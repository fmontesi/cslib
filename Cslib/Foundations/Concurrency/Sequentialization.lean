/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

module

public import Cslib.Foundations.Concurrency.Smurf
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Order.Bounds.Defs

/-!
# Representative sequentializations

A finite sequentialization of a smurf LTS represents every trace of the original LTS, up to an
extra suffix and swaps of independent labels. The construction maintains an executable residual
target: independent waiting steps preserve it, and consuming steps shorten it. The cycle condition
rules out infinite waiting by finite well-founded induction.

Luc's development, with help from DeepSeek-V4.1-Flash-1017 and Codex GPT-6 Astra Light.
-/

@[expose] public section

namespace Cslib.Concurrency

variable {RState State Label : Type*} {B : Branching Label} {I : Label → Label → Prop}

/-- LTS is sequential with conditional branching; no concurrent choice. -/
structure Sequential (B : Branching Label) (lts : LTS State Label) : Prop where
  /-- An enabled label is nonconditional or has an enabled matching partner. -/
  nonconditional_or_matching : ∀ s μ₁ s₁, lts.Tr s μ₁ s₁ →
    ¬ B.conditional μ₁ ∨ ∃ μ₂ s₂, lts.Tr s μ₂ s₂ ∧ B.matching μ₁ μ₂
  /-- Any two distinct labels enabled at the same state match. -/
  distinct_labels_match : ∀ s μ₁ μ₂ s₁ s₂,
    (lts.Tr s μ₁ s₁ ∧ lts.Tr s μ₂ s₂ ∧ μ₁ ≠ μ₂) → B.matching μ₁ μ₂

/-- In a sequential LTS, every enabled conditional label has an enabled matching partner. -/
@[grind →]
theorem isSequential_conditional_partner {lts : LTS State Label}
    (hseq : Sequential B lts) :
    ∀ s μ s', lts.Tr s μ s' → B.conditional μ →
      ∃ μ₂, B.matching μ μ₂ ∧ ∃ s₂, lts.Tr s μ₂ s₂ := by
  -- The sequentiality condition supplies a matching partner for a conditional transition.
  grind [hseq.nonconditional_or_matching]

/-- A sequential LTS whose state map preserves the initial state, steps, and terminal states.
On each nonempty cycle, every label enabled at the image of the starting state depends on
at least one label of the cycle. -/
structure Sequentialization (B : Branching Label) (I : Label → Label → Prop)
    (lts₁ : LTS RState Label) (lts₂ : LTS State Label) (s₁ : RState) (s₂ : State)
    (φ : RState → State) : Prop where
  /-- The source LTS is sequential. -/
  sequential : Sequential B lts₁
  -- TODO: if lts₂ finite then lts₁ also finite?
  /-- The state map sends the source initial state to the target initial state. -/
  map_initial : φ s₁ = s₂
  /-- The graph of the state map is a simulation. -/
  map_step : lts₁.IsSimulation lts₂ (fun s t => φ s = t)
  /-- The state map sends terminal states to terminal states. -/
  map_terminal : ∀ s, lts₁.IsTerminal s → lts₂.IsTerminal (φ s)
  /-- Every label enabled at the image of a nonempty cycle's starting state depends on
  some label of the cycle. -/
  cycle_dependency : ∀ s μs, μs ≠ [] → lts₁.MTr s μs s →
    ∀ μ s', lts₂.Tr (φ s) μ s' → ∃ μ' ∈ μs, ¬ I μ μ'

/-- If each allowed step preserves an invariant and lowers a natural-number rank, then
an allowed trace preserves the invariant and its length is bounded by the rank decrease. -/
theorem rank_bound_of_steps {R : LTS RState Label} {P : RState → Prop} {allowed : Label → Prop}
    {rank : RState → Nat}
    (step : ∀ {x a y}, P x → R.Tr x a y → allowed a → P y ∧ rank y < rank x)
    {x y : RState} {w : List Label} (run : R.MTr x w y) :
    P x → (∀ a ∈ w, allowed a) → P y ∧ w.length + rank y ≤ rank x := by
  induction run <;> grind

/-- A nonempty cycle must contain a label outside any class of labels whose traces
satisfy a rank-decrease bound. -/
theorem exists_mem_of_cycle_rank_bound {w : List Label} {allowed : Label → Prop} {rank : Nat}
    (hne : w ≠ []) (bound : (∀ a ∈ w, allowed a) → w.length + rank ≤ rank) :
    ∃ a ∈ w, ¬ allowed a := by grind

section Helpers

variable [Independence I] {R : LTS RState Label} {A : LTS State Label}
  {φ : RState → State}

/-- A matching partner also commutes with an executable prefix independent of the original
branch, provided both branches are initially enabled. -/
@[grind →]
private lemma matching_prefix_independent (h : Smurf A I B)
    -- matching pair `a b`, `a` independent of a trace `p`
    {a b : Label} (hm : B.matching a b) {p : List Label} {s sb t : State}
    (hb : A.Tr s b sb) (hp : A.MTr s p t)
    -- then `b` is also independent of `p`
    (hind : ∀ c ∈ p, I a c) : ∀ c ∈ p, I b c := by
  -- either `b` and `p` are independent, or the two hit an equality or a match
  rcases enabled_trace_cases h hb hp <;>
    grind [Std.Irrefl.irrefl (r := I), Std.Symm.symm (r := B.matching),
      B.functional, enabled_trace_cases]

/-- Move an enabled occurrence to the front and retain an executable residual target. -/
private lemma consume_enabled (h : Smurf A I B)
    -- `A` is Smurf, `R`-transitions map onto `A`
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    {q q' : RState} {t : State} {a : Label} {p r : List Label}
    -- `a` enabled in `R`, `p ++ a :: r` enabled in `A`, `a` independent of `p`
    (ha : R.Tr q a q') (hw : A.MTr (φ q) (p ++ a :: r) t)
    (hind : ∀ b ∈ p, I a b) :
    -- then `a` commutes along `p` in `A`, while retaining the tail `r`
    List.PermUpTo I (p ++ a :: r) (a :: (p ++ r)) ∧
      p ++ r ∈ A.traces (φ q') := by
  grind [LTS.traces, LTS.MTr.cons_iff, Std.Symm.symm (r := I), permUpTo_move_front]

/-- `WaitingPath R A I φ w q' q` holds when the target trace `w` is enabled at `φ q` and a
nonempty path from `q` to `q'` uses only labels independent of `w`. The predecessor comes first
for well-founded induction. -/
private def WaitingPath (R : LTS RState Label) (A : LTS State Label) (I : Label → Label → Prop)
    (φ : RState → State) (w : List Label) (q' q : RState) : Prop :=
  ∃ d, d ≠ [] ∧ R.MTr q d q' ∧ (∀ c ∈ d, ∀ b ∈ w, I c b) ∧ w ∈ A.traces (φ q)

namespace WaitingPath

omit [Independence I] in
/-- Waiting paths compose by concatenating their traces. -/
private lemma trans {w : List Label} : IsTrans RState (WaitingPath R A I φ w) := ⟨by
  intro x y z
  unfold WaitingPath
  rintro ⟨d, hd, hrun, hind, _⟩ ⟨e, _, hrun', hind', hw⟩
  refine ⟨e ++ d, ?_, LTS.MTr.comp R hrun' hrun, ?_, hw⟩
  · simp [hd]
  · simpa only [List.mem_append, or_imp, forall_and] using And.intro hind' hind⟩

/-- The cycle condition makes waiting paths irreflexive, hence well-founded on finite states. -/
private lemma wellFounded [Finite RState] {w : List Label} (hne : w ≠ [])
    (hcycle : ∀ q d, d ≠ [] → R.MTr q d q →
      ∀ a s, A.Tr (φ q) a s → ∃ b ∈ d, ¬ I a b) :
    WellFounded (WaitingPath R A I φ w) := by
  have : IsTrans RState (WaitingPath R A I φ w) := trans
  have : Std.Irrefl (WaitingPath R A I φ w) := ⟨by
    intro q
    unfold WaitingPath
    rintro ⟨d, hd, hrun, hind, t, ht⟩
    cases w with
    | nil => exact hne rfl
    | cons a w =>
      obtain ⟨s, ha, _⟩ := LTS.MTr.cons_iff.mp ht
      obtain ⟨b, hb, hnot⟩ := hcycle q d hd hrun a s ha
      exact hnot (Std.Symm.symm (r := I) (a := b) (b := a)
        (hind b hb a List.mem_cons_self))⟩
  exact Finite.wellFounded_of_trans_of_irrefl (WaitingPath R A I φ w)

end WaitingPath

/-- A nonempty executable residual target admits either a waiting path that preserves the target
or a step that consumes one of its occurrences. -/
private lemma wait_or_consume (h : Smurf A I B)
    -- `A` is smurf, `R` is sequential, `R`-transitions and -terminals map onto `A`
    (hseq : Sequential B R)
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    (hterm : ∀ q, R.IsTerminal q → A.IsTerminal (φ q))
    -- `w` is a nonempty trace of `A`
    {q : RState} {w : List Label} (hne : w ≠ []) (hw : w ∈ A.traces (φ q)) :
    -- then either `R` has a waiting path after which `w` remains enabled
    (∃ q', WaitingPath R A I φ w q' q ∧ w ∈ A.traces (φ q')) ∨
    -- or `R` can execute a label from `w`, after which the remainder of `w` remains enabled
    (∃ a q' w', R.Tr q a q' ∧ List.PermUpTo I w (a :: w') ∧
      w' ∈ A.traces (φ q')) := by
  classical
  obtain ⟨_, ht⟩ := hw
  -- `R` can take a transition `a`
  have henabled : ∃ a q', R.Tr q a q' := by
    cases w <;> grind [LTS.IsTerminal, LTS.MTr.cons_iff]
  obtain ⟨a, qa, ha⟩ := henabled
  -- either `a` fully commutes with `w`, or they hit a match or equality
  rcases enabled_trace_cases h (hmap q a qa ha) ht
  · refine Or.inl ⟨qa, ?_, ?_⟩
    · grind [WaitingPath, LTS.traces, → LTS.MTr.single]
    · grind [LTS.traces, Std.Symm.symm (r := I), → diamond_label_trace]
  · grind [LTS.MTr.split, B.functional, → B.matchcond, → consume_enabled (φ := φ),
    → diamond_label_trace]

/-- Waiting paths are finite: a repeated state would give a nonempty cycle independent of
an enabled head of the target. Thus some finite waiting path ends in a consuming step. -/
private lemma finite_progress [Finite RState] (h : Smurf A I B)
    -- `A` is Smurf, `R` is its sequentialization
    (hseq : Sequential B R)
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    (hterm : ∀ q, R.IsTerminal q → A.IsTerminal (φ q))
    (hcycle : ∀ q d, d ≠ [] → R.MTr q d q →
      ∀ a s, A.Tr (φ q) a s → ∃ b ∈ d, ¬ I a b)
    -- `A` contains a non-empty trace `w`
    {q : RState} {w : List Label} (hne : w ≠ []) (hw : w ∈ A.traces (φ q)) :
    -- then `R` has a trace `d ++ [a]`
    ∃ d a q' w', R.MTr q (d ++ [a]) q' ∧
      -- s.t. `d` is independent of `w`
      (∀ c ∈ d, ∀ b ∈ w, I c b) ∧
      -- and `a` can be commuted to the front of `w`, leaving its tail enabled
      List.PermUpTo I w (a :: w') ∧ w' ∈ A.traces (φ q') := by
  have hwf := WaitingPath.wellFounded hne hcycle
  induction q using hwf.induction with
  | _ q ih =>
    rcases wait_or_consume h hseq hmap hterm hne hw with ⟨qa, hwait, hw'⟩ | _
    -- Prepend the waiting path to the trace supplied by the induction hypothesis.
    · obtain ⟨d, a, q', w', hrun, hind, hperm, htail⟩ := ih qa hwait hw'
      obtain ⟨e, _, hrun', hind', _⟩ := hwait
      refine ⟨e ++ d, a, q', w', ?_, ?_, hperm, htail⟩
      · simpa only [List.append_assoc] using LTS.MTr.comp R hrun' hrun
      · simpa only [List.mem_append, or_imp, forall_and] using And.intro hind' hind
    -- or `R` can consume a step from `w` directly, leaving the empty trace as a witness
    · exists []
      grind [→ LTS.MTr.single]

/-- Construct a representative by induction on the length of the executable residual target.
Waiting labels become the extra suffix; each consuming step strictly shortens the target. -/
private lemma sequentialization_copy_trace [Finite RState] (h : Smurf A I B)
    -- `A` is Smurf, `R` is its sequentialization
    (hseq : Sequential B R)
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    (hterm : ∀ q, R.IsTerminal q → A.IsTerminal (φ q))
    (hcycle : ∀ q d, d ≠ [] → R.MTr q d q → ∀ a s, A.Tr (φ q) a s → ∃ b ∈ d, ¬ I a b)
    (q : RState) (w : List Label) :
    -- then for all `A`-traces `w`, there exists an `R`-trace `v`
    -- such that `w` is a prefix of `v` up to permutation
    w ∈ A.traces (φ q) →
      ∃ v q' u, R.MTr q v q' ∧ List.PermUpTo I (w ++ u) v := by
  -- by induction on the length of `w`
  induction hn : w.length using Nat.strong_induction_on generalizing q w with
  | ind n ih =>
    intro hw
    -- if `w` is empty, then trivial
    by_cases hnil : w = []
    · subst w
      exact ⟨[], q, [], .refl, .nil⟩
    -- else `R` can execute some action `a` from `w` after a finite number of steps,
    -- leaving the tail `w'` enabled
    -- then the induction hypothesis applies on `w'`, which chains into a full witness
    obtain ⟨d, a, q', w', hrun, hind, hperm, hw'⟩ :=
      finite_progress h hseq hmap hterm hcycle hnil hw
    have hlen := hperm.length_eq
    obtain ⟨v, q'', u, hv, hp⟩ := ih w'.length (by grind) q' w' rfl hw'
    refine ⟨(d ++ [a]) ++ v, q'', d ++ u, LTS.MTr.comp R hrun hv, ?_⟩
    have _ : List.PermUpTo I (w ++ d) (d ++ w) := by grind
    have _ : List.PermUpTo I ((d ++ (a :: w')) ++ u) ((d ++ [a]) ++ v) := by
      grind [List.append_assoc, List.PermUpTo.cons]
    grind [List.PermUpTo.trans]

end Helpers

-- matching labels can never be independent, given the participation hypotheses
theorem matching_not_independent {Pid : Type*}
    {pn : Label → Finset Pid}
    (hpn₀ : ∀ l, (pn l).Nonempty)
    (hpn₁ : ∀ l₁ l₂, I l₁ l₂ → Disjoint (pn l₁) (pn l₂))
    (hpn₂ : ∀ l₁ l₂, B.matching l₁ l₂ → (pn l₁) = (pn l₂))
    (a b : Label) (hm : B.matching a b) :
    ¬ I a b := by grind

/-- **Theorem 18.** The traces of a finite-state sequentialization represent the traces of the
original SMuRF system. -/
theorem sequentialization_is_representative [Independence I] [Finite RState]
    (lts₁ : LTS RState Label) (lts₂ : LTS State Label)
    (hsmurf : Smurf lts₂ I B)
    (s₁ : RState) (s₂ : State) (φ : RState → State)
  : Sequentialization B I lts₁ lts₂ s₁ s₂ φ →
    @IsCofinalFor _ (tracePrefixLE I) (lts₂.traces s₂) (lts₁.traces s₁)
  := by
    intro h w hw
    rw [← h.map_initial] at hw
    have hmap (s μ s') (htr : lts₁.Tr s μ s') : lts₂.Tr (φ s) μ (φ s') :=
      let ⟨_, hstep, htarget⟩ := h.map_step.follow (s₂ := φ s) rfl htr
      htarget.symm ▸ hstep
    obtain ⟨v, q, u, hv, hperm⟩ :=
      sequentialization_copy_trace hsmurf h.sequential hmap h.map_terminal
        h.cycle_dependency s₁ w hw
    exact ⟨v, ⟨q, hv⟩, u, hperm⟩

end Cslib.Concurrency
