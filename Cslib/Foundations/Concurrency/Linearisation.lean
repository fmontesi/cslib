/-
Copyright (c) 2026 Luc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc
-/

module

public import Cslib.Foundations.Concurrency.Smurf
import Mathlib.Data.Fintype.Card

/-!
# Representative linearisations

A finite linearisation of a smurf LTS represents every trace of the original LTS, up to an
extra suffix and swaps of independent labels. The construction maintains an executable residual
target: independent waiting steps preserve it, and consuming steps shorten it. The cycle condition
rules out infinite waiting by finite well-founded induction.

Luc's development, with help from DeepSeek-V4.1-Flash-1017 and Codex GPT-6 Astra Light.
-/

@[expose] public section

namespace Cslib.Concurrency

variable {RState State Label : Type*} {B : Branching Label} {I : Label → Label → Prop}

/-- At each state, every enabled conditional label has an enabled matching partner,
and any two distinct enabled labels match. -/
def IsLinear (lts : LTS State Label) :=
  -- if transitions, either a non-conditional or a matching pair
  (∀ s μ₁ s₁, lts.Tr s μ₁ s₁ → (¬ B.conditional μ₁ ∨ (∃ μ₂ s₂, lts.Tr s μ₂ s₂ ∧ B.matching μ₁ μ₂)))
  -- only pairs are matching conditionals
  ∧ (∀ s μ₁ μ₂ s₁ s₂, (lts.Tr s μ₁ s₁ ∧ lts.Tr s μ₂ s₂ ∧ μ₁ ≠ μ₂) → B.matching μ₁ μ₂)

-- in a linear LTS, every conditional label has a matching partner
theorem isLinear_conditional_partner {lts : LTS State Label} (hlin : IsLinear (B := B) lts) :
    ∀ s μ s', lts.Tr s μ s' → B.conditional μ →
      ∃ μ₂, B.matching μ μ₂ ∧ ∃ s₂, lts.Tr s μ₂ s₂ := by
  intro s μ s' htr hcond
  -- linearity at a conditional transition yields a matching partner
  rcases hlin.1 s μ s' htr with hnc | ⟨μ₂, s₂, htr₂, hmatch⟩
  · exact absurd hcond hnc
  · exact ⟨μ₂, hmatch, s₂, htr₂⟩

/-- A linear LTS whose state map preserves the initial state, steps, and terminal states.
On each nonempty cycle, every label enabled at the image of the starting state depends on
at least one label of the cycle. -/
def IsLinearisation
    (lts₁ : LTS RState Label) (lts₂ : LTS State Label) (s₁ : RState) (s₂ : State)
    (φ : RState → State) :=
  -- `lts₁` is linear
  IsLinear (B := B) lts₁
  -- TODO: if lts₂ finite then lts₁ also finite?
  -- there exists a corresponding state for `s₂` in `lts₁`
  ∧ φ s₁ = s₂
  -- all `lts₁` transitions can be mapped onto `lts₂`
  ∧ (∀ s μ s', lts₁.Tr s μ s' → lts₂.Tr (φ s) μ (φ s'))
  -- a state in `lts₁` is only terminal if its mapping in `lts₂` is
  ∧ (∀ s, lts₁.IsTerminal s → lts₂.IsTerminal (φ s))
  -- for any non-empty cycle in `lts₁`, any transition from the corresponding state in `lts₂`
  -- cannot be fully independent
  -- note: the cycle must be non-empty, otherwise the quantifier below is unsatisfiable
  -- (every state reaches itself with the empty trace); if `μ ∈ μs`, then this is covered by
  -- the irreflexivity of `I`
  ∧ (∀ s μs, μs ≠ [] → lts₁.MTr s μs s →
      (∀ μ s', lts₂.Tr (φ s) μ s' → (∃ μ' ∈ μs, ¬ I μ μ')))

/-- If each allowed step preserves an invariant and lowers a natural-number rank, then
an allowed trace preserves the invariant and its length is bounded by the rank decrease. -/
theorem rank_bound_of_steps {R : LTS RState Label} {P : RState → Prop} {allowed : Label → Prop}
    {rank : RState → Nat}
    (step : ∀ {x a y}, P x → R.Tr x a y → allowed a → P y ∧ rank y < rank x)
    {x y : RState} {w : List Label} (run : R.MTr x w y) :
    P x → (∀ a ∈ w, allowed a) → P y ∧ w.length + rank y ≤ rank x := by
  induction run with
  | refl => simp
  | stepL tr _ ih =>
    intro hx hall
    obtain ⟨hz, decrease⟩ := step hx tr (hall _ List.mem_cons_self)
    obtain ⟨hy, bound⟩ := ih hz (fun b hb => hall b (List.mem_cons_of_mem _ hb))
    exact ⟨hy, by simp only [List.length_cons]; omega⟩

/-- A nonempty cycle must contain a label outside any class of labels whose traces
satisfy a rank-decrease bound. -/
theorem exists_mem_of_cycle_rank_bound {w : List Label} {allowed : Label → Prop} {rank : Nat}
    (hne : w ≠ []) (bound : (∀ a ∈ w, allowed a) → w.length + rank ≤ rank) :
    ∃ a ∈ w, ¬ allowed a := by
  by_contra! hall
  have := bound hall
  exact hne (List.eq_nil_of_length_eq_zero (by omega))

section Helpers

variable [Independence I] {R : LTS RState Label} {A : LTS State Label}
  {φ : RState → State}

/-- A matching partner also commutes with an executable prefix independent of the original
branch, provided both branches are initially enabled. -/
private lemma matching_prefix_independent (h : Smurf A I B)
    (hno : ∀ a b, B.matching a b → ¬ I a b)
    -- matching pair `a b`, `a` independent of a trace `p`
    {a b : Label} (hm : B.matching a b) {p : List Label} {s sb t : State}
    (hb : A.Tr s b sb) (hp : A.MTr s p t)
    -- then `b` is also independent of `p`
    (hind : ∀ c ∈ p, I a c) : ∀ c ∈ p, I b c := by
  -- either `b` and `p` are independent, or the two hit an equality or a match
  rcases enabled_trace_cases h hb hp with _ | ⟨pre, c, tail, rfl, _, heq | hmatch⟩
  -- independence completes the lemma
  · assumption
  -- if equality, then `b` is in `p` and `I a b`, which contradicts `hno`
  · subst c
    exact False.elim (hno a b hm (hind b (by simp)))
  -- if match, then by uniqueness of matching partners `a` is in `p`
  -- then `I a a`, which contradicts irreflexiveness of independence
  · have hac := B.functional b a c (Std.Symm.symm a b hm) hmatch
    subst c
    exact False.elim (Std.Irrefl.irrefl (r := I) a (hind a (by simp)))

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
  have hperm := permUpTo_move_front r (fun b hb => Std.Symm.symm a b (hind b hb))
  obtain ⟨sa, hsa, htail⟩ := LTS.MTr.cons_iff.mp (mtr_permUpTo h hperm hw)
  have heq := h.d (φ q) sa (φ q') a hsa (hmap q a q' ha)
  exact ⟨hperm, t, heq ▸ htail⟩

/-- A nonempty executable residual target admits either an independent waiting step or a
step consuming one of its occurrences. The branch choice consults the entire residual target. -/
private lemma wait_or_consume (h : Smurf A I B)
    -- `A` is smurf, `R` is linear, `R`-transitions and -terminals map onto `A`
    (hno : ∀ a b, B.matching a b → ¬ I a b)
    (hlinear : IsLinear (B := B) R)
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    (hterm : ∀ q, R.IsTerminal q → A.IsTerminal (φ q))
    -- `w` is a nonempty trace of `A`
    {q : RState} {w : List Label} (hne : w ≠ []) (hw : w ∈ A.traces (φ q)) :
    -- then either `R` can take an independent transition, after which `w` remains enabled
    (∃ a q', R.Tr q a q' ∧ (∀ b ∈ w, I a b) ∧ w ∈ A.traces (φ q')) ∨
    -- or `R` can execute a label from `w`, after which the remainder of `w` remains enabled
    (∃ a q' w', R.Tr q a q' ∧ List.PermUpTo I w (a :: w') ∧
      w' ∈ A.traces (φ q')) := by
  classical
  obtain ⟨t, ht⟩ := hw
  -- `R` can take a transition `a`
  have henabled : ∃ a q', R.Tr q a q' := by
    by_contra hn
    have hterminal : R.IsTerminal q := by simpa only [LTS.IsTerminal, not_exists] using hn
    cases w with
    | nil => exact hne rfl
    | cons b w =>
      obtain ⟨s, hs, _⟩ := LTS.MTr.cons_iff.mp ht
      exact hterm q hterminal b s hs
  obtain ⟨a, qa, ha⟩ := henabled
  -- either `a` fully commutes with `w`, or they hit a match or equality
  rcases enabled_trace_cases h (hmap q a qa ha) ht with hind | ⟨p, b, r, rfl, hind, heq⟩
  -- if the two fully commute, then `w` remains enabled after `a`
  · obtain ⟨t', ht'⟩ := diamond_label_trace h a w (φ q) (φ qa) t
      (hmap q a qa ha) ht (fun b hb => Std.Symm.symm (r := I) (a := a) (b := b) (hind b hb))
    exact Or.inl ⟨a, qa, ha, hind, t', ht'⟩
  -- else, they hit an equality or a match after an independent prefix `p`
  · obtain ⟨qb, hb, hind'⟩ : ∃ qb, R.Tr q b qb ∧ ∀ c ∈ p, I b c := by
      rcases heq with rfl | hm
      -- an equality gives a witness immediately
      · exact ⟨qa, ha, hind⟩
      -- a match yields a matching transition `b`
      -- `b` must also be independent of `p` (see `matching_prefix_independent`)
      -- then `b` serves as the witness instead of `a`
      · obtain ⟨b', hm', qb, hb⟩ := isLinear_conditional_partner hlinear q a qa ha
          (B.matchcond a b hm).1
        obtain rfl := B.functional a b' b hm' hm
        obtain ⟨sp, hp, _⟩ := LTS.MTr.split ht
        exact ⟨qb, hb, matching_prefix_independent h hno hm (hmap _ _ _ hb) hp hind⟩
    obtain ⟨hperm, htail⟩ := consume_enabled h hmap hb ht hind'
    exact Or.inr ⟨b, qb, p ++ r, hb, hperm, htail⟩

/-- Waiting paths are finite: a repeated state would give a nonempty cycle independent of
an enabled head of the target. Thus some finite waiting path ends in a consuming step. -/
private lemma finite_progress [Finite RState] (h : Smurf A I B)
    -- `A` is Smurf, `R` is its linearisation
    (hno : ∀ a b, B.matching a b → ¬ I a b)
    (hlinear : IsLinear (B := B) R)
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
  -- Orient the relation towards predecessors for well-founded induction. Its edges are
  -- nonempty waiting paths, not individual transitions, so transitivity is immediate.
  -- `q' q` is a waiting path if there is a non-empty trace `d` from `q` to `q'` that is
  -- independent of `w`
  let waits : RState → RState → Prop := fun q' q =>
    ∃ d, d ≠ [] ∧ R.MTr q d q' ∧ (∀ c ∈ d, ∀ b ∈ w, I c b) ∧
      w ∈ A.traces (φ q)
  -- waiting paths are transitively closed
  have : IsTrans RState waits := ⟨by
    rintro x y z ⟨d, hd, hrun, hind, _⟩ ⟨e, he, hrun', hind', hw⟩
    refine ⟨e ++ d, ?_, LTS.MTr.comp R hrun' hrun, ?_, hw⟩
    · simp [hd]
    · simpa only [List.mem_append, or_imp, forall_and] using And.intro hind' hind⟩
  -- waiting paths are irreflexive
  have : Std.Irrefl waits := ⟨by
    rintro q ⟨d, hd, hrun, hind, t, ht⟩
    cases w with
    | nil => exact hne rfl
    | cons a w =>
      obtain ⟨s, ha, _⟩ := LTS.MTr.cons_iff.mp ht
      obtain ⟨b, hb, hnot⟩ := hcycle q d hd hrun a s ha
      exact hnot (Std.Symm.symm (r := I) (a := b) (b := a)
        (hind b hb a List.mem_cons_self))⟩
  -- waiting paths are well-founded
  have hwf := Finite.wellFounded_of_trans_of_irrefl waits
  induction q using hwf.induction with
  | h q ih =>
    rcases wait_or_consume h hno hlinear hmap hterm hne hw with
      ⟨a, qa, ha, hind, hw'⟩ | ⟨a, qa, w', ha, hperm, hw'⟩
    -- either `R` can take an independent waiting step `a` to `qa`, and `w` remains enabled
    -- then `qa q` is a waiting path and, by the induction hypothesis, we obtain a witness
    · have hwait : waits qa q := ⟨[a], by simp, LTS.MTr.single R ha,
        by simpa only [List.mem_singleton, forall_eq] using hind, hw⟩
      obtain ⟨d, b, qb, w', hrun, hind', hperm, hw''⟩ := ih qa hwait hw'
      refine ⟨a :: d, b, qb, w', .stepL ha hrun, ?_, hperm, hw''⟩
      intro c hc x hx
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hind x hx
      · exact hind' c hc x hx
    -- or `R` can consume a step from `w` directly, leaving the empty trace as a witness
    · exact ⟨[], a, qa, w', LTS.MTr.single R ha, by simp, hperm, hw'⟩

/-- Construct a representative by induction on the length of the executable residual target.
Waiting labels become the extra suffix; each consuming step strictly shortens the target. -/
private lemma lin_copy_trace [Finite RState] (h : Smurf A I B)
    -- `A` is Smurf, `R` is its linearisation
    (hno : ∀ a b, B.matching a b → ¬ I a b)
    (hlinear : IsLinear (B := B) R)
    (hmap : ∀ q a q', R.Tr q a q' → A.Tr (φ q) a (φ q'))
    (hterm : ∀ q, R.IsTerminal q → A.IsTerminal (φ q))
    (hcycle : ∀ q d, d ≠ [] → R.MTr q d q →
      ∀ a s, A.Tr (φ q) a s → ∃ b ∈ d, ¬ I a b) :
    -- then for all `A`-traces `w`, there exists an `R`-trace `v`
    -- such that `w` is a prefix of `v` up to permutation
    ∀ q w, w ∈ A.traces (φ q) →
      ∃ v q' u, R.MTr q v q' ∧ List.PermUpTo I (w ++ u) v := by
  intro q w
  -- by induction on the length of `w`
  induction hn : w.length using Nat.strong_induction_on generalizing q w with
  | h n ih =>
    intro hw
    -- if `w` is empty, then trivial
    by_cases hnil : w = []
    · subst w
      exact ⟨[], q, [], .refl, .nil⟩
    -- else `R` can execute some action `a` from `w` after a finite number of steps,
    -- leaving the tail `w'` enabled
    -- then the induction hypothesis applies on `w'`, which chains into a full witness
    obtain ⟨d, a, q', w', hrun, hind, hperm, hw'⟩ :=
      finite_progress h hno hlinear hmap hterm hcycle hnil hw
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    obtain ⟨v, q'', u, hv, hp⟩ := ih w'.length (by omega) q' w' rfl hw'
    refine ⟨(d ++ [a]) ++ v, q'', d ++ u, LTS.MTr.comp R hrun hv, ?_⟩
    have hswap : List.PermUpTo I (w ++ d) (d ++ w) :=
      permUpTo_append_comm w d fun b hb c hc =>
        Std.Symm.symm (r := I) (a := c) (b := b) (hind c hc b hb)
    have h₁ : List.PermUpTo I (w ++ (d ++ u)) ((d ++ w) ++ u) := by
      simpa only [List.append_assoc] using List.PermUpTo.append_right u _ _ hswap
    have h₂ : List.PermUpTo I ((d ++ w) ++ u) ((d ++ (a :: w')) ++ u) :=
      List.PermUpTo.append_right u _ _ (List.PermUpTo.append_left d _ _ hperm)
    have h₃ : List.PermUpTo I ((d ++ (a :: w')) ++ u) ((d ++ [a]) ++ v) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        List.PermUpTo.append_left d _ _ (List.PermUpTo.cons a hp)
    exact h₁.trans (h₂.trans h₃)

end Helpers

-- matching labels can never be independent, given the participation hypotheses
theorem matching_not_independent {Pid : Type*}
    {pn : Label → Finset Pid}
    (hpn₀ : ∀ l, (pn l).Nonempty)
    (hpn₁ : ∀ l₁ l₂, I l₁ l₂ → Disjoint (pn l₁) (pn l₂))
    (hpn₂ : ∀ l₁ l₂, B.matching l₁ l₂ → (pn l₁) = (pn l₂)) :
    ∀ a b, B.matching a b → ¬ I a b := by
  intro a b hm hi
  -- matching labels participate in the same set of processes, while independent labels
  -- participate in disjoint ones
  obtain ⟨p, hp⟩ := hpn₀ a
  have hp' : p ∈ pn b := (hpn₂ a b hm) ▸ hp
  exact Finset.disjoint_left.mp (hpn₁ a b hi) hp hp'

/-- **Theorem 18.** If matching labels are dependent, the traces of a finite-state
linearisation represent the traces of the original SMuRF system. -/
theorem linearisation_is_representative [Independence I] [Finite RState]
    (lts₁ : LTS RState Label) (lts₂ : LTS State Label)
    (hsmurf : Smurf lts₂ I B) (hno : ∀ a b, B.matching a b → ¬ I a b)
    (s₁ : RState) (s₂ : State) (φ : RState → State)
  : IsLinearisation (B := B) (I := I) lts₁ lts₂ s₁ s₂ φ →
    IsRepresentative I (lts₁.traces s₁) (lts₂.traces s₂)
  := by
    intro ⟨hlinear, hinit, hmap, hterm, hcycle⟩ w hw
    rw [← hinit] at hw
    obtain ⟨v, q, u, hv, hperm⟩ :=
      lin_copy_trace hsmurf hno hlinear hmap hterm hcycle s₁ w hw
    exact ⟨u, v, ⟨q, hv⟩, hperm⟩

end Cslib.Concurrency
