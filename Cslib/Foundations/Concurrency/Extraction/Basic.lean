/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

module

public import Cslib.Foundations.Concurrency.Sequentialization
public import Cslib.Languages.Mech.Choreography.Basic
public import Cslib.Languages.StatefulProcesses.Network

namespace Cslib.StatefulProcesses

/-- The process names participating in a symbolic network transition label. -/
@[expose] public def Network.TrLabel.pn [DecidableEq Pid] :
    Network.TrLabel Pid Var Val FunId SelLabel → Finset Pid
  | .local p _ => {p}
  | .com p _ q _ | .sel p q _ => {p, q}

public theorem Network.TrLabel.pn_nonempty [DecidableEq Pid]
    (μ : Network.TrLabel Pid Var Val FunId SelLabel) :
    μ.pn.Nonempty := by
  cases μ <;> simp [Network.TrLabel.pn]

/-- Two enabled actions coincide, choose opposite branches of one conditional, or receive
selections from the same peer. -/
public theorem Process.Tr.distinct_actions (ha : Process.Tr defs src a dst₁)
    (hb : Process.Tr defs src b dst₂) :
    a = b ∨ (∃ e, (a = .condThen e ∧ b = .condElse e) ∨ (a = .condElse e ∧ b = .condThen e)) ∨
    (∃ p l k, a = .recvLabel p l ∧ b = .recvLabel p k ∧ l ≠ k) := by
  induction ha generalizing b dst₂ <;> cases hb <;> grind

local grind_pattern Process.Tr.distinct_actions =>
  Process.Tr defs src a dst₁, Process.Tr defs src b dst₂

/-- Distinct enabled network labels have disjoint participants or are matching conditionals. -/
public theorem Network.Tr.distinct_labels [DecidableEq Pid]
    {defs : Process.Defs Pid Var Val FunId SelLabel ProcName}
    (ha : Network.Tr defs src a dst₁) (hb : Network.Tr defs src b dst₂) (hne : a ≠ b) :
    Disjoint a.pn b.pn ∨ ∃ p e,
      (a = .local p (.condThen e) ∧ b = .local p (.condElse e)) ∨
      (a = .local p (.condElse e) ∧ b = .local p (.condThen e)) := by
  cases ha <;> cases hb <;>
    simp_all only [Network.TrLabel.pn, Finset.disjoint_singleton_left,
      Finset.disjoint_singleton_right, Finset.disjoint_insert_left, Finset.mem_insert,
      Finset.mem_singleton, Process.lts] <;>
    grind [Act.isInternal]

/-- A symbolic process action determines its successor. -/
public theorem Process.Tr.deterministic (ha : Process.Tr defs src a t)
    (hb : Process.Tr defs src a u) : t = u := by
  induction ha generalizing u <;> cases hb <;> grind

section
variable [DecidableEq Pid] {defs : Process.Defs Pid Var Val FunId SelLabel ProcName}

private theorem Network.Tr.eq_outside (h : Network.Tr defs s a t) (hp : p ∉ a.pn) :
    t p = s p := by
  cases h <;> simp_all only [Network.TrLabel.pn, HasSubstitution.subst, Function.update_apply,
    Finset.mem_singleton, Finset.mem_insert] <;> grind

private theorem Network.Tr.replay (h : Network.Tr defs s a t)
    (hs : ∀ p ∈ a.pn, u p = s p)
    (ht : ∀ p, v p = if p ∈ a.pn then t p else u p) :
    Network.Tr defs u a v := by
  cases h
  all_goals first
    | apply Network.Tr.local (by assumption)
    | apply Network.Tr.com
    | apply Network.Tr.sel
  all_goals first
    | rwa [hs _ (by simp [Network.TrLabel.pn])]
    | funext p
      simp_all only [Network.TrLabel.pn, HasSubstitution.subst, Function.update_apply,
        Finset.mem_singleton, Finset.mem_insert]
      grind

/-- A step enabled after a disjoint step was already enabled before it. -/
public theorem Network.Tr.backward_concurrency (ha : Network.Tr defs s a t)
    (hb : Network.Tr defs t b v) (hd : Disjoint a.pn b.pn) :
    ∃ u, Network.Tr defs s b u := by
  refine ⟨_, hb.replay (u := s) (v := fun p => if p ∈ b.pn then v p else s p) ?_ (fun _ => rfl)⟩
  grind [Finset.disjoint_left, Network.Tr.eq_outside]

/-- Two steps with disjoint participants commute to a common successor. -/
public theorem Network.Tr.forward_diamond (ha : Network.Tr defs s a t)
    (hb : Network.Tr defs s b u) (hd : Disjoint a.pn b.pn) :
    ∃ v, Network.Tr defs t b v ∧ Network.Tr defs u a v := by
  refine ⟨fun p => if p ∈ a.pn then t p else u p, hb.replay ?_ ?_, ha.replay ?_ (fun _ => rfl)⟩ <;>
    grind [Finset.disjoint_left, Network.Tr.eq_outside, Network.Tr.replay]

/-- A symbolic network label determines its successor. -/
public theorem Network.Tr.deterministic (ha : Network.Tr defs src a t)
    (hb : Network.Tr defs src a u) : t = u := by
  cases ha <;> cases hb <;> simp only [Process.lts] at * <;> grind [→ Process.Tr.deterministic]

end

-- end Cslib.StatefulProcesses

namespace Extraction

open Cslib.StatefulProcesses
open Cslib.Languages.Mech (Choreography)
open Cslib.Concurrency

/- Show that LTS for Network of  Stateful Process is Smurf. -/

def SPI [DecidableEq Pid] (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop :=
  Disjoint a.pn b.pn

namespace SPI

private lemma symm [DecidableEq Pid] :
    Std.Symm (α := Network.TrLabel Pid Var Val FunId SelLabel) SPI := by
  grind [Std.Symm, SPI]

private lemma irrefl [DecidableEq Pid] :
    Std.Irrefl (α := Network.TrLabel Pid Var Val FunId SelLabel) SPI := by
  grind [Std.Irrefl, SPI, Network.TrLabel.pn_nonempty]

private lemma independence [DecidableEq Pid] :
    Independence (α := Network.TrLabel Pid Var Val FunId SelLabel) SPI := by
  exact @Concurrency.Independence.mk _ _ symm irrefl

end SPI

def BCond (a : Network.TrLabel Pid Var Val FunId SelLabel) : Prop := match a with
  | Network.TrLabel.local _ μ => match μ with
    | Act.condThen _ | Act.condElse _ => True
    | _ => False
  | _ => False

def BMatch (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop := match a, b with
  | Network.TrLabel.local pa μa, Network.TrLabel.local pb μb => match μa, μb with
    | Act.condThen ea, Act.condElse eb => pa = pb ∧ ea = eb
    | Act.condElse ea, Act.condThen eb => pa = pb ∧ ea = eb
    | _, _ => False
  | _, _ => False

namespace BMatch

private lemma match_eq_pn [DecidableEq Pid] : BMatch (Pid := Pid) a b → a.pn = b.pn := by
  intro hab
  unfold BMatch at hab
  grind [Network.TrLabel.pn]

private lemma symm : Std.Symm (α := Network.TrLabel Pid Var Val FunId SelLabel) BMatch := by
  constructor
  intro a b hab
  unfold BMatch at hab ⊢
  grind

private lemma irrefl : Std.Irrefl (α := Network.TrLabel Pid Var Val FunId SelLabel) BMatch := by
  constructor
  unfold BMatch
  grind

private lemma functional : ∀ (a b c : Network.TrLabel Pid Var Val FunId SelLabel),
    BMatch a b → BMatch a c → b = c := by
  intro a b c hab hac
  unfold BMatch at hab hac
  grind

private lemma matchcond : ∀ (a b : Network.TrLabel Pid Var Val FunId SelLabel),
    BMatch a b → BCond a ∧ BCond b := by
  intro a b hab
  unfold BMatch at hab
  grind [BCond]

-- TODO analyse
private lemma match_has_partner_proc
    {defs : Process.Defs Pid Var Val FunId SelLabel ProcName} {p : Pid}
    (step : Process.Tr defs pr μ next) (hcond : BCond (.local p μ)) :
    ∃ ν next', BMatch (.local p μ) (.local p ν) ∧ Process.Tr defs pr ν next' := by
  induction step
  case pre prf _ | recvLabel =>
    grind [BCond]
  case condThen guard _ _ =>
    exact ⟨.condElse guard, _, ⟨rfl, rfl⟩, .condElse⟩
  case condElse guard _ _ =>
    exact ⟨.condThen guard, _, ⟨rfl, rfl⟩, .condThen⟩
  case call _ _ ih =>
    obtain ⟨act', dst', _, _⟩ := ih hcond
    exists act', dst'
    grind [Process.Tr.call]

-- TODO analyse
private lemma match_has_partner [DecidableEq Pid]
    {defs : Process.Defs Pid Var Val FunId SelLabel ProcName}
    {a : Network.TrLabel Pid Var Val FunId SelLabel}
    (step : Network.Tr defs src a dst) (hcond : BCond a) :
    ∃ b dst', BMatch a b ∧ Network.Tr defs src b dst' := by
  cases step
  · rename_i act _ p _ htr _
    obtain ⟨ν, next', hm, ht⟩ := match_has_partner_proc (p := p) htr hcond
    have hi : ν.isInternal := by
      cases act <;> cases ν <;> simp_all [BMatch, Act.isInternal]
    exists .local p ν
    grind [Network.Tr.local _ ht rfl]
  · grind [BCond]
  · grind [BCond]

end BMatch

/-- Conditional branching for symbolic stateful-process networks. -/
public def SPB : Branching (Network.TrLabel Pid Var Val FunId SelLabel) where
  conditional := BCond
  matching := BMatch
  symm := BMatch.symm
  irrefl := BMatch.irrefl
  functional := BMatch.functional
  matchcond := BMatch.matchcond

theorem is_smurf
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName) [hpid : DecidableEq Pid] :
    ∃ I, ∃ hI : Independence I, ∃ B, @Smurf _ _ (Network.lts defs) I hI B := by
  exists SPI, SPI.independence, SPB
  unfold SPB
  -- show all Smurf properties
  refine @Smurf.mk _ _ _ _ SPI.independence _ ?_ ?_
    ?_ ?_ ?_ ?_
  -- matching labels not independent
  · grind [SPI, BMatch.match_eq_pn, Network.TrLabel.pn_nonempty]
  -- conditional labels have a partner
  · intro _ _ _ ⟨hc, ht⟩
    exact BMatch.match_has_partner ht hc
  -- distinct enabled labels are independent or matching
  · intro s s₁ s₂ l₁ l₂ hne ⟨hl₁, hl₂⟩
    grind [SPI, BMatch, Network.Tr.distinct_labels hl₁ hl₂ hne]
  -- an enabled label is also enabled before an independent label
  · intro _ _ _ _ ⟨hd, steps⟩
    obtain ⟨_, ha, rest⟩ := LTS.MTr.cons_iff.mp steps
    obtain ⟨_, hb, _⟩ := LTS.MTr.cons_iff.mp rest
    exact Network.Tr.backward_concurrency ha hb hd
  -- diamond
  · intro _ _ _ _ _ ⟨hd, ha, hb⟩
    exact Network.Tr.forward_diamond ha hb hd
  -- deterministic
  · intro _ _ _ _ ha hb
    exact Network.Tr.deterministic ha hb

section
-- variable {defs : Process.Defs Pid Var Val FunId SelLabel ProcName}

-- The stuff in this section follows `Implementing Choreography Extraction`,
-- by `Cruz-Filipe, Larsen, Montesi and Safina (2022)`.
-- first, DAG-ify the LTS: identify nodes with multiple incoming edges
-- (or at least one edge for the initial state)
-- then reroute all these edges to a new copy of the target node
-- these target nodes will later be extracted to procedure calls

/-- States with two distinct incoming edges in the LTS reachable from `initial`.
The initial state needs only one incoming edge. -/
public def subprocedure_states [DecidableEq Pid]
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName)
    (initial : Network Pid Var Val FunId SelLabel ProcName) :
    Set (Network Pid Var Val FunId SelLabel ProcName) :=
  let lts := Network.lts defs
  { dst | ∃ src μ, lts.CanReach initial src ∧ lts.Tr src μ dst ∧
      (dst = initial ∨ ∃ src' μ', lts.CanReach initial src' ∧ lts.Tr src' μ' dst ∧
        (src', μ') ≠ (src, μ)) }

/-- A subprocedure state `.subprocedure target` refers to the network state `.network target`. -/
public inductive ExtractionState (Pid Var Val FunId SelLabel ProcName : Type*) where
  | network (net : Network Pid Var Val FunId SelLabel ProcName)
  | subprocedure (target : Network Pid Var Val FunId SelLabel ProcName)

/-- The type of labelled transition systems used after preprocessing. -/
public abbrev ExtractionLTS (Pid Var Val FunId SelLabel ProcName : Type*) :=
  LTS (ExtractionState Pid Var Val FunId SelLabel ProcName)
    (Network.TrLabel Pid Var Val FunId SelLabel)

/-- Redirect transitions in the network graph generated by `initial` to terminal
subprocedure copies whenever their destination is a subprocedure target. -/
public def dagify [DecidableEq Pid]
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName)
    (initial : Network Pid Var Val FunId SelLabel ProcName) :
    ExtractionLTS Pid Var Val FunId SelLabel ProcName :=
  let lts := Network.lts defs
  let targets := subprocedure_states defs initial
  { Tr := fun src μ dst => match src with
      | .network s => lts.CanReach initial s ∧ match dst with
        | .network t => lts.Tr s μ t ∧ t ∉ targets
        | .subprocedure t => lts.Tr s μ t ∧ t ∈ targets
      | .subprocedure _ => False }

/-- Redirecting incoming edges to terminal subprocedure copies breaks every cycle. -/
public theorem dagify_acyclic [DecidableEq Pid]
    (initial : Network Pid Var Val FunId SelLabel ProcName) :
    (dagify defs initial).Acyclic := by
  -- `lts` is the original LTS (before `dagify`)
  let lts := Network.lts defs
  refine { acyclic := ⟨fun state cycle => ?_⟩ }
  -- Assuming a nonempty cycle on `state`, there is a transition from `state` (`first`) and then
  -- some path back (`rest`)
  obtain ⟨_, ⟨_, first⟩, rest⟩ := Relation.TransGen.head'_iff.mp cycle
  cases state with
  -- a subprocedure state has no outgoing transitions
  -- yields a contradiction immediately
  | subprocedure => grind [dagify]
  | network dst =>
    -- otherwise, take a path from `initial` to `state` in the original `lts`
    obtain ⟨path, reaches⟩ := first.1
    clear first rest
    induction path using List.reverseRecOn generalizing dst with
    -- if the path is empty, then `initial` is part of the cycle and has an incoming transition
    -- which contradicts `dagify`
    | nil =>
      have heq := (LTS.MTr.nil_iff lts initial dst).mp reaches
      obtain ⟨pred, _, μ, last⟩ := Relation.TransGen.tail'_iff.mp cycle
      cases pred with
      | subprocedure => exact last.elim
      | network s => exact last.2.2 ⟨s, μ, last.1, last.2.1, Or.inl heq.symm⟩
    -- else, split the final `label` of the prefix `path`
    -- induction hypothesis `ih` states that any cycle on a node in `path` yields a contradiction
    | append_singleton path label ih =>
      -- `prev` is the previous state on `path` (original `lts`)
      obtain ⟨prev, prefixPath, lastStep⟩ := LTS.MTr.split reaches
      have step := (LTS.MTr.singleton_iff lts prev label dst).mp lastStep
      -- `pred` is the previous state in the cycle from `dst`
      obtain ⟨pred, rest, μ, last⟩ := Relation.TransGen.tail'_iff.mp cycle
      cases pred with
      | subprocedure => exact last.elim
      | network s =>
        -- `prev` and `pred` must coincide, since distinct predecessors would have caused
        -- `dagify` to redirect the transitions
        have eq : prev = s := by
          by_contra ne
          exact last.2.2 ⟨s, μ, last.1, last.2.1, Or.inr
            ⟨prev, label, ⟨path, prefixPath⟩, step, fun h => ne (congrArg Prod.fst h)⟩⟩
        subst prev
        -- then the induction hypothesis gives a contradiction
        -- grind [dagify]
        exact ih (dst := s) (Relation.TransGen.head' ⟨μ, last⟩ rest) prefixPath

/-- DAG-ifying a Sequential LTS yields a Sequential LTS. -/
public theorem dagify_seq [DecidableEq Pid]
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName)
    (hseq : Sequential SPB (Network.lts defs))
    (initial : Network Pid Var Val FunId SelLabel ProcName) :
    Sequential SPB (dagify defs initial) := by
  -- grab the underlying network `lts`
  -- `lts` must have the same transition, and its sequentiality witnesses carry over
  let lts := Network.lts defs
  constructor
  -- goal: transition is either nonconditional, or has a matching transition
  · intro s μ₁ s₁ h₁
    cases s with
    | subprocedure _ => grind [dagify]
    | network n =>
      have ⟨n', hn⟩ : ∃ n', lts.Tr n μ₁ n' := by grind [dagify]
      rcases hseq.nonconditional_or_matching n μ₁ n' hn with _ | ⟨μ₂, n₂, _⟩
      · grind
      · apply Or.inr
        exists μ₂
        by_cases n₂ ∈ subprocedure_states defs initial
        · exists (ExtractionState.subprocedure n₂)
          grind [dagify]
        · exists (ExtractionState.network n₂)
          grind [dagify]
  -- goal: distinct transitions must be a matching pair
  · grind [dagify, Sequential]

/-- Helper def to convert a `Cslib.Mech.Expr` into a `Cslib.Languages.Mech.Expr`.
TODO: check with Fabrizio whether the distinction between the two is intended,
or whether both should actually use `Cslib.Mech.Expr`. -/
public def expr_to_chor_expr
    (e : Cslib.Mech.Expr Var Val FunId) :
    Cslib.Languages.Mech.Expr Var Val FunId := by
  sorry

/-- Extract a single subprocedure from a Sequential ExtractionLTS. -/
public noncomputable def extract_single [DecidableEq Pid]
    (lts : ExtractionLTS Pid Var Val FunId SelLabel ProcName)
    (hseq : Sequential SPB lts)
    (hacyclic : lts.Acyclic)
    (s : ExtractionState Pid Var Val FunId SelLabel ProcName):
    Choreography Pid Var Val FunId SelLabel ProcName := by
  classical
  cases s with
  -- extract procedure calls
  | subprocedure target =>
    -- TODO need some function to determine process name and participants (latter: simply everyone?)
    sorry
  -- and everything else
  | network n =>
    -- TODO might be able to use `hseq` to get rid of `choose`, and with it `classical` and
    -- `noncomputable` (here and in `extract`)
    exact if enabled : ∃ μ next, lts.Tr (ExtractionState.network n) μ next then
      match enabled.choose, enabled.choose_spec.choose with
      | .local p μ, next => match μ with
        | .assign x e =>
          Choreography.pre (Languages.Mech.Prefix.assign p x (expr_to_chor_expr e))
          (extract_single lts hseq hacyclic next)
        -- TODO check with F what to do with the sends and receives
        | .sendValue _ _ => Choreography.nil
        | .recvValue _ _ => Choreography.nil
        | .sendLabel _ _ => Choreography.nil
        | .recvLabel _ _ => Choreography.nil
        -- TODO handle conditionals specially: find matching partner through `hseq`,
        -- then extract both together
        | .condThen _ | .condElse _ => Choreography.nil
      | .com p e q x, next =>
        Choreography.pre (Languages.Mech.Prefix.com p (expr_to_chor_expr e) q x)
        (extract_single lts hseq hacyclic next)
      | .sel p q l, next =>
        Choreography.pre (Languages.Mech.Prefix.sel p q l)
        (extract_single lts hseq hacyclic next)
    -- if no enabled transitions, return nil
    else Choreography.nil
  -- TODO add proof of termination, follows from acyclicity
  -- preferably through some well-founded relation or something else without repetition
  decreasing_by
  · sorry
  · sorry
  · sorry

/-- Extract a Sequential Network starting at `initial` to a Choreography. -/
public noncomputable def extract [DecidableEq Pid]
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName)
    (hseq : Sequential SPB (Network.lts defs))
    (initial : Network Pid Var Val FunId SelLabel ProcName) :
    Choreography Pid Var Val FunId SelLabel NewProcName := by
  let dag := dagify defs initial
  let subprocs := subprocedure_states defs initial
  -- TODO: extract all subprocs
  by_cases initial ∈ subprocs
  -- `initial ∈ subprocs`: return the corresponding procedure call
  · sorry
  -- `initial ∉ subprocs`: extract `initial` and return that
  · sorry

end

/- Show correspondence between semantics of Sequential LTS and Core Choreography. -/

/- Assemble pipeline from Stateful Process to Core Choreography and prove bisimulation. -/

end Extraction
end Cslib.StatefulProcesses
