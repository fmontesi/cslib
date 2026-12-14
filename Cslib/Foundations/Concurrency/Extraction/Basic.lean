/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

module

public import Cslib.Foundations.Concurrency.Smurf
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

end Cslib.StatefulProcesses

namespace Cslib.Extraction

open Cslib.StatefulProcesses
open Cslib.Mech
open Cslib.Concurrency

/- Show that LTS for Network of  Stateful Process is Smurf. -/

def ISP [DecidableEq Pid] (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop :=
  Disjoint a.pn b.pn

namespace ISP

private lemma symm [DecidableEq Pid] :
    Std.Symm (α := Network.TrLabel Pid Var Val FunId SelLabel) ISP := by
  grind [Std.Symm, ISP]

private lemma irrefl [DecidableEq Pid] :
    Std.Irrefl (α := Network.TrLabel Pid Var Val FunId SelLabel) ISP := by
  grind [Std.Irrefl, ISP, Network.TrLabel.pn_nonempty]

private lemma independence [DecidableEq Pid] :
    Independence (α := Network.TrLabel Pid Var Val FunId SelLabel) ISP := by
  exact @Concurrency.Independence.mk _ _ symm irrefl

end ISP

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

theorem SP_is_smurf
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName) [hpid : DecidableEq Pid] :
    ∃ I, ∃ hI : Independence I, ∃ B, @Smurf _ _ (Network.lts defs) I hI B := by
  exists ISP, ISP.independence, {
    conditional := BCond
    matching := BMatch
    symm := BMatch.symm
    irrefl := BMatch.irrefl
    functional := BMatch.functional
    matchcond := BMatch.matchcond
  }
  -- show all Smurf properties
  refine @Smurf.mk _ _ _ _ ISP.independence _ ?_ ?_
    ?_ ?_ ?_ ?_
  -- matching labels not independent
  · grind [ISP, BMatch.match_eq_pn, Network.TrLabel.pn_nonempty]
  -- conditional labels have a partner
  · intro _ _ _ ⟨hc, ht⟩
    exact BMatch.match_has_partner ht hc
  -- distinct enabled labels are independent or matching
  · intro s s₁ s₂ l₁ l₂ hne ⟨hl₁, hl₂⟩
    grind [ISP, BMatch, Network.Tr.distinct_labels hl₁ hl₂ hne]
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

/- Define extraction from Sequential LTS to Core Choreography. -/

/- Show correspondence between semantics of Sequential LTS and Core Choreography. -/

/- Assemble pipeline from Stateful Process to Core Choreography and prove bisimulation. -/

end Cslib.Extraction
