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

private lemma Network.TrLabel.pn_nonempty [DecidableEq Pid]
    (μ : Network.TrLabel Pid Var Val FunId SelLabel) :
    μ.pn.Nonempty := by
  cases μ <;> simp [Network.TrLabel.pn]

end Cslib.StatefulProcesses

namespace Cslib.Extraction

open Cslib.StatefulProcesses
open Cslib.Mech
open Cslib.Concurrency

/- Show that LTS for Network of  Stateful Process is Smurf. -/

-- def ISP [DecidableEq Pid] (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop :=
--   Disjoint a.pn b.pn

def BCond (a : Network.TrLabel Pid Var Val FunId SelLabel) : Prop := match a with
  | Network.TrLabel.local _ μ => match μ with
    | Act.condThen _ | Act.condElse _ => true
    | _ => false
  | _ => false

def BMatch (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop := match a, b with
  | Network.TrLabel.local _ μa, Network.TrLabel.local _ μb => match μa, μb with
    | Act.condThen ea, Act.condElse eb => ea = eb
    | Act.condElse ea, Act.condThen eb => ea = eb
    | _, _ => false
  | _, _ => false

theorem SP_is_smurf
    (defs : Process.Defs Pid Var Val FunId SelLabel ProcName) [hpid : DecidableEq Pid] :
    ∃ I, ∃ hI : Independence I, ∃ B, @Smurf _ _ (Network.lts defs) I hI B := by
  -- I : disjointness of participants in the transition labels
  -- TODO: extract to separate def
  let I (a b : Network.TrLabel Pid Var Val FunId SelLabel) : Prop := Disjoint a.pn b.pn
  -- I is an Independence
  -- TODO: extract to separate lemma
  have : Std.Symm I := by grind [Std.Symm]
  have : Std.Irrefl I := by grind [Std.Irrefl, Network.TrLabel.pn_nonempty]
  have : Independence I := by grind [Independence]
  -- B : conditionals are condThen and condElse, which match if their guard is the same
  let B : Branching (Network.TrLabel Pid Var Val FunId SelLabel) := {
    conditional := BCond
    matching := BMatch
    symm := by sorry
    irrefl := by sorry
    functional := by sorry
    matchcond := by sorry
  }

  -- show all Smurf properties

  sorry

/- Define extraction from Sequential LTS to Core Choreography. -/

/- Show correspondence between semantics of Sequential LTS and Core Choreography. -/

/- Assemble pipeline from Stateful Process to Core Choreography and prove bisimulation. -/

end Cslib.Extraction
