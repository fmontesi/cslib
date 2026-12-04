/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

import Cslib.Languages.Mech.Choreography.Basic

namespace CslibTests.Choreography

open Cslib.Languages.Mech

private abbrev Chor := Choreography Nat Unit Bool Unit Unit Unit

private def assignAt (p : Nat) (c : Chor) : Chor :=
  .pre (.assign p () (.val true)) c

/-- An independent action can execute before a leading assignment. -/
example : Choreography.lts.Tr (assignAt 0 (assignAt 1 0)) (.assign 1 () (.val true))
    (assignAt 0 0) :=
  Choreography.Tr.delay Choreography.Tr.pre (by decide)

/-- Both branches can take the same action before an independent guard is resolved. -/
example : Choreography.lts.Tr
    (Choreography.cond 0 (.val true) (assignAt 1 0) (assignAt 1 (assignAt 2 0)))
    (.assign 1 () (.val true)) (Choreography.cond 0 (.val true) 0 (assignAt 2 0)) :=
  Choreography.Tr.delayCond Choreography.Tr.pre Choreography.Tr.pre (by decide)

private def sendDefs : Choreography.Defs Nat Unit Bool Unit Unit Unit
  | (), [p, q] => some (.pre (.com p (.val true) q ()) 0)
  | _, _ => none

/-- A call inherits the body transition with its actual participants. -/
example : (Choreography.lts sendDefs).Tr (Choreography.call () [1, 2])
    (.com 1 (.val true) 2 ()) 0 :=
  Choreography.Tr.call (proc := ()) (ps := [1, 2]) rfl Choreography.Tr.pre

end CslibTests.Choreography
