/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

module

public import Cslib.Foundations.Concurrency.RoundRobin.EntryScheduler

/-!
# Round-robin scheduling by participant

Select the first process involved in an enabled transition. All transitions involving the
selected process use the same queue rotation, including both branches of a conditional.

Luc Edixhoven, with help from OpenAI Codex.
-/

@[expose] public section

namespace Cslib.Concurrency.RoundRobin

variable {State Label Pid : Type*} {A : LTS State Label} {ids : List Pid}
  {B : Branching Label} {I : Label → Label → Prop} [Independence I]

open Classical in
/-- A process is ready if it participates in some enabled transition. -/
noncomputable def pidReady (A : LTS State Label) (uses : Pid → Label → Prop)
    (s : State) (p : Pid) : Bool := decide (∃ a t, A.Tr s a t ∧ uses p a)

/-- Schedule transitions involving the first ready process in the queue. -/
noncomputable def pidScheduler (A : LTS State Label) (uses : Pid → Label → Prop) (ids : List Pid) :
    LTS (State × Queue ids) Label :=
  entryScheduler A ids (pidReady A uses) uses

variable {uses : Pid → Label → Prop}

/-- Coverage needs only one queued participant per enabled action. The queue may use any
finite enumeration of the active process names. -/
theorem pidScheduler_isSequentialization (hs : Smurf A I B)
    (cover : ∀ {s a t}, A.Tr s a t → ∃ p ∈ ids, uses p a)
    (hdis : ∀ {p a b}, I a b → uses p a → ¬ uses p b)
    (hmatch : ∀ {p a b}, B.matching a b → uses p a → uses p b)
    (s₀ : State) : Sequentialization B I (pidScheduler A uses ids) A
      (s₀, Queue.initial ids) s₀ Prod.fst := by
  classical
  refine entryScheduler_isSequentialization hs ?_ ?_ ?_ ?_ s₀
  · exact fun hpa hm => hmatch hm hpa
  · intro s a b t u p ha hb hne hpa hpb
    exact (hs.distinct_enabled_independent_or_matching _ _ _ _ _ hne ⟨ha, hb⟩).resolve_left
      (fun hi => hdis hi hpa hpb)
  · exact fun _ _ hk => of_decide_eq_true hk
  · intro s a t ha
    obtain ⟨p, hp, hpa⟩ := cover ha
    exact ⟨p, hp, fun u ⟨v, hv⟩ => decide_eq_true ⟨a, v, hv, hpa⟩,
      fun _ hi => hdis hi hpa⟩

end Cslib.Concurrency.RoundRobin
