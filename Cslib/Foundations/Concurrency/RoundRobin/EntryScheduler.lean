/-
Copyright (c) 2026 Luc Edixhoven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luc Edixhoven
-/

module

public import Cslib.Foundations.Concurrency.Sequentialization
public import Cslib.Foundations.Concurrency.RoundRobin.Queue

/-!
# Round-robin scheduling over queue entries

The first ready entry determines which labels may run. Every permitted transition rotates
the queue around that entry.

Luc Edixhoven, with help from OpenAI Codex.
-/

@[expose] public section

namespace Cslib.Concurrency.RoundRobin

variable {State Label Entry : Type*}

/-- Schedule an original transition permitted by the first ready entry. -/
def entryScheduler (A : LTS State Label) (ids : List Entry) (ready : State → Entry → Bool)
    (permits : Entry → Label → Prop) : LTS (State × Queue ids) Label where
  Tr x a y := A.Tr x.1 a y.1 ∧ ∃ pre k post,
    Queue.select? (ready x.1) x.2.val = some (pre, k, post) ∧
    permits k a ∧ y.2.val = Queue.rotate pre post k

namespace entryScheduler

variable {A : LTS State Label} {ids : List Entry} {ready : State → Entry → Bool}
  {permits : Entry → Label → Prop} {I : Label → Label → Prop} [Independence I]
  {B : Branching Label}

/-- A ready entry in the queue ensures progress if every ready entry permits an enabled step. -/
theorem exists_step {x : State × Queue ids} {k : Entry} (hk : k ∈ ids) (hr : ready x.1 k)
    (realise : ∀ j, ready x.1 j → ∃ a t, A.Tr x.1 a t ∧ permits j a) :
    ∃ a y, (entryScheduler A ids ready permits).Tr x a y := by
  obtain ⟨pre, j, post, sel⟩ :=
    Queue.select?.eq_some_of_mem _ x.2.val k ((Queue.perm x.2).mem_iff.mpr hk) hr
  obtain ⟨d, hj, _⟩ := Queue.select?.eq_some_spec _ x.2.val sel
  obtain ⟨a, t, ha, hp⟩ := realise j hj
  exact ⟨a, (t, Queue.rotateQueue x.2 pre post j d), ha, pre, j, post, sel, hp, rfl⟩

/-- The scheduler is sequential if permitted labels include their matching partners and distinct
enabled labels permitted by a common entry match. -/
theorem isSequential (hs : Smurf A I B)
    (partner : ∀ {k a b}, permits k a → B.matching a b → permits k b)
    (distinct : ∀ {s a b t u k}, A.Tr s a t → A.Tr s b u → a ≠ b →
      permits k a → permits k b → B.matching a b) :
    Sequential B (entryScheduler A ids ready permits) := by
  constructor
  case nonconditional_or_matching =>
    rintro x a y ⟨ha, pre, k, post, sel, hka, _⟩
    by_cases hc : B.conditional a
    · obtain ⟨b, t, hm, hb⟩ := hs.conditional_partner _ _ _ ⟨hc, ha⟩
      have d := (Queue.select?.eq_some_spec _ x.2.val sel).1
      exact Or.inr ⟨b, (t, Queue.rotateQueue x.2 pre post k d),
        ⟨hb, pre, k, post, sel, partner hka hm, rfl⟩, hm⟩
    · exact Or.inl hc
  case distinct_labels_match =>
    rintro x a b y z ⟨⟨ha, pre, k, post, sel, hka, _⟩, ⟨hb, pre', j, post', sel', hjb, _⟩, hne⟩
    obtain ⟨_, rfl, _⟩ := Queue.select?.unique _ x.2.val pre k post pre' j post' sel sel'
    exact distinct ha hb hne hka hjb

/-- An independent step preserves enabledness and lowers the rank of a ready entry that
cannot permit the executed label. -/
theorem rank_decrease (hs : Smurf A I B) {x y : State × Queue ids} {a b : Label} {k : Entry}
    (enabled : A.HasOutLabel x.1 a) (step : (entryScheduler A ids ready permits).Tr x b y)
    (hi : I a b) (hk : k ∈ ids) (hr : ready x.1 k) (hkb : ¬ permits k b) :
    A.HasOutLabel y.1 a ∧ Queue.rank k y.2.val < Queue.rank k x.2.val := by
  obtain ⟨t, ha⟩ := enabled
  obtain ⟨hb, pre, j, post, sel, hjb, rot⟩ := step
  obtain ⟨t', _, ha'⟩ := hs.forward_diamond _ _ _ _ _ ⟨hi, ha, hb⟩
  refine ⟨⟨t', ha'⟩, ?_⟩
  rw [rot]
  exact Queue.rank_lt_of_select sel ((Queue.perm _).mem_iff.mpr hk) hr (fun e => hkb (e ▸ hjb))

/-- Bound the length of an independent trace using one fixed queued entry. -/
theorem rank_bound (hs : Smurf A I B) {k : Entry} {a : Label} (hk : k ∈ ids)
    (hr : ∀ s, A.HasOutLabel s a → ready s k) (exclude : ∀ b, I a b → ¬ permits k b)
    {x y : State × Queue ids} {w : List Label} (enabled : A.HasOutLabel x.1 a)
    (run : (entryScheduler A ids ready permits).MTr x w y) (hind : ∀ b ∈ w, I a b) :
    A.HasOutLabel y.1 a ∧ w.length + Queue.rank k y.2.val ≤ Queue.rank k x.2.val :=
  rank_bound_of_steps (R := entryScheduler A ids ready permits) (allowed := I a)
    (P := fun x => A.HasOutLabel x.1 a) (rank := fun x => Queue.rank k x.2.val)
    (fun hen step hi => rank_decrease hs hen step hi hk (hr _ hen) (exclude _ hi)) run enabled hind

end entryScheduler

/-- The entry scheduler sequentializes a SMuRF system when its permitted labels satisfy the
branching conditions and each ready entry permits an enabled step. For each enabled label,
coverage supplies one queued entry that is ready wherever that label is enabled and excludes
every label independent of it. Its rank bounds the time spent waiting on an independent cycle. -/
theorem entryScheduler_isSequentialization
    {A : LTS State Label} {ids : List Entry} {ready : State → Entry → Bool}
    {permits : Entry → Label → Prop} {I : Label → Label → Prop} [Independence I]
    {B : Branching Label} (hs : Smurf A I B)
    (partner : ∀ {k a b}, permits k a → B.matching a b → permits k b)
    (distinct : ∀ {s a b t u k}, A.Tr s a t → A.Tr s b u → a ≠ b →
      permits k a → permits k b → B.matching a b)
    (realise : ∀ s k, ready s k → ∃ a t, A.Tr s a t ∧ permits k a)
    (cover : ∀ {s a t}, A.Tr s a t → ∃ k ∈ ids,
      (∀ u, A.HasOutLabel u a → ready u k) ∧ (∀ b, I a b → ¬ permits k b))
    (s₀ : State) : Sequentialization B I (entryScheduler A ids ready permits) A
      (s₀, Queue.initial ids) s₀ Prod.fst := by
  refine {
    sequential := entryScheduler.isSequential hs (fun h => partner h) (fun ha hb => distinct ha hb)
    map_initial := rfl
    map_step := fun {_ _} hrel _ y htr => ⟨y.1, hrel ▸ htr.1, rfl⟩
    map_terminal := ?_
    cycle_dependency := ?_
  }
  · intro x terminal a t ha
    obtain ⟨k, hk, hr, _⟩ := cover ha
    obtain ⟨b, y, step⟩ := entryScheduler.exists_step (x := x) hk (hr _ ⟨t, ha⟩) (realise x.1)
    exact terminal b y step
  · intro x w hne run a t ha
    obtain ⟨k, hk, hr, exclude⟩ := cover ha
    exact exists_mem_of_cycle_rank_bound hne fun hind =>
      (entryScheduler.rank_bound hs hk hr exclude ⟨t, ha⟩ run hind).2

end Cslib.Concurrency.RoundRobin
