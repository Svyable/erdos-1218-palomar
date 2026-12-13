module

public import Erdos1218.TranscriptObstruction
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Data.Set.Countable

/-!
# The `hzeros` hypothesis, named and characterized

`Transcript.zero_clique_unbounded` takes as an explicit hypothesis

  `hzeros : ∀ n : I → ℕ, InjOn n {i | n i ≠ 0} →
      ∃ e : J → I, StrictMono e ∧ ∃ i, ∀ j, e j < i ∧ n (e j) = 0`.

This file names that hypothesis (`Hzeros`), proves it is *exactly* the
statement that every such `n` has a bounded copy of `J` inside its zero
set (no more, no less), and settles the `J = ℕ` case completely:
`Hzeros I ℕ` holds iff every injective-on-support `n` has infinitely
many zeros below some bound.  In particular the support of such an `n`
is countable, so any initial segment `Iio i` that is uncountable
contains infinitely many zeros of `n` — the cardinal input the
strong-limit application needs, isolated from the partition argument.

Labels: classical/conditional infrastructure.  Nothing here proves the
strong-limit case of Erdős 1218; it discharges/characterizes one named
hypothesis of the transcript obstruction.
-/

@[expose] public section

open Set

namespace Erdos1218.Transcript

universe u v

variable {I : Type u} {J : Type v} [LinearOrder I] [WellFoundedLT I] [LinearOrder J]

/-- The `hzeros` hypothesis of `zero_clique_unbounded`, as a named
proposition about the index orders alone. -/
def Hzeros (I : Type u) (J : Type v) [LinearOrder I] [LinearOrder J] : Prop :=
  ∀ n : I → ℕ, InjOn n {i | n i ≠ 0} →
    ∃ e : J → I, StrictMono e ∧ ∃ i : I, ∀ j, e j < i ∧ n (e j) = 0

/-- **Equivalence, exact.**  `Hzeros I J` holds iff every
injective-on-support `n : I → ℕ` admits a bound `i` and an order
embedding of `J` into the zeros of `n` below `i`.  This is the same
content with the bound moved outside the embedding; it shows `hzeros`
asks for nothing beyond a bounded zero-copy of `J`. -/
theorem hzeros_iff_bounded_zero_embedding :
    Hzeros I J ↔ ∀ n : I → ℕ, InjOn n {i | n i ≠ 0} →
      ∃ i : I, Nonempty (J ↪o {j : I // j < i ∧ n j = 0}) := by
  constructor
  · intro h n hn
    obtain ⟨e, he, i, hi⟩ := h n hn
    refine ⟨i, ⟨⟨⟨fun j => Subtype.mk (e j) ⟨(hi j).1, (hi j).2⟩,
      fun a b hab => he.injective (congrArg Subtype.val hab)⟩, ?_⟩⟩⟩
    intro a b
    exact he.le_iff_le
  · intro h n hn
    obtain ⟨i, ⟨f⟩⟩ := h n hn
    exact ⟨fun j => (f j).1, fun a b hab => f.lt_iff_lt.2 hab,
      i, fun j => ⟨(f j).2.1, (f j).2.2⟩⟩

/-- The support of an injective-on-support `n : I → ℕ` is countable:
`n` embeds it into `ℕ`.  This is why uncountable initial segments
cannot be covered by positive values. -/
theorem countable_support {n : I → ℕ} (hn : InjOn n {i | n i ≠ 0}) :
    {i | n i ≠ 0}.Countable :=
  Set.countable_iff_exists_injOn.2 ⟨n, hn⟩

/-- **`J = ℕ` case, exact.**  `Hzeros I ℕ` holds iff every
injective-on-support `n` has infinitely many zeros below some bound.
Forward: a strictly monotone `e : ℕ → I` has infinite range inside the
bounded zero set.  Reverse: an infinite subset of a well-order contains
a strictly monotone `ℕ`-sequence (the strictly antitone alternative is
impossible in a well-order). -/
theorem hzeros_nat_iff :
    Hzeros I ℕ ↔ ∀ n : I → ℕ, InjOn n {i | n i ≠ 0} →
      ∃ i : I, {j : I | j < i ∧ n j = 0}.Infinite := by
  constructor
  · intro h n hn
    obtain ⟨e, he, i, hi⟩ := h n hn
    refine ⟨i, ?_⟩
    apply Set.Infinite.mono (s := Set.range e) ?_
      (Set.infinite_range_of_injective he.injective)
    rintro _ ⟨j, rfl⟩
    exact hi j
  · intro h n hn
    obtain ⟨i, hinf⟩ := h n hn
    haveI : Infinite {j : I // j < i ∧ n j = 0} :=
      Set.infinite_coe_iff.2 hinf
    rcases Infinite.exists_strictMono_or_strictAnti
        {j : I // j < i ∧ n j = 0} with ⟨e, he | he⟩
    · exact ⟨fun k => (e k).1, fun a b hab => he hab, i,
        fun k => ⟨(e k).2.1, (e k).2.2⟩⟩
    · exfalso
      obtain ⟨m, hm, hmin⟩ :=
        wellFounded_lt.has_min (Set.range e) (Set.range_nonempty e)
      obtain ⟨k, rfl⟩ := hm
      exact (hmin _ ⟨k + 1, rfl⟩) (he (Nat.lt_succ_self k))

/-- **Sufficient cardinal condition.**  If some initial segment
`Iio i` is uncountable, then `Hzeros I ℕ` holds: the support of `n`
is countable, so `Iio i` minus the support — the zeros below `i` —
is infinite.  This is the exact point where uncountable cofinality
segments feed the transcript obstruction. -/
theorem hzeros_nat_of_uncountable_Iio {i : I}
    (hi : ¬ (Iio i).Countable) : Hzeros I ℕ := by
  rw [hzeros_nat_iff]
  intro n hn
  refine ⟨i, ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  apply hi
  have hsub : Iio i ⊆ {j : I | j < i ∧ n j = 0} ∪ {j | n j ≠ 0} := by
    intro j hj
    by_cases hnj : n j = 0
    · exact Or.inl ⟨hj, hnj⟩
    · exact Or.inr hnj
  exact (hfin.countable.union (countable_support hn)).mono hsub

end Erdos1218.Transcript

#print axioms Erdos1218.Transcript.hzeros_iff_bounded_zero_embedding
#print axioms Erdos1218.Transcript.hzeros_nat_iff
#print axioms Erdos1218.Transcript.hzeros_nat_of_uncountable_Iio
