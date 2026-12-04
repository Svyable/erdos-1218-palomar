module

public import Erdos1218.CofinalityLift

/-!
# Bridge from finite-set partition relations to symmetric pair colorings

Only the positive implication is needed: its contrapositive imports
the negative countable pair relation used by Problem 1168.
This is a research proof draft pending kernel verification.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

noncomputable def natColour (n : ℕ) : (ω : Ordinal.{0}).ToType :=
  enum (α := (ω : Ordinal.{0}).ToType) (· < ·) ⟨(n : Ordinal.{0}), by simpa only [type_toType, Set.mem_Iio] using natCast_lt_omega0 n⟩

theorem typein_natColour (n : ℕ) :
    typein (α := (ω : Ordinal.{0}).ToType) (· < ·) (natColour n) = (n : Ordinal.{0}) := by
  unfold natColour
  erw [typein_enum]

theorem natColour_injective : Function.Injective natColour := by
  intro m n h
  have hh := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·)) h
  rw [typein_natColour, typein_natColour] at hh
  exact_mod_cast hh

/-- Evaluate an unordered-pair color on a two-element finite set, by
choosing any two distinct representatives. Symmetry makes the choice irrelevant. -/
noncomputable def colourTwo {A : Type} [DecidableEq A] (c : Sym2 A → ℕ)
    (s : {s : Finset A // s.card = 2}) : ℕ :=
  let h := Finset.card_eq_two.mp s.property
  c s(h.choose, h.choose_spec.choose)

theorem colourTwo_pair {A : Type} [DecidableEq A] (c : Sym2 A → ℕ)
    (x y : A) (_hxy : x ≠ y) (hs : ({x, y} : Finset A).card = 2) :
    colourTwo c ⟨{x, y}, hs⟩ = c s(x, y) := by
  unfold colourTwo
  dsimp only
  let h := Finset.card_eq_two.mp hs
  change c s(h.choose, h.choose_spec.choose) = c s(x, y)
  have hne := h.choose_spec.choose_spec.1
  have he := h.choose_spec.choose_spec.2
  have ha : h.choose ∈ ({x, y} : Finset A) :=
    Eq.mpr (congrArg (fun t : Finset A => h.choose ∈ t) he) (by simp)
  have hb : h.choose_spec.choose ∈ ({x, y} : Finset A) :=
    Eq.mpr (congrArg (fun t : Finset A => h.choose_spec.choose ∈ t) he) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  apply congrArg c
  apply Sym2.eq_iff.mpr
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hne (ha.trans hb.symm))
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact False.elim (hne (ha.trans hb.symm))

/-- The finite-set positive partition relation implies the symmetric-pair
positive Ramsey property, with zero as the distinguished color. -/
theorem pairRamseyOn_of_partition {A : Type} {κ : Cardinal.{0}} (hA : #A = κ)
    (h : cardinalPartitionRel κ 2 ω (targets κ 3)) : PairRamseyOn A κ := by
  classical
  intro c
  let d : {s : Finset A // s.card = 2} → (ω : Ordinal.{0}).ToType :=
    fun s => natColour (colourTwo c s)
  obtain ⟨i, H, hH, hhom⟩ := h A hA d
  have hp (x y : A) (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) :
      natColour (c s(x, y)) = i := by
    have hs : ({x, y} : Finset A).card = 2 :=
      Finset.card_eq_two.mpr ⟨x, y, hne, rfl⟩
    have hsub : (↑({x, y} : Finset A) : Set A) ⊆ H := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hh := hhom {x, y} hs hsub
    change natColour (colourTwo c ⟨{x, y}, hs⟩) = i at hh
    rwa [colourTwo_pair c x y hne hs] at hh
  by_cases hi : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0
  · refine Or.inl ⟨H, ?_, ?_⟩
    · intro x hx y hy hne
      have hh := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·))
        (hp x y hx hy hne)
      rw [typein_natColour, hi] at hh
      exact_mod_cast hh
    · simpa [targets, hi] using hH
  · have hH3 : #H = (3 : ℕ) := by simpa [targets, hi] using hH
    obtain ⟨t, ht, htc⟩ := mk_set_eq_nat_iff_finset.1 hH3
    obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp htc
    have hx : x ∈ H := ht ▸ Finset.mem_coe.2 (by simp [hxyz])
    have hy : y ∈ H := ht ▸ Finset.mem_coe.2 (by simp [hxyz])
    have hz : z ∈ H := ht ▸ Finset.mem_coe.2 (by simp [hxyz])
    have h1 := hp x y hx hy hxy
    have h2 := hp x z hx hz hxz
    have h3 := hp y z hy hz hyz
    have hpos : c s(x, y) ≠ 0 := by
      intro he
      apply hi
      rw [← h1, typein_natColour, he, Nat.cast_zero]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, c s(x, y) = n + 1 :=
      ⟨c s(x, y) - 1, by omega⟩
    exact Or.inr ⟨n, x, y, z, hxy, hxz, hyz, hn,
      (natColour_injective (h2.trans h1.symm)).trans hn,
      (natColour_injective (h3.trans h1.symm)).trans hn⟩

theorem negative_partition_pairs_1218
    (h : ¬ PairRamseyOn (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType (ℵ_ (ω + 1))) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
      (targets (ℵ_ (ω_ (ω + 1))) 3) := by
  intro hp
  exact negative_pairs_1218 h (pairRamseyOn_of_partition (Cardinal.mk_ord_toType _) hp)

/-- End-to-end conditional reduction from the exact pair statement of 1168.
The local cardinal arithmetic and the restricted 1167 implication are explicit. -/
theorem corrected_1218_of_1168_and_restricted_step
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1)) = ℵ_ (ω_ (ω + 1) + 1))
    (h1168 : ¬ PairRamseyOn (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType (ℵ_ (ω + 1)))
    (hStep : cardinalPartitionRel ((2 : Cardinal.{0}) ^ ℵ_ (ω_ (ω + 1))) 3 ω
      (fun i => targets (ℵ_ (ω_ (ω + 1))) 3 i + 1) →
      cardinalPartitionRel (ℵ_ (ω_ (ω + 1))) 2 ω
        (targets (ℵ_ (ω_ (ω + 1))) 3)) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω
      (targets (ℵ_ (ω_ (ω + 1))) 4) :=
  corrected_1218_of_restricted_step hpow (negative_partition_pairs_1218 h1168) hStep

#print axioms pairRamseyOn_of_partition
#print axioms negative_partition_pairs_1218
#print axioms corrected_1218_of_1168_and_restricted_step

end Erdos1218.Research
