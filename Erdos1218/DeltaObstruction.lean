module

public import Mathlib

/-!
# First-difference stepping-up: the positive-color obstruction

The local combinatorial argument is independent of cardinal arithmetic.
In lexicographic order the first differences of consecutive points are
distinct, and the first difference across two consecutive intervals is
the minimum of their two labels. Tagging a positive pair color by the
direction of comparison excludes positive monochromatic quadruples.
This does not bound the zero-homogeneous sets in the singular case.
-/

@[expose] public section

namespace Erdos1218.Research

/-- Keep zero distinguished; split each positive color into two directions.
The palette is countable. -/
def taggedColour {A : Type} [LinearOrder A] (d : A → A → ℕ) (a b : A) :
    Option (ℕ × Bool) :=
  if d a b = 0 then none else some (d a b, decide (a < b))

theorem taggedColour_eq_none {A : Type} [LinearOrder A] (d : A → A → ℕ) (a b : A) :
    taggedColour d a b = none ↔ d a b = 0 := by
  by_cases h : d a b = 0 <;> simp [taggedColour, h]

theorem taggedColour_eq_some {A : Type} [LinearOrder A] {d : A → A → ℕ}
    {a b : A} {n : ℕ} {s : Bool} (h : taggedColour d a b = some (n, s)) :
    d a b = n ∧ decide (a < b) = s := by
  by_cases hz : d a b = 0
  · simp [taggedColour, hz] at h
  · simpa [taggedColour, hz] using h

/-- The four triples in a lex-ordered quadruple have adjacent-difference
labels (a,b), (b,c), (min a b,c), and (a,min b c). If all four get the
same tagged positive color, a,b,c are strictly monotone, and the underlying
pair color contains a forbidden triangle. -/
theorem no_tagged_positive_quadruple {A : Type} [LinearOrder A] (d : A → A → ℕ)
    (hTriangle : ∀ (a b c : A) (n : ℕ), a ≠ b → a ≠ c → b ≠ c → n ≠ 0 →
      d a b = n → d a c = n → d b c = n → False)
    {a b c : A} (hab : a ≠ b) (hbc : b ≠ c)
    {n : ℕ} (hn : n ≠ 0) {s : Bool}
    (h012 : taggedColour d a b = some (n, s))
    (h123 : taggedColour d b c = some (n, s))
    (h023 : taggedColour d (min a b) c = some (n, s))
    (h013 : taggedColour d a (min b c) = some (n, s)) : False := by
  obtain ⟨h1, hs1⟩ := taggedColour_eq_some h012
  obtain ⟨h2, hs2⟩ := taggedColour_eq_some h123
  have hdir : decide (a < b) = decide (b < c) := hs1.trans hs2.symm
  by_cases hlt : a < b
  · have hlt' : b < c := by simpa [hlt] using hdir.symm
    have h3 : d a c = n := by
      have h := (taggedColour_eq_some h023).1
      simpa only [min_eq_left hlt.le] using h
    exact hTriangle a b c n hab (hlt.trans hlt').ne hbc hn h1 h3 h2
  · have hlt' : ¬ b < c := by simpa [hlt] using hdir.symm
    have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hlt') hbc.symm
    have h3 : d a c = n := by
      have h := (taggedColour_eq_some h013).1
      simpa only [min_eq_right hcb.le] using h
    exact hTriangle a b c n hab (hcb.trans hba).ne' hbc hn h1 h3 h2

/-- A combinatorial obstruction to the naive cofinality-pullback construction:
if each point is in a group, a pair of points in different groups splits
at a common initial block, and a pair in the same group splits at that
group's block, then a zero star in the block coloring forces every triple
to have zero color. This is the local part of the large comb example. -/
theorem comb_zero {V I A : Type} [LinearOrder A] (p : A → I) (root : I)
    (group : V → I) (delta : V → V → A) (d : I → I → ℕ)
    (hdiag : ∀ i, d i i = 0)
    (hstar : ∀ x, d root (group x) = 0 ∧ d (group x) root = 0)
    (hwithin : ∀ x y, x ≠ y → group x = group y →
      p (delta x y) = group x)
    (hcross : ∀ x y, x ≠ y → group x ≠ group y → p (delta x y) = root)
    (x y z : V) (hxy : x ≠ y) (hyz : y ≠ z) :
    taggedColour (fun a b => d (p a) (p b)) (delta x y) (delta y z) = none := by
  apply (taggedColour_eq_none _ _ _).2
  by_cases h1 : group x = group y <;> by_cases h2 : group y = group z
  · rw [hwithin x y hxy h1, hwithin y z hyz h2, h1, hdiag]
  · rw [hwithin x y hxy h1, hcross y z hyz h2]
    exact (hstar x).2
  · rw [hcross x y hxy h1, hwithin y z hyz h2]
    exact (hstar y).1
  · rw [hcross x y hxy h1, hcross y z hyz h2, hdiag]

#print axioms no_tagged_positive_quadruple
#print axioms comb_zero

end Erdos1218.Research
