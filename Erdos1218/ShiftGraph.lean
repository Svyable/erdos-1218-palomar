module

-- Narrow imports (was `public import Mathlib`): doc-gen4 generates
-- documentation for every transitive import, so importing all of
-- Mathlib made the docs CI job exceed its 30-minute timeout.
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.RCases

/-!
# Shift graphs and the chromatic threshold

Classical shift-graph argument: the graph on increasing pairs joins
(a,b) to (b,c). It has no triangle, and a proper C-coloring induces
an injection of the underlying order into Set C. This is constructive
local graph infrastructure, not a solution to the triple relation.
AI-assisted proof development; no novelty or third-party proof claim.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

variable {A C : Type} [LinearOrder A]

/-- Vertices of the classical shift graph. -/
abbrev ShiftVertex (A : Type) [LinearOrder A] :=
  {p : A × A // p.1 < p.2}

/-- Consecutive increasing pairs are adjacent, in either direction. -/
def shiftAdj (x y : ShiftVertex A) : Prop :=
  x.val.2 = y.val.1 ∨ y.val.2 = x.val.1

theorem shiftAdj_symm {x y : ShiftVertex A} (h : shiftAdj x y) :
    shiftAdj y x := h.symm

theorem shiftAdj_irrefl (x : ShiftVertex A) : ¬ shiftAdj x x := by
  intro h
  rcases h with h | h
  · exact x.property.ne h.symm
  · exact x.property.ne h.symm

/-- A forward two-edge path cannot have an edge between its endpoints. -/
theorem shift_forward_no_triangle {x y z : ShiftVertex A}
    (hxy : x.val.2 = y.val.1) (hyz : y.val.2 = z.val.1)
    (hxz : shiftAdj x z) : False := by
  have h : x.val.2 < z.val.1 := by
    rw [hxy, ← hyz]
    exact y.property
  rcases hxz with hxz | hzx
  · exact h.ne hxz
  · exact (x.property.trans (h.trans z.property)).ne hzx.symm

private theorem shift_no_triangle_forward {x y z : ShiftVertex A}
    (hxy : x.val.2 = y.val.1) (hxz : shiftAdj x z)
    (hyz : shiftAdj y z) : False := by
  rcases hyz with hyz | hzy
  · exact shift_forward_no_triangle hxy hyz hxz
  · rcases hxz with hxz | hzx
    · exact shift_forward_no_triangle hxz hzy (Or.inl hxy)
    · exact shift_forward_no_triangle hzx hxy (Or.inl hzy)

theorem shift_no_triangle {x y z : ShiftVertex A}
    (hxy : shiftAdj x y) (hxz : shiftAdj x z) (hyz : shiftAdj y z) : False := by
  rcases hxy with hxy | hyx
  · exact shift_no_triangle_forward hxy hxz hyz
  · exact shift_no_triangle_forward hyx hyz hxz

/-- Colors occurring on pairs beginning at the given point. -/
def shiftRow (p : ShiftVertex A → C) (a : A) : Set C :=
  {c | ∃ v : ShiftVertex A, v.val.1 = a ∧ p v = c}

theorem shiftRow_ne_of_lt (p : ShiftVertex A → C)
    (hproper : ∀ x y, shiftAdj x y → p x ≠ p y)
    {a b : A} (hab : a < b) : shiftRow p a ≠ shiftRow p b := by
  intro he
  let v : ShiftVertex A := ⟨(a,b),hab⟩
  have hm : p v ∈ shiftRow p a := ⟨v,rfl,rfl⟩
  rw [he] at hm
  obtain ⟨w,hw,hc⟩ := hm
  have hadj : shiftAdj v w := Or.inl hw.symm
  exact hproper v w hadj hc.symm

theorem shiftRow_injective (p : ShiftVertex A → C)
    (hproper : ∀ x y, shiftAdj x y → p x ≠ p y) :
    Function.Injective (shiftRow p) := by
  intro a b he
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (shiftRow_ne_of_lt p hproper hab he).elim
  · exact hab
  · exact (shiftRow_ne_of_lt p hproper hba he.symm).elim

/-- A palette C for a proper coloring of the shift graph requires
at least as many binary color profiles as points of A. -/
theorem shift_chromatic_bound (p : ShiftVertex A → C)
    (hproper : ∀ x y, shiftAdj x y → p x ≠ p y) :
    #A ≤ (2 : Cardinal.{0}) ^ #C := by
  have h := Cardinal.mk_le_of_injective (shiftRow_injective p hproper)
  simpa only [Cardinal.mk_set] using h

#print axioms shift_no_triangle
#print axioms shiftRow_injective
#print axioms shift_chromatic_bound

end Erdos1218.Research
