module

public import Erdos1218.ShiftGraph

/-!
# The block/shift lift `e → c` (HIGH-CHROMATIC-TARGET §1, formalized)

Paper proposition (research/HIGH-CHROMATIC-TARGET.md §1): from a negative
pair colouring `e` on the cofinality `θ = cf κ` of a singular strong limit
`κ` (the GCH case of Erdős 1168), build a countable pair colouring `c` on
`κ` with no zero-homogeneous `κ`-set, no positive monochromatic triangle,
and one positive colour (colour `1`) whose graph has chromatic number
exactly `κ`.  The plain blowup along cofinality blocks has chromatic
number `≤ θ` and dies by ramification; putting a shift graph inside each
block, with block sizes cofinal in `κ`, is the fix.

This module formalizes the block-sum construction abstractly.  The vertex
type is `Σ i, ShiftVertex (A i)`: block `i` is the shift graph on the
linear order `A i`.  Inside a block, colour `1` on shift edges and `0`
elsewhere; across blocks `i ≠ j`, colour `2 * e s(i, j)` (even, so colour
`1` never crosses blocks, and a positive even colour forces three
distinct blocks and a positive `e`-triangle).

What is proved here, unconditionally, from the stated hypotheses on the
block data `(I, A, e)`:

* `liftColor_no_positive_triangle` — no positive monochromatic triangle,
  assuming `e` has none.
* `liftColor_zero_projection` — the block projection of a zero-homogeneous
  set is zero-homogeneous for `e`.
* `liftColor_zero_card_lt` — a zero-homogeneous set has cardinality `< κ`,
  assuming its projection has cardinality `< κ.ord.cof` (in the
  application: no zero-homogeneous `θ`-set for `e`, `θ = cf κ`) and every
  block has cardinality `< κ`.
* `liftColor_palette_bound` / `liftColor_palette_ge` — any proper
  colouring of the colour-`1` graph with palette `C` satisfies
  `#(A i) ≤ 2 ^ #C` for every block, hence `ν i < #C` whenever
  `2 ^ ν i < #(A i)`, hence `κ ≤ #C` when the `ν i` are cofinal in `κ`.
* `liftColor_chromatic_exactly` — packaging: under the block-data
  hypotheses plus `#(Σ i, ShiftVertex (A i)) = κ`, the colour-`1` graph
  has chromatic number exactly `κ` in the palette sense
  (`ChromaticExactly` below; Mathlib's `SimpleGraph.chromaticNumber` is
  `ℕ∞`-valued and cannot express this).

REDUCTION LABEL: this is the abstract lift.  It does NOT by itself
instantiate the block data at a singular strong limit `κ` under GCH
(choosing `I` of size `cf κ`, orders `A i` with `2 ^ ν i < #(A i) < κ`
for `ν i` cofinal in `κ`, `#(Σ i, ShiftVertex (A i)) = κ`, and `e` from
the 1168 GCH colouring on `cf κ`), nor transport along an equivalence
with `κ.ord.ToType`.  Those are the remaining instantiation steps; the
construction and all three properties are proved here once the data is
supplied.  No novelty claim for the construction (classical shift graphs;
see HIGH-CHROMATIC-TARGET.md §3); the contribution is the formalization
of the previously paper-only lift.  AI-assisted proof development.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

attribute [local instance] Classical.propDecidable

variable {I : Type} {A : I → Type} [∀ i, LinearOrder (A i)]

/-- Vertices of the block sum: block `i` is the shift graph on `A i`. -/
abbrev BlockVertex (I : Type) (A : I → Type) [∀ i, LinearOrder (A i)] :=
  Σ i, ShiftVertex (A i)

/-- Ordered-pair form of the lift colouring. -/
noncomputable def liftEdge (e : Sym2 I → ℕ)
    (x y : BlockVertex I A) : ℕ :=
  if h : x.1 = y.1 then
    (if shiftAdj x.2 (cast (by rw [h]) y.2) then 1 else 0)
  else
    2 * e s(x.1, y.1)

theorem liftEdge_same (e : Sym2 I → ℕ) {i : I} (x y : ShiftVertex (A i)) :
    liftEdge e ⟨i, x⟩ ⟨i, y⟩ = if shiftAdj x y then 1 else 0 := by
  simp [liftEdge]

theorem liftEdge_cross (e : Sym2 I → ℕ) {i j : I} (h : i ≠ j)
    (x : ShiftVertex (A i)) (y : ShiftVertex (A j)) :
    liftEdge e ⟨i, x⟩ ⟨j, y⟩ = 2 * e s(i, j) := by
  simp [liftEdge, h]

theorem liftEdge_symm (e : Sym2 I → ℕ) (x y : BlockVertex I A) :
    liftEdge e x y = liftEdge e y x := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  by_cases h : i = j
  · subst h
    rw [liftEdge_same, liftEdge_same]
    by_cases hadj : shiftAdj x y
    · rw [if_pos hadj, if_pos (shiftAdj_symm hadj)]
    · rw [if_neg hadj, if_neg (fun h' => hadj (shiftAdj_symm h'))]
  · rw [liftEdge_cross e h, liftEdge_cross e (Ne.symm h), Sym2.eq_swap]

/-- The lift colouring `c`: colour `1` on internal shift edges, `0` on
other internal pairs, `2 * e` across blocks. -/
noncomputable def liftColor (e : Sym2 I → ℕ) :
    Sym2 (BlockVertex I A) → ℕ :=
  Sym2.lift ⟨liftEdge e, liftEdge_symm e⟩

theorem liftColor_mk (e : Sym2 I → ℕ) (x y : BlockVertex I A) :
    liftColor e s(x, y) = liftEdge e x y := rfl

theorem liftColor_same (e : Sym2 I → ℕ) {i : I} (x y : ShiftVertex (A i)) :
    liftColor e s(⟨i, x⟩, ⟨i, y⟩) = if shiftAdj x y then 1 else 0 :=
  liftEdge_same e x y

theorem liftColor_cross (e : Sym2 I → ℕ) {i j : I} (h : i ≠ j)
    (x : ShiftVertex (A i)) (y : ShiftVertex (A j)) :
    liftColor e s(⟨i, x⟩, ⟨j, y⟩) = 2 * e s(i, j) :=
  liftEdge_cross e h x y

/-- Colour `1` occurs only inside a block, on a shift edge. -/
theorem eq_of_liftColor_eq_one {e : Sym2 I → ℕ}
    {x y : BlockVertex I A} (h : liftColor e s(x, y) = 1) :
    x.1 = y.1 := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  by_contra hij
  rw [liftColor_cross e hij] at h
  omega

/-- A colour `≥ 2` occurs only across blocks. -/
theorem ne_of_two_le_liftColor {e : Sym2 I → ℕ}
    {x y : BlockVertex I A} (h : 2 ≤ liftColor e s(x, y)) :
    x.1 ≠ y.1 := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  intro hij
  subst hij
  rw [liftColor_same] at h
  by_cases hadj : shiftAdj x y <;> simp [hadj] at h <;> omega

/-- **No positive monochromatic triangle** in the lift, assuming `e` has
none.  Colour `1` stays inside one shift graph (triangle-free); a colour
`≥ 2` forces three distinct blocks and a positive `e`-triangle. -/
theorem liftColor_no_positive_triangle {e : Sym2 I → ℕ}
    (he : ∀ (n : ℕ) (i j k : I), i ≠ j → i ≠ k → j ≠ k →
      ¬ (e s(i, j) = n + 1 ∧ e s(i, k) = n + 1 ∧ e s(j, k) = n + 1))
    (n : ℕ) (x y z : BlockVertex I A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (liftColor e s(x, y) = n + 1 ∧ liftColor e s(x, z) = n + 1 ∧
      liftColor e s(y, z) = n + 1) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  obtain ⟨k, z⟩ := z
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- colour 1: all in one block, a shift triangle
    subst hn
    have hij : i = j := eq_of_liftColor_eq_one h1
    have hik : i = k := eq_of_liftColor_eq_one h2
    subst hij
    subst hik
    rw [liftColor_same] at h1 h2 h3
    by_cases hadj1 : shiftAdj x y
    · rw [if_pos hadj1] at h1
      by_cases hadj2 : shiftAdj x z
      · rw [if_pos hadj2] at h2
        by_cases hadj3 : shiftAdj y z
        · exact shift_no_triangle hadj1 hadj2 hadj3
        · rw [if_neg hadj3] at h3; omega
      · rw [if_neg hadj2] at h2; omega
    · rw [if_neg hadj1] at h1; omega
  · -- colour ≥ 2: three distinct blocks, a positive e-triangle
    have hij : i ≠ j := ne_of_two_le_liftColor (e := e) (x := ⟨i, x⟩) (y := ⟨j, y⟩) (by omega)
    have hik : i ≠ k := ne_of_two_le_liftColor (e := e) (x := ⟨i, x⟩) (y := ⟨k, z⟩) (by omega)
    have hjk : j ≠ k := ne_of_two_le_liftColor (e := e) (x := ⟨j, y⟩) (y := ⟨k, z⟩) (by omega)
    rw [liftColor_cross e hij] at h1
    rw [liftColor_cross e hik] at h2
    rw [liftColor_cross e hjk] at h3
    -- e-values are all equal and positive
    obtain ⟨m, hm⟩ : ∃ m, e s(i, j) = m + 1 := ⟨e s(i, j) - 1, by omega⟩
    exact he m i j k hij hik hjk ⟨hm, by omega, by omega⟩

/-- The block projection of a zero-homogeneous set is zero-homogeneous
for `e`. -/
theorem liftColor_zero_projection {e : Sym2 I → ℕ}
    {Z : Set (BlockVertex I A)}
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → liftColor e s(x, y) = 0)
    {i j : I} (hi : i ∈ Sigma.fst '' Z) (hj : j ∈ Sigma.fst '' Z)
    (hij : i ≠ j) : e s(i, j) = 0 := by
  obtain ⟨x, hxZ, rfl⟩ := hi
  obtain ⟨y, hyZ, rfl⟩ := hj
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  simp only [] at hij ⊢
  have hxy : (⟨i, x⟩ : BlockVertex I A) ≠ ⟨j, y⟩ := by
    intro h
    exact hij (congrArg Sigma.fst h)
  have h := hZ ⟨i, x⟩ hxZ ⟨j, y⟩ hyZ hxy
  rw [liftColor_cross e hij] at h
  omega

/-- Cardinality of a zero-homogeneous set is at most the sum of the
block cardinalities over its projection. -/
theorem liftColor_zero_card_le_sum {Z : Set (BlockVertex I A)} :
    #Z ≤ Cardinal.sum (fun i : Sigma.fst '' Z => #(ShiftVertex (A i.1))) := by
  rw [← Cardinal.mk_sigma]
  apply Cardinal.mk_le_of_injective (f := fun x : Z =>
    (⟨⟨x.1.1, x.1, x.2, rfl⟩, x.1.2⟩ :
      Σ i : Sigma.fst '' Z, ShiftVertex (A i.1)))
  intro a b hab
  obtain ⟨⟨i, x⟩, ha⟩ := a
  obtain ⟨⟨j, y⟩, hb⟩ := b
  simp only [Sigma.mk.inj_iff] at hab
  obtain ⟨h1, h2⟩ := hab
  have hij : i = j := congrArg Subtype.val h1
  subst hij
  simp only [Subtype.mk.injEq, heq_eq_eq] at h2
  simp [h2]

/-- **No zero-homogeneous `κ`-set**: if the projection of a
zero-homogeneous set has cardinality below `κ.ord.cof` (application:
`e` has no zero-homogeneous `cf κ`-set) and every block has cardinality
`< κ`, then the set itself has cardinality `< κ`. -/
theorem liftColor_zero_card_lt {e : Sym2 I → ℕ} {κ : Cardinal}
    (hκ : ℵ₀ ≤ κ)
    {Z : Set (BlockVertex I A)}
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → liftColor e s(x, y) = 0)
    (hproj : #(Sigma.fst '' Z) < κ.ord.cof)
    (hblock : ∀ i, #(ShiftVertex (A i)) < κ) :
    #Z < κ := by
  refine liftColor_zero_card_le_sum.trans_lt ?_
  refine (Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_
  exact Cardinal.mul_lt_of_lt hκ (hproj.trans_le (Ordinal.cof_ord_le κ))
    (Cardinal.iSup_lt_of_lt_cof_ord hproj (fun i => hblock i.1))

/-- **Palette bound**: a proper colouring of the colour-`1` graph
restricts to a proper colouring of each block's shift graph, so every
block order injects into `Set C`. -/
theorem liftColor_palette_bound {e : Sym2 I → ℕ} {C : Type}
    (p : BlockVertex I A → C)
    (hp : ∀ x y : BlockVertex I A, liftColor e s(x, y) = 1 → p x ≠ p y)
    (i : I) : #(A i) ≤ (2 : Cardinal) ^ #C := by
  apply shift_chromatic_bound (fun v => p ⟨i, v⟩)
  intro x y hadj
  apply hp
  rw [liftColor_same, if_pos hadj]

/-- If `2 ^ ν i < #(A i)` for all `i`, every palette for the colour-`1`
graph exceeds every `ν i`. -/
theorem liftColor_palette_gt {e : Sym2 I → ℕ} {C : Type} {ν : I → Cardinal}
    (p : BlockVertex I A → C)
    (hp : ∀ x y : BlockVertex I A, liftColor e s(x, y) = 1 → p x ≠ p y)
    (hν : ∀ i, (2 : Cardinal) ^ ν i < #(A i)) (i : I) :
    ν i < #C := by
  by_contra h
  have h : #C ≤ ν i := not_lt.mp h
  have h1 := liftColor_palette_bound p hp i
  have h2 : (2 : Cardinal) ^ #C ≤ 2 ^ ν i :=
    Cardinal.power_le_power_left (by norm_num) h
  exact absurd (h1.trans h2) (not_le_of_gt (hν i))

/-- If moreover the `ν i` are cofinal in `κ`, every palette has
cardinality at least `κ`. -/
theorem liftColor_palette_ge {e : Sym2 I → ℕ} {C : Type} {ν : I → Cardinal}
    {κ : Cardinal}
    (p : BlockVertex I A → C)
    (hp : ∀ x y : BlockVertex I A, liftColor e s(x, y) = 1 → p x ≠ p y)
    (hν : ∀ i, (2 : Cardinal) ^ ν i < #(A i))
    (hcof : ∀ a : Cardinal, a < κ → ∃ i, a ≤ ν i) :
    κ ≤ #C := by
  by_contra h
  obtain ⟨i, hi⟩ := hcof #C (not_le.mp h)
  exact absurd hi (not_le_of_gt (liftColor_palette_gt p hp hν i))

/-- Chromatic number exactly `κ`, in palette form: some palette of size
`κ` properly colours the colour-`1` graph, and no smaller palette does.
(Mathlib's `SimpleGraph.chromaticNumber` is `ℕ∞`-valued.) -/
def ChromaticExactly (e : Sym2 I → ℕ) (κ : Cardinal) : Prop :=
  (∃ (C : Type) (p : BlockVertex I A → C), #C = κ ∧
    ∀ x y : BlockVertex I A, liftColor e s(x, y) = 1 → p x ≠ p y) ∧
  ∀ (C : Type) (p : BlockVertex I A → C),
    (∀ x y : BlockVertex I A, liftColor e s(x, y) = 1 → p x ≠ p y) →
    κ ≤ #C

/-- **The lift, packaged.**  Given block data with `2 ^ ν i < #(A i)`,
`ν` cofinal in `κ`, and `#(BlockVertex I A) = κ`, the colour-`1` graph
of `liftColor e` has chromatic number exactly `κ`.  (The identity is a
proper colouring with palette the vertex type itself.) -/
theorem liftColor_chromatic_exactly {e : Sym2 I → ℕ} {ν : I → Cardinal}
    {κ : Cardinal}
    (hν : ∀ i, (2 : Cardinal) ^ ν i < #(A i))
    (hcof : ∀ a : Cardinal, a < κ → ∃ i, a ≤ ν i)
    (hV : #(BlockVertex I A) = κ) :
    ChromaticExactly (I := I) (A := A) e κ := by
  constructor
  · refine ⟨BlockVertex I A, fun v => v, hV, ?_⟩
    intro x y h1 hxy
    subst hxy
    obtain ⟨i, x⟩ := x
    rw [liftColor_same] at h1
    by_cases hadj : shiftAdj x x
    · exact shiftAdj_irrefl x hadj
    · rw [if_neg hadj] at h1; omega
  · intro C p hp
    exact liftColor_palette_ge p hp hν hcof

#print axioms liftColor_no_positive_triangle
#print axioms liftColor_zero_card_lt
#print axioms liftColor_chromatic_exactly

end Erdos1218.Research
