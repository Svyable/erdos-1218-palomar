module

public import Erdos1218.BlockLift

/-!
# Instantiating the block/shift lift at a strong limit `κ`

This module discharges the cardinal-arithmetic and transport steps left
open by `Erdos1218.BlockLift` (the abstract `e → c` lift):

* `#(ShiftVertex A) = #A` for an infinite linear order `A` with no maximum
  (`mk_shiftVertex_eq`), and in particular for `A = μ.ord.ToType` with
  `ℵ₀ ≤ μ` (`mk_shiftVertex_ord_toType`), since `μ.ord` is then a limit
  ordinal, so every point has a strictly larger point.
* The concrete block orders `BlockOrder ν := (Order.succ ((2 : Cardinal) ^ ν)).ord.ToType`
  satisfy `2 ^ ν < #(BlockOrder ν)`, and `#(BlockOrder ν) < κ` when `κ` is
  a strong limit and `ν < κ`.
* The cofinal block sum has cardinality exactly `κ`:
  `#(BlockVertex I (fun i => BlockOrder (ν i))) = κ` when `κ` is a strong
  limit, every `ν i` is infinite and `< κ`, the `ν i` are cofinal in `κ`,
  and `#I ≤ κ` (`mk_blockVertex_blockOrder`).
* Transport along an equivalence `BlockVertex ≃ κ.ord.ToType` (from the
  cardinality equality), giving a colouring `c` on `κ.ord.ToType` itself
  with no positive monochromatic triangle, no zero-homogeneous `κ`-set,
  and colour-`1` chromatic number exactly `κ` in the palette sense
  (`blockLift_instantiated`).

REDUCTION LABEL / exact residual.  This is conditional: it is NOT an
unconditional solve of Erdős 1168 or 1218, and it does not construct the
input data.  Hypotheses crossed here (proved, not assumed): the
shift-vertex cardinality, the block cardinal arithmetic at a strong
limit, the cofinal block sum `= κ`, and the transport to `κ.ord.ToType`.
Hypotheses still to supply from the 1168 GCH colouring (assumed as
`he_tri`, `he_zero`, `hcof`, `hI`, `hνlt`, `hνinf` below): an index type
`I` with `#I ≤ κ`, cardinals `ν i` infinite, `< κ`, and cofinal in `κ`
(in the application `#I = cf κ`), and a colouring `e : Sym2 I → ℕ` with
no positive monochromatic triangle and with every zero-homogeneous
`T ⊆ I` satisfying `#T < κ.ord.cof` (in the application `cf κ = ℵ_{ω+1}`
and `e` is the 1168 GCH colouring, where a zero-homogeneous set of size
`cf κ` would contradict `not_cardinalCountableColorRamsey_of_GCH`).
No novelty claim for the construction (classical shift graphs).
AI-assisted proof development.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

attribute [local instance] Classical.propDecidable

/-! ## Cardinality of a shift graph -/

variable {A : Type} [LinearOrder A]

/-- The shift graph on an infinite order has at most as many vertices as
the order has points. -/
theorem mk_shiftVertex_le (hA : ℵ₀ ≤ #A) : #(ShiftVertex A) ≤ #A := by
  refine (Cardinal.mk_le_of_injective (f := fun x : ShiftVertex A => x.1)
    Subtype.val_injective).trans ?_
  rw [Cardinal.mk_prod]
  simpa using le_of_eq (Cardinal.mul_eq_self hA)

/-- The shift graph on an infinite order with no maximum has exactly as
many vertices as the order has points: `a ↦ (a, f a)` for a choice of
`f a > a` is injective. -/
theorem mk_shiftVertex_eq (hA : ℵ₀ ≤ #A) (hmax : ∀ a : A, ∃ b, a < b) :
    #(ShiftVertex A) = #A := by
  apply le_antisymm (mk_shiftVertex_le hA)
  choose f hf using hmax
  apply Cardinal.mk_le_of_injective
    (f := fun a : A => (⟨(a, f a), hf a⟩ : ShiftVertex A))
  intro a b hab
  exact congrArg (fun x : ShiftVertex A => x.1.1) hab

/-- Every point of `μ.ord.ToType` has a strictly larger point when `μ` is
infinite: `μ.ord` is a limit ordinal. -/
theorem exists_gt_ord_toType {μ : Cardinal} (hμ : ℵ₀ ≤ μ)
    (a : μ.ord.ToType) : ∃ b, a < b := by
  haveI : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ
  exact exists_gt a

/-- `#(ShiftVertex μ.ord.ToType) = μ` for infinite `μ`. -/
theorem mk_shiftVertex_ord_toType {μ : Cardinal} (hμ : ℵ₀ ≤ μ) :
    #(ShiftVertex μ.ord.ToType) = μ := by
  rw [mk_shiftVertex_eq (by rwa [Cardinal.mk_ord_toType])
    (exists_gt_ord_toType hμ), Cardinal.mk_ord_toType]

/-! ## The concrete block orders `(2 ^ ν)⁺` -/

/-- The block order at level `ν`: the initial ordinal of `(2 ^ ν)⁺`. -/
abbrev BlockOrder (ν : Cardinal.{0}) : Type :=
  (Order.succ ((2 : Cardinal) ^ ν)).ord.ToType

theorem mk_blockOrder (ν : Cardinal.{0}) :
    #(BlockOrder ν) = Order.succ ((2 : Cardinal) ^ ν) :=
  Cardinal.mk_ord_toType _

theorem two_pow_lt_mk_blockOrder (ν : Cardinal.{0}) :
    (2 : Cardinal) ^ ν < #(BlockOrder ν) := by
  rw [mk_blockOrder]
  exact Order.lt_succ _

theorem aleph0_le_mk_blockOrder {ν : Cardinal.{0}} (hν : ℵ₀ ≤ ν) :
    ℵ₀ ≤ #(BlockOrder ν) :=
  hν.trans ((Cardinal.cantor ν).le.trans (two_pow_lt_mk_blockOrder ν).le)

theorem mk_shiftVertex_blockOrder {ν : Cardinal.{0}} (hν : ℵ₀ ≤ ν) :
    #(ShiftVertex (BlockOrder ν)) = Order.succ ((2 : Cardinal) ^ ν) :=
  mk_shiftVertex_ord_toType
    (hν.trans ((Cardinal.cantor ν).le.trans (Order.le_succ _)))

/-- At a strong limit `κ`, the block at level `ν < κ` still has
cardinality `< κ`: `2 ^ ν < κ` and `κ` is a successor prelimit. -/
theorem mk_blockOrder_lt {κ ν : Cardinal.{0}} (hκ : Cardinal.IsStrongLimit κ)
    (hν : ν < κ) : #(BlockOrder ν) < κ := by
  rw [mk_blockOrder]
  exact hκ.isSuccPrelimit.succ_lt (hκ.isStrongPrelimit hν)

theorem mk_shiftVertex_blockOrder_lt {κ ν : Cardinal.{0}}
    (hκ : Cardinal.IsStrongLimit κ) (hνlt : ν < κ) (hνinf : ℵ₀ ≤ ν) :
    #(ShiftVertex (BlockOrder ν)) < κ := by
  rw [mk_shiftVertex_blockOrder hνinf, ← mk_blockOrder]
  exact mk_blockOrder_lt hκ hνlt

/-! ## The cofinal block sum is exactly `κ` -/

variable {I : Type} {κ : Cardinal.{0}} {ν : I → Cardinal.{0}}

/-- **Cofinal block sum.**  If `κ` is a strong limit, every `ν i` is
infinite and `< κ`, the `ν i` are cofinal in `κ`, and `#I ≤ κ`, then the
block-sum vertex type has cardinality exactly `κ`.

Upper bound: a sum of `≤ κ` many cardinals each `≤ κ`.  Lower bound: if
the sum were `< κ`, cofinality would give `sum ≤ ν i` for some `i`, but
`ν i < 2 ^ ν i < #(block i) ≤ sum`. -/
theorem mk_blockVertex_blockOrder (hκ : Cardinal.IsStrongLimit κ)
    (hνlt : ∀ i, ν i < κ) (hνinf : ∀ i, ℵ₀ ≤ ν i)
    (hcof : ∀ a : Cardinal.{0}, a < κ → ∃ i, a ≤ ν i) (hI : #I ≤ κ) :
    #(BlockVertex I (fun i => BlockOrder (ν i))) = κ := by
  rw [Cardinal.mk_sigma]
  apply le_antisymm
  · refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
    refine Cardinal.mul_le_of_le hκ.aleph0_le hI ?_
    exact ciSup_le' fun i =>
      (mk_shiftVertex_blockOrder_lt hκ (hνlt i) (hνinf i)).le
  · by_contra hlt
    have hlt : Cardinal.sum (fun i => #(ShiftVertex (BlockOrder (ν i)))) < κ :=
      lt_of_not_ge hlt
    obtain ⟨i, hi⟩ := hcof _ hlt
    have h1 : ν i < #(ShiftVertex (BlockOrder (ν i))) :=
      (Cardinal.cantor (ν i)).trans (by
        rw [mk_shiftVertex_blockOrder (hνinf i)]; exact Order.lt_succ _)
    have h2 := Cardinal.le_sum
      (fun i => #(ShiftVertex (BlockOrder (ν i)))) i
    exact absurd ((h1.trans_le h2).trans_le hi) (lt_irrefl _)

/-! ## Transport to `κ.ord.ToType` -/

/-- Chromatic number exactly `κ` in palette form, for an arbitrary vertex
type and colouring.  This generalizes `ChromaticExactly` (which is stated
for the block-sum vertex type) so it can be transported. -/
def ChromaticExactlyOn {V : Type} (c : Sym2 V → ℕ) (κ : Cardinal.{0}) : Prop :=
  (∃ (C : Type) (p : V → C), #C = κ ∧
    ∀ x y : V, c s(x, y) = 1 → p x ≠ p y) ∧
  ∀ (C : Type) (p : V → C),
    (∀ x y : V, c s(x, y) = 1 → p x ≠ p y) → κ ≤ #C

/-- The block-sum `ChromaticExactly` is `ChromaticExactlyOn` of the lift
colouring. -/
theorem chromaticExactlyOn_liftColor {e : Sym2 I → ℕ}
    (h : ChromaticExactly (I := I) (A := fun i => BlockOrder (ν i)) e κ) :
    ChromaticExactlyOn (liftColor (A := fun i => BlockOrder (ν i)) e) κ :=
  h

/-- Transport a colouring along an equivalence of vertex types:
`c' = c ∘ Sym2.map φ.symm`.  Positive triangles, zero-homogeneous sets,
and the palette chromatic number all transport. -/
theorem chromaticExactlyOn_map_equiv {V W : Type} (φ : V ≃ W)
    {c : Sym2 V → ℕ} (h : ChromaticExactlyOn c κ) :
    ChromaticExactlyOn (fun p => c (Sym2.map φ.symm p)) κ := by
  obtain ⟨⟨C, p, hC, hp⟩, hmin⟩ := h
  constructor
  · refine ⟨C, fun w => p (φ.symm w), hC, ?_⟩
    intro x y h1
    apply hp
    simpa using h1
  · intro C p hp
    apply hmin C (fun v => p (φ v))
    intro x y h1
    have := hp (φ x) (φ y) (by simpa using h1)
    simpa using this

/-! ## The instantiated lift on `κ.ord.ToType` -/

/-- **The lift, instantiated at a strong limit `κ` (conditional).**

Given a strong limit `κ`, an index type `I` with `#I ≤ κ`, infinite
cardinals `ν i < κ` cofinal in `κ`, and a colouring `e` on `I` with no
positive monochromatic triangle and no zero-homogeneous set of size
`κ.ord.cof` or more, there is a colouring `c` on `κ.ord.ToType` with:

* no positive monochromatic triangle;
* every zero-homogeneous set has cardinality `< κ`;
* colour-`1` chromatic number exactly `κ` (palette sense).

The remaining input to supply from Erdős 1168 under GCH is exactly
`(I, ν, e)` with the stated properties (application: `#I = cf κ =
ℵ_{ω+1}`, `e` the 1168 GCH colouring).  See the module docstring for the
reduction label; this is not an unconditional solve of 1168 or 1218. -/
theorem blockLift_instantiated (hκ : Cardinal.IsStrongLimit κ)
    (hνlt : ∀ i, ν i < κ) (hνinf : ∀ i, ℵ₀ ≤ ν i)
    (hcof : ∀ a : Cardinal.{0}, a < κ → ∃ i, a ≤ ν i) (hI : #I ≤ κ)
    {e : Sym2 I → ℕ}
    (he_tri : ∀ (n : ℕ) (i j k : I), i ≠ j → i ≠ k → j ≠ k →
      ¬ (e s(i, j) = n + 1 ∧ e s(i, k) = n + 1 ∧ e s(j, k) = n + 1))
    (he_zero : ∀ T : Set I,
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → e s(i, j) = 0) → #T < κ.ord.cof) :
    ∃ c : Sym2 κ.ord.ToType → ℕ,
      (∀ (n : ℕ) (x y z : κ.ord.ToType), x ≠ y → x ≠ z → y ≠ z →
        ¬ (c s(x, y) = n + 1 ∧ c s(x, z) = n + 1 ∧ c s(y, z) = n + 1)) ∧
      (∀ Z : Set κ.ord.ToType,
        (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < κ) ∧
      ChromaticExactlyOn c κ := by
  -- The block-sum vertex type has cardinality `κ`, hence is equivalent
  -- to `κ.ord.ToType`.
  have hV : #(BlockVertex I (fun i => BlockOrder (ν i))) = κ :=
    mk_blockVertex_blockOrder hκ hνlt hνinf hcof hI
  obtain ⟨φ⟩ := Cardinal.eq.mp (hV.trans (Cardinal.mk_ord_toType κ).symm)
  refine ⟨fun p => liftColor e (Sym2.map φ.symm p), ?_, ?_, ?_⟩
  · -- No positive triangle: transport back to the block sum.
    intro n x y z hxy hxz hyz htri
    obtain ⟨h1, h2, h3⟩ := htri
    simp only [Sym2.map_mk] at h1 h2 h3
    exact liftColor_no_positive_triangle he_tri n (φ.symm x) (φ.symm y)
      (φ.symm z)
      (fun h => hxy (φ.symm.injective h))
      (fun h => hxz (φ.symm.injective h))
      (fun h => hyz (φ.symm.injective h))
      ⟨h1, h2, h3⟩
  · -- No zero-homogeneous `κ`-set: the preimage in the block sum is
    -- zero-homogeneous, its projection is zero-homogeneous for `e`, so
    -- the projection is `< κ.ord.cof` and every block is `< κ`.
    intro Z hZ
    have hZ' : ∀ x ∈ φ.symm '' Z, ∀ y ∈ φ.symm '' Z, x ≠ y →
        liftColor e s(x, y) = 0 := by
      rintro x ⟨x', hx'Z, rfl⟩ y ⟨y', hy'Z, rfl⟩ hxy
      exact hZ x' hx'Z y' hy'Z (fun h => hxy (by rw [h]))
    have hproj : #(Sigma.fst '' (φ.symm '' Z)) < κ.ord.cof := by
      apply he_zero
      intro i hi j hj hij
      exact liftColor_zero_projection hZ' hi hj hij
    have hlt : #(φ.symm '' Z) < κ :=
      liftColor_zero_card_lt hκ.aleph0_le hZ' hproj
        (fun i => mk_shiftVertex_blockOrder_lt hκ (hνlt i) (hνinf i))
    rwa [Cardinal.mk_image_eq φ.symm.injective] at hlt
  · -- Chromatic number exactly `κ`: the abstract lift plus transport.
    apply chromaticExactlyOn_map_equiv φ
    apply chromaticExactlyOn_liftColor
    exact liftColor_chromatic_exactly
      (fun i => two_pow_lt_mk_blockOrder (ν i)) hcof hV

#print axioms mk_shiftVertex_ord_toType
#print axioms mk_blockVertex_blockOrder
#print axioms blockLift_instantiated

end Erdos1218.Research
