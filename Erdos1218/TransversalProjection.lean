module

public import Erdos1218.BlockLiftSupply

/-!
# One colouring, two projections: the block transversal is exactly `2 • e`,
# and the lift at the Erdős 1218 cardinal

## Exact source statements (verified, not paraphrased into a resolution)

* **Erdős 1168** (Formal Conjectures, `Erdos1168.erdos_1168`, research open):
  `¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))`, i.e.
  `ℵ_{ω+1} ↛ (ℵ_{ω+1}, 3, 3, …)²_{ℵ₀}` in ZFC, without GCH.
  The GCH variant `erdos_1168.variants.under_GCH` is the classical
  Erdős–Hajnal–Rado theorem; in this repository it is
  `Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH`, and
  `not_cardinalCountableColorRamsey_of_local` shows the single local
  instance `2 ^ ℵ_ ω = ℵ_ (ω + 1)` already suffices.
* **Erdős 1218** (erdosproblems.com/1218): assuming GCH, with
  `β = ω_{ω+1}`, is `ℵ_{β+1} ↛ (ℵ_β, 4, 4, …)³` (countably many colours)?
  In this repository's `Challenge.lean` notation this is the negation of
  `cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4)`.
  That triple relation is **not** settled here, and nothing below is a
  resolution of 1168 in ZFC or of 1218 under GCH.  There are not two
  resolutions; there is one conditional pair-colouring bridge and one
  exact wall, stated at the end.

## What is proved

The block/shift lift `liftColor e` on `BlockVertex I A = Σ i, ShiftVertex (A i)`
has two projections: the block projection `Sigma.fst` and the dependent
shift projection `Sigma.snd`.  A *transversal* is a section `s` of the block
projection.  We prove, with no extra assumption:

1. `exists_transversal_iff`: a transversal exists **iff** every block is
   nonempty.  Nonemptiness is therefore the exact, and only, hypothesis;
   an empty block is a falsifier (`no_transversal_of_empty`).  For the
   native blocks `BlockOrder ν` with `ν` infinite the hypothesis is
   discharged (`nonempty_shiftVertex_blockOrder`), so the native
   transversal is built outright.
2. `transversal_color`: on any transversal, the single lift colouring
   restricts to exactly `2 * e` across blocks.  Consequently
   (`transversal_zero_iff`, `transversal_noPositiveTriangle_iff`) the
   transversal has a zero-homogeneous set, resp. no positive monochromatic
   triangle, **iff** `e` already does.  The transversal manufactures no
   shared premise: whatever pair premise it carries was already in `e`.
   Foreign controls make this sharp: `e ≡ 0` makes every transversal pair
   colour `0` (`transversal_const_zero`), and `e ≡ 1` makes every
   transversal triple a colour-`2` triangle
   (`transversal_const_one_triangle`).  No choice of section repairs a
   foreign `e`.
3. `pairPremise_1218_of_GCH_below`: the conditional block lift, previously
   instantiated at `κ = ℵ_ ((ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord)`, in fact
   instantiates at the exact Erdős 1218 cardinal `ℵ_β`, `β = ω_{ω+1}`,
   whose cofinality is `ℵ_{ω+1}` (`cof_ord_kappa1218`).  Assuming only GCH
   below `β`, there is a pair colouring of `ℵ_β` with no positive
   monochromatic triangle, no zero-homogeneous `ℵ_β`-set, and colour-`1`
   chromatic number exactly `ℵ_β`; equivalently
   `¬ CardinalCountableColorRamsey (ℵ_ (ω_ (ω + 1)))`.  This is the pair
   premise a stepping-up to the 1218 triple relation would consume.

## Exact wall

The pair premise in (3) is **not** the bounded-common-zero-neighbourhood
premise (Theorem A′ (ii)) that the known stepping-up route also needs, and
(2) shows no transversal of the lift can supply extra pair structure
beyond `e`.  Supplying (ii) is a separate obligation, obstructed by the
transcript/BNTP line (`Erdos1218/TranscriptObstruction.lean`,
`research/BOUNDED-NEIGHBORHOOD-OBSTRUCTION.md`); it is not proved, assumed,
or circumvented here.  Conditional reduction only: GCH below `β` is
assumed in (3), ZFC 1168 and GCH 1218 remain open, and this module is not
submission-ready.  No novelty claim for the classical shift/block
construction or the EHR input.  AI-assisted proof development.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

variable {I : Type} {A : I → Type} [∀ i, LinearOrder (A i)]

/-! ## Two projections and transversals -/

/-- First projection of a block vertex: its block index. -/
def blockProj (x : BlockVertex I A) : I := x.1

/-- Second projection of a block vertex: its shift vertex, in the fibre
over its block index. -/
def shiftProj (x : BlockVertex I A) : ShiftVertex (A x.1) := x.2

/-- A transversal is a section of the block projection: one chosen vertex
in every block. -/
def IsTransversal (s : I → BlockVertex I A) : Prop :=
  ∀ i, blockProj (s i) = i

/-- **A transversal exists iff every block is nonempty.**  This is the
exact hypothesis: no cardinal, cofinality, strong-limit, or GCH assumption
is used, and none can replace nonemptiness. -/
theorem exists_transversal_iff :
    (∃ s : I → BlockVertex I A, IsTransversal s) ↔
      ∀ i, Nonempty (ShiftVertex (A i)) := by
  constructor
  · rintro ⟨s, hs⟩ i
    exact ⟨hs i ▸ shiftProj (s i)⟩
  · intro h
    exact ⟨fun i => ⟨i, Classical.choice (h i)⟩, fun _ => rfl⟩

/-- Falsifier: a single empty block kills every transversal. -/
theorem no_transversal_of_empty {i : I}
    (h : ¬ Nonempty (ShiftVertex (A i))) :
    ¬ ∃ s : I → BlockVertex I A, IsTransversal s :=
  fun hex => h ((exists_transversal_iff.mp hex) i)

/-- Native control: the concrete blocks of the lift are nonempty as soon
as the level is infinite, so the native transversal needs no hypothesis
beyond the infinitude already in the lift data. -/
theorem nonempty_shiftVertex_blockOrder {ν : Cardinal.{0}}
    (hν : ℵ₀ ≤ ν) : Nonempty (ShiftVertex (BlockOrder ν)) := by
  have hcard : ℵ₀ ≤ #(BlockOrder ν) := aleph0_le_mk_blockOrder hν
  have hne : Nonempty (BlockOrder ν) := by
    rw [← mk_ne_zero_iff]
    exact (aleph0_pos.trans_le hcard).ne'
  obtain ⟨a⟩ := hne
  obtain ⟨b, hab⟩ := exists_gt_ord_toType (μ := Order.succ ((2 : Cardinal) ^ ν))
    (by rwa [mk_blockOrder] at hcard) a
  exact ⟨⟨(a, b), hab⟩⟩

/-- The native transversal, built with no extra assumption. -/
theorem exists_transversal_blockOrder {ν : I → Cardinal.{0}}
    (hν : ∀ i, ℵ₀ ≤ ν i) :
    ∃ s : I → BlockVertex I (fun i => BlockOrder (ν i)), IsTransversal s :=
  exists_transversal_iff.mpr fun i => nonempty_shiftVertex_blockOrder (hν i)

/-! ## The transversal restriction is exactly `2 • e` -/

/-- **The single lift colouring, read along a transversal, is `2 * e`.**
The shift projection of the chosen vertices is invisible across blocks:
only the block projection enters. -/
theorem transversal_color {e : Sym2 I → ℕ} {s : I → BlockVertex I A}
    (hs : IsTransversal s) {i j : I} (hij : i ≠ j) :
    liftColor e s(s i, s j) = 2 * e s(i, j) := by
  rcases hsi : s i with ⟨i', x⟩
  rcases hsj : s j with ⟨j', y⟩
  have hi : i' = i := by
    have h := hs i
    rw [hsi] at h
    exact h
  have hj : j' = j := by
    have h := hs j
    rw [hsj] at h
    exact h
  subst hi
  subst hj
  exact liftColor_cross e hij x y

/-- Zero-homogeneity along a transversal is equivalent to
zero-homogeneity of `e`: the transversal neither creates nor destroys
zero sets. -/
theorem transversal_zero_iff {e : Sym2 I → ℕ} {s : I → BlockVertex I A}
    (hs : IsTransversal s) {T : Set I} :
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → liftColor e s(s i, s j) = 0) ↔
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → e s(i, j) = 0 := by
  constructor
  · intro h i hi j hj hij
    have := h i hi j hj hij
    rw [transversal_color hs hij] at this
    omega
  · intro h i hi j hj hij
    rw [transversal_color hs hij, h i hi j hj hij, mul_zero]

/-- No positive monochromatic triangle, as a property of a pair
colouring. -/
def NoPositiveTriangle {V : Type} (c : Sym2 V → ℕ) : Prop :=
  ∀ (n : ℕ) (x y z : V), x ≠ y → x ≠ z → y ≠ z →
    ¬ (c s(x, y) = n + 1 ∧ c s(x, z) = n + 1 ∧ c s(y, z) = n + 1)

/-- Triangle-freeness along a transversal is equivalent to
triangle-freeness of `e`.  Together with `transversal_zero_iff`, this says
the transversal carries exactly the pair premise of `e`, no more. -/
theorem transversal_noPositiveTriangle_iff {e : Sym2 I → ℕ}
    {s : I → BlockVertex I A} (hs : IsTransversal s) :
    NoPositiveTriangle (fun p : Sym2 I => liftColor e (Sym2.map s p)) ↔
      NoPositiveTriangle e := by
  constructor
  · intro h n i j k hij hik hjk htri
    refine h (2 * n + 1) i j k hij hik hjk ⟨?_, ?_, ?_⟩ <;>
      simp only [Sym2.map_mk, transversal_color hs hij,
        transversal_color hs hik, transversal_color hs hjk,
        htri.1, htri.2.1, htri.2.2] <;> omega
  · intro h n i j k hij hik hjk htri
    simp only [Sym2.map_mk, transversal_color hs hij,
      transversal_color hs hik, transversal_color hs hjk] at htri
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact h m i j k hij hik hjk ⟨by omega, by omega, by omega⟩

/-- Foreign control, zero side: if `e ≡ 0`, every transversal pair has
colour `0`, so the whole transversal is zero-homogeneous regardless of
the section chosen.  The lift plus transversal cannot manufacture the
zero bound. -/
theorem transversal_const_zero {s : I → BlockVertex I A}
    (hs : IsTransversal s) {i j : I} (hij : i ≠ j) :
    liftColor (fun _ => 0) s(s i, s j) = 0 := by
  rw [transversal_color hs hij]

/-- Foreign control, triangle side: if `e ≡ 1`, every transversal triple
is a colour-`2` monochromatic triangle, regardless of the section chosen.
The lift plus transversal cannot manufacture triangle-freeness. -/
theorem transversal_const_one_triangle {s : I → BlockVertex I A}
    (hs : IsTransversal s) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    liftColor (fun _ => 1) s(s i, s j) = 2 ∧
      liftColor (fun _ => 1) s(s i, s k) = 2 ∧
      liftColor (fun _ => 1) s(s j, s k) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [transversal_color hs hij]
  · rw [transversal_color hs hik]
  · rw [transversal_color hs hjk]

/-! ## The pair premise, and the lift at the exact 1218 cardinal -/

/-- The pair premise at `κ`: the negative countable-colour partition
relation `κ ↛ (κ, 3, 3, …)²_{ℵ₀}`, in the Formal Conjectures predicate.
Erdős 1168 is this premise at `κ = ℵ_{ω+1}` in ZFC; a stepping-up to
Erdős 1218 would consume it at `κ = ℵ_β`, `β = ω_{ω+1}`, under GCH. -/
def PairPremise (κ : Cardinal.{0}) : Prop :=
  ¬ CardinalCountableColorRamsey κ

/-- A colouring with no positive triangle and no zero-homogeneous
`κ`-set is exactly a witness to the pair premise. -/
theorem pairPremise_of_colouring {κ : Cardinal.{0}}
    (c : Sym2 κ.ord.ToType → ℕ)
    (htri : NoPositiveTriangle c)
    (hzero : ∀ Z : Set κ.ord.ToType,
      (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < κ) :
    PairPremise κ := by
  intro h
  rcases h c with ⟨Z, hZ, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩
  · exact absurd hcard (ne_of_lt (hzero Z hZ))
  · exact htri n x y z hxy hxz hyz ⟨h1, h2, h3⟩

/-- The index ordinal of Erdős 1218: `β = ω_{ω+1}`. -/
noncomputable abbrev beta1218 : Ordinal.{0} := ω_ (ω + 1)

/-- The cardinal of Erdős 1218: `ℵ_β` with `β = ω_{ω+1}`. -/
noncomputable abbrev kappa1218 : Cardinal.{0} := ℵ_ beta1218

/-- `cf ℵ_β = ℵ_{ω+1}`: the cofinality of the 1218 cardinal is exactly
the cardinal of Erdős 1168.  This equality is what lets the 1168 colouring
index the blocks of the lift at `ℵ_β`. -/
theorem cof_ord_kappa1218 : kappa1218.ord.cof = ℵ_ (ω + 1) := by
  rw [ord_aleph, cof_omega (isSuccLimit_omega _), cof_omega_add_one]

theorem omega_lt_beta1218 : (ω : Ordinal.{0}) < beta1218 := by
  rw [← omega_zero, omega_lt_omega]
  positivity

/-- The cofinal levels for the lift at `ℵ_β`: `ν i = ℵ_{i}` for
`i < β = (ℵ_{ω+1}).ord`, indexed by the 1168 vertex type. -/
noncomputable def nu1218
    (i : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) :
    Cardinal.{0} :=
  ℵ_ i.toOrd.1

theorem nu1218_lt (i : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) :
    nu1218 i < kappa1218 := by
  apply aleph_lt_aleph.mpr
  have h := i.toOrd.2
  simpa using h

theorem nu1218_cofinal :
    ∀ a : Cardinal.{0}, a < kappa1218 →
      ∃ i, a ≤ nu1218 i := by
  intro a ha
  obtain ⟨γ, hγβ, haγ⟩ : ∃ γ < beta1218, a ≤ ℵ_ γ := by
    by_cases hainf : ℵ₀ ≤ a
    · obtain ⟨γ, rfl⟩ := mem_range_aleph_iff.mpr hainf
      exact ⟨γ, aleph_lt_aleph.mp ha, le_rfl⟩
    · exact ⟨0, isSuccLimit_omega _ |>.pos,
        (not_le.mp hainf).le.trans (by simp)⟩
  have hγ' : γ < (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord := by
    simpa using hγβ
  refine ⟨Ordinal.ToType.mk ⟨γ, hγ'⟩, ?_⟩
  refine haγ.trans_eq ?_
  congr 1
  show γ = (Ordinal.ToType.mk ⟨γ, hγ'⟩).toOrd.1
  rw [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]

/-- **The lift at the exact Erdős 1218 cardinal (conditional reduction).**

Assuming only GCH below `β = ω_{ω+1}` — no hypothesis at or above `β` —
the block/shift lift of the 1168 colouring gives a pair colouring `c` of
`ℵ_β` with no positive monochromatic triangle, no zero-homogeneous
`ℵ_β`-set, and colour-`1` chromatic number exactly `ℵ_β`; in particular
the pair premise `¬ CardinalCountableColorRamsey (ℵ_ (ω_ (ω + 1)))`
holds.  The instance at `ω < β` discharges the 1168 input via
`not_cardinalCountableColorRamsey_of_local`; the instances below `β` give
strong-limitness of `ℵ_β`; `cof_ord_kappa1218` matches the zero bound.

This supplies the pair premise for a 1218 stepping-up and nothing more:
it is not the triple relation, not Theorem A′ (ii), not a ZFC proof of
1168, and not submission-ready. -/
theorem pairPremise_1218_of_GCH_below
    (hGCH : ∀ γ < beta1218, (2 : Cardinal.{0}) ^ ℵ_ γ = ℵ_ (γ + 1)) :
    PairPremise kappa1218 ∧
      ∃ c : Sym2 kappa1218.ord.ToType → ℕ,
        NoPositiveTriangle c ∧
        (∀ Z : Set kappa1218.ord.ToType,
          (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < kappa1218) ∧
        ChromaticExactlyOn c kappa1218 := by
  obtain ⟨e, he_tri, he_zero⟩ := exists_colouring_of_not_ramsey
    (not_cardinalCountableColorRamsey_of_local
      (hGCH ω omega_lt_beta1218))
  have hI : #((ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) ≤
      kappa1218 := by
    rw [mk_ord_toType]
    exact (aleph_lt_aleph.mpr (by
      rw [lt_omega_iff_card_lt]; simp)).le
  obtain ⟨c, hc_tri, hc_zero, hc_chrom⟩ := blockLift_instantiated
    (κ := kappa1218) (ν := nu1218)
    (isStrongLimit_aleph_of_GCH_below (isSuccLimit_omega _) hGCH)
    nu1218_lt (fun i => aleph0_le_aleph _) nu1218_cofinal hI he_tri
    (fun T hT => by rw [cof_ord_kappa1218]; exact he_zero T hT)
  exact ⟨pairPremise_of_colouring c hc_tri hc_zero, c, hc_tri, hc_zero,
    hc_chrom⟩

#print axioms exists_transversal_iff
#print axioms transversal_color
#print axioms transversal_zero_iff
#print axioms transversal_noPositiveTriangle_iff
#print axioms transversal_const_zero
#print axioms transversal_const_one_triangle
#print axioms cof_ord_kappa1218
#print axioms pairPremise_1218_of_GCH_below

end Erdos1218.Research
