module

public import Erdos1218.BlockLiftInstantiation
public import Erdos1218.EHR1168
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Supplying the `(I, ν, e)` input to the block/shift lift from Erdős 1168

`Erdos1218.BlockLiftInstantiation.blockLift_instantiated` is conditional on
block data `(I, ν, e)`: an index type `I`, infinite cardinals `ν i < κ`
cofinal in a strong limit `κ`, and a colouring `e : Sym2 I → ℕ` with no
positive monochromatic triangle and no zero-homogeneous set of size
`κ.ord.cof`.  This module supplies that data from the Erdős 1168 input,
extracted at its exact interface:

* `exists_colouring_of_not_ramsey` — the adapter.  The 1168 GCH theorem
  (repo `Svyable/erdos-1168`, commit `ebe3f04`, `Solution.lean`:
  `Erdos1168.erdos_1168.variants.under_GCH`, resting on
  `Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH` in
  `Erdos1218/EHR1168.lean`) concludes
  `¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))`, where the predicate and
  `Cardinal.GCH` are the Formal Conjectures definitions in
  `Erdos1218/FCDefs.lean`.  Classically, the negation of the partition
  relation is exactly a colouring `e` on
  `I := (ℵ_ (ω + 1)).ord.ToType` with no positive monochromatic triangle
  and every zero-homogeneous `T ⊆ I` of cardinality `< ℵ_ (ω + 1)`.
  `EHR1168.lean` and `FCDefs.lean` are ported verbatim from that repo at
  commit `ebe3f04a42a0556455d2efc6896295379d694358` (a lake dependency
  was rejected: both repos name their library `Erdos1218`, so module
  names would collide), so the former hypothesis `h1168` is discharged
  in-repo by `blockLift_of_GCH` below, whose sole hypothesis is GCH.
  `blockLift_of_GCH_and_1168` is kept as the explicit two-hypothesis
  interface.
* The cardinal `κ := ℵ_ ((ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord)`.  Its
  cofinality is exactly `ℵ_ (ω + 1)` (`cof_ord_kappa`), matching the bound
  on zero-homogeneous sets for `e` — this equality is forced: a cofinal
  `ν` indexed by `I` needs `cf κ ≤ #I = ℵ_ (ω + 1)`, and `he_zero` needs
  `ℵ_ (ω + 1) ≤ cf κ`.  Under GCH, `κ` is a strong limit
  (`isStrongLimit_kappa_of_GCH`, via the general
  `isStrongLimit_aleph_of_GCH` at a limit index).
* The cofinal sequence `ν i := ℵ_ ((ℵ_ (ω + 1)).ord + i.toOrd.1)`
  for `i : I`: each `ν i` is infinite and `< κ`, and the `ν i` are cofinal
  in `κ` (`nu_lt_kappa`, `nu_cofinal`).

Headline: `blockLift_of_GCH` — assuming GCH alone (the 1168 negative
partition relation at `ℵ_ (ω + 1)` now being proved in-repo in
`Erdos1218/EHR1168.lean`), there is a colouring `c` on
`κ.ord.ToType` with no positive monochromatic triangle, no
zero-homogeneous `κ`-set, and colour-`1` chromatic number exactly `κ`
(palette sense, `ChromaticExactlyOn`).

REDUCTION LABEL / exact residual.  This is a conditional reduction, NOT
an unconditional solve of Erdős 1168 or 1218, not submission-ready, and
claims nothing about the transversal or about ZFC.  Hypotheses crossed
here (proved, not assumed): the 1168 negative partition relation itself
(ported `EHR1168.lean`, from GCH), the extraction of `e` from its
conclusion, the choice of `κ` with `cf κ = ℵ_ (ω + 1)`,
strong-limitness of `κ` under GCH, and the cofinal `ν`.  Sole
hypothesis still assumed: GCH itself.  Note the local hypothesis
`2 ^ ℵ_ ω = ℵ_ (ω + 1)` that also suffices for the 1168 conclusion does
NOT suffice here: strong-limitness of `κ` uses GCH at every index below
`(ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord`.  No novelty claim for the
construction (classical shift graphs; the 1168 argument is
Erdős–Hajnal–Rado, credited in `EHR1168.lean`).  AI-assisted proof
development.
-/

@[expose] public section

open Cardinal Ordinal Set

universe u

namespace Erdos1218.Research

attribute [local instance] Classical.propDecidable

/-! ## The adapter: extracting `e` from the 1168 conclusion -/

/-- **Adapter.**  The negation of the countable-colour partition relation
at `θ` is, classically, exactly the colouring data the block lift needs:
a colouring `e` on `θ.ord.ToType` with no positive monochromatic triangle
and every zero-homogeneous set of cardinality `< θ`.  Applied at
`θ = ℵ_ (ω + 1)` this consumes the 1168 GCH conclusion at its exact
interface; the construction behind that conclusion is the ported
`Erdos1218/EHR1168.lean`, used only through this interface. -/
theorem exists_colouring_of_not_ramsey {θ : Cardinal.{0}}
    (h : ¬ CardinalCountableColorRamsey θ) :
    ∃ e : Sym2 θ.ord.ToType → ℕ,
      (∀ (n : ℕ) (i j k : θ.ord.ToType), i ≠ j → i ≠ k → j ≠ k →
        ¬ (e s(i, j) = n + 1 ∧ e s(i, k) = n + 1 ∧ e s(j, k) = n + 1)) ∧
      (∀ T : Set θ.ord.ToType,
        (∀ i ∈ T, ∀ j ∈ T, i ≠ j → e s(i, j) = 0) → #T < θ) := by
  rw [CardinalCountableColorRamsey, not_forall] at h
  obtain ⟨e, he⟩ := h
  rw [not_or] at he
  obtain ⟨hzero, htri⟩ := he
  refine ⟨e, ?_, ?_⟩
  · intro n i j k hij hik hjk htri'
    exact htri ⟨n, i, j, k, hij, hik, hjk, htri'.1, htri'.2.1, htri'.2.2⟩
  · intro T hT
    have hle : #T ≤ θ := by
      refine (mk_set_le T).trans_eq ?_
      rw [mk_ord_toType]
    refine hle.lt_of_ne (fun hTθ => hzero ⟨T, hT, hTθ⟩)

/-! ## The cardinal `κ` and the cofinal sequence `ν` -/

/-- The index ordinal for `κ`: `(ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord`, a
limit ordinal of cofinality `ℵ_ (ω + 1)`. -/
noncomputable abbrev kappaIndex : Ordinal.{0} := (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord +
  (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord

/-- The strong limit (under GCH) at which the lift is instantiated:
`κ = ℵ_ ((ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord)`, of cofinality exactly
`ℵ_ (ω + 1)`. -/
noncomputable abbrev kappa : Cardinal.{0} := ℵ_ kappaIndex

theorem isSuccLimit_aleph_omega_succ_ord :
    Order.IsSuccLimit (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord :=
  isSuccLimit_ord (aleph0_le_aleph _)

theorem isSuccLimit_kappaIndex : Order.IsSuccLimit kappaIndex :=
  isSuccLimit_add _ isSuccLimit_aleph_omega_succ_ord

/-- `cf κ = ℵ_ (ω + 1)`: the cofinality matches the index type
`I = (ℵ_ (ω + 1)).ord.ToType` of the 1168 colouring exactly. -/
theorem cof_ord_kappa : kappa.ord.cof = ℵ_ (ω + 1) := by
  have hreg : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).IsRegular := by
    rw [← succ_aleph]
    exact isRegular_succ (aleph0_le_aleph _)
  rw [ord_aleph, cof_omega isSuccLimit_kappaIndex,
    cof_add _ (by exact isSuccLimit_aleph_omega_succ_ord.ne_zero)]
  exact hreg.cof_ord

/-- Under GCH, `ℵ_ o` is a strong limit at every limit index `o`:
`μ < ℵ_ o` gives `μ ≤ ℵ_ β` for some `β < o`, and then
`2 ^ μ ≤ 2 ^ ℵ_ β = ℵ_ (β + 1) < ℵ_ o`. -/
theorem isStrongLimit_aleph_of_GCH (hGCH : Cardinal.GCH)
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
    IsStrongLimit (ℵ_ o) := by
  refine ⟨(aleph_pos o).ne', ?_⟩
  intro μ hμ
  -- some `β < o` with `μ ≤ ℵ_ β`
  obtain ⟨β, hβo, hμβ⟩ : ∃ β < o, μ ≤ ℵ_ β := by
    by_cases hμinf : ℵ₀ ≤ μ
    · obtain ⟨β, rfl⟩ := mem_range_aleph_iff.mpr hμinf
      exact ⟨β, aleph_lt_aleph.mp hμ, le_rfl⟩
    · exact ⟨0, ho.pos, (not_le.mp hμinf).le.trans (by simp)⟩
  have hpow : (2 : Cardinal.{0}) ^ μ ≤ ℵ_ (β + 1) := by
    refine (power_le_power_left (by norm_num) hμβ).trans_eq ?_
    rw [hGCH β, Order.succ_eq_add_one]
  exact hpow.trans_lt (aleph_lt_aleph.mpr (ho.succ_lt hβo))

theorem isStrongLimit_kappa_of_GCH (hGCH : Cardinal.GCH) :
    IsStrongLimit kappa :=
  isStrongLimit_aleph_of_GCH hGCH isSuccLimit_kappaIndex

/-- The cofinal sequence: `ν i = ℵ_ ((ℵ_ (ω + 1)).ord + i.toOrd.1)` for
`i : (ℵ_ (ω + 1)).ord.ToType`. -/
noncomputable def nu (i : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) :
    Cardinal.{0} :=
  ℵ_ ((ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord + i.toOrd.1)

theorem aleph0_le_nu (i : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) :
    ℵ₀ ≤ nu i :=
  aleph0_le_aleph _

theorem nu_lt_kappa (i : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) :
    nu i < kappa := by
  apply aleph_lt_aleph.mpr
  exact (add_lt_add_iff_left _).mpr i.toOrd.2

/-- The `ν i` are cofinal in `κ`: any `a < κ` satisfies `a ≤ ℵ_ β` for
some `β < kappaIndex`, and `β ≤ (ℵ_ (ω + 1)).ord + i.toOrd.1` for the `i`
with `i.toOrd.1` at least the remainder of `β` over `(ℵ_ (ω + 1)).ord`. -/
theorem nu_cofinal : ∀ a : Cardinal.{0}, a < kappa → ∃ i, a ≤ nu i := by
  intro a ha
  obtain ⟨β, hβo, haβ⟩ : ∃ β < kappaIndex, a ≤ ℵ_ β := by
    by_cases hainf : ℵ₀ ≤ a
    · obtain ⟨β, rfl⟩ := mem_range_aleph_iff.mpr hainf
      exact ⟨β, aleph_lt_aleph.mp ha, le_rfl⟩
    · exact ⟨0, isSuccLimit_kappaIndex.pos,
        (not_le.mp hainf).le.trans (by simp)⟩
  -- write `β = (ℵ_ (ω + 1)).ord + γ` or bound `β` by `(ℵ_ (ω + 1)).ord`
  by_cases hβ : β ≤ (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord
  · -- any index works; take the one with `toOrd.1 = 0`
    refine ⟨Ordinal.ToType.mk ⟨0, isSuccLimit_aleph_omega_succ_ord.pos⟩, ?_⟩
    refine haβ.trans (aleph_le_aleph.mpr ?_)
    exact hβ.trans le_self_add
  · obtain ⟨γ, hγ⟩ := exists_add_of_le (le_of_lt (not_le.mp hβ))
    have hγlt : γ < (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord := by
      have h : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord + γ <
          (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord + (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord := by
        rw [← hγ]; exact hβo
      exact (add_lt_add_iff_left _).mp h
    refine ⟨Ordinal.ToType.mk ⟨γ, hγlt⟩, ?_⟩
    refine haβ.trans (aleph_le_aleph.mpr ?_)
    show β ≤ (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord +
      (Ordinal.ToType.mk ⟨γ, hγlt⟩).toOrd.1
    rw [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    exact le_of_eq hγ

theorem mk_index_le_kappa :
    #((ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord.ToType) ≤ kappa := by
  rw [mk_ord_toType]
  apply aleph_le_aleph.mpr
  have h : (ω : Ordinal.{0}) + 1 ≤ (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord := by
    by_contra hlt
    rw [not_le] at hlt
    have hle : (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord ≤ ω :=
      Order.lt_succ_iff.mp (by rwa [Order.succ_eq_add_one])
    have hcard : ℵ_ (ω + 1) ≤ ℵ₀ := by
      have h1 := card_le_card hle
      rwa [card_ord, card_omega0] at h1
    exact absurd hcard (not_le_of_gt (aleph0_lt_aleph.mpr (by positivity)))
  exact h.trans le_add_self

/-! ## The headline: GCH + 1168 ⟹ χ = κ colouring on `κ` -/

/-- **The lift, supplied from Erdős 1168 (conditional).**

Assuming GCH and the 1168 negative partition relation
`¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))` — the exact conclusion of
`Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH` in the ported
`Erdos1218/EHR1168.lean`, kept explicit here as `h1168` and discharged
in `blockLift_of_GCH` below — there is a colouring `c` on
`kappa.ord.ToType`,
where `kappa = ℵ_ ((ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord)` has cofinality
`ℵ_ (ω + 1)` and is a strong limit under GCH, such that:

* `c` has no positive monochromatic triangle;
* every zero-homogeneous set has cardinality `< kappa`;
* the colour-`1` graph of `c` has chromatic number exactly `kappa`
  (palette sense).

See the module docstring for the reduction label; this is not an
unconditional solve of 1168 or 1218, and claims nothing about the
transversal or ZFC. -/
theorem blockLift_of_GCH_and_1168 (hGCH : Cardinal.GCH)
    (h1168 : ¬ CardinalCountableColorRamsey (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0})) :
    ∃ c : Sym2 kappa.ord.ToType → ℕ,
      (∀ (n : ℕ) (x y z : kappa.ord.ToType), x ≠ y → x ≠ z → y ≠ z →
        ¬ (c s(x, y) = n + 1 ∧ c s(x, z) = n + 1 ∧ c s(y, z) = n + 1)) ∧
      (∀ Z : Set kappa.ord.ToType,
        (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < kappa) ∧
      ChromaticExactlyOn c kappa := by
  obtain ⟨e, he_tri, he_zero⟩ := exists_colouring_of_not_ramsey h1168
  exact blockLift_instantiated (isStrongLimit_kappa_of_GCH hGCH)
    nu_lt_kappa aleph0_le_nu nu_cofinal mk_index_le_kappa he_tri
    (fun T hT => by rw [cof_ord_kappa]; exact he_zero T hT)

/-- **The lift, supplied from Erdős 1168, `h1168` discharged
(conditional reduction).**

Assuming GCH alone, there is a colouring `c` on `kappa.ord.ToType`,
where `kappa = ℵ_ ((ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord)` has cofinality
`ℵ_ (ω + 1)` and is a strong limit under GCH, such that `c` has no
positive monochromatic triangle, every zero-homogeneous set has
cardinality `< kappa`, and the colour-`1` graph of `c` has chromatic
number exactly `kappa` (palette sense).  The 1168 input is
`Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH`, ported
verbatim from `Svyable/erdos-1168` at commit
`ebe3f04a42a0556455d2efc6896295379d694358`; GCH is the sole remaining
hypothesis.  This is a conditional reduction, NOT an unconditional
solve of Erdős 1168 or 1218, and is not submission-ready. -/
theorem blockLift_of_GCH (hGCH : Cardinal.GCH) :
    ∃ c : Sym2 kappa.ord.ToType → ℕ,
      (∀ (n : ℕ) (x y z : kappa.ord.ToType), x ≠ y → x ≠ z → y ≠ z →
        ¬ (c s(x, y) = n + 1 ∧ c s(x, z) = n + 1 ∧ c s(y, z) = n + 1)) ∧
      (∀ Z : Set kappa.ord.ToType,
        (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < kappa) ∧
      ChromaticExactlyOn c kappa :=
  blockLift_of_GCH_and_1168 hGCH
    (Erdos1218.EHR.not_cardinalCountableColorRamsey_of_GCH hGCH)


/-! ## Localization: GCH below `kappaIndex` suffices

The global GCH hypothesis above is stronger than what the proof
consumes.  Auditing the two GCH uses: the ported EHR argument uses
GCH only at `ω` (`mk_Req_le` in `EHR1168.lean`: `2 ^ ℵ_ ω =
ℵ_ (ω + 1)` bounds the requirement type), and strong-limitness of
`κ = ℵ_ kappaIndex` uses GCH only at indices `β < kappaIndex`.
Hence GCH *below* `kappaIndex` — no information at or above
`kappaIndex` — already gives the full conclusion.  This is the
exact residual hypothesis; global GCH is a corollary input, not
the sharp one. -/

/-- The EHR requirement bound from the single local instance
`2 ^ ℵ_ ω = ℵ_ (ω + 1)` (the only GCH instance the ported
1168 proof consumes). -/
theorem mk_Req_le_of_local
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    #Erdos1218.EHR.Req ≤ #Erdos1218.EHR.Vtx := by
  have h1 : #Erdos1218.EHR.Req ≤ #{t : Set Erdos1218.EHR.Vtx // #t ≤ ℵ_ ω} :=
    mk_subtype_mono fun t ht => ht.le
  refine h1.trans ((mk_bounded_set_le Erdos1218.EHR.Vtx _).trans ?_)
  have hinf : ℵ₀ ≤ #Erdos1218.EHR.Vtx := by
    rw [Erdos1218.EHR.mk_Vtx]; exact aleph0_le_aleph _
  rw [max_eq_left hinf, Erdos1218.EHR.mk_Vtx, ← hpow, ← power_mul,
    mul_eq_self (aleph0_le_aleph _)]

/-- **Erdős–Hajnal–Rado from the local instance alone:**
`2 ^ ℵ_ ω = ℵ_ (ω + 1)` implies
`¬ CardinalCountableColorRamsey (ℵ_ (ω + 1))`, via the ported
colouring.  No other GCH instance is used. -/
theorem not_cardinalCountableColorRamsey_of_local
    (hpow : (2 : Cardinal.{0}) ^ ℵ_ ω = ℵ_ (ω + 1)) :
    ¬ CardinalCountableColorRamsey (ℵ_ (ω + 1) : Cardinal.{0}) := by
  obtain ⟨index⟩ := (Cardinal.le_def _ _).mp (mk_Req_le_of_local hpow)
  intro h
  obtain ⟨X, hX, hcard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ :=
    h (Erdos1218.EHR.colouring index)
  · obtain ⟨x, hx, y, hy, hne, hpos⟩ :=
      Erdos1218.EHR.exists_positive index X hcard
    exact (Nat.ne_of_gt hpos) (hX x hx y hy hne)
  · exact Erdos1218.EHR.no_triangle index n x y z hxy hxz hyz h₁ h₂ h₃

/-- Strong limit at a limit index from GCH *below that index*
only: `μ < ℵ_ o` gives `μ ≤ ℵ_ β` for some `β < o`, and then
`2 ^ μ ≤ 2 ^ ℵ_ β = ℵ_ (β + 1) < ℵ_ o`. -/
theorem isStrongLimit_aleph_of_GCH_below
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (hGCH : ∀ β < o, (2 : Cardinal.{0}) ^ ℵ_ β = ℵ_ (β + 1)) :
    IsStrongLimit (ℵ_ o) := by
  refine ⟨(aleph_pos o).ne', ?_⟩
  intro μ hμ
  obtain ⟨β, hβo, hμβ⟩ : ∃ β < o, μ ≤ ℵ_ β := by
    by_cases hμinf : ℵ₀ ≤ μ
    · obtain ⟨β, rfl⟩ := mem_range_aleph_iff.mpr hμinf
      exact ⟨β, aleph_lt_aleph.mp hμ, le_rfl⟩
    · exact ⟨0, ho.pos, (not_le.mp hμinf).le.trans (by simp)⟩
  have hpow : (2 : Cardinal.{0}) ^ μ ≤ ℵ_ (β + 1) :=
    (power_le_power_left (by norm_num) hμβ).trans_eq (hGCH β hβo)
  exact hpow.trans_lt (aleph_lt_aleph.mpr (ho.succ_lt hβo))

theorem omega_lt_kappaIndex : (ω : Ordinal.{0}) < kappaIndex := by
  have h1 : (ω : Ordinal.{0}) <
      (ℵ_ ((ω : Ordinal.{0}) + 1) : Cardinal.{0}).ord := by
    by_contra hlt
    rw [not_lt] at hlt
    have hcard : ℵ_ (ω + 1) ≤ ℵ₀ := by
      have h := card_le_card hlt
      rwa [card_ord, card_omega0] at h
    exact absurd hcard (not_le_of_gt (aleph0_lt_aleph.mpr (by positivity)))
  exact h1.trans_le le_add_self

/-- **The lift from GCH below `kappaIndex` (conditional
reduction, sharp hypothesis).**  Assuming only
`∀ β < kappaIndex, 2 ^ ℵ_ β = ℵ_ (β + 1)` — GCH at indices
below `kappaIndex = (ℵ_ (ω + 1)).ord + (ℵ_ (ω + 1)).ord`, with
no hypothesis at or above `kappaIndex` — there is a colouring
`c` on `kappa.ord.ToType` with no positive monochromatic
triangle, every zero-homogeneous set of cardinality `< kappa`,
and colour-`1` chromatic number exactly `kappa` (palette
sense).  The instance at `β = ω < kappaIndex` discharges the
1168 input via `not_cardinalCountableColorRamsey_of_local`;
the instances at `β < kappaIndex` give strong-limitness of
`kappa`.  This strictly weakens `blockLift_of_GCH`.  Still a
conditional reduction, NOT an unconditional solve of 1168 or
1218, and not submission-ready. -/
theorem blockLift_of_GCH_below_kappa
    (hGCH : ∀ β < kappaIndex,
      (2 : Cardinal.{0}) ^ ℵ_ β = ℵ_ (β + 1)) :
    ∃ c : Sym2 kappa.ord.ToType → ℕ,
      (∀ (n : ℕ) (x y z : kappa.ord.ToType), x ≠ y → x ≠ z → y ≠ z →
        ¬ (c s(x, y) = n + 1 ∧ c s(x, z) = n + 1 ∧ c s(y, z) = n + 1)) ∧
      (∀ Z : Set kappa.ord.ToType,
        (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → c s(x, y) = 0) → #Z < kappa) ∧
      ChromaticExactlyOn c kappa := by
  obtain ⟨e, he_tri, he_zero⟩ := exists_colouring_of_not_ramsey
    (not_cardinalCountableColorRamsey_of_local
      (hGCH ω omega_lt_kappaIndex))
  exact blockLift_instantiated
    (isStrongLimit_aleph_of_GCH_below isSuccLimit_kappaIndex hGCH)
    nu_lt_kappa aleph0_le_nu nu_cofinal mk_index_le_kappa he_tri
    (fun T hT => by rw [cof_ord_kappa]; exact he_zero T hT)

#print axioms mk_Req_le_of_local
#print axioms not_cardinalCountableColorRamsey_of_local
#print axioms isStrongLimit_aleph_of_GCH_below
#print axioms blockLift_of_GCH_below_kappa

#print axioms exists_colouring_of_not_ramsey
#print axioms cof_ord_kappa
#print axioms isStrongLimit_kappa_of_GCH
#print axioms nu_cofinal
#print axioms blockLift_of_GCH_and_1168
#print axioms blockLift_of_GCH

end Erdos1218.Research
