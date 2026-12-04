module

public import Mathlib

/-!
# Two-stage pair canonization on large blocks

This is a special case of the classical General Canonization Lemma, with
explicit cardinal profile bounds. It is useful in the least-difference
obstruction; it does not resolve Problem 1218.

References:
* Erdős–Hajnal–Rado, On certain polarized partitions (1970),
  https://www.renyi.hu/~p_erdos/1970-25.pdf#page=21
* Hajnal–Larson, Partition Relations, Handbook of Set Theory (2010), §7.

AI-assisted proof draft. No third-party proof code is copied.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

/-- A function on a set of regular cardinality into a smaller type is
constant on a subset of the original cardinality. -/
theorem large_constant_subset {V C : Type} {S : Set V} {ν : Cardinal.{0}}
    (hν : ν.IsRegular) (hS : #S = ν) (hC : #C < ν) (f : S → C) :
    ∃ T : Set V, ∃ v : C, T ⊆ S ∧ #T = ν ∧
      ∀ x : S, x.val ∈ T → f x = v := by
  classical
  obtain ⟨v, hv⟩ := infinite_pigeonhole_card f ν hS.ge hν.aleph0_le
    (by rw [hν.cof_ord]; exact hC)
  let T : Set V := Subtype.val '' (f ⁻¹' {v})
  have hsub : T ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  have hlow : ν ≤ #T := by
    rw [show T = Subtype.val '' (f ⁻¹' {v}) from rfl, mk_image_eq Subtype.val_injective]
    exact hv
  have hcard : #T = ν := le_antisymm ((mk_le_mk_of_subset hsub).trans_eq hS) hlow
  refine ⟨T, v, hsub, hcard, ?_⟩
  rintro x ⟨y, hy, he⟩
  have hxy : y = x := Subtype.ext he
  subst y
  exact hy

/-- The points belonging to a strictly earlier block. -/
def Earlier {I V : Type} [LinearOrder I] (A : I → Set V) (j : I) : Set V :=
  {x | ∃ i < j, x ∈ A i}

/-- Pair canonization by two applications of regular-cardinal pigeonhole.
The first thinning makes the color to a later block independent of the
later point. The second makes it independent of the earlier point.
Disjointness is not needed for this abstract statement. -/
theorem canonize_cross_blocks {I V C : Type} [LinearOrder I]
    (A : I → Set V) (ν : I → Cardinal.{0})
    (hA : ∀ i, #(A i) = ν i)
    (hreg : ∀ i, (ν i).IsRegular)
    (hprev : ∀ j, #((Earlier A j) → C) < ν j)
    (hfuture : ∀ i, #(I → C) < ν i)
    (c : V → V → C) :
    ∃ B : I → Set V, ∃ e : I → I → C,
      (∀ i, B i ⊆ A i ∧ #(B i) = ν i) ∧
      ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, c x y = e i j := by
  classical
  let profile (j : I) (y : A j) : Earlier A j → C := fun x => c x.val y.val
  have hfirst (j : I) := large_constant_subset (hreg j) (hA j) (hprev j) (profile j)
  choose B1 row hB1sub hB1card hrow using hfirst
  have hnonempty (j : I) : (B1 j).Nonempty := by
    by_contra hn
    have he : B1 j = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hcard := hB1card j
    have hz : #(∅ : Set V) = 0 := by simp
    rw [he, hz] at hcard
    exact (aleph0_pos.trans_le (hreg j).aleph0_le).ne' hcard.symm
  let rep (j : I) : V := (hnonempty j).choose
  have hrep (j : I) : rep j ∈ B1 j := (hnonempty j).choose_spec
  let profile2 (i : I) (x : B1 i) : I → C := fun j => c x.val (rep j)
  have hsecond (i : I) :=
    large_constant_subset (hreg i) (hB1card i) (hfuture i) (profile2 i)
  choose B2 row2 hB2sub hB2card hrow2 using hsecond
  refine ⟨B2, row2, fun i => ⟨(hB2sub i).trans (hB1sub i), hB2card i⟩, ?_⟩
  intro i j hij x hx y hy
  have hxB1 := hB2sub i hx
  have hyB1 := hB2sub j hy
  have hxA := hB1sub i hxB1
  have hyA := hB1sub j hyB1
  let xp : Earlier A j := ⟨x, i, hij, hxA⟩
  have h1 : c x y = row j xp :=
    congrFun (hrow j ⟨y, hyA⟩ hyB1) xp
  have h2 : c x (rep j) = row j xp :=
    congrFun (hrow j ⟨rep j, hB1sub j (hrep j)⟩ (hrep j)) xp
  have h3 : c x (rep j) = row2 i j :=
    congrFun (hrow2 i ⟨x, hxB1⟩ hx) j
  exact h1.trans (h2.symm.trans h3)

#print axioms large_constant_subset
#print axioms canonize_cross_blocks

end Erdos1218.Research
