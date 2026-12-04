module

public import Erdos1218.PrefixReduction
public import Erdos1218.PairCanonization

/-!
# End-vertex pair rules and vertical-color bounds

An alternative to first-difference stepping-up: each highest vertex
chooses a pair coloring on its predecessors. Positive monochromatic
quadruples are automatically excluded by positive triangle avoidance
at that vertex. The hard requirement is finding a positive pair in some
predecessor section of every full-sized set.

A simple sufficient condition using unbounded vertical color images
is itself obstructed by classical cross-block canonization.
The abstract cardinal lemma below explicitly assumes the within-block
positive partition input. No new assumptions are registered as axioms.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

section EndPair

variable {V : Type} [LinearOrder V]

/-- Interpret the pair rule associated with the last vertex as a triple
color, with zero distinguished and no direction tag needed. -/
def endPairRule (d : V → V → V → ℕ) (x y z : V) : Option (ℕ × Bool) :=
  if d z x y = 0 then none else some (d z x y, false)

theorem endPairRule_none (d : V → V → V → ℕ) (x y z : V) :
    endPairRule d x y z = none ↔ d z x y = 0 := by
  by_cases h : d z x y = 0 <;> simp [endPairRule,h]

theorem endPairRule_some {d : V → V → V → ℕ} {x y z : V} {n : ℕ} {b : Bool}
    (h : endPairRule d x y z = some (n,b)) :
    d z x y = n ∧ n ≠ 0 := by
  by_cases hz : d z x y = 0
  · simp [endPairRule,hz] at h
  · have he : d z x y = n := by
      have hh := congrArg (fun c : Option (ℕ × Bool) => c.map Prod.fst) h
      simpa [endPairRule,hz] using hh
    exact ⟨he, fun hn => hz (he.trans hn)⟩

/-- End-vertex pair rules are sufficient for the exact negative triple
relation. This criterion does not use a binary tree or a coordinate order. -/
theorem negative_triples_of_end_pair_rule {μ κ : Cardinal.{0}} (hV : #V = μ)
    (d : V → V → V → ℕ)
    (hTriangle : ∀ w x y z : V, w < x → x < y → y < z →
      ∀ n : ℕ, n ≠ 0 → d z w x = n → d z w y = n → d z x y = n → False)
    (hlarge : ∀ H : Set V, #H = κ →
      ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧ d z x y ≠ 0) :
    ¬ cardinalPartitionRel μ 3 ω (targets κ 4) := by
  apply negative_triples_of_ordered_rule hV (endPairRule d)
  · intro H hH
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hn⟩ := hlarge H hH
    exact ⟨x,hx,y,hy,z,hz,hxy,hyz,fun h => hn ((endPairRule_none d x y z).mp h)⟩
  · intro w x y z hwx hxy hyz n b _h1 h2 h3 h4
    have hd2 := endPairRule_some h2
    have hd3 := endPairRule_some h3
    have hd4 := endPairRule_some h4
    exact hTriangle w x y z hwx hxy hyz n hd2.2 hd4.1 hd3.1 hd2.1

end EndPair

section Vertical

variable {I V C : Type} [LinearOrder I] [LinearOrder V]

/-- Colors of earlier elements as seen by one vertex. -/
def verticalColours (p : V → V → C) (H : Set V) (z : V) : Set C :=
  p z '' {x | x ∈ H ∧ x < z}

theorem verticalColours_mono (p : V → V → C) {H H' : Set V}
    (h : H ⊆ H') (z : V) : verticalColours p H z ⊆ verticalColours p H' z := by
  rintro c ⟨x,hx,rfl⟩
  exact ⟨x,⟨h hx.1,hx.2⟩,rfl⟩

/-- For canonized ordered blocks, each vertex sees at most one color
from each earlier block and one color from its own block. -/
theorem verticalColours_bound (B : I → Set V) (p : V → V → C)
    (e : I → I → C) (q : I → C)
    (hOrder : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x < y)
    (hCross : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, p y x = e i j)
    (hInside : ∀ j, ∀ x ∈ B j, ∀ y ∈ B j, x < y → p y x = q j)
    {j : I} {z : V} (hz : z ∈ B j) :
    #(verticalColours p (⋃ i, B i) z) ≤ #(Iio j : Set I) + 1 := by
  let f : ↥(Iio j : Set I) → C := fun i => e i.val j
  have hsub : verticalColours p (⋃ i, B i) z ⊆ insert (q j) (Set.range f) := by
    rintro c ⟨x,⟨hx,hxz⟩,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rcases lt_trichotomy i j with hij | he | hji
    · apply Set.mem_insert_of_mem
      exact ⟨⟨i,hij⟩,(hCross i j hij x hi z hz).symm⟩
    · subst i
      rw [hInside j x hi z hz hxz]
      exact Set.mem_insert _ _
    · exact ((hOrder j i hji z hz x hi).not_gt hxz).elim
  calc
    #(verticalColours p (⋃ i, B i) z) ≤ #(insert (q j) (Set.range f) : Set C) :=
      Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(Set.range f) + 1 := Cardinal.mk_insert_le
    _ ≤ #(Iio j : Set I) + 1 := add_le_add_right Cardinal.mk_range_le 1

/-- Abstract obstruction to unbounded vertical images. The only partition
input is `hThin`: within any full-sized block, extract a homogeneous
subset of the requested size. Cross-block thinning is proved internally.
Cofinal sizes then yield a set of cardinality κ with small vertical
color images at every one of its vertices. -/
theorem small_vertical_images_of_blocks {κ θ : Cardinal.{0}}
    (A : I → Set V) (ν μ : I → Cardinal.{0}) (p : V → V → C)
    (hA : ∀ i, #(A i) = ν i)
    (hreg : ∀ i, (ν i).IsRegular)
    (hprev : ∀ j, #((Earlier A j) → C) < ν j)
    (hfuture : ∀ i, #(I → C) < ν i)
    (hOrder : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (hThin : ∀ i (S : Set V), S ⊆ A i → #S = ν i →
      ∃ T : Set V, ∃ q : C, T ⊆ S ∧ #T = μ i ∧
        ∀ x ∈ T, ∀ y ∈ T, x < y → p y x = q)
    (hsize : ∀ ρ < κ, ∃ i, ρ < μ i)
    (hearlier : ∀ j, #(Iio j : Set I) + 1 < θ) :
    ∃ H : Set V, #H = κ ∧ ∀ z ∈ H, #(verticalColours p H z) < θ := by
  classical
  obtain ⟨B,e,hB,hCross⟩ :=
    canonize_cross_blocks A ν hA hreg hprev hfuture (fun x y => p y x)
  have hthin (i : I) := hThin i (B i) (hB i).1 (hB i).2
  choose T q hTsub hTcard hInside using hthin
  let K : Set V := ⋃ i, T i
  have hK : κ ≤ #K := by
    by_contra! hlt
    obtain ⟨i,hi⟩ := hsize _ hlt
    have hsub : T i ⊆ K := fun x hx => Set.mem_iUnion.mpr ⟨i,hx⟩
    have hle := Cardinal.mk_le_mk_of_subset hsub
    rw [hTcard i] at hle
    exact (not_lt_of_ge hle) hi
  obtain ⟨H,hHsub,hH⟩ := Cardinal.le_mk_iff_exists_subset.mp hK
  have hTO : ∀ i j, i < j → ∀ x ∈ T i, ∀ y ∈ T j, x < y := by
    intro i j hij x hx y hy
    exact hOrder i j hij x ((hB i).1 (hTsub i hx)) y ((hB j).1 (hTsub j hy))
  have hTC : ∀ i j, i < j → ∀ x ∈ T i, ∀ y ∈ T j, p y x = e i j := by
    intro i j hij x hx y hy
    exact hCross i j hij x (hTsub i hx) y (hTsub j hy)
  refine ⟨H,hH,?_⟩
  intro z hz
  obtain ⟨j,hzj⟩ := Set.mem_iUnion.mp (hHsub hz)
  have hb := verticalColours_bound T p e q hTO hTC hInside hzj
  exact ((Cardinal.mk_le_mk_of_subset (verticalColours_mono p hHsub z)).trans hb).trans_lt
    (hearlier j)

end Vertical

#print axioms negative_triples_of_end_pair_rule
#print axioms verticalColours_bound
#print axioms small_vertical_images_of_blocks

end Erdos1218.Research
