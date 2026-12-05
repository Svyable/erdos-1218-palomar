module

public import Erdos1218.Defs

/-!
# Local reductions for research-route obstructions

The classical positive pair-partition input is explicit. These lemmas
are separate from the registry Challenge and Solution, and do not
assert a solution to the corrected Erdős 1218 problem.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

variable {V C : Type} [LinearOrder V]

/-- Lower-link labels: if equal labels imply a zero triple, a large
homogeneous set for the pair map is a zero-homogeneous triple family. -/
theorem zero_triples_of_link_labels {κ : Cardinal.{0}}
    (d : V → V → V → ℕ) (p : V → V → C)
    (hPair : ∀ q : V → V → C, ∃ H : Set V, ∃ a : C, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → q x y = a)
    (hzero : ∀ x y z : V, x < y → y < z → p z x = p z y → d z x y = 0) :
    ∃ H : Set V, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → d z x y = 0 := by
  obtain ⟨H,a,hH,hhom⟩ := hPair (fun x y => p y x)
  refine ⟨H,hH,?_⟩
  intro x hx y hy z hz hxy hyz
  exact hzero x y z hxy hyz
    ((hhom x hx z hz (hxy.trans hyz)).trans (hhom y hy z hz hyz).symm)

/-- Product labels combine proper vertex colourings of each positive
colour graph of a link. The required pair theorem is for the product
palette, not just one coordinate of the product. -/
theorem zero_triples_of_separate_link_labels {κ : Cardinal.{0}}
    (d : V → V → V → ℕ) (p : V → ℕ → V → C)
    (hPair : ∀ q : V → V → (ℕ → C), ∃ H : Set V, ∃ a : ℕ → C, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → q x y = a)
    (hproper : ∀ x y z : V, x < y → y < z → ∀ n : ℕ,
      n ≠ 0 → d z x y = n → p z n x ≠ p z n y) :
    ∃ H : Set V, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → d z x y = 0 := by
  apply zero_triples_of_link_labels d (fun z x n => p z n x) hPair
  intro x y z hxy hyz he
  by_contra hn
  exact hproper x y z hxy hyz (d z x y) hn rfl (congrFun he (d z x y))

/-- Even the zero mask alone may not factor through a homogeneous
pair profile if every target-sized family contains a zero triple.
The last hypothesis is supplied by classical triple Erdős–Rado when
positive four-sets are forbidden and the target cardinal is large. -/
theorem zero_triples_of_pair_mask {κ : Cardinal.{0}}
    (d : V → V → V → ℕ) (p : V → V → C) (F : C → C → C → Prop)
    (hPair : ∀ q : V → V → C, ∃ H : Set V, ∃ a : C, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → q x y = a)
    (hmask : ∀ x y z : V, x < y → y < z →
      (d z x y = 0 ↔ F (p x y) (p x z) (p y z)))
    (hSomeZero : ∀ H : Set V, #H = κ →
      ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧ d z x y = 0) :
    ∃ H : Set V, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → d z x y = 0 := by
  obtain ⟨H,a,hH,hhom⟩ := hPair p
  obtain ⟨u,hu,v,hv,w,hw,huv,hvw,hzero⟩ := hSomeZero H hH
  have hF := (hmask u v w huv hvw).mp hzero
  rw [hhom u hu v hv huv, hhom u hu w hw (huv.trans hvw),
    hhom v hv w hw hvw] at hF
  refine ⟨H,hH,?_⟩
  intro x hx y hy z hz hxy hyz
  apply (hmask x y z hxy hyz).mpr
  rw [hhom x hx y hy hxy, hhom x hx z hz (hxy.trans hyz),
    hhom y hy z hz hyz]
  exact hF

/-- Common zero-neighbours above every point of the root set. -/
def upperZeroNeighbours (c : V → V → ℕ) (W : Set V) : Set V :=
  {x | ∀ w ∈ W, w < x ∧ c w x = 0}

/-- A zero-star of cofinally large blocks has a full-sized common
zero-neighbourhood. No partition input or homogeneity of the blocks
is needed for this cardinal bookkeeping step. -/
theorem large_upperZeroNeighbours_of_blocks {I : Type} {κ : Cardinal.{0}}
    (c : V → V → ℕ) (W : Set V) (B : I → Set V) (J : Set I)
    (hcross : ∀ j ∈ J, ∀ w ∈ W, ∀ x ∈ B j, w < x ∧ c w x = 0)
    (hcofinal : ∀ ρ < κ, ∃ j ∈ J, ρ < #(B j)) :
    κ ≤ #(upperZeroNeighbours c W) := by
  by_contra! hsmall
  obtain ⟨j,hj,hlarge⟩ := hcofinal _ hsmall
  have hsub : B j ⊆ upperZeroNeighbours c W := by
    intro x hx w hw
    exact hcross j hj w hw x hx
  exact (not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub)) hlarge

#print axioms zero_triples_of_link_labels
#print axioms zero_triples_of_separate_link_labels
#print axioms zero_triples_of_pair_mask
#print axioms large_upperZeroNeighbours_of_blocks

end Erdos1218.Research
