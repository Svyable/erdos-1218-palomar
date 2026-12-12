module

public import Erdos1218.TwoEnded
-- Narrow import (was `public import Mathlib`, which made doc-gen4
-- document all of Mathlib and timed out the docs CI job).
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.RCases

/-!
# Block-choice gluing

One need not stabilize the individual injection labels. It suffices to
assemble compatible cofinality-block indices, provided the column fibres
are small and the realizing columns are few. The classical compactness
argument producing compatible indices from finite row lists is recorded
separately in the research note. No existence claim for the needed local
finite-list condition is made here.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

variable {V I : Type} [LinearOrder V]

/-- A compatible block assignment is zero-homogeneous: unlike exact
column-label gluing, no injectivity is assumed or concluded. -/
theorem zero_range_of_pairwise_block_choices
    (q : V → V → I) (e : I → I → ℕ) (H : Set V) (X : Set V)
    (hXH : X ⊆ H) (J : Set V) (hJH : J ⊆ H)
    (hsym : ∀ a b, e a b = e b a)
    (hLower : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
      e (q x z) (q y z) = 0)
    (f : X → I)
    (hRealize : ∀ x y : X, ∃ z ∈ J, x.val < z ∧ y.val < z ∧
      q x.val z = f x ∧ q y.val z = f y) :
    ∀ a ∈ Set.range f, ∀ b ∈ Set.range f, a ≠ b → e a b = 0 := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
  obtain ⟨z,hz,hxz,hyz,hx,hy⟩ := hRealize x y
  have hxy : x.val ≠ y.val := fun he => hne (congrArg f (Subtype.ext he))
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h := hLower x.val (hXH x.property) y.val (hXH y.property)
      z (hJH hz) hlt hyz
    rwa [hx,hy] at h
  · have h := hLower y.val (hXH y.property) x.val (hXH x.property)
      z (hJH hz) hgt hxz
    rw [hy,hx] at h
    exact (hsym (f x) (f y)).trans h

/-- A selected block index that occurs in some column of J has a
fibre bounded by |J| times the common capacity of that block.
The proof embeds the fibre in a product of realizing columns and slots. -/
theorem block_choice_fibre_bound {κ : Cardinal.{0}}
    (q : V → V → I) (X J : Set V) (f : X → I) (i : I) (μ : Cardinal.{0})
    (hcap : ∀ z ∈ J, #({x : V | x < z ∧ q x z = i} : Set V) ≤ μ)
    (hoccurs : ∀ x : X, ∃ z ∈ J, x.val < z ∧ q x.val z = f x) :
    #(f ⁻¹' {i} : Set X) ≤ #J * μ := by
  classical
  let T := μ.ord.ToType
  let F := (f ⁻¹' {i} : Set X)
  have hr (x : F) : ∃ z : J, x.val.val < z.val ∧ q x.val.val z.val = i := by
    obtain ⟨z,hz,hlt,he⟩ := hoccurs x.val
    exact ⟨⟨z,hz⟩,hlt,he.trans (show f x.val = i from x.property)⟩
  let D (z : J) := {x : V // x < z.val ∧ q x z.val = i}
  have hD (z : J) : #(D z) ≤ #T := by
    rw [Cardinal.mk_ord_toType]
    exact hcap z.val z.property
  let a (z : J) : D z ↪ T := ((Cardinal.le_def _ _).mp (hD z)).some
  let k (x : F) : Σ z : J, D z :=
    ⟨(hr x).choose,⟨x.val.val,(hr x).choose_spec⟩⟩
  have hk : Function.Injective k := by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun v : Σ z : J, D z => v.2.val) he))
  let g (v : Σ z : J, D z) : J × T := (v.1,a v.1 v.2)
  have hg' : Function.Injective g := by
    rintro ⟨z,x⟩ ⟨w,y⟩ he
    have hz : z = w := congrArg Prod.fst he
    subst w
    have hxy : x = y := (a z).injective (congrArg Prod.snd he)
    subst y
    rfl
  have hg := hg'.comp hk
  have h := Cardinal.mk_le_of_injective hg
  calc #(f ⁻¹' {i} : Set X) ≤ #(J × T) := h
    _ = #J * #T := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
    _ = #J * μ := by rw [Cardinal.mk_ord_toType]

#print axioms zero_range_of_pairwise_block_choices
#print axioms block_choice_fibre_bound

end Erdos1218.Research
