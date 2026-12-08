module

public import Erdos1218.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The full-range upper-rank reduction

Separate the combinatorial rank-map obligation from the pair target.
The rank map is a hypothesis, not an established construction on κ⁺.
AI-assisted proof development; no priority claim.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

variable {V C : Type} [LinearOrder V]

/-- The image of a row on the strict upper section of H. -/
def upperRankImage (p : V → V → C) (H : Set V) (x : V) : Set C :=
  p x '' {y | y ∈ H ∧ x < y}

/-- The exact full-cardinality sufficient condition, with the pivot
required to belong to the tested family. -/
def FullUpperRank (p : V → V → C) (κ : Cardinal.{0}) : Prop :=
  ∀ H : Set V, #H = κ → ∃ x ∈ H, #(upperRankImage p H x) = κ

/-- A single full-sized test family with row-specific small palettes
rules out the full-rank condition. The palettes may vary with x. -/
theorem not_fullUpperRank_of_small_rows {κ : Cardinal.{0}}
    (p : V → V → C) (H : Set V) (hH : #H = κ)
    (hsmall : ∀ x ∈ H, ∃ S : Set C, #S < κ ∧
      ∀ y ∈ H, x < y → p x y ∈ S) :
    ¬ FullUpperRank p κ := by
  intro h
  obtain ⟨x,hx,hcard⟩ := h H hH
  obtain ⟨S,hS,hsub⟩ := hsmall x hx
  have hinc : upperRankImage p H x ⊆ S := by
    rintro c ⟨y,hy,rfl⟩
    exact hsub y hy.1 hy.2
  have hle := Cardinal.mk_le_mk_of_subset hinc
  rw [hcard] at hle
  exact (not_lt_of_ge hle) hS

/-- An ordered triple rule using two labels from the least vertex. -/
def upperRankRule (p : V → V → C) (c : C → C → ℕ) (x y z : V) : ℕ :=
  c (p x y) (p x z)

/-- A full-rank map into a negative pair target hits every large family
with a positive triple. The image witnesses are transported explicitly. -/
theorem upperRankRule_hits {κ : Cardinal.{0}}
    (p : V → V → C) (c : C → C → ℕ)
    (hsym : ∀ a b, c a b = c b a)
    (hRank : FullUpperRank p κ)
    (hPair : ∀ S : Set C, #S = κ →
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ c a b ≠ 0)
    (H : Set V) (hH : #H = κ) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧
      upperRankRule p c x y z ≠ 0 := by
  obtain ⟨x,hx,hr⟩ := hRank H hH
  obtain ⟨a,ha,b,hb,hab,hpos⟩ := hPair (upperRankImage p H x) hr
  obtain ⟨y,hy,rfl⟩ := ha
  obtain ⟨z,hz,rfl⟩ := hb
  have hne : y ≠ z := fun he => hab (congrArg (p x) he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x,hx,y,hy.1,z,hz.1,hy.2,hlt,hpos⟩
  · refine ⟨x,hx,z,hz.1,y,hy.1,hz.2,hgt,?_⟩
    unfold upperRankRule
    rw [hsym]
    exact hpos

/-- Triangle avoidance at the pair target prevents a positive
monochromatic quadruple, already using the three faces at its minimum.
The diagonal-zero convention is subsumed by the stated triangle law. -/
theorem upperRankRule_no_four (p : V → V → C) (c : C → C → ℕ)
    (hTri : ∀ a b e : C, ∀ n : ℕ, n ≠ 0 →
      c a b = n → c a e = n → c b e = n → False)
    {w x y z : V} {n : ℕ} (hn : n ≠ 0)
    (h1 : upperRankRule p c w x y = n)
    (h2 : upperRankRule p c w x z = n)
    (h3 : upperRankRule p c w y z = n) : False :=
  hTri (p w x) (p w y) (p w z) n hn h1 h2 h3

/-- Cross-group compression: every row is constant on each other
group, and each individual group is small. The number of groups
is also small. This obstructs full row rank even when the global
profile space and the nominal target palette are huge. -/
theorem not_fullUpperRank_of_group_profiles {I : Type} {κ : Cardinal.{0}}
    (p : V → V → C) (H : Set V) (hH : #H = κ) (hκ : ℵ₀ ≤ κ)
    (g : V → I) (hI : #I < κ)
    (hgroup : ∀ i : I, #({y | y ∈ H ∧ g y = i} : Set V) < κ)
    (q : V → I → C)
    (hcross : ∀ x ∈ H, ∀ y ∈ H, g x ≠ g y → p x y = q x (g y)) :
    ¬ FullUpperRank p κ := by
  apply not_fullUpperRank_of_small_rows p H hH
  intro x hx
  let B : Set V := {y | y ∈ H ∧ g y = g x}
  let S : Set C := (p x '' B) ∪ Set.range (q x)
  have hB : #(p x '' B) < κ := Cardinal.mk_image_le.trans_lt (hgroup (g x))
  have hQ : #(Set.range (q x)) < κ := Cardinal.mk_range_le.trans_lt hI
  refine ⟨S, (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt hκ hB hQ), ?_⟩
  intro y hy _
  by_cases he : g y = g x
  · exact Or.inl ⟨y, ⟨hy,he⟩, rfl⟩
  · exact Or.inr ⟨g y, (hcross x hx y hy (Ne.symm he)).symm⟩

/-- The weaker target-specific condition asks for a positive edge
in a row image, not a full-sized image. It is sufficient without
any cardinal arithmetic or FullUpperRank hypothesis. -/
theorem upperRankRule_hits_of_row_edge {κ : Cardinal.{0}}
    (p : V → V → C) (c : C → C → ℕ)
    (hsym : ∀ a b, c a b = c b a)
    (hrow : ∀ H : Set V, #H = κ → ∃ x ∈ H,
      ∃ a ∈ upperRankImage p H x, ∃ b ∈ upperRankImage p H x,
        a ≠ b ∧ c a b ≠ 0)
    (H : Set V) (hH : #H = κ) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧
      upperRankRule p c x y z ≠ 0 := by
  obtain ⟨x,hx,a,ha,b,hb,hab,hpos⟩ := hrow H hH
  obtain ⟨y,hy,rfl⟩ := ha
  obtain ⟨z,hz,rfl⟩ := hb
  have hne : y ≠ z := fun he => hab (congrArg (p x) he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨x,hx,y,hy.1,z,hz.1,hy.2,hlt,hpos⟩
  · refine ⟨x,hx,z,hz.1,y,hy.1,hz.2,hgt,?_⟩
    unfold upperRankRule
    rw [hsym]
    exact hpos

#print axioms not_fullUpperRank_of_group_profiles
#print axioms upperRankRule_hits_of_row_edge
#print axioms not_fullUpperRank_of_small_rows
#print axioms upperRankRule_hits
#print axioms upperRankRule_no_four

end Erdos1218.Research
