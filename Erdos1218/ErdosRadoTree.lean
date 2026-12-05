module

public import Mathlib

/-!
# The Erdős–Rado predecessor tree

The classical tree proof of the positive pair partition theorem.
This module proves the structural predecessor lemmas and extraction
of a homogeneous set from a sufficiently large predecessor chain.
The remaining cardinal estimate on the number of short tree codes
is deliberately separated from these results.

Reference: Hajnal–Larson, Partition Relations (2010), §2,
https://doi.org/10.1007/978-1-4020-5764-9_3.
AI-assisted formalization; no third-party proof code copied.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

section ER

variable {A C : Type} [LinearOrder A] [WellFoundedLT A]

/-- A predecessor of b is an earlier point a agreeing with b on all
colors from predecessors of a. The recursion is on the first point. -/
def erPred (c : A → A → C) (a : A) : A → Prop :=
  wellFounded_lt.fix (C := fun _ => A → Prop)
    (fun a rec b => a < b ∧ ∀ x (hx : x < a), rec x hx a → c x a = c x b) a

theorem erPred_iff (c : A → A → C) (a b : A) :
    erPred c a b ↔ a < b ∧ ∀ x (hx : x < a), erPred c x a → c x a = c x b := by
  conv_lhs =>
    unfold erPred
    rw [WellFounded.fix_eq]
  rfl

theorem erPred_lt {c : A → A → C} {a b : A} (h : erPred c a b) : a < b :=
  ((erPred_iff c a b).mp h).1

theorem erPred_color {c : A → A → C} {a b x : A}
    (hab : erPred c a b) (hxa : erPred c x a) : c x a = c x b :=
  ((erPred_iff c a b).mp hab).2 x (erPred_lt hxa) hxa

theorem erPred_trans {c : A → A → C} {a b z : A}
    (hab : erPred c a b) (hbz : erPred c b z) : erPred c a z := by
  have aux (a : A) : ∀ b z : A, erPred c a b → erPred c b z → erPred c a z := by
    induction a using (wellFounded_lt (α := A)).induction with
    | h a ih =>
      intro b z hab hbz
      refine (erPred_iff c a z).mpr ⟨(erPred_lt hab).trans (erPred_lt hbz),?_⟩
      intro x hx hxa
      have hxb : erPred c x b := ih x hx a b hxa hab
      exact (erPred_color hab hxa).trans (erPred_color hbz hxb)
  exact aux a b z hab hbz

/-- The predecessors of a vertex form a chain in the tree order. -/
theorem erPred_of_common {c : A → A → C} {a b z : A}
    (hab : a < b) (haz : erPred c a z) (hbz : erPred c b z) :
    erPred c a b := by
  have aux (a : A) : ∀ b z : A, a < b → erPred c a z → erPred c b z → erPred c a b := by
    induction a using (wellFounded_lt (α := A)).induction with
    | h a ih =>
      intro b z hab haz hbz
      refine (erPred_iff c a b).mpr ⟨hab,?_⟩
      intro x hx hxa
      have hxz := erPred_trans hxa haz
      have hxb : erPred c x b := ih x hx b z (hx.trans hab) hxz hbz
      exact (erPred_color haz hxa).trans (erPred_color hbz hxb).symm
  exact aux a b z hab haz hbz

def erPredecessors (c : A → A → C) (a : A) : Set A := {x | erPred c x a}

theorem erPredecessors_initial {c : A → A → C} {a b : A} (hab : erPred c a b) :
    erPredecessors c a = {x | x ∈ erPredecessors c b ∧ x < a} := by
  ext x
  constructor
  · intro hx
    exact ⟨erPred_trans hx hab,erPred_lt hx⟩
  · intro hx
    exact erPred_of_common hx.2 hx.1 hab

/-- Identical predecessor sets and identical color profiles force
identical vertices. This is the key injection in the tree-size bound. -/
theorem erPred_profile_injective {c : A → A → C} {a b : A}
    (hP : erPredecessors c a = erPredecessors c b)
    (hC : ∀ x ∈ erPredecessors c a, c x a = c x b) : a = b := by
  rcases lt_trichotomy a b with hlt | he | hgt
  · have hab : erPred c a b := (erPred_iff c a b).mpr ⟨hlt,fun x _ hx => hC x hx⟩
    have ha : a ∈ erPredecessors c b := hab
    rw [← hP] at ha
    exact (lt_irrefl _ (erPred_lt ha)).elim
  · exact he
  · have hba : erPred c b a := (erPred_iff c b a).mpr ⟨hgt,?_⟩
    · have hb : b ∈ erPredecessors c a := hba
      rw [hP] at hb
      exact (lt_irrefl _ (erPred_lt hb)).elim
    · intro x _ hx
      have hx' : x ∈ erPredecessors c b := hx
      rw [← hP] at hx'
      exact (hC x hx').symm

/-- End-homogeneity along the predecessors of one vertex. -/
theorem erPred_chain_color {c : A → A → C} {x y a : A}
    (hx : x ∈ erPredecessors c a) (hy : y ∈ erPredecessors c a) (hxy : x < y) :
    c x y = c x a :=
  erPred_color hy (erPred_of_common hxy hx hy)

/-- A long predecessor chain yields an actual homogeneous set when
the palette is smaller than the cofinality of the target cardinal. -/
theorem homogeneous_of_large_predecessors (c : A → A → C) (a : A)
    {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hC : #C < κ.ord.cof)
    (hlarge : κ ≤ #(erPredecessors c a)) :
    ∃ H : Set A, ∃ v : C, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = v := by
  classical
  obtain ⟨S,hsub,hS⟩ := Cardinal.le_mk_iff_exists_subset.mp hlarge
  let f : S → C := fun x => c x.val a
  obtain ⟨v,hv⟩ := infinite_pigeonhole_card f κ hS.ge hκ hC
  let H : Set A := Subtype.val '' (f ⁻¹' {v})
  have hHS : H ⊆ S := by
    rintro x ⟨y,hy,rfl⟩
    exact y.property
  have hlow : κ ≤ #H := by
    rw [show H = Subtype.val '' (f ⁻¹' {v}) from rfl,
      Cardinal.mk_image_eq Subtype.val_injective]
    exact hv
  have hcard : #H = κ := le_antisymm ((Cardinal.mk_le_mk_of_subset hHS).trans_eq hS) hlow
  refine ⟨H,v,hcard,?_⟩
  intro x hx y hy hxy
  have h1 := erPred_chain_color (hsub (hHS hx)) (hsub (hHS hy)) hxy
  obtain ⟨u,hu,rfl⟩ := hx
  exact h1.trans hu

end ER

#print axioms erPred_trans
#print axioms erPred_of_common
#print axioms erPredecessors_initial
#print axioms erPred_profile_injective
#print axioms homogeneous_of_large_predecessors

end Erdos1218.Research
