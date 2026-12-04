module

public import Mathlib
public import Erdos1218.DeltaObstruction

/-!
# First differences of binary sequences

The actual lexicographic first-difference identities, and the root-split
argument bounding homogeneous sets. These are used for the small-cofinality
construction; they do not settle the large-cofinality case of 1218.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

section Binary

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]

/-- An increasing lexicographic pair has a first difference with bits 0,1. -/
theorem lexWitness {x y : Lex (A → Bool)} (h : x < y) :
    ∃ a : A, (∀ j < a, ofLex x j = ofLex y j) ∧
      ofLex x a = false ∧ ofLex y a = true := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha, Bool.lt_iff.mp hb⟩

noncomputable def firstDiff (x y : Lex (A → Bool)) : A := by
  classical
  exact if h : x < y then (lexWitness h).choose else Classical.choice inferInstance

theorem firstDiff_spec {x y : Lex (A → Bool)} (h : x < y) :
    (∀ j < firstDiff x y, ofLex x j = ofLex y j) ∧
      ofLex x (firstDiff x y) = false ∧ ofLex y (firstDiff x y) = true := by
  classical
  unfold firstDiff
  rw [dif_pos h]
  exact (lexWitness h).choose_spec

theorem firstDiff_eq {x y : Lex (A → Bool)} (h : x < y) {a : A}
    (ha : ∀ j < a, ofLex x j = ofLex y j)
    (hx : ofLex x a = false) (hy : ofLex y a = true) :
    firstDiff x y = a := by
  obtain ⟨hb, hbx, hby⟩ := firstDiff_spec h
  rcases lt_trichotomy (firstDiff x y) a with hlt | he | hgt
  · have hh := ha _ hlt
    rw [hbx, hby] at hh
    contradiction
  · exact he
  · have hh := hb _ hgt
    rw [hx, hy] at hh
    contradiction

theorem lex_lt_of_bits {x y : Lex (A → Bool)} {a : A}
    (ha : ∀ j < a, ofLex x j = ofLex y j)
    (hx : ofLex x a = false) (hy : ofLex y a = true) : x < y :=
  ⟨a, ha, Bool.lt_iff.mpr ⟨hx, hy⟩⟩

theorem adjacent_firstDiff_ne {x y z : Lex (A → Bool)} (hxy : x < y) (hyz : y < z) :
    firstDiff x y ≠ firstDiff y z := by
  intro he
  have h1 := (firstDiff_spec hxy).2.2
  have h2 := (firstDiff_spec hyz).2.1
  rw [he, h2] at h1
  contradiction

theorem firstDiff_min {x y z : Lex (A → Bool)} (hxy : x < y) (hyz : y < z) :
    firstDiff x z = min (firstDiff x y) (firstDiff y z) := by
  obtain ⟨hxy', hx, hy⟩ := firstDiff_spec hxy
  obtain ⟨hyz', hy', hz⟩ := firstDiff_spec hyz
  rcases lt_or_gt_of_ne (adjacent_firstDiff_ne hxy hyz) with hlt | hgt
  · rw [min_eq_left hlt.le]
    exact firstDiff_eq (hxy.trans hyz) (fun j hj => (hxy' j hj).trans (hyz' j (hj.trans hlt)))
      hx ((hyz' _ hlt).symm.trans hy)
  · rw [min_eq_right hgt.le]
    exact firstDiff_eq (hxy.trans hyz) (fun j hj => (hxy' j (hj.trans hgt)).trans (hyz' j hj))
      ((hxy' _ hgt).trans hy') hz

/-- The direction-tagged triple coloring on actual binary sequences. -/
noncomputable def deltaTriple (d : A → A → ℕ) (x y z : Lex (A → Bool)) :
    Option (ℕ × Bool) := taggedColour d (firstDiff x y) (firstDiff y z)

theorem deltaTriple_no_positive_quadruple (d : A → A → ℕ)
    (hTriangle : ∀ a b c n, a ≠ b → a ≠ c → b ≠ c → n ≠ 0 →
      d a b = n → d a c = n → d b c = n → False)
    {w x y z : Lex (A → Bool)} (hwx : w < x) (hxy : x < y) (hyz : y < z)
    {n : ℕ} (hn : n ≠ 0) {s : Bool}
    (h012 : deltaTriple d w x y = some (n, s))
    (h123 : deltaTriple d x y z = some (n, s))
    (h023 : deltaTriple d w y z = some (n, s))
    (h013 : deltaTriple d w x z = some (n, s)) : False := by
  unfold deltaTriple at h012 h123 h023 h013
  rw [firstDiff_min hwx hxy] at h023
  rw [firstDiff_min hxy hyz] at h013
  exact no_tagged_positive_quadruple d hTriangle (adjacent_firstDiff_ne hwx hxy)
    (adjacent_firstDiff_ne hxy hyz) hn h012 h123 h023 h013

/-- A set with at least two points and constant zero block-color on triples
has all its first differences in the block of its earliest split. -/
theorem common_firstDiff_block {I : Type} (p : A → I) (H : Set (Lex (A → Bool)))
    (hn : ∃ x ∈ H, ∃ y ∈ H, x < y)
    (hzero : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
      p (firstDiff x y) = p (firstDiff y z)) :
    ∃ i : I, ∀ x ∈ H, ∀ y ∈ H, x < y → p (firstDiff x y) = i := by
  classical
  let D : Set A := {a | ∃ x ∈ H, ∃ y ∈ H, x < y ∧ firstDiff x y = a}
  have hD : D.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    exact ⟨firstDiff x y, x, hx, y, hy, hxy, rfl⟩
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min D hD
  obtain ⟨u, hu, v, hv, huv, hδ⟩ := ha
  have hle (x : Lex (A → Bool)) (hx : x ∈ H) (y : Lex (A → Bool))
      (hy : y ∈ H) (hxy : x < y) : a ≤ firstDiff x y :=
    le_of_not_gt (hmin _ ⟨x, hx, y, hy, hxy, rfl⟩)
  obtain ⟨hbefore, huf, hvt⟩ := firstDiff_spec huv
  rw [hδ] at hbefore huf hvt
  have hagree (x : Lex (A → Bool)) (hx : x ∈ H) (j : A) (hj : j < a) :
      ofLex x j = ofLex u j := by
    rcases lt_trichotomy x u with hlt | rfl | hgt
    · exact (firstDiff_spec hlt).1 j (hj.trans_le (hle x hx u hu hlt))
    · rfl
    · exact ((firstDiff_spec hgt).1 j (hj.trans_le (hle u hu x hx hgt))).symm
  refine ⟨p a, ?_⟩
  intro x hx y hy hxy
  rcases (hle x hx y hy hxy).eq_or_lt with he | hlt
  · rw [← he]
  · have hb := (firstDiff_spec hxy).1 a hlt
    cases hxa : ofLex x a
    · have hya : ofLex y a = false := hb.symm.trans hxa
      have hpre : ∀ j < a, ofLex y j = ofLex v j :=
        fun j hj => (hagree y hy j hj).trans (hbefore j hj)
      have hyv : y < v := lex_lt_of_bits hpre hya hvt
      have hdyv := firstDiff_eq hyv hpre hya hvt
      simpa only [hdyv] using hzero x hx y hy v hv hxy hyv
    · have hpre : ∀ j < a, ofLex u j = ofLex x j :=
        fun j hj => (hagree x hx j hj).symm
      have hux : u < x := lex_lt_of_bits hpre huf hxa
      have hdux := firstDiff_eq hux hpre huf hxa
      simpa only [hdux] using (hzero u hu x hx y hy hux hxy).symm

/-- Restriction to the common first-difference block injects the set into
a binary function space on that block. -/
theorem common_block_card_bound {I : Type} (p : A → I) (H : Set (Lex (A → Bool)))
    (hn : ∃ x ∈ H, ∃ y ∈ H, x < y)
    (hzero : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
      p (firstDiff x y) = p (firstDiff y z)) :
    ∃ i : I, #H ≤ (2 : Cardinal.{0}) ^ #({a : A | p a = i} : Set A) := by
  obtain ⟨i, hi⟩ := common_firstDiff_block p H hn hzero
  let f : H → ({a : A | p a = i} : Set A) → Bool := fun x a => ofLex x.val a.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with hlt | hh | hgt
    · have hm := hi x.val x.property y.val y.property hlt
      have h := congrFun he ⟨firstDiff x.val y.val, hm⟩
      change ofLex x.val (firstDiff x.val y.val) =
        ofLex y.val (firstDiff x.val y.val) at h
      rw [(firstDiff_spec hlt).2.1, (firstDiff_spec hlt).2.2] at h
      contradiction
    · exact hh
    · have hm := hi y.val y.property x.val x.property hgt
      have h := congrFun he ⟨firstDiff y.val x.val, hm⟩
      change ofLex x.val (firstDiff y.val x.val) =
        ofLex y.val (firstDiff y.val x.val) at h
      rw [(firstDiff_spec hgt).2.2, (firstDiff_spec hgt).2.1] at h
      contradiction
  refine ⟨i, (Cardinal.mk_le_of_injective hf).trans_eq ?_⟩
  simp [Cardinal.mk_arrow]

end Binary

#print axioms firstDiff_min
#print axioms deltaTriple_no_positive_quadruple
#print axioms common_firstDiff_block
#print axioms common_block_card_bound

end Erdos1218.Research
