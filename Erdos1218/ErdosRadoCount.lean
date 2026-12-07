module

public import Erdos1218.ErdosRadoTree

/-!
# Counting Erdős–Rado tree levels

A node's ordinal height and its predecessor color word determine it.
Counting short words gives the classical positive pair partition bound
at the successor of a strong-limit cardinal, with fewer colors than
the target's cofinality. This proof does not assume the partition theorem.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

section ERCount

variable {A C : Type} [LinearOrder A] [WellFoundedLT A]

noncomputable def erHeight (c : A → A → C) (a : A) : Ordinal.{0} :=
  typeLT (erPredecessors c a)

theorem erHeight_card (c : A → A → C) (a : A) :
    (erHeight c a).card = #(erPredecessors c a) := rfl

/-- The height of a predecessor is its index in the predecessor chain. -/
theorem erHeight_eq_typein {c : A → A → C} {a b : A} (hab : erPred c a b) :
    erHeight c a =
      typein (α := erPredecessors c b) (· < ·) ⟨a,hab⟩ := by
  let e : erPredecessors c a ≃o
      ↥(Iio (⟨a,hab⟩ : erPredecessors c b)) :=
    { toFun := fun x => ⟨⟨x.val,erPred_trans x.property hab⟩,erPred_lt x.property⟩
      invFun := fun y => ⟨y.val.val,erPred_of_common y.property y.val.property hab⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.trans (Ordinal.type_Iio_lt _)

theorem erHeight_lt {c : A → A → C} {a b : A} (hab : erPred c a b) :
    erHeight c a < erHeight c b := by
  rw [erHeight_eq_typein hab]
  exact typein_lt_type _ _

theorem erHeight_surj {c : A → A → C} {a : A} {o : Ordinal.{0}}
    (ho : o < erHeight c a) :
    ∃ x ∈ erPredecessors c a, erHeight c x = o := by
  obtain ⟨x,hx⟩ := typein_surj (α := erPredecessors c a) (· < ·) ho
  exact ⟨x.val,x.property,(erHeight_eq_typein x.property).trans hx⟩

theorem erHeight_pred_injective {c : A → A → C} {a x y : A}
    (hx : x ∈ erPredecessors c a) (hy : y ∈ erPredecessors c a)
    (he : erHeight c x = erHeight c y) : x = y := by
  rw [erHeight_eq_typein hx,erHeight_eq_typein hy] at he
  exact congrArg Subtype.val (typein_injective (· < ·) he)

/-- Equal indexed profiles imply equality of nodes, by induction on
their predecessors. This is the nontrivial part of the tree count. -/
theorem erNode_eq_of_indexed_profile (c : A → A → C) {a b : A}
    (hh : erHeight c a = erHeight c b)
    (hp : ∀ x ∈ erPredecessors c a, ∀ y ∈ erPredecessors c b,
      erHeight c x = erHeight c y → c x a = c y b) : a = b := by
  have aux (a : A) : ∀ (b : A), erHeight c a = erHeight c b →
      (∀ x ∈ erPredecessors c a, ∀ y ∈ erPredecessors c b,
        erHeight c x = erHeight c y → c x a = c y b) → a = b := by
    induction a using (wellFounded_lt (α := A)).induction with
    | h a ih =>
      intro b hh hp
      have hmatch (x : A) (hx : x ∈ erPredecessors c a)
          (y : A) (hy : y ∈ erPredecessors c b)
          (he : erHeight c x = erHeight c y) : x = y := by
        apply ih x (erPred_lt hx) y he
        intro u hu v hv huv
        have hua := erPred_trans hu hx
        have hvb := erPred_trans hv hy
        exact (erPred_color hx hu).trans
          ((hp u hua v hvb huv).trans (erPred_color hy hv).symm)
      have hP : erPredecessors c a = erPredecessors c b := by
        ext x
        constructor
        · intro hx
          have hlt := erHeight_lt hx
          rw [hh] at hlt
          obtain ⟨y,hy,he⟩ := erHeight_surj hlt
          rw [hmatch x hx y hy he.symm]
          exact hy
        · intro hx
          have hlt := erHeight_lt hx
          rw [← hh] at hlt
          obtain ⟨y,hy,he⟩ := erHeight_surj hlt
          rw [← hmatch y hy x hx he]
          exact hy
      apply erPred_profile_injective hP
      intro x hx
      have hy := hx
      rw [hP] at hy
      exact hp x hx x hy rfl
  exact aux a b hh hp

/-- The color word at a fixed level. Its domain is small even though
the type of all ordinals is in a higher universe. -/
noncomputable def erLevelCode (c : A → A → C) (h : Ordinal.{0})
    (a : {a : A // erHeight c a = h}) (i : h.ToType) : C :=
  let o := typein (α := h.ToType) (· < ·) i
  let ho : o < erHeight c a.val := a.property.symm ▸ typein_lt_self i
  c (erHeight_surj ho).choose a.val

theorem erLevelCode_eq (c : A → A → C) (h : Ordinal.{0})
    (a : {a : A // erHeight c a = h}) (i : h.ToType)
    (x : A) (hx : x ∈ erPredecessors c a.val)
    (he : erHeight c x = typein (α := h.ToType) (· < ·) i) :
    erLevelCode c h a i = c x a.val := by
  unfold erLevelCode
  dsimp only
  let ho : typein (α := h.ToType) (· < ·) i < erHeight c a.val :=
    a.property.symm ▸ typein_lt_self i
  have hp := (erHeight_surj ho).choose_spec
  have hxx : (erHeight_surj ho).choose = x :=
    erHeight_pred_injective hp.1 hx (hp.2.trans he.symm)
  exact congrArg (fun y => c y a.val) hxx

theorem erLevelCode_injective (c : A → A → C) (h : Ordinal.{0}) :
    Function.Injective (erLevelCode c h) := by
  intro a b he
  apply Subtype.ext
  apply erNode_eq_of_indexed_profile c (a.property.trans b.property.symm)
  intro x hx y hy hxy
  have hlt := erHeight_lt hx
  rw [a.property] at hlt
  obtain ⟨i,hi⟩ := typein_surj (α := h.ToType) (· < ·)
    (by simpa only [type_toType] using hlt)
  have h1 := erLevelCode_eq c h a i x hx hi.symm
  have h2 := erLevelCode_eq c h b i y hy (hxy.symm.trans hi.symm)
  exact h1.symm.trans ((congrFun he i).trans h2)

theorem erLevel_card_le (c : A → A → C) (h : Ordinal.{0}) :
    #({a : A // erHeight c a = h}) ≤ #C ^ h.card := by
  have hle := Cardinal.mk_le_of_injective (erLevelCode_injective c h)
  simpa only [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_toType] using hle

/-- If all levels have cardinality at most κ and all heights are below
the initial ordinal κ, then the entire tree has cardinality at most κ. -/
theorem erTree_card_le (c : A → A → C) {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (hHeight : ∀ a, erHeight c a < κ.ord)
    (hLevel : ∀ h < κ.ord, #({a : A // erHeight c a = h}) ≤ κ) :
    #A ≤ κ := by
  classical
  let I := κ.ord.ToType
  let rank (i : I) : Ordinal.{0} := typein (α := I) (· < ·) i
  have hrank (i : I) : rank i < κ.ord := typein_lt_self i
  let D (i : I) := {a : A // erHeight c a = rank i}
  have hD (i : I) : #(D i) ≤ #I := by
    rw [show #I = κ from Cardinal.mk_ord_toType _]
    exact hLevel _ (hrank i)
  let e (i : I) : D i ↪ I := ((Cardinal.le_def _ _).mp (hD i)).some
  have hex (a : A) : ∃ i : I, rank i = erHeight c a := by
    have hlt : erHeight c a < typeLT I := by
      change erHeight c a < typeLT κ.ord.ToType
      rw [type_toType]
      exact hHeight a
    exact typein_surj (α := I) (· < ·) hlt
  let g (a : A) : Σ i : I, D i := ⟨(hex a).choose,⟨a,(hex a).choose_spec.symm⟩⟩
  have hg : Function.Injective g := by
    intro a b hh
    exact congrArg (fun p : Σ i : I, D i => p.2.val) hh
  let f (p : Σ i : I, D i) : I × I := (p.1,e p.1 p.2)
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    have hij : i = j := congrArg Prod.fst hh
    subst j
    have hxy : x = y := (e i).injective (congrArg Prod.snd hh)
    subst y
    rfl
  have hle := Cardinal.mk_le_of_injective (hf.comp hg)
  have hcard : #(I × I) = κ := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id,show #I = κ from Cardinal.mk_ord_toType _]
    exact Cardinal.mul_eq_left hκ le_rfl (aleph0_pos.trans_le hκ).ne'
  exact hle.trans_eq hcard

/-- The cardinal counting step produces a long predecessor chain with
no small-cofinality requirement on the palette. -/
theorem exists_large_erPredecessors (c : A → A → C) {κ : Cardinal.{0}}
    (hκ : κ.IsStrongLimit) (hA : κ < #A) (hCsmall : #C < κ) :
    ∃ a : A, κ ≤ #(erPredecessors c a) := by
  by_contra! hpred
  have hheight (a : A) : erHeight c a < κ.ord := by
    apply Cardinal.lt_ord.mpr
    rw [erHeight_card]
    exact hpred a
  have hlevel (h : Ordinal.{0}) (hh : h < κ.ord) :
      #({a : A // erHeight c a = h}) ≤ κ := by
    have hpow : #C ^ h.card ≤ (2 : Cardinal.{0}) ^ (#C * h.card) := by
      rw [Cardinal.power_mul]
      exact Cardinal.power_le_power_right (Cardinal.cantor _).le
    have hsmall := Cardinal.mul_lt_of_lt hκ.aleph0_le hCsmall (Cardinal.lt_ord.mp hh)
    exact ((erLevel_card_le c h).trans hpow).trans (hκ.isStrongPrelimit hsmall).le
  exact (not_le_of_gt hA) (erTree_card_le c hκ.aleph0_le hheight hlevel)

/-- Retain the end-homogeneous conclusion before applying pigeonhole.
The palette can be as large as any cardinal strictly below κ. -/
theorem erdosRado_strongLimit_endHom (c : A → A → C) {κ : Cardinal.{0}}
    (hκ : κ.IsStrongLimit) (hA : κ < #A) (hCsmall : #C < κ) :
    ∃ H : Set A, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → x < z → c x y = c x z := by
  obtain ⟨a,ha⟩ := exists_large_erPredecessors c hκ hA hCsmall
  obtain ⟨H,hsub,hH⟩ := Cardinal.le_mk_iff_exists_subset.mp ha
  refine ⟨H,hH,?_⟩
  intro x hx y hy z hz hxy hxz
  exact (erPred_chain_color (hsub hx) (hsub hy) hxy).trans
    (erPred_chain_color (hsub hx) (hsub hz) hxz).symm

/-- Positive pair theorem at a strong-limit target. The ambient set
may have any well-order and cardinality strictly above κ. -/
theorem erdosRado_strongLimit_pairs (c : A → A → C) {κ : Cardinal.{0}}
    (hκ : κ.IsStrongLimit) (hA : κ < #A) (hC : #C < κ.ord.cof)
    (hCsmall : #C < κ) :
    ∃ H : Set A, ∃ v : C, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = v := by
  obtain ⟨a,ha⟩ := exists_large_erPredecessors c hκ hA hCsmall
  exact homogeneous_of_large_predecessors c a hκ.aleph0_le hC ha

/-- An upper-link labeling with fewer than κ labels forces a zero
triple family of cardinality κ. No restriction on the triple palette
or positive homogeneous sets is needed for this implication. -/
theorem zero_triples_of_upper_link_labels {κ : Cardinal.{0}}
    (hκ : κ.IsStrongLimit) (hA : κ < #A) (hC : #C < κ)
    (d : A → A → A → ℕ) (p : A → A → C)
    (hzero : ∀ x y z : A, x < y → y < z → p x y = p x z → d x y z = 0) :
    ∃ H : Set A, #H = κ ∧
      ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → d x y z = 0 := by
  obtain ⟨H,hH,hEnd⟩ := erdosRado_strongLimit_endHom p hκ hA hC
  refine ⟨H,hH,?_⟩
  intro x hx y hy z hz hxy hyz
  exact hzero x y z hxy hyz (hEnd x hx y hy z hz hxy (hxy.trans hyz))

end ERCount

#print axioms erHeight_eq_typein
#print axioms erNode_eq_of_indexed_profile
#print axioms erLevelCode_injective
#print axioms erTree_card_le
#print axioms exists_large_erPredecessors
#print axioms erdosRado_strongLimit_endHom
#print axioms erdosRado_strongLimit_pairs
#print axioms zero_triples_of_upper_link_labels

end Erdos1218.Research
