module

public import Erdos1218.EndPair

/-!
# The thin zero-family reduction

A negative pair coloring on κ can be pulled back to every predecessor
section of κ⁺. This excludes all zero-homogeneous families having a point
with κ many predecessors. In particular, a zero family of cardinality κ
must have order type exactly the initial ordinal κ.

The construction is conditional on the negative pair theorem (for 1218
this is supplied by the known GCH-dependent 1168 result and cofinality
lifting). It does not exclude the remaining thin families of type κ.

AI-assisted development; no priority claim.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

section Thin

variable {V A : Type} [LinearOrder V]

/-- The predecessor section of a family. -/
def predSection (H : Set V) (z : V) : Set V := {x | x ∈ H ∧ x < z}

/-- Positive triangle avoidance in each lower link. -/
def PositiveLinkTriangleFree (d : V → V → V → ℕ) : Prop :=
  ∀ w x y z : V, w < x → x < y → y < z →
    ∀ n : ℕ, n ≠ 0 → d z w x = n → d z w y = n → d z x y = n → False

def ZeroEndFamily (d : V → V → V → ℕ) (H : Set V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → d z x y = 0

/-- Pull a single negative pair coloring back into every lower link.
The zero-family conclusion is stated with exact cardinal bound, without
assuming the stronger (false in general) full vertical-image condition. -/
theorem exists_thin_zero_end_rule {κ : Cardinal.{0}}
    (hPair : ¬ PairRamseyOn A κ)
    (e : ∀ z : V, ↥(Iio z : Set V) ↪ A) :
    ∃ d : V → V → V → ℕ, PositiveLinkTriangleFree d ∧
      ∀ H : Set V, ZeroEndFamily d H → ∀ z ∈ H, #(predSection H z) < κ := by
  classical
  unfold PairRamseyOn at hPair
  obtain ⟨c,hc⟩ := not_forall.mp hPair
  let d (z x y : V) : ℕ :=
    if hx : x < z then if hy : y < z then
      c s(e z ⟨x,hx⟩,e z ⟨y,hy⟩) else 0 else 0
  have hd (z x y : V) (hx : x < z) (hy : y < z) :
      d z x y = c s(e z ⟨x,hx⟩,e z ⟨y,hy⟩) := by
    unfold d
    rw [dif_pos hx,dif_pos hy]
  have hinj (z x y : V) (hx : x < z) (hy : y < z) (hxy : x ≠ y) :
      e z ⟨x,hx⟩ ≠ e z ⟨y,hy⟩ :=
    fun he => hxy (congrArg Subtype.val ((e z).injective he))
  refine ⟨d,?_,?_⟩
  · intro w x y z hwx hxy hyz n hn h1 h2 h3
    have hxz := hxy.trans hyz
    have hwz := hwx.trans hxz
    rw [hd z w x hwz hxz] at h1
    rw [hd z w y hwz hyz] at h2
    rw [hd z x y hxz hyz] at h3
    apply hc
    apply Or.inr
    obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n-1,by omega⟩
    exact ⟨m,e z ⟨w,hwz⟩,e z ⟨x,hxz⟩,e z ⟨y,hyz⟩,
      hinj z w x hwz hxz hwx.ne,hinj z w y hwz hyz (hwx.trans hxy).ne,
      hinj z x y hxz hyz hxy.ne,h1.trans hm,h2.trans hm,h3.trans hm⟩
  · intro H hH z hz
    by_contra! hlarge
    obtain ⟨S,hSsub,hS⟩ := Cardinal.le_mk_iff_exists_subset.mp hlarge
    let f : S → A := fun x => e z ⟨x.val,(hSsub x.property).2⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      exact congrArg (fun t : ↥(Iio z : Set V) => t.val) ((e z).injective he)
    have hT : #(Set.range f) = κ := (Cardinal.mk_range_eq f hf).trans hS
    apply hc
    apply Or.inl
    refine ⟨Set.range f,?_,hT⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
    have hx := hSsub x.property
    have hy := hSsub y.property
    have hxy : x.val ≠ y.val := fun he => hne (congrArg f (Subtype.ext he))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hh := hH x.val hx.1 y.val hy.1 z hz hlt hy.2
      rw [hd z x.val y.val hx.2 hy.2] at hh
      exact hh
    · have hh := hH y.val hy.1 x.val hx.1 z hz hgt hx.2
      rw [hd z y.val x.val hy.2 hx.2] at hh
      rw [Sym2.eq_swap] at hh
      exact hh

end Thin

section OrderType

variable {V : Type} [LinearOrder V] [WellFoundedLT V]

/-- Cardinality of the predecessor section is the cardinal of the
ordinal index of that point in H. -/
theorem predSection_card (H : Set V) (z : H) :
    #(predSection H z.val) = (typein (α := H) (· < ·) z).card := by
  rw [Ordinal.card_typein]
  apply Cardinal.mk_congr
  exact
    { toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      invFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A family of cardinality κ with no full-sized predecessor section
has exactly the order type of the initial ordinal of κ. -/
theorem thin_family_order_type {κ : Cardinal.{0}} (H : Set V) (hH : #H = κ)
    (hthin : ∀ z ∈ H, #(predSection H z) < κ) :
    typeLT H = κ.ord := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨z,hz⟩ := typein_surj (α := H) (· < ·) hlt
    have hsmall := hthin z.val z.property
    rw [predSection_card H z,hz,Cardinal.card_ord] at hsmall
    exact (lt_irrefl _ hsmall)
  · have h := Cardinal.ord_le_type (α := H) (· < ·)
    rwa [hH] at h

/-- Specialization to the successor cardinal, whose every proper
predecessor section embeds in κ. -/
theorem exists_thin_zero_successor_rule (κ : Cardinal.{0})
    (hPair : ¬ PairRamseyOn κ.ord.ToType κ) :
    ∃ d : (Order.succ κ).ord.ToType → (Order.succ κ).ord.ToType →
        (Order.succ κ).ord.ToType → ℕ,
      PositiveLinkTriangleFree d ∧
      ∀ H : Set (Order.succ κ).ord.ToType, #H = κ → ZeroEndFamily d H →
        typeLT H = κ.ord := by
  classical
  let V := (Order.succ κ).ord.ToType
  have he (z : V) : #(Iio z : Set V) ≤ #κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType]
    exact Order.lt_succ_iff.mp (Cardinal.mk_Iio_toType_ord_lt z)
  let e (z : V) : ↥(Iio z : Set V) ↪ κ.ord.ToType :=
    ((Cardinal.le_def _ _).mp (he z)).some
  obtain ⟨d,htri,hthin⟩ := exists_thin_zero_end_rule hPair e
  exact ⟨d,htri,fun H hH hz => thin_family_order_type H hH (hthin H hz)⟩

/-- At the actual 1218 cardinal, the negative pair input at its
cofinality suffices for the thin-zero reduction. -/
theorem exists_thin_zero_1218
    (h1168 : ¬ PairRamseyOn (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType (ℵ_ (ω + 1))) :
    ∃ d : (Order.succ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0})).ord.ToType →
        (Order.succ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0})).ord.ToType →
        (Order.succ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0})).ord.ToType → ℕ,
      PositiveLinkTriangleFree d ∧
      ∀ H : Set (Order.succ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0})).ord.ToType,
        #H = ℵ_ (ω_ (ω + 1)) → ZeroEndFamily d H →
          typeLT H = (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).ord :=
  exists_thin_zero_successor_rule _ (negative_pairs_1218 h1168)

end OrderType

#print axioms exists_thin_zero_end_rule
#print axioms predSection_card
#print axioms thin_family_order_type
#print axioms exists_thin_zero_successor_rule
#print axioms exists_thin_zero_1218

end Erdos1218.Research
