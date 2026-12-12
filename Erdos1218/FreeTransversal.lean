module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Erdos1218.ErdosRado

/-! # Free transversals

Port of the free-transversal section of `Erdos1218/EHR1168.lean` from
`Svyable/erdos-1168` (commit `d6dcb82`), reproduced verbatim (including the
`mk_iUnion_le_mul` helper), with the same statement and name
`Erdos1218.EHR.exists_free_transversal`.

The 1168 file's own note: the argument follows an earlier proof by Ian Qvist
(no code copied). The helper `Erdos1218.mk_Iio_toType_lt` is not duplicated
here: it is shared from `Erdos1218.ErdosRado` (itself copied from the same
1168 file).

This is the engine of the bounded-neighbourhood transversal obstruction for
Erdős 1218: given blocks `A i` of size `> μ⁺` and back-sets of size `≤ μ`, it
produces a transversal meeting every block while avoiding back edges.
-/

open Cardinal Ordinal Set

namespace Erdos1218.EHR

universe u

public theorem mk_iUnion_le_mul {α ι : Type u} {κ : Cardinal.{u}} (A : ι → Set α)
    (hA : ∀ i, #(A i) ≤ κ) : #(⋃ i, A i) ≤ #ι * κ :=
  (mk_iUnion_le A).trans (mul_le_mul' le_rfl (ciSup_le' hA))

/-! ### Free transversals -/

section FreeTransversal

variable {V ι : Type u} {μ : Cardinal.{u}}

/-- Stages for the free transversal construction: `μ⁺⁺` of them. -/
public abbrev Stage (μ : Cardinal.{u}) : Type u := (Order.succ (Order.succ μ)).ord.ToType

/-- Everything chosen before stage `a`, together with the back sets of those points. -/
public def used (back : V → Set V) {a : Stage μ} (prev : ∀ b : Stage μ, b < a → ι → V) : Set V :=
  ⋃ b : Iio a, ⋃ i, insert (prev b.1 b.2 i) (back (prev b.1 b.2 i))

public theorem mk_used_le (hμ : ℵ₀ ≤ μ) (back : V → Set V) (hback : ∀ x, #(back x) ≤ μ)
    (hι : #ι ≤ μ) {a : Stage μ} (prev : ∀ b : Stage μ, b < a → ι → V) :
    #(used back prev) ≤ Order.succ μ := by
  have hins (x : V) : #(insert x (back x) : Set V) ≤ μ :=
    mk_insert_le.trans ((add_le_add_left (hback x) 1).trans (add_one_of_aleph0_le hμ).le)
  have hinner (b : Iio a) : #(⋃ i, insert (prev b.1 b.2 i) (back (prev b.1 b.2 i))) ≤ μ :=
    (mk_iUnion_le_mul _ fun i => hins _).trans
      ((mul_le_mul' hι le_rfl).trans (mul_eq_self hμ).le)
  have hIio : #(Iio a) ≤ Order.succ μ :=
    Order.lt_succ_iff.mp (mk_Iio_toType_lt a)
  refine (mk_iUnion_le_mul _ hinner).trans ?_
  calc #(Iio a) * μ ≤ Order.succ μ * Order.succ μ := mul_le_mul' hIio (Order.le_succ μ)
    _ = Order.succ μ := mul_eq_self (hμ.trans (Order.le_succ μ))

public theorem exists_fresh (hμ : ℵ₀ ≤ μ) (back : V → Set V) (hback : ∀ x, #(back x) ≤ μ)
    (hι : #ι ≤ μ) (A : ι → Set V) (hA : ∀ i, Order.succ μ < #(A i)) {a : Stage μ}
    (prev : ∀ b : Stage μ, b < a → ι → V) (i : ι) : ∃ x ∈ A i, x ∉ used back prev := by
  by_contra! h
  have hsub : A i ⊆ used back prev := h
  exact (not_le_of_gt (hA i))
    ((mk_le_mk_of_subset hsub).trans (mk_used_le hμ back hback hι prev))

public theorem exists_free_transversal (hμ : ℵ₀ ≤ μ) (back : V → Set V)
    (hback : ∀ x, #(back x) ≤ μ) (hι : #ι ≤ μ) (A : ι → Set V)
    (hA : ∀ i, Order.succ μ < #(A i)) :
    ∃ T : Set V, #T ≤ μ ∧ (∀ i, (T ∩ A i).Nonempty) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ back x := by
  classical
  -- Fresh points at every stage.
  let F : ∀ a : Stage μ, (∀ b, b < a → ι → V) → ι → V := fun a prev i =>
    (exists_fresh hμ back hback hι A hA prev i).choose
  let P : Stage μ → ι → V := wellFounded_lt.fix F
  have hP (a : Stage μ) : P a = F a (fun b _ => P b) := WellFounded.fix_eq wellFounded_lt F a
  have hPA (a : Stage μ) (i : ι) : P a i ∈ A i := by
    rw [hP]; exact (exists_fresh hμ back hback hι A hA (a := a) _ i).choose_spec.1
  have hPfresh {a b : Stage μ} (hba : b < a) (i j : ι) :
      P a i ≠ P b j ∧ P a i ∉ back (P b j) := by
    have h := (exists_fresh hμ back hback hι A hA (a := a) (fun b _ => P b) i).choose_spec.2
    have hPai : P a i =
        (exists_fresh hμ back hback hι A hA (a := a) (fun b _ => P b) i).choose := by
      rw [hP]
    rw [← hPai] at h
    refine ⟨fun he => h ?_, fun hm => h ?_⟩
    · exact mem_iUnion.2 ⟨⟨b, hba⟩, mem_iUnion.2 ⟨j, he ▸ mem_insert _ _⟩⟩
    · exact mem_iUnion.2 ⟨⟨b, hba⟩, mem_iUnion.2 ⟨j, mem_insert_of_mem _ hm⟩⟩
  -- Stage `b < a` is adjacent to `a` when a point of `b` is a back neighbour at `a`.
  let adj (b a : Stage μ) : Prop := b < a ∧ ∃ j k, P b j ∈ back (P a k)
  have hadj_card (a : Stage μ) : #{b // adj b a} ≤ μ := by
    let w (b : {b // adj b a}) : ⋃ k, back (P a k) :=
      ⟨P b.1 b.2.2.choose, mem_iUnion.2 ⟨b.2.2.choose_spec.choose, b.2.2.choose_spec.choose_spec⟩⟩
    have hw : Function.Injective w := by
      intro b c hbc
      have he : P b.1 b.2.2.choose = P c.1 c.2.2.choose := congrArg Subtype.val hbc
      apply Subtype.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hPfresh hlt _ _).1 he.symm
      · exact (hPfresh hgt _ _).1 he
    refine (mk_le_of_injective hw).trans ?_
    refine (mk_iUnion_le_mul _ fun k => hback _).trans ?_
    exact (mul_le_mul' hι le_rfl).trans (mul_eq_self hμ).le
  -- Colour the stages with `μ⁺` colours, adjacent stages getting different colours.
  have hfree_colour (a : Stage μ) (prev : ∀ b, b < a → (Order.succ μ).ord.ToType) :
      ∃ q : (Order.succ μ).ord.ToType, ∀ b (h : b < a), adj b a → prev b h ≠ q := by
    by_contra! hall
    let g (b : {b // adj b a}) : (Order.succ μ).ord.ToType := prev b.1 b.2.1
    have hsurj : Function.Surjective g := by
      intro q
      obtain ⟨b, hb, hadj, he⟩ := hall q
      exact ⟨⟨b, hadj⟩, he⟩
    have h1 := mk_le_of_surjective hsurj
    rw [mk_ord_toType] at h1
    exact (Order.lt_succ_of_le (hadj_card a)).not_ge (h1.trans le_rfl) |>.elim
  let G : ∀ a : Stage μ, (∀ b, b < a → (Order.succ μ).ord.ToType) → (Order.succ μ).ord.ToType :=
    fun a prev => (hfree_colour a prev).choose
  let χ : Stage μ → (Order.succ μ).ord.ToType := wellFounded_lt.fix G
  have hχ (a : Stage μ) : χ a = G a (fun b _ => χ b) := WellFounded.fix_eq wellFounded_lt G a
  have hχadj {b a : Stage μ} (h : adj b a) : χ b ≠ χ a := by
    rw [hχ a]
    exact (hfree_colour a (fun b _ => χ b)).choose_spec b h.1 h
  -- A large colour class.
  have hcard : #((Order.succ μ).ord.ToType) < #(Stage μ) := by
    rw [mk_ord_toType, mk_ord_toType]
    exact Order.lt_succ_of_not_isMax (not_isMax _)
  have hinf : ℵ₀ ≤ #(Stage μ) := by
    rw [mk_ord_toType]
    exact hμ.trans ((Order.le_succ μ).trans (Order.le_succ _))
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card_lt χ hcard hinf
  rw [mk_ord_toType] at hq
  obtain ⟨e⟩ : Nonempty (ι ↪ χ ⁻¹' {q}) :=
    (Cardinal.le_def _ _).mp (hι.trans ((Order.le_succ μ).trans hq.le))
  let x (i : ι) : V := P (e i).1 i
  refine ⟨range x, mk_range_le.trans hι, fun i => ⟨x i, mem_range_self i, hPA _ i⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hmem
  have hij : (e i).1 ≠ (e j).1 := by
    intro h
    have : i = j := e.injective (Subtype.ext h)
    exact hne (this ▸ rfl)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hPfresh hlt j i).2 hmem
  · have hq1 : χ (e j).1 = q := (e j).2
    have hq2 : χ (e i).1 = q := (e i).2
    exact hχadj ⟨hgt, j, i, hmem⟩ (hq1.trans hq2.symm)

end FreeTransversal

end Erdos1218.EHR

#print axioms Erdos1218.EHR.exists_free_transversal
