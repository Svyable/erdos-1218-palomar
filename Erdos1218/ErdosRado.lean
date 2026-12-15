module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The pair Erdős–Rado theorem

The partition relation `(2 ^ κ)⁺ → (κ⁺)²_κ` for every infinite cardinal `κ`:
any colouring of the pairs of a set of cardinality `(2 ^ κ)⁺` with at most `κ`
colours has a monochromatic subset of cardinality `κ⁺`.

The proof is the classical end-homogeneous routing-tree argument (see e.g. the
solution to Cambridge Tripos 2010, Paper 20, Question 7): each vertex `β` is
routed through an increasing sequence of earlier vertices, at each step taking
the least candidate whose colours to the earlier vertices match the colours to
`β`. A vertex is determined by the sequence of colours on its route, so if
every route had length `< κ⁺`, the whole vertex set would have cardinality at
most `κ⁺ · 2 ^ κ = 2 ^ κ`, a contradiction. Hence some route has length at
least `κ⁺`, and one colour occurs `κ⁺` often on it, giving the homogeneous set.

This is the spec pinned by `research/BOUNDED-NEIGHBORHOOD-TRANSVERSAL-PROOF.md`:
the two partition relations used by the bounded-neighbourhood transversal
obstruction are instances of this theorem (at `κ = ℵ₀` and at `κ = ν`).
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218

universe u

variable (κ : Cardinal.{u}) {C : Type u} {A : Type u}
  [LinearOrder A] [WellFoundedLT A]

/-- The cardinality of a proper initial segment of an initial ordinal is
strictly smaller than the cardinal. (From the 1168 development,
`Erdos1218/EHR1168.lean`.) -/
theorem mk_Iio_toType_lt {c : Cardinal.{u}} (i : c.ord.ToType) : #(Iio i) < c := by
  have h := mk_Iio_lt i (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at h

/-- Step indices for routes: the initial ordinal of `κ⁺`. A route that has not
terminated within these indices already has length `κ⁺`. -/
abbrev RouteIdx (κ : Cardinal.{u}) : Type u := (Order.succ κ).ord.ToType

theorem mk_routeIdx : #(RouteIdx κ) = Order.succ κ := mk_ord_toType _

/-- Candidate next ancestors for the route to `β`: vertices strictly above all
previous ancestors whose colours to those ancestors match the colours to `β`. -/
def routeCand (c : Sym2 A → C) (β : A) (i : RouteIdx κ)
    (prev : ∀ j, j < i → A) : Set A :=
  {γ | (∀ j (hj : j < i), prev j hj < γ) ∧
    ∀ j (hj : j < i), c s(prev j hj, γ) = c s(prev j hj, β)}

-- The route to `β`: at each step, the least candidate, or `β` itself when the
-- candidate set is empty (the route has already terminated).
open Classical in
noncomputable def route (c : Sym2 A → C) (β : A) : RouteIdx κ → A :=
  wellFounded_lt.fix (fun i prev =>
    if h : (routeCand κ c β i prev).Nonempty then wellFounded_lt.min _ h else β)

open Classical in
theorem route_eq (c : Sym2 A → C) (β : A) (i : RouteIdx κ) :
    route κ c β i =
      (if h : (routeCand κ c β i (fun j _ => route κ c β j)).Nonempty then
        wellFounded_lt.min _ h else β) :=
  WellFounded.fix_eq wellFounded_lt _ i

-- `β` itself is always a candidate at step `i`, provided every earlier
-- ancestor lies below `β`.
omit [WellFoundedLT A] in
theorem mem_routeCand_self (c : Sym2 A → C) (β : A) (i : RouteIdx κ)
    (prev : ∀ j, j < i → A) (hprev : ∀ j (hj : j < i), prev j hj < β) :
    β ∈ routeCand κ c β i prev := ⟨hprev, fun _j _hj => rfl⟩

/-- If the route has not terminated before step `i`, the next ancestor is at
most `β`. -/
theorem route_le (c : Sym2 A → C) (β : A) (i : RouteIdx κ)
    (hprev : ∀ j (_hj : j < i), route κ c β j < β) : route κ c β i ≤ β := by
  rw [route_eq]
  have hne : (routeCand κ c β i (fun j _ => route κ c β j)).Nonempty :=
    ⟨β, mem_routeCand_self κ c β i _ hprev⟩
  rw [dite_eq_left hne]
  exact not_lt.mp (WellFounded.not_lt_min _ _ (mem_routeCand_self κ c β i _ hprev))

/-- If the route has not terminated before step `i`, the next ancestor lies in
the candidate set. -/
theorem route_mem (c : Sym2 A → C) (β : A) (i : RouteIdx κ)
    (hprev : ∀ j (_hj : j < i), route κ c β j < β) :
    route κ c β i ∈ routeCand κ c β i (fun j _ => route κ c β j) := by
  rw [route_eq]
  have hne : (routeCand κ c β i (fun j _ => route κ c β j)).Nonempty :=
    ⟨β, mem_routeCand_self κ c β i _ hprev⟩
  rw [dite_eq_left hne]
  exact wellFounded_lt.min_mem _ hne

/-- If the route to `β` never reaches `β`, every ancestor lies strictly below
`β`. -/
theorem route_lt_of_ne (c : Sym2 A → C) {β : A}
    (hne : ∀ i : RouteIdx κ, route κ c β i ≠ β) (i : RouteIdx κ) :
    route κ c β i < β := by
  let wf : WellFounded (fun a b : RouteIdx κ => a < b) := wellFounded_lt
  refine wf.induction (C := fun i => route κ c β i < β) i ?_
  intro i ih
  have hprev : ∀ j (hj : j < i), route κ c β j < β := fun j hj => ih j hj
  exact (route_le κ c β i hprev).lt_of_ne (hne i)

/-- If the route to `β` never reaches `β` before step `m`, every ancestor
before `m` lies strictly below `β`. -/
theorem route_lt_of_ne_before (c : Sym2 A → C) {β : A} {m : RouteIdx κ}
    (hne : ∀ k : RouteIdx κ, k < m → route κ c β k ≠ β) (i : RouteIdx κ)
    (hi : i < m) : route κ c β i < β := by
  let wf : WellFounded (fun a b : RouteIdx κ => a < b) := wellFounded_lt
  refine wf.induction (C := fun i => i < m → route κ c β i < β) i ?_ hi
  intro i ih hi
  have hprev : ∀ j (hj : j < i), route κ c β j < β := fun j hj => ih j hj (hj.trans hi)
  exact (route_le κ c β i hprev).lt_of_ne (hne i hi)

/-- Two routes with the same colours to their targets agree up to step `m`,
provided neither has terminated before `m`. This is the reconstruction step:
an ancestor is the least candidate for the prescribed colours, so it does not
depend on the target. -/
theorem route_eq_of_colour_eq (c : Sym2 A → C) {β₁ β₂ : A} {m : RouteIdx κ}
    (hagree : ∀ k : RouteIdx κ, k < m →
      c s(route κ c β₁ k, β₁) = c s(route κ c β₂ k, β₂))
    (hne₁ : ∀ k : RouteIdx κ, k < m → route κ c β₁ k ≠ β₁)
    (hne₂ : ∀ k : RouteIdx κ, k < m → route κ c β₂ k ≠ β₂)
    (i : RouteIdx κ) (hi : i ≤ m) :
    route κ c β₁ i = route κ c β₂ i := by
  let wf : WellFounded (fun a b : RouteIdx κ => a < b) := wellFounded_lt
  refine wf.induction (C := fun i => i ≤ m → route κ c β₁ i = route κ c β₂ i) i ?_ hi
  intro i ih hi
  have hprev₁ : ∀ j (hj : j < i), route κ c β₁ j < β₁ := fun j hj =>
    route_lt_of_ne_before κ c hne₁ j (hj.trans_le hi)
  have hprev₂ : ∀ j (hj : j < i), route κ c β₂ j < β₂ := fun j hj =>
    route_lt_of_ne_before κ c hne₂ j (hj.trans_le hi)
  have heq : ∀ j (hj : j < i), route κ c β₁ j = route κ c β₂ j := fun j hj =>
    ih j hj (hj.le.trans hi)
  have hcand : routeCand κ c β₁ i (fun j _ => route κ c β₁ j) =
      routeCand κ c β₂ i (fun j _ => route κ c β₂ j) := by
    ext γ
    simp only [routeCand, Set.mem_ofPred_eq]
    constructor
    · intro ⟨hlt, hcol⟩
      refine ⟨fun j hj => (heq j hj) ▸ hlt j hj, fun j hj => ?_⟩
      exact (congrArg (fun x => c s(x, γ)) (heq j hj).symm).trans
        ((hcol j hj).trans (hagree j (hj.trans_le hi)))
    · intro ⟨hlt, hcol⟩
      refine ⟨fun j hj => (heq j hj).symm ▸ hlt j hj, fun j hj => ?_⟩
      exact (congrArg (fun x => c s(x, γ)) (heq j hj)).trans
        ((hcol j hj).trans (hagree j (hj.trans_le hi)).symm)
  have hne₁' : (routeCand κ c β₁ i (fun j _ => route κ c β₁ j)).Nonempty :=
    ⟨β₁, mem_routeCand_self κ c β₁ i _ hprev₁⟩
  have hne₂' : (routeCand κ c β₂ i (fun j _ => route κ c β₂ j)).Nonempty :=
    ⟨β₂, mem_routeCand_self κ c β₂ i _ hprev₂⟩
  rw [route_eq, route_eq, dite_eq_left hne₁', dite_eq_left hne₂']
  simp only [hcand]

/-- A route that never reaches its target is strictly increasing and
end-homogeneous, so one colour occurs `κ⁺` often on it, giving a monochromatic
set of size `κ⁺`. -/
theorem exists_homogeneous_of_long_route (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (c : Sym2 A → C) {β : A} (hne : ∀ i : RouteIdx κ, route κ c β i ≠ β) :
    ∃ (i : C) (H : Set A), #H = Order.succ κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = i := by
  classical
  have hlt : ∀ i : RouteIdx κ, route κ c β i < β := fun i => route_lt_of_ne κ c hne i
  have hmono : StrictMono (route κ c β) := by
    intro i j hij
    exact (route_mem κ c β j (fun k _ => hlt k)).1 i hij
  have hend : ∀ i j : RouteIdx κ, i < j →
      c s(route κ c β i, route κ c β j) = c s(route κ c β i, β) := by
    intro i j hij
    exact (route_mem κ c β j (fun k _ => hlt k)).2 i hij
  let n : RouteIdx κ → C := fun i => c s(route κ c β i, β)
  have hcof : (Order.succ κ).ord.cof = Order.succ κ := (isRegular_succ hκ).cof_ord
  obtain ⟨i₀, hi₀⟩ := infinite_pigeonhole_card n (Order.succ κ)
    (le_of_eq (mk_routeIdx κ).symm) (hκ.trans (Order.le_succ κ))
    (by rw [hcof]; exact hC.trans_lt (Order.lt_succ κ))
  refine ⟨i₀, route κ c β '' (n ⁻¹' {i₀}), ?_, ?_⟩
  · rw [mk_image_eq hmono.injective]
    exact le_antisymm
      ((mk_routeIdx κ) ▸ mk_le_of_injective Subtype.val_injective) hi₀
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hxy
    rcases lt_or_gt_of_ne (mt (congrArg (route κ c β)) hxy) with hij | hji
    · rw [hend i j hij]
      exact hi
    · rw [Sym2.eq_swap, hend j i hji]
      exact hj

/-- If every route terminates, the vertex set is covered by the `κ⁺` levels
`{β | height β = j}`, each of size at most `2 ^ κ` (a vertex is determined by
its colour sequence, which has length `< κ⁺` and at most `2 ^ κ` possibilities).
Hence `#A ≤ κ⁺ · 2 ^ κ = 2 ^ κ`, contradicting `#A = (2 ^ κ)⁺`. -/
theorem false_of_all_routes_terminate (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (hA : #A = Order.succ (2 ^ κ)) (c : Sym2 A → C)
    (hterm : ∀ β : A, ∃ i : RouteIdx κ, route κ c β i = β) : False := by
  classical
  set hgt : A → RouteIdx κ := fun β =>
    wellFounded_lt.min {i | route κ c β i = β} (hterm β) with hhgt
  have hgt_spec : ∀ β, route κ c β (hgt β) = β := by
    intro β
    have h := wellFounded_lt.min_mem {i | route κ c β i = β} (hterm β)
    exact h
  have hgt_min : ∀ β, ∀ i, i < hgt β → route κ c β i ≠ β := by
    intro β i hi hcon
    exact (WellFounded.not_lt_min wellFounded_lt {k | route κ c β k = β} hcon) hi
  set L : RouteIdx κ → Set A := fun j => {β | hgt β = j} with hL
  have hcount : #A ≤ Cardinal.sum fun j : RouteIdx κ => #(L j) := by
    have hunion : ⋃ j, L j = Set.univ := by
      rw [eq_univ_iff_forall]
      intro β
      exact mem_iUnion.2 ⟨hgt β, rfl⟩
    calc #A = #(⋃ j, L j) := by rw [hunion, mk_univ]
      _ ≤ Cardinal.sum fun j : RouteIdx κ => #(L j) := mk_iUnion_le_sum_mk
  have hlevel : ∀ j : RouteIdx κ, #(L j) ≤ 2 ^ κ := by
    intro j
    let φ : ↥(L j) → (↥(Iio j) → C) := fun β i => c s(route κ c β.1 i.1, β.1)
    have hφ : Function.Injective φ := by
      intro β₁ β₂ hφ
      have hj₁ : hgt β₁.1 = j := β₁.2
      have hj₂ : hgt β₂.1 = j := β₂.2
      have hagree : ∀ k : RouteIdx κ, k < j →
          c s(route κ c β₁.1 k, β₁.1) = c s(route κ c β₂.1 k, β₂.1) := by
        intro k hk
        exact congrFun hφ ⟨k, hk⟩
      have hne₁ : ∀ k : RouteIdx κ, k < j → route κ c β₁.1 k ≠ β₁.1 :=
        fun k hk => hgt_min β₁.1 k (by rw [hj₁]; exact hk)
      have hne₂ : ∀ k : RouteIdx κ, k < j → route κ c β₂.1 k ≠ β₂.1 :=
        fun k hk => hgt_min β₂.1 k (by rw [hj₂]; exact hk)
      have heq := route_eq_of_colour_eq κ c hagree hne₁ hne₂ j le_rfl
      have e1 : route κ c β₁.1 j = β₁.1 := by
        have h1 := hgt_spec β₁.1
        rwa [hj₁] at h1
      have e2 : route κ c β₂.1 j = β₂.1 := by
        have h2 := hgt_spec β₂.1
        rwa [hj₂] at h2
      exact Subtype.ext (e1.symm.trans (heq.trans e2))
    have hle : #(L j) ≤ #(↥(Iio j) → C) := mk_le_of_injective hφ
    have hIio : #(Iio j) ≤ κ := by
      have h1 : #(Iio j) < Order.succ κ := mk_Iio_toType_lt j
      exact Order.lt_succ_iff.mp h1
    have hpow : #(↥(Iio j) → C) = #C ^ #(Iio j) := by
      rw [Cardinal.mk_arrow]
      simp
    rw [hpow] at hle
    exact hle.trans ((power_le_power_right hC).trans
      ((power_le_power_left (aleph0_pos.trans_le hκ).ne' hIio).trans
        (power_self_eq hκ).le))
  have hsum : Cardinal.sum (fun j : RouteIdx κ => #(L j)) ≤ 2 ^ κ := by
    calc Cardinal.sum (fun j : RouteIdx κ => #(L j))
        ≤ Cardinal.sum (fun _j : RouteIdx κ => (2 ^ κ)) :=
          Cardinal.sum_le_sum _ _ (fun j => hlevel j)
      _ = #(RouteIdx κ) * (2 ^ κ) := Cardinal.sum_const' _ _
      _ = Order.succ κ * (2 ^ κ) := by rw [mk_routeIdx]
      _ ≤ (2 ^ κ) * (2 ^ κ) :=
          mul_le_mul' (Order.succ_le_of_lt (cantor κ)) le_rfl
      _ = 2 ^ κ := mul_eq_self (hκ.trans (cantor κ).le)
  have hfinal : #A ≤ 2 ^ κ := hcount.trans hsum
  rw [hA] at hfinal
  exact (Order.lt_succ (2 ^ κ)).not_ge hfinal

/-- The pair Erdős–Rado theorem: `(2 ^ κ)⁺ → (κ⁺)²_κ`. -/
theorem erdos_rado_pair (hκ : ℵ₀ ≤ κ) (hC : #C ≤ κ)
    (hA : #A = Order.succ (2 ^ κ)) (c : Sym2 A → C) :
    ∃ (i : C) (H : Set A), #H = Order.succ κ ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = i := by
  classical
  by_cases hterm : ∀ β : A, ∃ i : RouteIdx κ, route κ c β i = β
  · exact (false_of_all_routes_terminate κ hκ hC hA c hterm).elim
  · obtain ⟨β, hβ⟩ := not_forall.mp hterm
    exact exists_homogeneous_of_long_route κ hκ hC c (fun i => not_exists.mp hβ i)

end Erdos1218

#print axioms Erdos1218.erdos_rado_pair
