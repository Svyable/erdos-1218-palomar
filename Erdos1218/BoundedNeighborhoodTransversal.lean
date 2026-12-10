module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Erdos1218.ErdosRado
public import Erdos1218.FreeTransversal

/-! # Bounded-neighbourhood transversal obstruction

The abstract obstruction to the bounded-common-zero-neighbourhood route for
Erdős 1218, following `research/BOUNDED-NEIGHBORHOOD-TRANSVERSAL-PROOF.md`.

**Claim.** Let `ρ` be infinite, `τ = (2^ℵ₀)⁺`, `μ = max(τ, ρ)`, `ν = μ⁺⁺`,
and assume `2^ν < cf κ`. There is no colouring `c : [κ]² → ω` satisfying
both (1) every positive colour is triangle-free and (2) every
zero-homogeneous set of order type `ρ` has its common zero-neighbourhood
above it bounded in `κ`.

**Honest ceiling.** This rules out the bounded-common-zero-neighbourhood
sufficient condition (Theorem A′) at the GCH parameters. It does NOT decide
1218, does NOT touch the strong-limit case, and is a negative result about a
route, not a positive theorem. The argument is already known to the repos
(the 1218 note cites the 1168 free-transversal lemma); the work here is
formalization, not discovery. The direct transcript-tree obstruction
(`Erdos1218/TranscriptObstruction.lean`) is stronger and supersedes this
proof as the primary target; this proof is retained as a useful
cross-block lemma.

**Proof outline.** Step 1: every tail of `κ` contains a zero-homogeneous
`ν`-set (pair Erdős–Rado at `ν`, positive colours excluded by (1)).
Step 2: a zero-homogeneous `ν`-set `W` has a bound `b(W)` above it such that
every `x > b(W)` has `< ρ` zero-neighbours in `W` (boundedness via
`2^ν < cf κ`, plus the first-`ρ`-neighbours argument). Step 3: a
`τ`-recursion chooses pairwise-disjoint zero-homogeneous `ν`-sets `Wᵢ`,
each above all previous bounds. Step 4: the free-transversal lemma
(`Erdos1218.EHR.exists_free_transversal`, ported from the 1168 proof)
applied to the `Wᵢ` with back-sets `≤ μ` yields a transversal whose points
are pairwise positively coloured; pair Erdős–Rado at `ℵ₀` then gives a
homogeneous `ℵ₁`-set, contradicting either positivity or (1).
-/

open Cardinal Ordinal Set

namespace Erdos1218

universe u

/-- `τ = (2^ℵ₀)⁺`, the number of blocks in the recursion. -/
public noncomputable abbrev tau : Cardinal.{u} := Order.succ (2 ^ (ℵ₀ : Cardinal.{u}))

/-- `μ = max(τ, ρ)`, the transversal bound. -/
public noncomputable abbrev mu (ρ : Cardinal.{u}) : Cardinal.{u} := max tau ρ

/-- `ν = μ⁺⁺`, the block size. -/
public noncomputable abbrev nu (ρ : Cardinal.{u}) : Cardinal.{u} :=
  Order.succ (Order.succ (mu ρ))

/-- The index type for the `τ`-recursion: `τ` many stages. -/
public noncomputable abbrev TauIdx : Type u := tau.ord.ToType

/-- The sum of two cardinals below an infinite cardinal is below it. -/
theorem add_lt_of_lt_of_lt {κ a b : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (ha : a < κ)
    (hb : b < κ) : a + b < κ := by
  by_cases ha' : ℵ₀ ≤ a
  · rw [add_eq_max ha']
    exact max_lt ha hb
  · have ha'' : a < ℵ₀ := not_le.mp ha'
    by_cases hb' : ℵ₀ ≤ b
    · rw [add_comm, add_eq_max hb']
      exact max_lt hb ha
    · exact (add_lt_aleph0 ha'' (not_le.mp hb')).trans_le hκ

/-- Every tail of `κ.ord.ToType` has cardinality `κ`. -/
theorem mk_Ioi {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (b : κ.ord.ToType) :
    #(Ioi b : Set κ.ord.ToType) = κ := by
  have h1 : #(Iio b : Set κ.ord.ToType) < κ := mk_Iio_toType_lt b
  have hunion : (Iio b : Set κ.ord.ToType) ∪ {b} ∪ Ioi b = Set.univ := by
    rw [eq_univ_iff_forall]
    intro x
    rcases lt_trichotomy x b with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ (mem_singleton_iff.mpr h))
    · exact mem_union_right _ h
  have hle : κ ≤ #(Iio b : Set κ.ord.ToType) + #(Ioi b : Set κ.ord.ToType) + 1 := by
    calc κ = #((Iio b ∪ {b} ∪ Ioi b : Set κ.ord.ToType)) := by
            rw [hunion, mk_univ, mk_ord_toType]
      _ ≤ #(Iio b ∪ {b} : Set κ.ord.ToType) + #(Ioi b : Set κ.ord.ToType) :=
          mk_union_le _ _
      _ ≤ (#(Iio b : Set κ.ord.ToType) + #({b} : Set κ.ord.ToType)) +
          #(Ioi b : Set κ.ord.ToType) :=
          add_le_add (mk_union_le _ _) le_rfl
      _ = #(Iio b : Set κ.ord.ToType) + #(Ioi b : Set κ.ord.ToType) + 1 := by
          rw [mk_singleton]; exact add_right_comm _ _ _
  by_contra hcon
  have hle2 : #(Ioi b : Set κ.ord.ToType) ≤ κ := by
    calc #(Ioi b : Set κ.ord.ToType) ≤ #(Set.univ : Set κ.ord.ToType) :=
          mk_le_mk_of_subset (subset_univ _)
      _ = κ := by rw [mk_univ, mk_ord_toType]
  have hlt : #(Ioi b : Set κ.ord.ToType) < κ := lt_of_le_of_ne hle2 hcon
  have hsum : #(Iio b : Set κ.ord.ToType) + #(Ioi b : Set κ.ord.ToType) + 1 < κ :=
    add_lt_of_lt_of_lt hκ (add_lt_of_lt_of_lt hκ h1 hlt)
      (one_lt_aleph0.trans_le hκ)
  exact (lt_irrefl κ) (hle.trans_lt hsum)

/-- Boundedness from cofinality: a set of size `≤ 2^ν` has an upper bound,
when `2^ν < cf κ`. -/
theorem exists_bound_of_small {κ ν : Cardinal.{u}} (h2ν : 2 ^ ν < Ordinal.cof κ.ord)
    {S : Set κ.ord.ToType} (hS : #S ≤ 2 ^ ν) :
    ∃ b : κ.ord.ToType, ∀ s ∈ S, s ≤ b := by
  by_contra h
  have hcof : IsCofinal S := by
    intro b
    by_contra hcon
    apply h
    refine ⟨b, fun s hs => ?_⟩
    by_contra hslt
    exact hcon ⟨s, hs, (not_le.mp hslt).le⟩
  have hle : Ordinal.cof κ.ord ≤ #S := by
    have h1 : Order.cof κ.ord.ToType ≤ #S := (Order.le_cof_iff).mp le_rfl S hcof
    rwa [Ordinal.cof_toType] at h1
  exact (lt_irrefl _) (h2ν.trans_le (hle.trans hS))

/-- Three distinct elements of an infinite set in a linear order, in
increasing order. -/
theorem exists_lt_chain_three {α : Type u} [LinearOrder α] {s : Set α}
    (hs : ℵ₀ ≤ #s) :
    ∃ a b d : α, a ∈ s ∧ b ∈ s ∧ d ∈ s ∧ a < b ∧ b < d := by
  have hinf : s.Infinite := by
    have h1 : Infinite ↥s := Cardinal.infinite_iff.mpr hs
    exact Set.infinite_coe_iff.mp h1
  obtain ⟨p, hp⟩ := hinf.nonempty
  obtain ⟨q, hq, hqne⟩ := hinf.exists_notMem_finset {p}
  obtain ⟨r, hr, hrne⟩ := hinf.exists_notMem_finset {p, q}
  have hpq : p ≠ q := fun h => hqne (Finset.mem_singleton.mpr h.symm)
  have hpr : p ≠ r :=
    fun h => hrne (Finset.mem_insert.mpr (Or.inl h.symm))
  have hqr : q ≠ r :=
    fun h => hrne (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm)))
  rcases lt_trichotomy p q with h1 | h1 | h1
  · rcases lt_trichotomy q r with h2 | h2 | h2
    · exact ⟨p, q, r, hp, hq, hr, h1, h2⟩
    · exact absurd h2 hqr
    · rcases lt_trichotomy p r with h3 | h3 | h3
      · exact ⟨p, r, q, hp, hr, hq, h3, h2⟩
      · exact absurd h3 hpr
      · exact ⟨r, p, q, hr, hp, hq, h3, h1⟩
  · exact absurd h1 hpq
  · rcases lt_trichotomy p r with h2 | h2 | h2
    · exact ⟨q, p, r, hq, hp, hr, h1, h2⟩
    · exact absurd h2 hpr
    · rcases lt_trichotomy q r with h3 | h3 | h3
      · exact ⟨q, r, p, hq, hr, hp, h3, h2⟩
      · exact absurd h3 hqr
      · exact ⟨r, q, p, hr, hq, hp, h3, h1⟩

/-- The first-`ρ` argument: a set of size `≥ ρ` in a well-order has a subset
of order type exactly `ρ`. -/
theorem exists_subset_typeLT {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {ρ : Cardinal.{u}} {Z : Set V} (hZ : ρ ≤ #Z) :
    ∃ U : Set V, U ⊆ Z ∧ typeLT ↥U = ρ.ord := by
  have hcard : (typeLT ↥Z).card = #Z := Ordinal.card_type (· < ·)
  have hle : ρ.ord ≤ typeLT ↥Z := by
    by_contra hcon
    have hlt : (typeLT ↥Z).card < ρ := Cardinal.lt_ord.mp (not_le.mp hcon)
    rw [hcard] at hlt
    exact (not_le_of_gt hlt) hZ
  -- The order-enumeration of `↥Z`, restricted to the first `ρ` ordinals.
  let f : ρ.ord.ToType → ↥Z := fun i =>
    Ordinal.enum (· < · : ↥Z → ↥Z → Prop) ⟨i.toOrd.1, i.toOrd.2.trans_le hle⟩
  have hfmono : StrictMono f := by
    intro i j hij
    apply (Ordinal.enum (· < · : ↥Z → ↥Z → Prop)).map_rel_iff.mpr
    exact (Ordinal.ToType.mk (o := ρ.ord)).symm.strictMono hij
  refine ⟨Set.range (fun i : ρ.ord.ToType => (f i : V)), ?_, ?_⟩
  · rintro y ⟨i, rfl⟩
    exact (f i).2
  · let g : ρ.ord.ToType → ↥(Set.range (fun i : ρ.ord.ToType => (f i : V))) :=
      fun i => ⟨(f i : V), Set.mem_range_self i⟩
    have hgmono : StrictMono g := fun i j hij => hfmono hij
    have hgsurj : Function.Surjective g := by
      rintro ⟨y, ⟨i, rfl⟩⟩
      exact ⟨i, Subtype.ext rfl⟩
    let o : ρ.ord.ToType ≃o ↥(Set.range (fun i : ρ.ord.ToType => (f i : V))) :=
      StrictMono.orderIsoOfSurjective g hgmono hgsurj
    have h1 : typeLT ρ.ord.ToType =
        typeLT ↥(Set.range (fun i : ρ.ord.ToType => (f i : V))) :=
      Ordinal.type_eq.mpr ⟨o.toRelIsoLT⟩
    rw [Ordinal.type_toType] at h1
    exact h1.symm

/-- Pair Erdős–Rado plus the triangle-free hypothesis gives a homogeneous
set of size `κ₀⁺` in colour `0`. -/
theorem exists_homogeneous_zero_or_triangle {κ₀ : Cardinal.{u}} (hκ₀ : ℵ₀ ≤ κ₀)
    {A : Type u} [LinearOrder A] [WellFoundedLT A] (hA : #A = Order.succ (2 ^ κ₀))
    (c₀ : Sym2 A → ℕ)
    (htri₀ : ∀ a b d : A, a < b → b < d →
      c₀ s(a, b) = c₀ s(a, d) → c₀ s(a, d) = c₀ s(b, d) → c₀ s(a, d) = 0) :
    ∃ H : Set A, #H = Order.succ κ₀ ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c₀ s(x, y) = 0 := by
  have hC : #(ULift.{u} ℕ) ≤ κ₀ := by
    have h1 : #(ULift.{u} ℕ) = ℵ₀ := by simp
    rw [h1]; exact hκ₀
  obtain ⟨k, H, hHcard, hHhom⟩ :=
    erdos_rado_pair κ₀ hκ₀ hC hA (fun s => ULift.up (c₀ s))
  have hk0 : k.down = 0 := by
    by_contra hkne
    obtain ⟨a, b, d, ha, hb, hd, hab, hbd⟩ :=
      exists_lt_chain_three (s := H) (by
        rw [hHcard]; exact hκ₀.trans (Order.le_succ κ₀))
    have h1 : c₀ s(a, b) = k.down :=
      congrArg ULift.down (hHhom a ha b hb (ne_of_lt hab))
    have h2 : c₀ s(a, d) = k.down :=
      congrArg ULift.down (hHhom a ha d hd (ne_of_lt (hab.trans hbd)))
    have h3 : c₀ s(b, d) = k.down :=
      congrArg ULift.down (hHhom b hb d hd (ne_of_lt hbd))
    have hzero : c₀ s(a, d) = 0 :=
      htri₀ a b d hab hbd (h1.trans h2.symm) (h2.trans h3.symm)
    exact hkne (h2.symm.trans hzero)
  exact ⟨H, hHcard, fun x hx y hy hne =>
    (congrArg ULift.down (hHhom x hx y hy hne)).trans hk0⟩

/-- `ℵ₀ ≤ ν`. -/
theorem aleph0_le_nu {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) : ℵ₀ ≤ nu ρ :=
  hρ.trans ((le_max_right _ _).trans ((Order.le_succ _).trans (Order.le_succ _)))

/-- `ℵ₀ ≤ μ`. -/
theorem aleph0_le_mu {ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ) : ℵ₀ ≤ mu ρ :=
  hρ.trans (le_max_right _ _)

/-- `τ ≤ μ`. -/
theorem tau_le_mu {ρ : Cardinal.{u}} : tau ≤ mu ρ := le_max_left _ _

/-- `ℵ₀ ≤ κ`, from `2^ν < cf κ ≤ κ`. -/
theorem aleph0_le_kappa {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) : ℵ₀ ≤ κ :=
  (aleph0_le_nu hρ).trans ((cantor _).le.trans (h2ν.le.trans (Ordinal.cof_ord_le _)))

/-- `(2^ν)⁺ ≤ κ`. -/
theorem succ_two_pow_le_kappa {κ ρ : Cardinal.{u}}
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) : Order.succ (2 ^ nu ρ) ≤ κ :=
  Order.succ_le_of_lt (h2ν.trans_le (Ordinal.cof_ord_le _))

/-- `τ ≤ 2^ν`. -/
theorem tau_le_two_pow {ρ : Cardinal.{u}} : tau ≤ 2 ^ nu ρ :=
  tau_le_mu.trans ((Order.le_succ _).trans ((Order.le_succ _).trans (cantor _).le))

/-- Step 1: every tail of `κ` contains a zero-homogeneous `ν`-set. -/
theorem exists_zero_homog_in_tail {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ a b d : κ.ord.ToType, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0)
    (B : κ.ord.ToType) :
    ∃ W : Set κ.ord.ToType, W ⊆ Ioi B ∧ #W = nu ρ ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0 := by
  have htail : #(Ioi B : Set κ.ord.ToType) = κ :=
    mk_Ioi (aleph0_le_kappa hρ h2ν) B
  have hle : Order.succ (2 ^ nu ρ) ≤ #(Ioi B : Set κ.ord.ToType) :=
    (succ_two_pow_le_kappa h2ν).trans htail.ge
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := (Cardinal.le_mk_iff_exists_subset).mp hle
  have htri₀ : ∀ a b d : ↥A₀, a < b → b < d →
      (fun s => c (Sym2.map (↑) s)) s(a, b) =
        (fun s => c (Sym2.map (↑) s)) s(a, d) →
      (fun s => c (Sym2.map (↑) s)) s(a, d) =
        (fun s => c (Sym2.map (↑) s)) s(b, d) →
      (fun s => c (Sym2.map (↑) s)) s(a, d) = 0 := by
    intro a b d hab hbd h1 h2
    exact htri a.1 b.1 d.1 hab hbd h1 h2
  obtain ⟨H, hHcard, hHhom⟩ := exists_homogeneous_zero_or_triangle (aleph0_le_nu hρ)
    hA₀card (fun s => c (Sym2.map (↑) s)) htri₀
  have hW₀card : #(Subtype.val '' H : Set κ.ord.ToType) = Order.succ (nu ρ) := by
    rw [mk_image_eq Subtype.val_injective]
    exact hHcard
  obtain ⟨W, hWsub, hWcard⟩ := (Cardinal.le_mk_iff_exists_subset).mp
    (show nu ρ ≤ #(Subtype.val '' H : Set κ.ord.ToType) by
      rw [hW₀card]; exact Order.le_succ _)
  refine ⟨W, ?_, hWcard, ?_⟩
  · exact hWsub.trans (by
      intro x hx
      obtain ⟨a, _ha, rfl⟩ := hx
      exact hA₀sub a.2)
  · intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := hWsub hx
    obtain ⟨b, hb, rfl⟩ := hWsub hy
    have hab : a ≠ b := fun h => hne (congrArg Subtype.val h)
    exact hHhom a ha b hb hab

/-- Step 2: a zero-homogeneous `ν`-set has a bound above it such that every
point beyond the bound has `< ρ` zero-neighbours in it. -/
theorem exists_bound_above {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) (c : Sym2 κ.ord.ToType → ℕ)
    (hbound : ∀ W : Set κ.ord.ToType,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) → typeLT ↥W = ρ.ord →
      ∃ b : κ.ord.ToType, (∀ w ∈ W, w ≤ b) ∧
        ∀ x : κ.ord.ToType, (∀ w ∈ W, w < x ∧ c s(w, x) = 0) → x ≤ b)
    {W : Set κ.ord.ToType}
    (hWzero : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) (hWcard : #W = nu ρ) :
    ∃ bW : κ.ord.ToType, (∀ w ∈ W, w ≤ bW) ∧
      ∀ x : κ.ord.ToType, bW < x → #{w ∈ W | c s(w, x) = 0} < ρ := by
  set Fam : Set (Set κ.ord.ToType) := {U | U ⊆ W ∧ typeLT ↥U = ρ.ord} with hFam
  have hFamcard : #Fam ≤ 2 ^ nu ρ := by
    calc #Fam ≤ #(𝒫 W : Set (Set κ.ord.ToType)) :=
          mk_le_mk_of_subset (by intro U hU; exact hU.1)
      _ = 2 ^ nu ρ := by rw [mk_powerset, hWcard]
  have hb0 : ∀ U : ↥Fam, ∃ b : κ.ord.ToType, (∀ w ∈ (U : Set κ.ord.ToType), w ≤ b) ∧
      ∀ x : κ.ord.ToType, (∀ w ∈ (U : Set κ.ord.ToType), w < x ∧ c s(w, x) = 0) →
        x ≤ b := by
    intro U
    exact hbound U.1
      (fun x hx y hy hne => hWzero x (U.2.1 hx) y (U.2.1 hy) hne) U.2.2
  choose b hb using hb0
  have hScard : #(W ∪ Set.range b : Set κ.ord.ToType) ≤ 2 ^ nu ρ := by
    calc #(W ∪ Set.range b : Set κ.ord.ToType) ≤ #W + #(Set.range b) :=
          mk_union_le _ _
      _ ≤ nu ρ + #↥Fam := add_le_add hWcard.le (mk_range_le)
      _ ≤ nu ρ + 2 ^ nu ρ := add_le_add le_rfl hFamcard
      _ ≤ 2 ^ nu ρ := by
          calc nu ρ + 2 ^ nu ρ ≤ 2 ^ nu ρ + 2 ^ nu ρ :=
                add_le_add (cantor _).le le_rfl
            _ = 2 ^ nu ρ := by
                rw [add_eq_max ((aleph0_le_nu hρ).trans (cantor _).le)]
                exact max_self _
  obtain ⟨bW, hbW⟩ := exists_bound_of_small h2ν hScard
  refine ⟨bW, fun w hw => hbW w (mem_union_left _ hw), ?_⟩
  intro x hx
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨U, hUZ, hUtype⟩ := exists_subset_typeLT (V := κ.ord.ToType) hcon
  have hUmem : U ∈ Fam := ⟨hUZ.trans (fun w hw => hw.1), hUtype⟩
  have hxle : x ≤ b ⟨U, hUmem⟩ := by
    apply (hb ⟨U, hUmem⟩).2 x
    intro w hw
    have hwZ : w ∈ {w ∈ W | c s(w, x) = 0} := hUZ hw
    refine ⟨?_, hwZ.2⟩
    exact (hbW w (mem_union_left _ hwZ.1)).trans_lt hx
  have hbUle : b ⟨U, hUmem⟩ ≤ bW :=
    hbW _ (mem_union_right _ ⟨⟨U, hUmem⟩, rfl⟩)
  exact (not_le_of_gt hx) (hxle.trans hbUle)

/-- Steps 1 and 2 combined: above any bound there is a zero-homogeneous
`ν`-block with its Step-2 bound. -/
theorem exists_block_above {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ a b d : κ.ord.ToType, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0)
    (hbound : ∀ W : Set κ.ord.ToType,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) → typeLT ↥W = ρ.ord →
      ∃ b : κ.ord.ToType, (∀ w ∈ W, w ≤ b) ∧
        ∀ x : κ.ord.ToType, (∀ w ∈ W, w < x ∧ c s(w, x) = 0) → x ≤ b)
    (B : κ.ord.ToType) :
    ∃ W bW, W ⊆ Ioi B ∧ #W = nu ρ ∧
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) ∧
      (∀ w ∈ W, w ≤ bW) ∧
      ∀ x : κ.ord.ToType, bW < x → #{w ∈ W | c s(w, x) = 0} < ρ := by
  obtain ⟨W, hWsub, hWcard, hWzero⟩ := exists_zero_homog_in_tail hρ h2ν c htri B
  obtain ⟨bW, hbW1, hbW2⟩ := exists_bound_above hρ h2ν c hbound hWzero hWcard
  exact ⟨W, bW, hWsub, hWcard, hWzero, hbW1, hbW2⟩

/-- The set of previous bounds has size `≤ 2^ν`. -/
theorem mk_range_prev_le {κ ρ : Cardinal.{u}} {i : TauIdx.{u}}
    (prev : ∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType) :
    #(Set.range fun j : Iio i => (prev j.1 j.2).2) ≤ 2 ^ nu ρ := by
  calc #(Set.range fun j : Iio i => (prev j.1 j.2).2) ≤ #(Iio i) := mk_range_le
    _ ≤ tau := (mk_Iio_toType_lt i).le
    _ ≤ 2 ^ nu ρ := tau_le_two_pow

/-- A bound above all previous second components. -/
noncomputable def prevBound {κ ρ : Cardinal.{u}}
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) {i : TauIdx.{u}}
    (prev : ∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType) : κ.ord.ToType :=
  (exists_bound_of_small h2ν (mk_range_prev_le prev)).choose

theorem prevBound_spec {κ ρ : Cardinal.{u}}
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) {i : TauIdx.{u}}
    (prev : ∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType)
    (j : TauIdx.{u}) (hj : j < i) :
    (prev j hj).2 ≤ prevBound h2ν prev :=
  (exists_bound_of_small h2ν (mk_range_prev_le prev)).choose_spec _
    ⟨⟨j, hj⟩, rfl⟩

/-- One step of the `τ`-recursion: the block above all previous bounds,
together with its Step-2 bound. -/
noncomputable def bntpStep {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ a b d : κ.ord.ToType, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0)
    (hbound : ∀ W : Set κ.ord.ToType,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) → typeLT ↥W = ρ.ord →
      ∃ b : κ.ord.ToType, (∀ w ∈ W, w ≤ b) ∧
        ∀ x : κ.ord.ToType, (∀ w ∈ W, w < x ∧ c s(w, x) = 0) → x ≤ b)
    {i : TauIdx.{u}}
    (prev : ∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType) :
    Set κ.ord.ToType × κ.ord.ToType :=
  let h := exists_block_above hρ h2ν c htri hbound
    (prevBound h2ν prev)
  (h.choose, h.choose_spec.choose)

theorem bntpStep_spec {κ ρ : Cardinal.{u}} (hρ : ℵ₀ ≤ ρ)
    (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord) (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ a b d : κ.ord.ToType, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0)
    (hbound : ∀ W : Set κ.ord.ToType,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) → typeLT ↥W = ρ.ord →
      ∃ b : κ.ord.ToType, (∀ w ∈ W, w ≤ b) ∧
        ∀ x : κ.ord.ToType, (∀ w ∈ W, w < x ∧ c s(w, x) = 0) → x ≤ b)
    {i : TauIdx.{u}}
    (prev : ∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType) :
    (bntpStep hρ h2ν c htri hbound prev).1 ⊆
      Ioi (prevBound h2ν prev) ∧
    #(bntpStep hρ h2ν c htri hbound prev).1 = nu ρ ∧
    (∀ x ∈ (bntpStep hρ h2ν c htri hbound prev).1,
      ∀ y ∈ (bntpStep hρ h2ν c htri hbound prev).1, x ≠ y → c s(x, y) = 0) ∧
    (∀ w ∈ (bntpStep hρ h2ν c htri hbound prev).1,
      w ≤ (bntpStep hρ h2ν c htri hbound prev).2) ∧
    ∀ x : κ.ord.ToType, (bntpStep hρ h2ν c htri hbound prev).2 < x →
      #{w ∈ (bntpStep hρ h2ν c htri hbound prev).1 | c s(w, x) = 0} < ρ :=
  (exists_block_above hρ h2ν c htri hbound
    (prevBound h2ν prev)).choose_spec.choose_spec

/-- The bounded-neighbourhood transversal obstruction (Theorem A′ is
impossible at these parameters). -/
public theorem bounded_neighborhood_transversal_obstruction {κ ρ : Cardinal.{u}}
    (hρ : ℵ₀ ≤ ρ) (h2ν : 2 ^ nu ρ < Ordinal.cof κ.ord)
    (c : Sym2 κ.ord.ToType → ℕ)
    (htri : ∀ a b d : κ.ord.ToType, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0)
    (hbound : ∀ W : Set κ.ord.ToType,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → c s(x, y) = 0) → typeLT ↥W = ρ.ord →
      ∃ b : κ.ord.ToType, (∀ w ∈ W, w ≤ b) ∧
        ∀ x : κ.ord.ToType, (∀ w ∈ W, w < x ∧ c s(w, x) = 0) → x ≤ b) :
    False := by
  -- Step 3: the `τ`-recursion.
  let F : ∀ i : TauIdx.{u}, (∀ j, j < i → Set κ.ord.ToType × κ.ord.ToType) →
      Set κ.ord.ToType × κ.ord.ToType := fun i prev => bntpStep hρ h2ν c htri hbound prev
  let Wb : TauIdx.{u} → Set κ.ord.ToType × κ.ord.ToType := wellFounded_lt.fix F
  have hWb : ∀ i, Wb i = bntpStep hρ h2ν c htri hbound (fun j _ => Wb j) :=
    fun i => WellFounded.fix_eq wellFounded_lt F i
  let W : TauIdx.{u} → Set κ.ord.ToType := fun i => (Wb i).1
  let bW : TauIdx.{u} → κ.ord.ToType := fun i => (Wb i).2
  have hspec : ∀ i, W i ⊆ Ioi (prevBound (i := i) h2ν (fun j _ => Wb j)) ∧
      #(W i) = nu ρ ∧
      (∀ x ∈ W i, ∀ y ∈ W i, x ≠ y → c s(x, y) = 0) ∧
      (∀ w ∈ W i, w ≤ bW i) ∧
      ∀ x : κ.ord.ToType, bW i < x → #{w ∈ W i | c s(w, x) = 0} < ρ := by
    intro i
    have h := bntpStep_spec (i := i) hρ h2ν c htri hbound (fun j _ => Wb j)
    rw [← hWb i] at h
    exact h
  -- Each block lies above all previous bounds.
  have habove : ∀ {i j : TauIdx.{u}}, j < i → ∀ w ∈ W i, bW j < w := by
    intro i j hji w hw
    have h1 : w ∈ Ioi (prevBound (i := i) h2ν (fun j _ => Wb j)) := (hspec i).1 hw
    have h2 : (Wb j).2 ≤ prevBound (i := i) h2ν (fun j _ => Wb j) :=
      prevBound_spec (i := i) h2ν (fun j _ => Wb j) j hji
    exact h2.trans_lt h1
  -- The blocks are pairwise disjoint.
  have hdisj : ∀ {i j : TauIdx.{u}}, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : bW i < x := habove hlt x hxj
      have h2 : x ≤ bW i := (hspec i).2.2.2.1 x hxi
      exact (not_le_of_gt h1) h2
    · have h1 : bW j < x := habove hgt x hxi
      have h2 : x ≤ bW j := (hspec j).2.2.2.1 x hxj
      exact (not_le_of_gt h1) h2
  -- Step 4: the back sets.
  let back : κ.ord.ToType → Set κ.ord.ToType := fun x =>
    {y | ∃ i j, i < j ∧ x ∈ W j ∧ y ∈ W i ∧ c s(x, y) = 0}
  have hback : ∀ x : κ.ord.ToType, #(back x) ≤ mu ρ := by
    intro x
    by_cases hx : x ∈ ⋃ i, W i
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      have hsub : back x ⊆ ⋃ i : Iio j, {y ∈ W i.1 | c s(x, y) = 0} := by
        intro y hy
        obtain ⟨i, j', hij, hxj', hyi, hxy⟩ := hy
        have hjeq : j' = j := by
          by_contra hne
          have hdis := hdisj hne
          exact (Set.disjoint_left.mp hdis hxj') hj
        subst hjeq
        exact Set.mem_iUnion.mpr ⟨⟨i, hij⟩, hyi, hxy⟩
      have hfiber : ∀ i : Iio j,
          #({y ∈ W i.1 | c s(x, y) = 0} : Set κ.ord.ToType) ≤ ρ := by
        intro i
        have hxb : bW i.1 < x := habove i.2 x hj
        have hlt := (hspec i.1).2.2.2.2 x hxb
        have heq : ({y ∈ W i.1 | c s(x, y) = 0} : Set κ.ord.ToType) =
            {w ∈ W i.1 | c s(w, x) = 0} := by
          ext y
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Sym2.eq_swap]; exact h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [Sym2.eq_swap]; exact h2⟩
        rw [heq]
        exact hlt.le
      calc #(back x) ≤
            #(⋃ i : Iio j, {y ∈ W i.1 | c s(x, y) = 0} : Set κ.ord.ToType) :=
            mk_le_mk_of_subset hsub
        _ ≤ #(Iio j) * ρ := EHR.mk_iUnion_le_mul _ hfiber
        _ ≤ tau * ρ := mul_le_mul' (mk_Iio_toType_lt j).le le_rfl
        _ ≤ mu ρ * mu ρ := mul_le_mul' tau_le_mu (le_max_right _ _)
        _ = mu ρ := mul_eq_self (aleph0_le_mu hρ)
    · have hempty : back x = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hy
        obtain ⟨i, j, hij, hxj, hyi, hxy⟩ := hy
        exact hx (Set.mem_iUnion.mpr ⟨j, hxj⟩)
      rw [hempty]
      simp
  obtain ⟨T, hTcard, hTmeet, hTfree⟩ :=
    EHR.exists_free_transversal (aleph0_le_mu hρ)
    back hback (by rw [mk_ord_toType]; exact tau_le_mu) W (fun i => by
      rw [(hspec i).2.1]
      exact Order.lt_succ _)
  choose x hx using hTmeet
  have hxT : ∀ i, x i ∈ T := fun i => (hx i).1
  have hxW : ∀ i, x i ∈ W i := fun i => (hx i).2
  have hxinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hdis := hdisj hne
    exact (Set.disjoint_left.mp hdis (hxW i)) (hij.symm ▸ hxW j)
  set X : Set κ.ord.ToType := Set.range x with hX
  have hXcard : #X = tau := by
    rw [hX, Cardinal.mk_range_eq x hxinj, mk_ord_toType]
  have hXpos : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → c s(a, b) ≠ 0 := by
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hfree := hTfree (x j) (hxT j) (x i) (hxT i)
        (fun h => hij (hxinj h.symm))
      intro hzero
      apply hfree
      exact ⟨i, j, hlt, hxW j, hxW i, by rw [Sym2.eq_swap]; exact hzero⟩
    · have hfree := hTfree (x i) (hxT i) (x j) (hxT j)
        (fun h => hij (hxinj h))
      intro hzero
      apply hfree
      exact ⟨j, i, hgt, hxW i, hxW j, hzero⟩
  have htriX : ∀ a b d : ↥X, a < b → b < d →
      (fun s => c (Sym2.map (↑) s)) s(a, b) =
        (fun s => c (Sym2.map (↑) s)) s(a, d) →
      (fun s => c (Sym2.map (↑) s)) s(a, d) =
        (fun s => c (Sym2.map (↑) s)) s(b, d) →
      (fun s => c (Sym2.map (↑) s)) s(a, d) = 0 := by
    intro a b d hab hbd h1 h2
    exact htri a.1 b.1 d.1 hab hbd h1 h2
  have hAX : #↥X = Order.succ (2 ^ ℵ₀) := by rw [hXcard]
  obtain ⟨H, hHcard, hHhom⟩ := exists_homogeneous_zero_or_triangle (A := ↥X)
    (le_rfl : ℵ₀ ≤ ℵ₀) hAX (fun s => c (Sym2.map (↑) s)) htriX
  obtain ⟨a, b, d, ha, hb, hd, hab, hbd⟩ :=
    exists_lt_chain_three (s := H) (by
      rw [hHcard]; exact Order.le_succ ℵ₀)
  have hab2 : a.1 < b.1 := hab
  have hne : a ≠ b := ne_of_lt hab
  have hzero2 : c s(a.1, b.1) = 0 := hHhom a ha b hb hne
  have hpos : c s(a.1, b.1) ≠ 0 :=
    hXpos a.1 a.2 b.1 b.2 (ne_of_lt hab2)
  exact hpos hzero2

#print axioms Erdos1218.bounded_neighborhood_transversal_obstruction

end Erdos1218
