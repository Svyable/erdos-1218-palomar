module

public import Mathlib
public import Erdos1218.FirstDifference
public import Erdos1218.PairBridge

/-!
# Negative triples for strong limits of small cofinality

A constructive theorem in the small-cofinality range. This is distinct
from the corrected 1218 case, whose cofinality is too large under GCH.
The proof is based on the root-split argument and direction tagging.
All claims in this module require CI replay.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

/-- The first differing bit of two distinct binary streams, plus one;
zero is reserved for equality. -/
noncomputable def streamColour {I : Type} (f : I → ℕ → Bool) (i j : I) : ℕ := by
  classical
  exact if h : f i ≠ f j then Nat.find (Function.ne_iff.mp h) + 1 else 0

theorem streamColour_zero_iff {I : Type} {f : I → ℕ → Bool}
    (hf : Function.Injective f) (i j : I) : streamColour f i j = 0 ↔ i = j := by
  classical
  unfold streamColour
  split
  · rename_i h
    have hne : i ≠ j := fun he => h (congrArg f he)
    simp [hne]
  · rename_i h
    simp [hf (not_ne_iff.mp h)]

theorem streamColour_bit_ne {I : Type} (f : I → ℕ → Bool) {i j : I} {n : ℕ}
    (h : streamColour f i j = n + 1) : f i n ≠ f j n := by
  classical
  unfold streamColour at h
  split at h
  · rename_i hne
    have hn : Nat.find (Function.ne_iff.mp hne) = n := by omega
    exact hn ▸ Nat.find_spec (Function.ne_iff.mp hne)
  · omega

theorem streamColour_no_triangle {I : Type} (f : I → ℕ → Bool)
    (i j k : I) (n : ℕ) (hn : n ≠ 0)
    (h1 : streamColour f i j = n) (h2 : streamColour f i k = n)
    (h3 : streamColour f j k = n) : False := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n-1, by omega⟩
  have ha := streamColour_bit_ne f h1
  have hb := streamColour_bit_ne f h2
  have hc := streamColour_bit_ne f h3
  cases hi : f i m <;> cases hj : f j m <;> cases hk : f k m <;> simp_all

/-- An explicit zero-preserving injective encoding of the tagged colors. -/
def tagCode : Option (ℕ × Bool) → ℕ
  | none => 0
  | some (n, false) => 2*n+1
  | some (n, true) => 2*n+2

theorem tagCode_injective : Function.Injective tagCode := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => rcases b with ⟨n,s⟩; cases s <;> simp [tagCode] at h <;> omega
  | some a =>
    rcases a with ⟨m,t⟩
    cases b with
    | none => cases t <;> simp [tagCode] at h <;> omega
    | some b =>
      rcases b with ⟨n,s⟩
      cases t <;> cases s <;> simp [tagCode] at h <;> congr <;> omega

section Sorted

variable {V : Type} [LinearOrder V]

/-- Extend a rule on ordered triples to the three-element finite sets. -/
def sortedTripleRule (c : V → V → V → Option (ℕ × Bool))
    (s : Finset V) : Option (ℕ × Bool) :=
  match s.sort with
  | [x,y,z] => c x y z
  | _ => none

theorem sortedTripleRule_eq (c : V → V → V → Option (ℕ × Bool))
    {x y z : V} (hxy : x < y) (hyz : y < z) :
    sortedTripleRule c {x,y,z} = c x y z := by
  classical
  have hxz := hxy.trans hyz
  have h1 : ({y,z} : Finset V).sort = [y,z] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp [hyz.le]) (by simp [hyz.ne]), Finset.sort_singleton]
  have h2 : ({x,y,z} : Finset V).sort = [x,y,z] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp [hxy.le, hxz.le])
      (by simp [hxy.ne, hxz.ne]), h1]
  simp [sortedTripleRule, h2]

theorem ordered_four_of_card {H : Set V} (hH : #H = (4 : ℕ)) :
    ∃ w ∈ H, ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, w < x ∧ x < y ∧ y < z := by
  classical
  obtain ⟨t, ht, htc⟩ := mk_set_eq_nat_iff_finset.mp hH
  let e := t.orderIsoOfFin htc
  have h01 : e (0 : Fin 4) < e 1 := e.strictMono (by decide)
  have h12 : e (1 : Fin 4) < e 2 := e.strictMono (by decide)
  have h23 : e (2 : Fin 4) < e 3 := e.strictMono (by decide)
  refine ⟨(e 0).val, ht ▸ (e 0).property, (e 1).val, ht ▸ (e 1).property,
    (e 2).val, ht ▸ (e 2).property, (e 3).val, ht ▸ (e 3).property, ?_, ?_, ?_⟩
  · exact h01
  · exact h12
  · exact h23

end Sorted

/-- A block partition with small binary function spaces and at most
continuum-many indices yields the required negative triple relation.
This formulation isolates the cardinal arithmetic from the coloring. -/
theorem negative_triples_of_small_blocks {A I : Type} [LinearOrder A]
    [WellFoundedLT A] [Nonempty A] {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    (p : A → I) (f : I → ℕ → Bool) (hf : Function.Injective f)
    (hsmall : ∀ i, (2 : Cardinal.{0}) ^ #({a : A | p a = i} : Set A) < κ) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ #A) 3 ω (targets κ 4) := by
  classical
  let V := Lex (A → Bool)
  letI : LinearOrder V := inferInstanceAs (LinearOrder (Lex (A → Bool)))
  letI : DecidableEq V := LinearOrder.toDecidableEq
  have hV : #V = (2 : Cardinal.{0}) ^ #A := by
    rw [show #V = #(A → Bool) from Cardinal.mk_congr ofLex]
    simp [Cardinal.mk_arrow]
  let d : A → A → ℕ := fun a b => streamColour f (p a) (p b)
  let c : V → V → V → Option (ℕ × Bool) := deltaTriple d
  let col : {s : Finset V // s.card = 3} → (ω : Ordinal.{0}).ToType :=
    fun s => natColour (tagCode (sortedTripleRule c s.val))
  intro h
  obtain ⟨i,H,hH,hhom⟩ := h V hV col
  have htr (x y z : V) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : x < y) (hyz : y < z) :
      natColour (tagCode (c x y z)) = i := by
    have hs : ({x,y,z} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨x,y,z,hxy.ne,(hxy.trans hyz).ne,hyz.ne,rfl⟩
    have hsub : (↑({x,y,z} : Finset V) : Set V) ⊆ H := by
      intro w hw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hh := hhom {x,y,z} hs hsub
    change natColour (tagCode (sortedTripleRule c {x,y,z})) = i at hh
    erw [sortedTripleRule_eq c hxy hyz] at hh
    exact hh
  by_cases hi : typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0
  · have hcard : #H = κ := by simpa [targets, hi] using hH
    have hn : ∃ x ∈ H, ∃ y ∈ H, x < y := by
      by_contra! hn
      have hsub : H.Subsingleton := fun x hx y hy =>
        le_antisymm (le_of_not_gt (hn y hy x hx)) (le_of_not_gt (hn x hx y hy))
      have hle := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
      rw [hcard] at hle
      exact (not_le_of_gt (one_lt_aleph0.trans_le hκ)) hle
    have hzero : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
        p (firstDiff x y) = p (firstDiff y z) := by
      intro x hx y hy z hz hxy hyz
      have hh := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·))
        (htr x y z hx hy hz hxy hyz)
      rw [typein_natColour, hi] at hh
      have hcode : tagCode (c x y z) = 0 := by exact_mod_cast hh
      have hc0 : c x y z = none := tagCode_injective (hcode.trans rfl)
      have hd0 : d (firstDiff x y) (firstDiff y z) = 0 :=
        (taggedColour_eq_none _ _ _).mp hc0
      exact (streamColour_zero_iff hf _ _).mp hd0
    obtain ⟨j,hj⟩ := common_block_card_bound p H hn hzero
    rw [hcard] at hj
    exact (not_le_of_gt (hsmall j)) hj
  · have hcard : #H = (4 : ℕ) := by simpa [targets, hi] using hH
    obtain ⟨w,hw,x,hx,y,hy,z,hz,hwx,hxy,hyz⟩ := ordered_four_of_card hcard
    have h1 := htr w x y hw hx hy hwx hxy
    have h2 := htr x y z hx hy hz hxy hyz
    have h3 := htr w y z hw hy hz (hwx.trans hxy) hyz
    have h4 := htr w x z hw hx hz hwx (hxy.trans hyz)
    have he2 := tagCode_injective (natColour_injective (h2.trans h1.symm))
    have he3 := tagCode_injective (natColour_injective (h3.trans h1.symm))
    have he4 := tagCode_injective (natColour_injective (h4.trans h1.symm))
    cases hc : c w x y with
    | none =>
      apply hi
      rw [← h1, hc, show tagCode none = 0 from rfl, typein_natColour, Nat.cast_zero]
    | some ns =>
      obtain ⟨n,s⟩ := ns
      have hnn : n ≠ 0 := by
        intro he
        subst n
        have hzero := (taggedColour_eq_some hc).1
        have hn := (taggedColour_eq_none d _ _).2 hzero
        change c w x y = none at hn
        rw [hc] at hn
        contradiction
      exact deltaTriple_no_positive_quadruple d
        (fun a b c n _ _ _ hn ha hb hc => streamColour_no_triangle f (p a) (p b) (p c)
          n hn ha hb hc) hwx hxy hyz hnn hc
        (he2.trans hc) (he3.trans hc) (he4.trans hc)

/-- The full constructive small-cofinality theorem. -/
theorem negative_triples_of_small_cofinality (κ : Cardinal.{0})
    (hκ : κ.IsStrongLimit) (hcof : κ.ord.cof ≤ (2 : Cardinal.{0}) ^ ℵ₀) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ κ) 3 ω (targets κ 4) := by
  classical
  let A := κ.ord.ToType
  have hA : #A = κ := Cardinal.mk_ord_toType _
  haveI : Nonempty A := Cardinal.mk_ne_zero_iff.mp (hA ▸ hκ.ne_zero)
  obtain ⟨S,hS,hSc⟩ := Order.exists_cof_eq A
  change #S = Order.cof κ.ord.ToType at hSc
  rw [Ordinal.cof_toType] at hSc
  let p : A → S := fun x => ⟨(hS x).choose, (hS x).choose_spec.1⟩
  have hp (x : A) : x ≤ (p x).val := (hS x).choose_spec.2
  have hle : #S ≤ #(ℕ → Bool) := by
    rw [hSc]
    simpa [Cardinal.mk_arrow] using hcof
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  have hsmall (i : S) : (2 : Cardinal.{0}) ^ #({a : A | p a = i} : Set A) < κ := by
    apply hκ.isStrongPrelimit
    have hsub : {a : A | p a = i} ⊆ Iic i.val := by
      intro x hx
      have h := hp x
      change p x = i at hx
      rwa [hx] at h
    have hbound : #(Iic i.val : Set A) < κ := by
      have h := Cardinal.mk_Iic_lt i.val
        (by rw [hA, type_toType])
        (by rw [hA]; exact hκ.aleph0_le)
      simpa only [hA] using h
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hbound
  have h := negative_triples_of_small_blocks hκ.aleph0_le p f f.injective hsmall
  rwa [hA] at h

#print axioms streamColour_no_triangle
#print axioms tagCode_injective
#print axioms negative_triples_of_small_blocks
#print axioms negative_triples_of_small_cofinality

end Erdos1218.Research
