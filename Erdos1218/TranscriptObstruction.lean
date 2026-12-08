module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.WellFounded

/-!
# Color transcript tree for a pair coloring

The combinatorial part of the direct obstruction to Theorem A′. The
domination of all transcripts and extraction of a bounded zero-index
subsequence are explicit hypotheses here; their cardinal/cofinality
specializations are separate obligations. No strong-limit or GCH
assumption, nor any partition theorem, is used in this module.

See research/BOUNDED-NEIGHBORHOOD-OBSTRUCTION.md.
-/

@[expose] public section

open Set

namespace Erdos1218.Transcript

universe u

variable {V I : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I]

abbrev Prefix (I : Type u) [Preorder I] : Type u := Σ i : I, Iio i → ℕ

/-- Candidate vertices match the transcript of all earlier pivots. -/
def candidates (c : Sym2 V → ℕ) (guide : V → I → ℕ)
    (i : I) (prev : ∀ j, j < i → V) : Set V :=
  {y | ∀ j (hj : j < i), prev j hj < y ∧
    c s(prev j hj, y) = guide (prev j hj) j}

noncomputable def pick (fallback : V) (A : Set V) : V := by
  classical
  exact if h : A.Nonempty then wellFounded_lt.min A h else fallback

theorem pick_mem (fallback : V) (A : Set V) (h : A.Nonempty) :
    pick fallback A ∈ A := by
  classical
  rw [pick, dite_eq_left h]
  exact wellFounded_lt.min_mem A h

noncomputable def pivot (c : Sym2 V → ℕ) (fallback : V)
    (guide : V → I → ℕ) : I → V :=
  wellFounded_lt.fix (fun i prev => pick fallback (candidates c guide i prev))

def atStage (c : Sym2 V → ℕ) (fallback : V)
    (guide : V → I → ℕ) (i : I) : Set V :=
  candidates c guide i (fun j _ => pivot c fallback guide j)

theorem pivot_eq (c : Sym2 V → ℕ) (fallback : V)
    (guide : V → I → ℕ) (i : I) :
    pivot c fallback guide i = pick fallback (atStage c fallback guide i) :=
  WellFounded.fix_eq wellFounded_lt _ i

/-- Only earlier transcript values affect the candidate set at this stage. -/
theorem stage_eq_of_prefix (c : Sym2 V → ℕ) (fallback : V)
    (guide : V → I → ℕ) (n : I → ℕ) (i : I) :
    (∀ j, j < i → n j = guide (pivot c fallback guide j) j) →
    atStage c fallback (fun _ j => n j) i = atStage c fallback guide i := by
  let wf : WellFounded (fun a b : I => a < b) := wellFounded_lt
  refine wf.induction (C := fun i =>
    (∀ j, j < i → n j = guide (pivot c fallback guide j) j) →
      atStage c fallback (fun _ j => n j) i = atStage c fallback guide i) i ?_
  intro i ih hn
  have hp (j : I) (hj : j < i) :
      pivot c fallback (fun _ k => n k) j = pivot c fallback guide j := by
    rw [pivot_eq c fallback (fun _ k => n k) j, pivot_eq c fallback guide j,
      ih j hj (fun k hk => hn k (hk.trans hj))]
  ext y
  change (∀ j, j < i → _) ↔ (∀ j, j < i → _)
  constructor
  · intro hy j hj
    have h := hy j hj
    change pivot c fallback (fun _ k => n k) j < y ∧
      c s(pivot c fallback (fun _ k => n k) j, y) = n j at h
    rw [hp j hj, hn j hj] at h
    exact h
  · intro hy j hj
    change pivot c fallback (fun _ k => n k) j < y ∧
      c s(pivot c fallback (fun _ k => n k) j, y) = n j
    rw [hp j hj, hn j hj]
    exact hy j hj

noncomputable def extend (t : Prefix I) (j : I) : ℕ := by
  classical
  exact if h : j < t.1 then t.2 ⟨j, h⟩ else 0

noncomputable def prefixOf (c : Sym2 V → ℕ) (fallback : V) (guide : V → I → ℕ)
    (i : I) : Prefix I :=
  ⟨i, fun j => guide (pivot c fallback guide j.1) j.1⟩

theorem canonical_stage_eq (c : Sym2 V → ℕ) (fallback : V)
    (guide : V → I → ℕ) (i : I) :
    atStage c fallback (fun _ j => extend (prefixOf c fallback guide i) j) i =
      atStage c fallback guide i := by
  apply stage_eq_of_prefix
  intro j hj
  classical
  simp only [extend, prefixOf]
  exact dif_pos hj

def UnboundedAbove (A : Set V) : Prop := ∀ b : V, ∃ y ∈ A, b < y

noncomputable def boundOr (fallback : V) (A : Set V) : V := by
  classical
  exact if h : ∃ b : V, ∀ y ∈ A, y ≤ b then h.choose else fallback

theorem le_boundOr (fallback : V) (A : Set V)
    (h : ∃ b : V, ∀ y ∈ A, y ≤ b) {y : V} (hy : y ∈ A) :
    y ≤ boundOr fallback A := by
  classical
  rw [boundOr, dite_eq_left h]
  exact h.choose_spec y hy

/-- If the set of all proper transcripts can be dominated, there is an
end-homogeneous pivot sequence with an unbounded candidate set at each stage. -/
theorem unbounded_path (c : Sym2 V → ℕ) (fallback : V)
    (hdom : ∀ f : Prefix I → V, ∃ x : V, ∀ t, f t < x) :
    ∃ x : V, ∃ p : I → V, StrictMono p ∧ (∀ i, p i < x) ∧
      (∀ i j, i < j → c s(p i, p j) = c s(p i, x)) ∧
      ∀ i : I, ∀ b : V, ∃ y : V, b < y ∧
        ∀ j, j < i → p j < y ∧ c s(p j, y) = c s(p j, x) := by
  classical
  let A (t : Prefix I) := atStage c fallback (fun _ j => extend t j) t.1
  obtain ⟨x, hx⟩ := hdom (fun t => max (pick fallback (A t)) (boundOr fallback (A t)))
  let g : V → I → ℕ := fun a _ => c s(a, x)
  let p := pivot c fallback g
  let t (i : I) := prefixOf c fallback g i
  have hA (i : I) : A (t i) = atStage c fallback g i :=
    canonical_stage_eq c fallback g i
  have hp (i : I) : p i = pick fallback (A (t i)) := by
    change pivot c fallback g i = _
    rw [pivot_eq, hA]
  have hpx (i : I) : p i < x := by
    rw [hp]
    exact (le_max_left _ _).trans_lt (hx (t i))
  have hxmem (i : I) : x ∈ atStage c fallback g i := by
    intro j hj
    exact ⟨hpx j, rfl⟩
  have hp_mem (i : I) : p i ∈ atStage c fallback g i := by
    change pivot c fallback g i ∈ _
    rw [pivot_eq]
    exact pick_mem _ _ ⟨x, hxmem i⟩
  have hunb (i : I) : UnboundedAbove (atStage c fallback g i) := by
    by_contra h
    have hb : ∃ b : V, ∀ y ∈ atStage c fallback g i, y ≤ b := by
      unfold UnboundedAbove at h
      push_neg at h
      exact h
    rw [← hA i] at hb
    have hxA : x ∈ A (t i) := by rw [hA]; exact hxmem i
    exact (not_lt_of_ge (le_boundOr fallback _ hb hxA))
      ((le_max_right _ _).trans_lt (hx (t i)))
  refine ⟨x, p, ?_, hpx, ?_, ?_⟩
  · intro i j hij
    exact (hp_mem j i hij).1
  · intro i j hij
    exact (hp_mem j i hij).2
  · intro i b
    obtain ⟨y, hy, hby⟩ := hunb i b
    exact ⟨y, hby, hy⟩

/-- Positive colors cannot repeat on an end-homogeneous path if positive
monochromatic triangles are forbidden. -/
theorem positive_injective (c : Sym2 V → ℕ) (x : V) (p : I → V)
    (hmono : StrictMono p) (hpx : ∀ i, p i < x)
    (hend : ∀ i j, i < j → c s(p i, p j) = c s(p i, x))
    (htri : ∀ a b d : V, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0) :
    Set.InjOn (fun i => c s(p i, x)) {i | c s(p i, x) ≠ 0} := by
  intro i hi j hj he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hi (htri _ _ _ (hmono hij) (hpx j) (hend i j hij) he)
  · exact hj (htri _ _ _ (hmono hji) (hpx i) (hend j i hji) he.symm)

/-- Abstract transcript obstruction. The two explicit hypotheses describe
the cardinal/cofinality facts required of the chosen index well-order.
The output is a zero-homogeneous sequence with a strict upper bound and
unbounded common zero-neighbors above that bound. -/
theorem zero_clique_unbounded {J : Type u} [LinearOrder J]
    (c : Sym2 V → ℕ) (fallback : V)
    (hdom : ∀ f : Prefix I → V, ∃ x : V, ∀ t, f t < x)
    (hzeros : ∀ n : I → ℕ, Set.InjOn n {i | n i ≠ 0} →
      ∃ e : J → I, StrictMono e ∧ ∃ i : I, ∀ j, e j < i ∧ n (e j) = 0)
    (htri : ∀ a b d : V, a < b → b < d →
      c s(a, b) = c s(a, d) → c s(a, d) = c s(b, d) → c s(a, d) = 0) :
    ∃ w : J → V, StrictMono w ∧
      (∀ j k, j < k → c s(w j, w k) = 0) ∧
      ∃ upper : V, (∀ j, w j < upper) ∧
        ∀ b : V, ∃ y : V, b < y ∧ upper < y ∧ ∀ j, c s(w j, y) = 0 := by
  obtain ⟨x, p, hp, hpx, hend, hpath⟩ := unbounded_path c fallback hdom
  obtain ⟨e, he, i, hz⟩ := hzeros (fun j => c s(p j, x))
    (positive_injective c x p hp hpx hend htri)
  refine ⟨p ∘ e, hp.comp he, ?_, p i, ?_, ?_⟩
  · intro j k hjk
    exact (hend (e j) (e k) (he hjk)).trans (hz j).2
  · intro j
    exact hp (hz j).1
  · intro b
    obtain ⟨y, hy, hall⟩ := hpath i (max b (p i))
    refine ⟨y, (le_max_left _ _).trans_lt hy, (le_max_right _ _).trans_lt hy, ?_⟩
    intro j
    exact (hall (e j) (hz j).1).2.trans (hz j).2

end Erdos1218.Transcript

#print axioms Erdos1218.Transcript.unbounded_path
#print axioms Erdos1218.Transcript.zero_clique_unbounded
