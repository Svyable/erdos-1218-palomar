module

public import Erdos1218.SpineComb

/-!
# Two-level comb for shallow-prefix colorings

This is the combinatorial core of the shallow-prefix/deep-length
obstruction in research/PREFIX-OBSTRUCTIONS.md. It assumes explicit
zero-star block data; the existence of those data at singular strong
limits is a separate cardinal partition argument.

AI-assisted development. No claim of a solution to corrected 1218.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

section TwoLevel

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]

/-- Flips at distinct root levels have different bits at the earlier root. -/
theorem flipBranch_ne_at_min (x : Lex (A → Bool)) {a b : A} (hab : a ≠ b) :
    ofLex (flipBranch x a) (min a b) ≠ ofLex (flipBranch x b) (min a b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [min_eq_left hlt.le, flipBranch_at, flipBranch_off x hab]
    cases ofLex x a <;> decide
  · rw [min_eq_right hgt.le, flipBranch_off x hab.symm, flipBranch_at]
    cases ofLex x b <;> decide

/-- Two more distant flips do not change the cross-group splitting node. -/
theorem splitNode_double_flips_cross (x : Lex (A → Bool)) {a b c e : A}
    (hab : a ≠ b) (hac : a < c) (hbc : b < c) (hae : a < e) (hbe : b < e)
    (h : flipBranch (flipBranch x a) c < flipBranch (flipBranch x b) e) :
    splitNode (flipBranch (flipBranch x a) c) (flipBranch (flipBranch x b) e) =
      prefixAt x (min a b) := by
  have hpreL (j : A) (hj : j < min a b) :
      ofLex (flipBranch (flipBranch x a) c) j = ofLex x j := by
    have hja : j < a := hj.trans_le (min_le_left _ _)
    rw [flipBranch_off _ (hja.trans hac).ne, flipBranch_off _ hja.ne]
  have hpreR (j : A) (hj : j < min a b) :
      ofLex (flipBranch (flipBranch x b) e) j = ofLex x j := by
    have hjb : j < b := hj.trans_le (min_le_right _ _)
    rw [flipBranch_off _ (hjb.trans hbe).ne, flipBranch_off _ hjb.ne]
  have hne : ofLex (flipBranch (flipBranch x a) c) (min a b) ≠
      ofLex (flipBranch (flipBranch x b) e) (min a b) := by
    rw [flipBranch_off _ ((min_le_left _ _).trans_lt hac).ne,
      flipBranch_off _ ((min_le_right _ _).trans_lt hbe).ne]
    exact flipBranch_ne_at_min x hab
  have hδ := firstDiff_eq_of_ne h (fun j hj => (hpreL j hj).trans (hpreR j hj).symm) hne
  unfold splitNode
  rw [hδ]
  exact prefixAt_eq hpreL

/-- Internal nodes in two distinct root cones cannot be comparable. -/
theorem internal_prefix_incomparable (x : Lex (A → Bool)) {a b c e : A}
    (hab : a ≠ b) (hac : a < c) (hbc : b < c) (hae : a < e) (hbe : b < e) :
    ¬ PrefixLt (prefixAt (flipBranch x a) c) (prefixAt (flipBranch x b) e) := by
  intro h
  have hc : min a b < c := (min_le_left _ _).trans_lt hac
  have he : min a b < e := (min_le_right _ _).trans_lt hbe
  have hh := h.2 (min a b) hc
  change (if min a b < c then ofLex (flipBranch x a) (min a b) else false) =
    (if min a b < e then ofLex (flipBranch x b) (min a b) else false) at hh
  rw [if_pos hc, if_pos he] at hh
  exact flipBranch_ne_at_min x hab hh

/-- The union of one-bit combs, each on a distinct one-bit offshoot. -/
def twoLevelComb {J : Type} (x : Lex (A → Bool)) (r : J → A)
    (L : J → Set A) : Set (Lex (A → Bool)) :=
  ⋃ j, flipBranch (flipBranch x (r j)) '' L j

/-- Every split is a root-spine node or an internal node of one group. -/
theorem splits_twoLevelComb {J : Type} (x : Lex (A → Bool)) (r : J → A)
    (hr : Function.Injective r) (L : J → Set A)
    (hAbove : ∀ j k, ∀ c ∈ L j, r k < c) {s : SplitNode A}
    (hs : s ∈ Splits (twoLevelComb x r L)) :
    (∃ a ∈ Set.range r, s = prefixAt x a) ∨
    (∃ j, ∃ c ∈ L j, s = prefixAt (flipBranch x (r j)) c) := by
  classical
  obtain ⟨u,hu,v,hv,huv,rfl⟩ := hs
  change u ∈ ⋃ j, flipBranch (flipBranch x (r j)) '' L j at hu
  change v ∈ ⋃ j, flipBranch (flipBranch x (r j)) '' L j at hv
  obtain ⟨j,huj⟩ := Set.mem_iUnion.mp hu
  obtain ⟨k,hvk⟩ := Set.mem_iUnion.mp hv
  obtain ⟨c,hc,rfl⟩ := huj
  obtain ⟨e,he,rfl⟩ := hvk
  by_cases hjk : j = k
  · subst k
    rw [splitNode_flips _ huv]
    refine Or.inr ⟨j,min c e,?_,rfl⟩
    rcases le_total c e with hh | hh
    · simpa only [min_eq_left hh] using hc
    · simpa only [min_eq_right hh] using he
  · rw [splitNode_double_flips_cross x (fun h => hjk (hr h))
      (hAbove j j c hc) (hAbove j k c hc) (hAbove k j e he)
      (hAbove k k e he) huv]
    refine Or.inl ⟨min (r j) (r k),?_,rfl⟩
    rcases le_total (r j) (r k) with hh | hh
    · rw [min_eq_left hh]
      exact ⟨j,rfl⟩
    · rw [min_eq_right hh]
      exact ⟨k,rfl⟩

/-- The local two-level comb obstruction. Zero root and internal chains,
plus a zero star across the spine and internal levels, force all realized
comparable splits to be zero for a shallow-prefix/deep-length rule. -/
theorem twoLevelComb_zero {J : Type} (x : Lex (A → Bool)) (r : J → A)
    (hr : Function.Injective r) (L : J → Set A)
    (hAbove : ∀ j k, ∀ c ∈ L j, r k < c)
    (d : SplitNode A → SplitNode A → ℕ)
    (hDepth : ∀ s t u, PrefixLt s t → PrefixLt s u → t.1 = u.1 → d s t = d s u)
    (hRoot : ∀ a ∈ Set.range r, ∀ b ∈ Set.range r, a < b →
      d (prefixAt x a) (prefixAt x b) = 0)
    (hInternal : ∀ j, ∀ c ∈ L j, ∀ e ∈ L j, c < e →
      d (prefixAt (flipBranch x (r j)) c) (prefixAt (flipBranch x (r j)) e) = 0)
    (hStar : ∀ j, ∀ a ∈ Set.range r, ∀ c ∈ L j,
      d (prefixAt x a) (prefixAt x c) = 0) :
    ∀ s ∈ Splits (twoLevelComb x r L), ∀ t ∈ Splits (twoLevelComb x r L),
      PrefixLt s t → d s t = 0 := by
  intro s hs t ht hst
  rcases splits_twoLevelComb x r hr L hAbove hs with ⟨a,ha,rfl⟩ | ⟨j,c,hc,rfl⟩ <;>
    rcases splits_twoLevelComb x r hr L hAbove ht with ⟨b,hb,rfl⟩ | ⟨k,e,he,rfl⟩
  · exact hRoot a ha b hb hst.1
  · obtain ⟨j,rfl⟩ := ha
    have hlt := hAbove k j e he
    have hsp : PrefixLt (prefixAt x (r j)) (prefixAt x e) :=
      prefixAt_lt hlt (fun _ _ => rfl)
    exact (hDepth _ _ _ hst hsp rfl).trans (hStar k _ ⟨j,rfl⟩ e he)
  · obtain ⟨k,rfl⟩ := hb
    exact ((hAbove j k c hc).not_gt hst.1).elim
  · by_cases hjk : j = k
    · subst k
      exact hInternal j c hc e he hst.1
    · exact (internal_prefix_incomparable x (fun h => hjk (hr h))
        (hAbove j j c hc) (hAbove j k c hc)
        (hAbove k j e he) (hAbove k k e he) hst).elim

/-- Cofinally large groups give enough branches, even without establishing
an exact cardinal sum. Extracting a subset of size κ preserves zero. -/
theorem twoLevelComb_zero_full_card {J : Type} {κ : Cardinal.{0}}
    (x : Lex (A → Bool)) (r : J → A) (L : J → Set A)
    (hsize : ∀ μ < κ, ∃ j, μ < #(L j))
    (d : SplitNode A → SplitNode A → ℕ)
    (hzero : ∀ s ∈ Splits (twoLevelComb x r L), ∀ t ∈ Splits (twoLevelComb x r L),
      PrefixLt s t → d s t = 0) :
    ∃ H : Set (Lex (A → Bool)), #H = κ ∧
      ∀ s ∈ Splits H, ∀ t ∈ Splits H, PrefixLt s t → d s t = 0 := by
  have hlarge : κ ≤ #(twoLevelComb x r L) := by
    by_contra! hlt
    obtain ⟨j,hj⟩ := hsize _ hlt
    have hsub : flipBranch (flipBranch x (r j)) '' L j ⊆ twoLevelComb x r L := by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨j,hy⟩
    have hh := Cardinal.mk_le_mk_of_subset hsub
    rw [spineComb_card] at hh
    exact (not_lt_of_ge hh) hj
  obtain ⟨H,hHsub,hH⟩ := Cardinal.le_mk_iff_exists_subset.mp hlarge
  have hmono : Splits H ⊆ Splits (twoLevelComb x r L) := by
    rintro s ⟨u,hu,v,hv,huv,hs⟩
    exact ⟨u,hHsub hu,v,hHsub hv,huv,hs⟩
  exact ⟨H,hH,fun s hs t ht hst => hzero s (hmono hs) t (hmono ht) hst⟩

end TwoLevel

#print axioms splitNode_double_flips_cross
#print axioms internal_prefix_incomparable
#print axioms splits_twoLevelComb
#print axioms twoLevelComb_zero
#print axioms twoLevelComb_zero_full_card

end Erdos1218.Research
