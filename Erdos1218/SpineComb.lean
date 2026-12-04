module

public import Erdos1218.PrefixTree
public import Erdos1218.PairCanonization

/-!
# Spine-comb obstruction for prefix-sensitive rules

Every set of levels on a single binary spine is exactly the splitting
pattern (up to possibly omitting a last level) of its one-bit flips.
Thus a full-cardinality zero chain already defeats a proposed prefix
coloring. In particular, a node labeling with fewer labels than the
cofinality cannot work if equal labels force zero.

This is a restriction on a construction method, not a resolution of 1218.
AI-assisted proof draft; check CI and axioms before using.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

section Spine

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]

/-- Flip exactly one coordinate of a binary branch. -/
def flipBranch (x : Lex (A → Bool)) (a : A) : Lex (A → Bool) :=
  toLex (Function.update (ofLex x) a (!ofLex x a))

theorem flipBranch_at (x : Lex (A → Bool)) (a : A) :
    ofLex (flipBranch x a) a = !ofLex x a := by
  simp [flipBranch]

theorem flipBranch_off (x : Lex (A → Bool)) {a j : A} (h : j ≠ a) :
    ofLex (flipBranch x a) j = ofLex x j := by
  simp [flipBranch, Function.update_of_ne h]

theorem flipBranch_injective (x : Lex (A → Bool)) : Function.Injective (flipBranch x) := by
  intro a b h
  by_contra hab
  have he := congrArg (fun y : Lex (A → Bool) => ofLex y a) h
  rw [flipBranch_at, flipBranch_off x hab] at he
  cases hb : ofLex x a <;> simp [hb] at he

/-- The first-difference characterization without having to specify the
bits individually. The lexicographic order already determines their order. -/
theorem firstDiff_eq_of_ne {x y : Lex (A → Bool)} (h : x < y) {a : A}
    (hpre : ∀ j < a, ofLex x j = ofLex y j)
    (hne : ofLex x a ≠ ofLex y a) : firstDiff x y = a := by
  obtain ⟨hp,hx,hy⟩ := firstDiff_spec h
  rcases lt_trichotomy (firstDiff x y) a with hlt | he | hgt
  · have hh := hpre _ hlt
    rw [hx,hy] at hh
    contradiction
  · exact he
  · exact (hne (hp _ hgt)).elim

/-- The split of two single-bit flips lies on the original spine. -/
theorem splitNode_flips (x : Lex (A → Bool)) {a b : A}
    (h : flipBranch x a < flipBranch x b) :
    splitNode (flipBranch x a) (flipBranch x b) = prefixAt x (min a b) := by
  have hab : a ≠ b := fun he => h.ne (congrArg (flipBranch x) he)
  have hpre (j : A) (hj : j < min a b) :
      ofLex (flipBranch x a) j = ofLex (flipBranch x b) j := by
    rw [flipBranch_off x (hj.trans_le (min_le_left _ _)).ne,
      flipBranch_off x (hj.trans_le (min_le_right _ _)).ne]
  have hne : ofLex (flipBranch x a) (min a b) ≠
      ofLex (flipBranch x b) (min a b) := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [min_eq_left hlt.le, flipBranch_at, flipBranch_off x hab]
      cases ofLex x a <;> decide
    · rw [min_eq_right hgt.le, flipBranch_off x hab.symm, flipBranch_at]
      cases ofLex x b <;> decide
  unfold splitNode
  rw [firstDiff_eq_of_ne h hpre hne]
  exact prefixAt_eq (fun j hj => flipBranch_off x (hj.trans_le (min_le_left _ _)).ne)

/-- The one-bit flips of a set of levels preserve cardinality. -/
theorem spineComb_card (x : Lex (A → Bool)) (S : Set A) :
    #(flipBranch x '' S) = #S :=
  Cardinal.mk_image_eq (flipBranch_injective x)

/-- All genuine splits of the comb belong to the selected spine nodes. -/
theorem splits_spineComb (x : Lex (A → Bool)) (S : Set A) :
    Splits (flipBranch x '' S) ⊆ (prefixAt x) '' S := by
  rintro s ⟨u,hu,v,hv,huv,rfl⟩
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  rw [splitNode_flips x huv]
  refine ⟨min a b, ?_, rfl⟩
  rcases le_total a b with h | h
  · simpa only [min_eq_left h] using ha
  · simpa only [min_eq_right h] using hb

/-- Any full-size zero chain on one spine yields a full-size family of
branches all of whose comparable split pairs are zero. -/
theorem spine_zero_comb (d : SplitNode A → SplitNode A → ℕ)
    (x : Lex (A → Bool)) (S : Set A)
    (hz : ∀ a ∈ S, ∀ b ∈ S, a < b → d (prefixAt x a) (prefixAt x b) = 0) :
    ∀ s ∈ Splits (flipBranch x '' S), ∀ t ∈ Splits (flipBranch x '' S),
      PrefixLt s t → d s t = 0 := by
  intro s hs t ht hst
  obtain ⟨a,ha,rfl⟩ := splits_spineComb x S hs
  obtain ⟨b,hb,rfl⟩ := splits_spineComb x S ht
  exact hz a ha b hb hst.1

/-- The zero-chain obstruction directly contradicts the avoidance
hypothesis of the prefix-sensitive criterion. -/
theorem spine_zero_obstruction {κ : Cardinal.{0}} (d : SplitNode A → SplitNode A → ℕ)
    (x : Lex (A → Bool)) (S : Set A) (hS : #S = κ)
    (hz : ∀ a ∈ S, ∀ b ∈ S, a < b → d (prefixAt x a) (prefixAt x b) = 0)
    (havoid : ∀ H : Set (Lex (A → Bool)), #H = κ →
      ∃ s ∈ Splits H, ∃ t ∈ Splits H, PrefixLt s t ∧ d s t ≠ 0) : False := by
  obtain ⟨s,hs,t,ht,hst,hn⟩ := havoid (flipBranch x '' S) ((spineComb_card x S).trans hS)
  exact hn (spine_zero_comb d x S hz s hs t ht hst)

/-- Even prefix-dependent labels cannot work if there are fewer than
cf κ labels and equal labels force zero. A constant-label set of κ
levels on any spine exists by the cofinal pigeonhole theorem. -/
theorem small_label_obstruction {C : Type} {κ : Cardinal.{0}}
    (hA : #A = κ) (hκ : ℵ₀ ≤ κ) (hC : #C < κ.ord.cof)
    (label : SplitNode A → C) (d : SplitNode A → SplitNode A → ℕ)
    (hzero : ∀ s t, label s = label t → d s t = 0)
    (x : Lex (A → Bool))
    (havoid : ∀ H : Set (Lex (A → Bool)), #H = κ →
      ∃ s ∈ Splits H, ∃ t ∈ Splits H, PrefixLt s t ∧ d s t ≠ 0) : False := by
  let f : A → C := fun a => label (prefixAt x a)
  obtain ⟨c,hc⟩ := infinite_pigeonhole_card f κ hA.ge hκ hC
  let S : Set A := f ⁻¹' {c}
  have hS : #S = κ := le_antisymm ((Cardinal.mk_set_le S).trans_eq hA) hc
  apply spine_zero_obstruction d x S hS _ havoid
  intro a ha b hb _
  apply hzero
  change f a = c at ha
  change f b = c at hb
  exact ha.trans hb.symm

end Spine

#print axioms flipBranch_injective
#print axioms splitNode_flips
#print axioms spine_zero_obstruction
#print axioms small_label_obstruction

end Erdos1218.Research
