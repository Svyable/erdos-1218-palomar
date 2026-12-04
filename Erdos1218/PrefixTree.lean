module

public import Erdos1218.FirstDifference

/-!
# Prefix-sensitive negative stepping-up

A splitting node remembers the entire common binary prefix, not just its
length. The lemmas below identify the exact comparable-node condition
that gives a zero-homogeneous family of branches. They isolate a possible
route around the coordinate-only obstruction, not an existence proof for
the required coloring.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

section Prefix

variable {A : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]

/-- A coordinate together with its binary prefix, extended by zero above
the coordinate. Only nodes constructed by `prefixAt` are used. -/
abbrev SplitNode (A : Type) := A × (A → Bool)

def prefixAt (x : Lex (A → Bool)) (a : A) : SplitNode A :=
  (a, fun j => if j < a then ofLex x j else false)

theorem prefixAt_eq {x y : Lex (A → Bool)} {a : A}
    (h : ∀ j < a, ofLex x j = ofLex y j) : prefixAt x a = prefixAt y a := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases hj : j < a
    · simpa [prefixAt, hj] using h j hj
    · simp [prefixAt, hj]

noncomputable def splitNode (x y : Lex (A → Bool)) : SplitNode A :=
  prefixAt x (firstDiff x y)

/-- Proper prefix extension, expressed only on coordinates below the
shallower node. -/
def PrefixLt (s t : SplitNode A) : Prop :=
  s.1 < t.1 ∧ ∀ j < s.1, s.2 j = t.2 j

theorem prefixLt_trans {s t u : SplitNode A}
    (hst : PrefixLt s t) (htu : PrefixLt t u) : PrefixLt s u :=
  ⟨hst.1.trans htu.1, fun j hj => (hst.2 j hj).trans (htu.2 j (hj.trans hst.1))⟩

theorem prefixAt_lt {x y : Lex (A → Bool)} {a b : A} (hab : a < b)
    (h : ∀ j < a, ofLex x j = ofLex y j) :
    PrefixLt (prefixAt x a) (prefixAt y b) := by
  refine ⟨hab, ?_⟩
  intro j hj
  change j < a at hj
  simpa [prefixAt, hj, hj.trans hab] using h j hj

theorem splitNode_comparable {x y z : Lex (A → Bool)} (hxy : x < y) (hyz : y < z) :
    PrefixLt (splitNode x y) (splitNode y z) ∨
      PrefixLt (splitNode y z) (splitNode x y) := by
  rcases lt_or_gt_of_ne (adjacent_firstDiff_ne hxy hyz) with hlt | hgt
  · exact Or.inl (prefixAt_lt hlt (firstDiff_spec hxy).1)
  · exact Or.inr (prefixAt_lt hgt (fun j hj =>
      ((firstDiff_spec hxy).1 j (hj.trans hgt)).symm))

theorem splitNode_across_left {x y z : Lex (A → Bool)} (hxy : x < y) (hyz : y < z)
    (h : firstDiff x y < firstDiff y z) : splitNode x z = splitNode x y := by
  unfold splitNode
  rw [firstDiff_min hxy hyz, min_eq_left h.le]

theorem splitNode_across_right {x y z : Lex (A → Bool)} (hxy : x < y) (hyz : y < z)
    (h : firstDiff y z < firstDiff x y) : splitNode x z = splitNode y z := by
  unfold splitNode
  rw [firstDiff_min hxy hyz, min_eq_right h.le]
  exact prefixAt_eq (fun j hj => (firstDiff_spec hxy).1 j (hj.trans h))

/-- The splitting nodes actually realized by distinct branches of H. -/
def Splits (H : Set (Lex (A → Bool))) : Set (SplitNode A) :=
  {s | ∃ x ∈ H, ∃ y ∈ H, x < y ∧ splitNode x y = s}

/-- Every comparable pair of genuine splits is realized by two successive
splits in some sorted triple of H. The root split supplies a branch on the
side opposite the deeper split. -/
theorem comparable_splits_realized {H : Set (Lex (A → Bool))} {s t : SplitNode A}
    (hs : s ∈ Splits H) (ht : t ∈ Splits H) (hst : PrefixLt s t) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧
      ((splitNode x y = s ∧ splitNode y z = t) ∨
        (splitNode x y = t ∧ splitNode y z = s)) := by
  obtain ⟨u,hu,v,hv,huv,rfl⟩ := hs
  obtain ⟨x,hx,y,hy,hxy,rfl⟩ := ht
  let a := firstDiff u v
  let b := firstDiff x y
  have hab : a < b := hst.1
  have hpre : ∀ j < a, ofLex u j = ofLex x j := by
    intro j hj
    have h := hst.2 j hj
    simpa [splitNode, prefixAt, a, b, hj, hj.trans hab] using h
  have hxy_a := (firstDiff_spec hxy).1 a hab
  have hu0 : ofLex u a = false := (firstDiff_spec huv).2.1
  have hv1 : ofLex v a = true := (firstDiff_spec huv).2.2
  cases hxa : ofLex x a
  · have hya : ofLex y a = false := hxy_a.symm.trans hxa
    have hyv_pre : ∀ j < a, ofLex y j = ofLex v j := fun j hj =>
      ((firstDiff_spec hxy).1 j (hj.trans hab)).symm.trans
        ((hpre j hj).symm.trans ((firstDiff_spec huv).1 j hj))
    have hyv : y < v := lex_lt_of_bits hyv_pre hya hv1
    have hδ : firstDiff y v = a := firstDiff_eq hyv hyv_pre hya hv1
    have hs' : splitNode y v = splitNode u v := by
      unfold splitNode
      rw [hδ]
      exact prefixAt_eq (fun j hj =>
        ((firstDiff_spec hxy).1 j (hj.trans hab)).symm.trans (hpre j hj).symm)
    exact ⟨x,hx,y,hy,v,hv,hxy,hyv,Or.inr ⟨rfl,hs'⟩⟩
  · have hux : u < x := lex_lt_of_bits hpre hu0 hxa
    have hδ : firstDiff u x = a := firstDiff_eq hux hpre hu0 hxa
    have hs' : splitNode u x = splitNode u v := by
      unfold splitNode
      rw [hδ]
    exact ⟨u,hu,x,hx,y,hy,hux,hxy,Or.inl ⟨hs',rfl⟩⟩

/-- For a symmetric node coloring, zero-homogeneity on sorted triples is
equivalent to zero on all proper comparable pairs of realized splits. -/
theorem zero_triples_iff_zero_comparable (d : SplitNode A → SplitNode A → ℕ)
    (hsym : ∀ s t, d s t = d t s) (H : Set (Lex (A → Bool))) :
    (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
      d (splitNode x y) (splitNode y z) = 0) ↔
    (∀ s ∈ Splits H, ∀ t ∈ Splits H, PrefixLt s t → d s t = 0) := by
  constructor
  · intro h s hs t ht hst
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hh⟩ := comparable_splits_realized hs ht hst
    have h0 := h x hx y hy z hz hxy hyz
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rwa [h1,h2] at h0
    · rw [h1,h2] at h0
      exact (hsym s t).trans h0
  · intro h x hx y hy z hz hxy hyz
    have hs : splitNode x y ∈ Splits H := ⟨x,hx,y,hy,hxy,rfl⟩
    have ht : splitNode y z ∈ Splits H := ⟨y,hy,z,hz,hyz,rfl⟩
    rcases splitNode_comparable hxy hyz with hst | hts
    · exact h _ hs _ ht hst
    · exact (hsym _ _).trans (h _ ht _ hs hts)

/-- A direction-tagged node coloring. -/
def prefixTag (d : SplitNode A → SplitNode A → ℕ) (s t : SplitNode A) :
    Option (ℕ × Bool) :=
  if d s t = 0 then none else some (d s t, decide (s.1 < t.1))

theorem prefixTag_none (d : SplitNode A → SplitNode A → ℕ) (s t : SplitNode A) :
    prefixTag d s t = none ↔ d s t = 0 := by
  by_cases h : d s t = 0 <;> simp [prefixTag, h]

theorem prefixTag_some {d : SplitNode A → SplitNode A → ℕ}
    {s t : SplitNode A} {n : ℕ} {b : Bool} (h : prefixTag d s t = some (n,b)) :
    d s t = n ∧ decide (s.1 < t.1) = b := by
  by_cases hz : d s t = 0
  · simp [prefixTag,hz] at h
  · simpa [prefixTag,hz] using h

noncomputable def prefixTriple (d : SplitNode A → SplitNode A → ℕ)
    (x y z : Lex (A → Bool)) : Option (ℕ × Bool) :=
  prefixTag d (splitNode x y) (splitNode y z)

/-- Triangle avoidance is needed only on chains of actual prefixes,
not on all pairs of coordinates or all pairs of nodes. -/
theorem prefixTriple_no_positive_four (d : SplitNode A → SplitNode A → ℕ)
    (hsym : ∀ s t, d s t = d t s)
    (hTriangle : ∀ s t u, PrefixLt s t → PrefixLt t u → ∀ n : ℕ, n ≠ 0 →
      d s t = n → d s u = n → d t u = n → False)
    {w x y z : Lex (A → Bool)} (hwx : w < x) (hxy : x < y) (hyz : y < z)
    {n : ℕ} {b : Bool}
    (h1 : prefixTriple d w x y = some (n,b))
    (h2 : prefixTriple d x y z = some (n,b))
    (h3 : prefixTriple d w y z = some (n,b))
    (h4 : prefixTriple d w x z = some (n,b)) : False := by
  unfold prefixTriple at h1 h2 h3 h4
  obtain ⟨hd1,hb1⟩ := prefixTag_some h1
  obtain ⟨hd2,hb2⟩ := prefixTag_some h2
  have hn : n ≠ 0 := by
    intro he
    have hh := (prefixTag_none d _ _).2 (hd1.trans he)
    rw [h1] at hh
    contradiction
  have hdir := hb1.trans hb2.symm
  change decide (firstDiff w x < firstDiff x y) =
    decide (firstDiff x y < firstDiff y z) at hdir
  by_cases hab : firstDiff w x < firstDiff x y
  · have hbc : firstDiff x y < firstDiff y z := by simpa [hab] using hdir.symm
    have hs : PrefixLt (splitNode w x) (splitNode x y) :=
      prefixAt_lt hab (firstDiff_spec hwx).1
    have ht : PrefixLt (splitNode x y) (splitNode y z) :=
      prefixAt_lt hbc (firstDiff_spec hxy).1
    rw [splitNode_across_left hwx hxy hab] at h3
    exact hTriangle _ _ _ hs ht n hn hd1 (prefixTag_some h3).1 hd2
  · have hbc : ¬ firstDiff x y < firstDiff y z := by simpa [hab] using hdir.symm
    have hba : firstDiff x y < firstDiff w x :=
      lt_of_le_of_ne (le_of_not_gt hab) (adjacent_firstDiff_ne hwx hxy).symm
    have hcb : firstDiff y z < firstDiff x y :=
      lt_of_le_of_ne (le_of_not_gt hbc) (adjacent_firstDiff_ne hxy hyz).symm
    have hs : PrefixLt (splitNode y z) (splitNode x y) :=
      prefixAt_lt hcb (fun j hj => ((firstDiff_spec hxy).1 j (hj.trans hcb)).symm)
    have ht : PrefixLt (splitNode x y) (splitNode w x) :=
      prefixAt_lt hba (fun j hj => ((firstDiff_spec hwx).1 j (hj.trans hba)).symm)
    rw [splitNode_across_right hxy hyz hcb] at h4
    exact hTriangle _ _ _ hs ht n hn ((hsym _ _).trans hd2)
      ((hsym _ _).trans (prefixTag_some h4).1) ((hsym _ _).trans hd1)

/-- The set of coordinate levels at which H genuinely splits. -/
def SplitLevels (H : Set (Lex (A → Bool))) : Set A :=
  {a | ∃ x ∈ H, ∃ y ∈ H, x < y ∧ firstDiff x y = a}

theorem splitLevels_card_bound (H : Set (Lex (A → Bool))) :
    #H ≤ (2 : Cardinal.{0}) ^ #(SplitLevels H) := by
  let f : H → SplitLevels H → Bool := fun x a => ofLex x.val a.val
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rcases lt_trichotomy x.val y.val with hlt | hh | hgt
    · have hm : firstDiff x.val y.val ∈ SplitLevels H :=
        ⟨x.val,x.property,y.val,y.property,hlt,rfl⟩
      have h := congrFun he ⟨firstDiff x.val y.val,hm⟩
      change ofLex x.val (firstDiff x.val y.val) =
        ofLex y.val (firstDiff x.val y.val) at h
      rw [(firstDiff_spec hlt).2.1,(firstDiff_spec hlt).2.2] at h
      contradiction
    · exact hh
    · have hm : firstDiff y.val x.val ∈ SplitLevels H :=
        ⟨y.val,y.property,x.val,x.property,hgt,rfl⟩
      have h := congrFun he ⟨firstDiff y.val x.val,hm⟩
      change ofLex x.val (firstDiff y.val x.val) =
        ofLex y.val (firstDiff y.val x.val) at h
      rw [(firstDiff_spec hgt).2.2,(firstDiff_spec hgt).2.1] at h
      contradiction
  exact (Cardinal.mk_le_of_injective hf).trans_eq (by simp [Cardinal.mk_arrow])

theorem full_card_splitLevels {κ : Cardinal.{0}} (hκ : κ.IsStrongLimit)
    (hA : #A = κ) (H : Set (Lex (A → Bool))) (hH : #H = κ) :
    #(SplitLevels H) = κ := by
  apply le_antisymm ((Cardinal.mk_set_le _).trans_eq hA)
  by_contra! h
  have hb := splitLevels_card_bound H
  rw [hH] at hb
  exact (not_le_of_gt (hκ.isStrongPrelimit h)) hb

end Prefix

#print axioms comparable_splits_realized
#print axioms zero_triples_iff_zero_comparable
#print axioms prefixTriple_no_positive_four
#print axioms full_card_splitLevels

end Erdos1218.Research
