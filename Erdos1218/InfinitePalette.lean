module

public import Erdos1218.PrefixReduction

/-!
# Small-cofinality negative triples for arbitrary infinite palettes

This generalizes the countable construction of SmallCofinality.lean.
The threshold is the power set of the palette cardinal, rather than
the continuum. No GCH hypothesis is used. The large-cofinality case of
corrected 1218 is still outside the range.

The mathematical construction is classical in spirit and related to
the small-cofinality cases discussed in aiXiv:2612.01035. No priority
claim is made.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

/-- First difference of unequal codewords; equality is distinguished. -/
noncomputable def streamColourOf {I P : Type} [LinearOrder P] [WellFoundedLT P] [Nonempty P]
    (f : I → Lex (P → Bool)) (i j : I) : Option P := by
  classical
  exact if f i < f j then some (firstDiff (f i) (f j))
    else if f j < f i then some (firstDiff (f j) (f i)) else none

theorem streamColourOf_none {I P : Type} [LinearOrder P] [WellFoundedLT P] [Nonempty P]
    {f : I → Lex (P → Bool)} (hf : Function.Injective f) (i j : I) :
    streamColourOf f i j = none ↔ i = j := by
  classical
  rcases lt_trichotomy (f i) (f j) with h | h | h
  · have hne : i ≠ j := fun he => h.ne (congrArg f he)
    unfold streamColourOf
    rw [if_pos h]
    simp [hne]
  · have he := hf h
    subst j
    unfold streamColourOf
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  · have hne : i ≠ j := fun he => h.ne' (congrArg f he)
    unfold streamColourOf
    rw [if_neg (not_lt_of_gt h), if_pos h]
    simp [hne]

theorem streamColourOf_some_ne {I P : Type} [LinearOrder P] [WellFoundedLT P] [Nonempty P]
    {f : I → Lex (P → Bool)} {i j : I} {n : P} (h : streamColourOf f i j = some n) :
    ofLex (f i) n ≠ ofLex (f j) n := by
  classical
  by_cases hlt : f i < f j
  · have he : firstDiff (f i) (f j) = n := by simpa [streamColourOf,hlt] using h
    obtain ⟨_,h1,h2⟩ := firstDiff_spec hlt
    rw [he] at h1 h2
    rw [h1,h2]
    decide
  · by_cases hgt : f j < f i
    · have he : firstDiff (f j) (f i) = n := by simpa [streamColourOf,hlt,hgt] using h
      obtain ⟨_,h1,h2⟩ := firstDiff_spec hgt
      rw [he] at h1 h2
      rw [h1,h2]
      decide
    · simp [streamColourOf,hlt,hgt] at h

theorem streamColourOf_no_triangle {I P : Type} [LinearOrder P] [WellFoundedLT P] [Nonempty P]
    (f : I → Lex (P → Bool)) (i j k : I) (n : P)
    (h1 : streamColourOf f i j = some n) (h2 : streamColourOf f i k = some n)
    (h3 : streamColourOf f j k = some n) : False := by
  have ha := streamColourOf_some_ne h1
  have hb := streamColourOf_some_ne h2
  have hc := streamColourOf_some_ne h3
  cases hi : ofLex (f i) n <;> cases hj : ofLex (f j) n <;>
    cases hk : ofLex (f k) n <;> simp_all

/-- Keep the distinguished zero and attach a direction to every
nonzero color. -/
def taggedColourOf {A P : Type} [LinearOrder A] (d : A → A → Option P) (a b : A) :
    Option (P × Bool) := (d a b).map (fun n => (n, decide (a < b)))

theorem taggedColourOf_none {A P : Type} [LinearOrder A] (d : A → A → Option P) (a b : A) :
    taggedColourOf d a b = none ↔ d a b = none := by
  cases hd : d a b <;> simp [taggedColourOf,hd]

theorem taggedColourOf_some {A P : Type} [LinearOrder A] {d : A → A → Option P}
    {a b : A} {n : P} {s : Bool} (h : taggedColourOf d a b = some (n,s)) :
    d a b = some n ∧ decide (a < b) = s := by
  cases hd : d a b <;> simp_all [taggedColourOf]

theorem no_tagged_positive_quadruple_of {A P : Type} [LinearOrder A]
    (d : A → A → Option P)
    (hTriangle : ∀ a b c n, a ≠ b → a ≠ c → b ≠ c →
      d a b = some n → d a c = some n → d b c = some n → False)
    {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) {n : P} {s : Bool}
    (h012 : taggedColourOf d a b = some (n,s))
    (h123 : taggedColourOf d b c = some (n,s))
    (h023 : taggedColourOf d (min a b) c = some (n,s))
    (h013 : taggedColourOf d a (min b c) = some (n,s)) : False := by
  obtain ⟨h1,hs1⟩ := taggedColourOf_some h012
  obtain ⟨h2,hs2⟩ := taggedColourOf_some h123
  have hdir := hs1.trans hs2.symm
  by_cases hlt : a < b
  · have hlt' : b < c := by simpa [hlt] using hdir.symm
    have h3 : d a c = some n := by
      simpa only [min_eq_left hlt.le] using (taggedColourOf_some h023).1
    exact hTriangle a b c n hab (hlt.trans hlt').ne hbc h1 h3 h2
  · have hlt' : ¬ b < c := by simpa [hlt] using hdir.symm
    have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    have hcb : c < b := lt_of_le_of_ne (le_of_not_gt hlt') hbc.symm
    have h3 : d a c = some n := by
      simpa only [min_eq_right hcb.le] using (taggedColourOf_some h013).1
    exact hTriangle a b c n hab (hcb.trans hba).ne' hbc h1 h3 h2

noncomputable def deltaTripleOf {A P : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]
    (d : A → A → Option P) (x y z : Lex (A → Bool)) : Option (P × Bool) :=
  taggedColourOf d (firstDiff x y) (firstDiff y z)

theorem deltaTripleOf_no_four {A P : Type} [LinearOrder A] [WellFoundedLT A] [Nonempty A]
    (d : A → A → Option P)
    (hTriangle : ∀ a b c n, a ≠ b → a ≠ c → b ≠ c →
      d a b = some n → d a c = some n → d b c = some n → False)
    {w x y z : Lex (A → Bool)} (hwx : w < x) (hxy : x < y) (hyz : y < z)
    {n : P} {s : Bool}
    (h012 : deltaTripleOf d w x y = some (n,s))
    (h123 : deltaTripleOf d x y z = some (n,s))
    (h023 : deltaTripleOf d w y z = some (n,s))
    (h013 : deltaTripleOf d w x z = some (n,s)) : False := by
  unfold deltaTripleOf at h012 h123 h023 h013
  rw [firstDiff_min hwx hxy] at h023
  rw [firstDiff_min hxy hyz] at h013
  exact no_tagged_positive_quadruple_of d hTriangle (adjacent_firstDiff_ne hwx hxy)
    (adjacent_firstDiff_ne hxy hyz) h012 h123 h023 h013

/-- One distinguished infinite target, and target four for every
other member of an arbitrary ordinal palette. -/
noncomputable def targetsAt {γ : Ordinal.{0}} (zero : γ.ToType) (κ : Cardinal.{0}) :
    γ.ToType → Cardinal.{0} := by
  classical
  exact fun i => if i = zero then κ else 4

def sortedTripleOf {V P : Type} [LinearOrder V] (c : V → V → V → Option (P × Bool))
    (s : Finset V) : Option (P × Bool) :=
  match s.sort with
  | [x,y,z] => c x y z
  | _ => none

theorem sortedTripleOf_eq {V P : Type} [LinearOrder V] (c : V → V → V → Option (P × Bool))
    {x y z : V} (hxy : x < y) (hyz : y < z) : sortedTripleOf c {x,y,z} = c x y z := by
  classical
  have hxz := hxy.trans hyz
  have h1 : ({y,z} : Finset V).sort = [y,z] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp [hyz.le]) (by simp [hyz.ne]), Finset.sort_singleton]
  have h2 : ({x,y,z} : Finset V).sort = [x,y,z] := by
    rw [Finset.sort_insert (· ≤ ·) (by simp [hxy.le,hxz.le])
      (by simp [hxy.ne,hxz.ne]),h1]
  simp [sortedTripleOf,h2]

/-- Transport an ordered triple rule through a zero-preserving palette
embedding. -/
theorem negative_triples_of_ordered_rule_palette {V P : Type} [LinearOrder V]
    {μ κ : Cardinal.{0}} (hV : #V = μ) {γ : Ordinal.{0}} (zero : γ.ToType)
    (encode : Option (P × Bool) → γ.ToType) (he : Function.Injective encode)
    (hzero : encode none = zero) (c : V → V → V → Option (P × Bool))
    (hlarge : ∀ H : Set V, #H = κ →
      ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧ c x y z ≠ none)
    (hfour : ∀ w x y z : V, w < x → x < y → y < z →
      ∀ n : P, ∀ b : Bool,
        c w x y = some (n,b) → c x y z = some (n,b) →
        c w y z = some (n,b) → c w x z = some (n,b) → False) :
    ¬ cardinalPartitionRel μ 3 γ (targetsAt zero κ) := by
  classical
  letI : DecidableEq V := LinearOrder.toDecidableEq
  let col : {s : Finset V // s.card = 3} → γ.ToType :=
    fun s => encode (sortedTripleOf c s.val)
  intro h
  obtain ⟨i,H,hH,hhom⟩ := h V hV col
  have htr (x y z : V) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H)
      (hxy : x < y) (hyz : y < z) : encode (c x y z) = i := by
    have hs : ({x,y,z} : Finset V).card = 3 :=
      Finset.card_eq_three.mpr ⟨x,y,z,hxy.ne,(hxy.trans hyz).ne,hyz.ne,rfl⟩
    have hsub : (↑({x,y,z} : Finset V) : Set V) ⊆ H := by
      intro w hw
      simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hh := hhom {x,y,z} hs hsub
    change encode (sortedTripleOf c {x,y,z}) = i at hh
    erw [sortedTripleOf_eq c hxy hyz] at hh
    exact hh
  by_cases hi : i = zero
  · have hcard : #H = κ := by simpa [targetsAt,hi] using hH
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hn⟩ := hlarge H hcard
    exact hn (he ((htr x y z hx hy hz hxy hyz).trans (hi.trans hzero.symm)))
  · have hcard : #H = (4 : ℕ) := by simpa [targetsAt,hi] using hH
    obtain ⟨w,hw,x,hx,y,hy,z,hz,hwx,hxy,hyz⟩ := ordered_four_of_card hcard
    have h1 := htr w x y hw hx hy hwx hxy
    have h2 := htr x y z hx hy hz hxy hyz
    have h3 := htr w y z hw hy hz (hwx.trans hxy) hyz
    have h4 := htr w x z hw hx hz hwx (hxy.trans hyz)
    have he2 := he (h2.trans h1.symm)
    have he3 := he (h3.trans h1.symm)
    have he4 := he (h4.trans h1.symm)
    cases hc : c w x y with
    | none =>
      apply hi
      rw [hc,hzero] at h1
      exact h1.symm
    | some ns =>
      obtain ⟨n,b⟩ := ns
      exact hfour w x y z hwx hxy hyz n b hc
        (he2.trans hc) (he3.trans hc) (he4.trans hc)

/-- An infinite palette absorbs the direction tag and zero without
increasing its cardinality. -/
theorem exists_tag_encoding (P : Type) (hP : ℵ₀ ≤ #P) (zero : P) :
    ∃ e : Option (P × Bool) ≃ P, e none = zero := by
  classical
  have htwo : (2 : Cardinal.{0}) ≤ #P := (show (2 : Cardinal.{0}) ≤ ℵ₀ by simp).trans hP
  have hc : #(Option (P × Bool)) = #P := by
    rw [Cardinal.mk_option,Cardinal.mk_prod,Cardinal.mk_bool]
    simp only [Cardinal.lift_id]
    rw [Cardinal.mul_eq_left hP htwo (by norm_num)]
    exact Cardinal.add_one_of_aleph0_le hP
  let e : Option (P × Bool) ≃ P := (Cardinal.eq.mp hc).some
  refine ⟨e.trans (Equiv.swap (e none) zero),?_⟩
  simp

/-- Small block spaces and a palette large enough to distinguish the
blocks by binary codewords suffice for a negative triple relation. -/
theorem negative_triples_of_small_blocks_palette {A I : Type} [LinearOrder A]
    [WellFoundedLT A] [Nonempty A] {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ)
    {γ : Ordinal.{0}} (hγ : ℵ₀ ≤ #γ.ToType) (zero : γ.ToType)
    (p : A → I) (f : I → γ.ToType → Bool) (hf : Function.Injective f)
    (hsmall : ∀ i, (2 : Cardinal.{0}) ^ #({a : A | p a = i} : Set A) < κ) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ #A) 3 γ (targetsAt zero κ) := by
  classical
  haveI : Nonempty γ.ToType := ⟨zero⟩
  let f' : I → Lex (γ.ToType → Bool) := fun i => toLex (f i)
  have hf' : Function.Injective f' := toLex.injective.comp hf
  let d : A → A → Option γ.ToType := fun a b => streamColourOf f' (p a) (p b)
  have hV : #(Lex (A → Bool)) = (2 : Cardinal.{0}) ^ #A := by
    rw [Cardinal.mk_congr ofLex]
    simp
  obtain ⟨e,he⟩ := exists_tag_encoding γ.ToType hγ zero
  apply negative_triples_of_ordered_rule_palette hV zero e e.injective he (deltaTripleOf d)
  · intro H hH
    by_contra! hbad
    have hn : ∃ x ∈ H, ∃ y ∈ H, x < y := by
      by_contra! hn
      have hsub : H.Subsingleton := fun x hx y hy =>
        le_antisymm (le_of_not_gt (hn y hy x hx)) (le_of_not_gt (hn x hx y hy))
      have hle := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
      rw [hH] at hle
      exact (not_le_of_gt (one_lt_aleph0.trans_le hκ)) hle
    have hz : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
        p (firstDiff x y) = p (firstDiff y z) := by
      intro x hx y hy z hz hxy hyz
      have hh := (taggedColourOf_none d _ _).mp (hbad x hx y hy z hz hxy hyz)
      exact (streamColourOf_none hf' _ _).mp hh
    obtain ⟨i,hi⟩ := common_block_card_bound p H hn hz
    rw [hH] at hi
    exact (not_le_of_gt (hsmall i)) hi
  · intro w x y z hwx hxy hyz n s h1 h2 h3 h4
    exact deltaTripleOf_no_four d
      (fun a b c n _ _ _ ha hb hc => streamColourOf_no_triangle f' (p a) (p b) (p c)
        n ha hb hc) hwx hxy hyz h1 h2 h3 h4

/-- General infinite-palette constructive theorem: the power set of
the palette cardinal bounds the cofinality, not the continuum alone. -/
theorem negative_triples_of_small_cofinality_palette (κ : Cardinal.{0})
    (hκ : κ.IsStrongLimit) (γ : Ordinal.{0}) (hγ : ℵ₀ ≤ #γ.ToType)
    (zero : γ.ToType) (hcof : κ.ord.cof ≤ (2 : Cardinal.{0}) ^ #γ.ToType) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ κ) 3 γ (targetsAt zero κ) := by
  classical
  let A := κ.ord.ToType
  have hA : #A = κ := Cardinal.mk_ord_toType _
  haveI : Nonempty A := Cardinal.mk_ne_zero_iff.mp (hA ▸ hκ.ne_zero)
  obtain ⟨S,hS,hSc⟩ := Order.exists_cof_eq A
  change #S = Order.cof κ.ord.ToType at hSc
  rw [Ordinal.cof_toType] at hSc
  let p : A → S := fun x => ⟨(hS x).choose,(hS x).choose_spec.1⟩
  have hp (x : A) : x ≤ (p x).val := (hS x).choose_spec.2
  have hle : #S ≤ #(γ.ToType → Bool) := by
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
        (by rw [hA,type_toType])
        (by rw [hA]; exact hκ.aleph0_le)
      simpa only [hA] using h
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt hbound
  have h := negative_triples_of_small_blocks_palette hκ.aleph0_le hγ zero p f f.injective hsmall
  rwa [hA] at h

#print axioms streamColourOf_no_triangle
#print axioms no_tagged_positive_quadruple_of
#print axioms deltaTripleOf_no_four
#print axioms negative_triples_of_ordered_rule_palette
#print axioms exists_tag_encoding
#print axioms negative_triples_of_small_blocks_palette
#print axioms negative_triples_of_small_cofinality_palette

end Erdos1218.Research
