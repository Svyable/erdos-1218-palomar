module

public import Erdos1218.SmallCofinality
public import Erdos1218.PrefixTree

/-!
# Reduction of negative triple partition relations to a prefix coloring

This module separates the generic transport from ordered triples to the
Formal Conjectures finite-set statement. The final prefix criterion is
conditional: constructing a coloring satisfying its hypotheses at the
1218 cardinal remains the open mathematical problem.
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Erdos1218.Research

/-- A rule on increasing triples witnesses the finite-set negative
partition relation if it has neither a full-sized zero-homogeneous family
nor a positive homogeneous increasing quadruple. -/
theorem negative_triples_of_ordered_rule {V : Type} [LinearOrder V]
    {μ κ : Cardinal.{0}} (hV : #V = μ)
    (c : V → V → V → Option (ℕ × Bool))
    (hlarge : ∀ H : Set V, #H = κ →
      ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, x < y ∧ y < z ∧ c x y z ≠ none)
    (hfour : ∀ w x y z : V, w < x → x < y → y < z →
      ∀ n : ℕ, ∀ b : Bool,
        c w x y = some (n,b) → c x y z = some (n,b) →
        c w y z = some (n,b) → c w x z = some (n,b) → False) :
    ¬ cardinalPartitionRel μ 3 ω (targets κ 4) := by
  classical
  letI : DecidableEq V := LinearOrder.toDecidableEq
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
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hn⟩ := hlarge H hcard
    have hh := congrArg (typein (α := (ω : Ordinal.{0}).ToType) (· < ·))
      (htr x y z hx hy hz hxy hyz)
    rw [typein_natColour, hi] at hh
    have hcode : tagCode (c x y z) = 0 := by exact_mod_cast hh
    exact hn (tagCode_injective (hcode.trans rfl))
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
      obtain ⟨n,b⟩ := ns
      exact hfour w x y z hwx hxy hyz n b hc
        (he2.trans hc) (he3.trans hc) (he4.trans hc)

/-- The sufficient prefix-sensitive criterion for a negative triple relation.
The two requirements are precisely positive-triangle avoidance along
prefix chains and a positive comparable pair in every family of realized
splits of a κ-sized branch family. -/
theorem negative_triples_of_prefix_rule {A : Type} [LinearOrder A]
    [WellFoundedLT A] [Nonempty A] {κ : Cardinal.{0}}
    (d : SplitNode A → SplitNode A → ℕ)
    (hsym : ∀ s t, d s t = d t s)
    (hTriangle : ∀ s t u, PrefixLt s t → PrefixLt t u → ∀ n : ℕ, n ≠ 0 →
      d s t = n → d s u = n → d t u = n → False)
    (havoid : ∀ H : Set (Lex (A → Bool)), #H = κ →
      ∃ s ∈ Splits H, ∃ t ∈ Splits H, PrefixLt s t ∧ d s t ≠ 0) :
    ¬ cardinalPartitionRel ((2 : Cardinal.{0}) ^ #A) 3 ω (targets κ 4) := by
  have hV : #(Lex (A → Bool)) = (2 : Cardinal.{0}) ^ #A := by
    rw [Cardinal.mk_congr ofLex]
    simp
  apply negative_triples_of_ordered_rule hV (prefixTriple d)
  · intro H hH
    obtain ⟨s,hs,t,ht,hst,hn⟩ := havoid H hH
    obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hh⟩ := comparable_splits_realized hs ht hst
    refine ⟨x,hx,y,hy,z,hz,hxy,hyz,?_⟩
    intro h0
    have he := (prefixTag_none d _ _).mp h0
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1,h2] at he
      exact hn he
    · rw [h1,h2] at he
      exact hn ((hsym s t).trans he)
  · intro w x y z hwx hxy hyz n b h1 h2 h3 h4
    exact prefixTriple_no_positive_four d hsym hTriangle hwx hxy hyz h1 h2 h3 h4

#print axioms negative_triples_of_ordered_rule
#print axioms negative_triples_of_prefix_rule

end Erdos1218.Research
