module

public import Erdos1218.RankMap

/-!
# Two-ended pair rules and coherent columns

Two separately tagged positive pair rules can be combined without
introducing a positive monochromatic four-set. The gluing lemma
isolates a sufficient local coherence condition on a zero family.
It is not a construction of such coherence on the successor cardinal.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Research

variable {V C : Type} [LinearOrder V]

/-- Positive colors remember which end of the triple supplied them. -/
def twoEndedRule (p : V → V → C) (c : C → C → ℕ)
    (x y z : V) : Option (ℕ × Bool) :=
  if c (p x y) (p x z) ≠ 0 then some (c (p x y) (p x z), false)
  else if c (p x z) (p y z) ≠ 0 then some (c (p x z) (p y z), true)
  else none

theorem twoEndedRule_none (p : V → V → C) (c : C → C → ℕ) (x y z : V) :
    twoEndedRule p c x y z = none ↔
      c (p x y) (p x z) = 0 ∧ c (p x z) (p y z) = 0 := by
  by_cases hu : c (p x y) (p x z) = 0 <;>
    by_cases hl : c (p x z) (p y z) = 0 <;>
    simp [twoEndedRule, hu, hl]

theorem twoEndedRule_some_upper (p : V → V → C) (c : C → C → ℕ)
    {x y z : V} {n : ℕ} (h : twoEndedRule p c x y z = some (n,false)) :
    n ≠ 0 ∧ c (p x y) (p x z) = n := by
  by_cases hu : c (p x y) (p x z) = 0
  · by_cases hl : c (p x z) (p y z) = 0 <;>
      simp [twoEndedRule, hu, hl] at h
  · have he : c (p x y) (p x z) = n := by
      simpa [twoEndedRule, hu] using h
    exact ⟨fun hn => hu (he.trans hn), he⟩

theorem twoEndedRule_some_lower (p : V → V → C) (c : C → C → ℕ)
    {x y z : V} {n : ℕ} (h : twoEndedRule p c x y z = some (n,true)) :
    n ≠ 0 ∧ c (p x z) (p y z) = n := by
  by_cases hu : c (p x y) (p x z) = 0
  · by_cases hl : c (p x z) (p y z) = 0
    · simp [twoEndedRule, hu, hl] at h
    · have he : c (p x z) (p y z) = n := by
        simpa [twoEndedRule, hu, hl] using h
      exact ⟨fun hn => hl (he.trans hn), he⟩
  · simp [twoEndedRule, hu] at h

/-- Three faces with the same tagged end are already enough to
contradict the positive triangle law of the pair target. -/
theorem twoEndedRule_no_four (p : V → V → C) (c : C → C → ℕ)
    (hTri : ∀ a b e : C, ∀ n : ℕ, n ≠ 0 →
      c a b = n → c a e = n → c b e = n → False)
    {w x y z : V} {n : ℕ} {b : Bool}
    (h1 : twoEndedRule p c w x y = some (n,b))
    (h2 : twoEndedRule p c x y z = some (n,b))
    (h3 : twoEndedRule p c w y z = some (n,b))
    (h4 : twoEndedRule p c w x z = some (n,b)) : False := by
  cases b
  · obtain ⟨hn, hxy⟩ := twoEndedRule_some_upper p c h1
    exact hTri (p w x) (p w y) (p w z) n hn hxy
      (twoEndedRule_some_upper p c h4).2
      (twoEndedRule_some_upper p c h3).2
  · obtain ⟨hn, hwx⟩ := twoEndedRule_some_lower p c h4
    exact hTri (p w z) (p x z) (p y z) n hn hwx
      (twoEndedRule_some_lower p c h3).2
      (twoEndedRule_some_lower p c h2).2

/-- A column injection and simultaneous pairwise realization of a
proposed limit labeling of H assemble a zero clique of size κ.
The realizations may depend on the pair of earlier vertices. -/
theorem zero_clique_of_coherent_columns {κ : Cardinal.{0}}
    (p : V → V → C) (c : C → C → ℕ) (H : Set V) (hH : #H = κ)
    (hsym : ∀ a b, c a b = c b a)
    (hinj : ∀ x y z : V, x < z → y < z → p x z = p y z → x = y)
    (hLower : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z →
      c (p x z) (p y z) = 0)
    (f : H → C)
    (hRealize : ∀ x y : H, ∃ z ∈ H, x.val < z ∧ y.val < z ∧
      p x.val z = f x ∧ p y.val z = f y) :
    ∃ S : Set C, #S = κ ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → c a b = 0 := by
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨z,hz,hxz,hyz,hx,hy⟩ := hRealize x y
    exact Subtype.ext (hinj x.val y.val z hxz hyz (hx.trans (he.trans hy.symm)))
  refine ⟨Set.range f, (Cardinal.mk_range_eq f hf).trans hH, ?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
  obtain ⟨z,hz,hxz,hyz,hx,hy⟩ := hRealize x y
  have hxy : x.val ≠ y.val := fun he => hne (congrArg f (Subtype.ext he))
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h := hLower x.val x.property y.val y.property z hz hlt hyz
    rwa [hx,hy] at h
  · have h := hLower y.val y.property x.val x.property z hz hgt hxz
    rw [hy,hx] at h
    exact (hsym (f x) (f y)).trans h

#print axioms twoEndedRule_none
#print axioms twoEndedRule_no_four
#print axioms zero_clique_of_coherent_columns

end Erdos1218.Research
