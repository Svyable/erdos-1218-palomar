module

public import Mathlib

/-!
# Local compatibility-cover and typed coding lemmas

The local core of research/STATIONARY-CODING-COUNTERMODEL.md.
No stationarity, cardinal arithmetic, or hitting hypothesis is proved here.
-/

@[expose] public section

namespace Erdos1218

/-- A positive triple forces its first vertex into the left type and its
second into the disjoint right type. Two consecutive positive triples
are therefore impossible, a fortiori a positive monochromatic four-set. -/
theorem no_consecutive_positive_of_disjoint_types {V : Type*}
    (d : V → V → V → ℕ) (L R : V → Prop)
    (hdisj : ∀ x, L x → R x → False)
    (hpos : ∀ x y z, d x y z ≠ 0 → L x ∧ R y)
    (w x y z : V) (h₁ : d w x y ≠ 0) (h₂ : d x y z ≠ 0) :
    False :=
  hdisj x (hpos x y z h₂).1 (hpos w x y h₁).2

/-- If a set of pair coordinates reads all bits of an injective code,
the profile on those coordinates uniquely determines the vertex. -/
theorem eq_of_code_coordinates {V I B : Type*}
    (d : V → V → V → B) (f : V → I → B)
    (a b : I → V) (hf : Function.Injective f)
    (hread : ∀ z i, d (a i) (b i) z = f z i)
    (z w : V) (hagree : ∀ i, d (a i) (b i) z = d (a i) (b i) w) :
    z = w := by
  apply hf
  funext i
  exact (hread z i).symm.trans ((hagree i).trans (hread w i))

/-- A nonzero completion value cannot have the inactive tag. If all
three pair tags agree and a common active tag certifies a nonzero
threefold meet, the zero-meet safety constraint is contradictory. -/
theorem false_of_compatible_completion_tags {B C : Type*}
    [SemilatticeInf B] [OrderBot B]
    (a b c : B) (i j k : Option C)
    (ha : a ≠ ⊥)
    (hinactive : i = none → a = ⊥)
    (hij : i = j) (hik : i = k)
    (hcompat : ∀ t, i = some t → j = some t → k = some t →
      (a ⊓ b) ⊓ c ≠ ⊥)
    (hsafe : (a ⊓ b) ⊓ c = ⊥) :
    False := by
  cases h : i with
  | none => exact ha (hinactive h)
  | some t =>
    exact hcompat t h (hij.symm.trans h) (hik.symm.trans h) hsafe

/-- The compression inference for a single increasing triple. The
hypotheses are explicit local activity and safety conditions, plus
a three-wise-compatible covering certificate for its active tag. -/
theorem zero_of_compatible_completion_profile {V B C : Type*}
    [SemilatticeInf B] [OrderBot B]
    (d : V → V → V → ℕ) (v : ℕ → V → V → B)
    (q : V → V → ℕ → Option C) (x y z : V)
    (hactive : d x y z ≠ 0 → v (d x y z) x y ≠ ⊥)
    (hinactive : ∀ n, q x y n = none → v n x y = ⊥)
    (hcompat : ∀ n t, q x y n = some t → q x z n = some t →
      q y z n = some t → (v n x y ⊓ v n x z) ⊓ v n y z ≠ ⊥)
    (hsafe : d x y z ≠ 0 →
      (v (d x y z) x y ⊓ v (d x y z) x z) ⊓ v (d x y z) y z = ⊥)
    (hxyxz : q x y = q x z) (hxyyz : q x y = q y z) :
    d x y z = 0 := by
  by_contra hn
  exact false_of_compatible_completion_tags
    (v (d x y z) x y) (v (d x y z) x z) (v (d x y z) y z)
    (q x y (d x y z)) (q x z (d x y z)) (q y z (d x y z))
    (hactive hn) (hinactive _) (congrFun hxyxz _) (congrFun hxyyz _)
    (hcompat _) (hsafe hn)

end Erdos1218

#print axioms Erdos1218.no_consecutive_positive_of_disjoint_types
#print axioms Erdos1218.eq_of_code_coordinates
#print axioms Erdos1218.false_of_compatible_completion_tags
#print axioms Erdos1218.zero_of_compatible_completion_profile
