module

public import Mathlib

/-!
# Local activation: the delta-system inference

The cardinal delta-system construction and recursive thinning remain paper
arguments in research/LOCAL-ACTIVATION-DELTA-SYSTEM.md.
This module isolates the local logic after that thinning.
-/

@[expose] public section

namespace Erdos1218

/-- A label outside the root of a delta-system occurs in at most one petal. -/
theorem eq_of_common_nonroot_label {V L : Type*}
    (M : V → Set L) (R : Set L)
    (hdelta : ∀ z w, z ≠ w → M z ∩ M w = R)
    (z w : V) (a : L) (hz : a ∈ M z) (hw : a ∈ M w)
    (ha : a ∉ R) : z = w := by
  by_contra hne
  apply ha
  rw [← hdelta z w hne]
  exact ⟨hz, hw⟩

/-- Once nonroot activations are avoided, the triple colour is determined
by root membership of its pair labels. -/
theorem eq_of_root_activation {L : Type*}
    (R M N : Set L) (p : ℕ → L) (a b : ℕ)
    (hRM : R ⊆ M) (hRN : R ⊆ N)
    (hM : ∀ n, n ≠ 0 → (a = n ↔ p n ∈ M))
    (hN : ∀ n, n ≠ 0 → (b = n ↔ p n ∈ N))
    (havoidM : ∀ n, n ≠ 0 → p n ∈ M → p n ∈ R)
    (havoidN : ∀ n, n ≠ 0 → p n ∈ N → p n ∈ R) :
    a = b := by
  by_cases ha : a = 0
  · by_contra hne
    have hb : b ≠ 0 := by
      intro h
      exact hne (ha.trans h.symm)
    have hp : p b ∈ N := (hN b hb).mp rfl
    exact hne ((hM b hb).mpr (hRM (havoidN b hb hp)))
  · have hp : p a ∈ M := (hM a ha).mp rfl
    exact ((hN a ha).mpr (hRN (havoidM a ha hp))).symm

/-- Distinct nonzero elements with zero pairwise meet need distinct tags
in any compatible cover (where equal tags certify nonzero meet). -/
theorem injective_of_incompatible_cover {I B C : Type*}
    [SemilatticeInf B] [OrderBot B]
    (v : I → B) (tag : I → C)
    (hdisj : ∀ i j, i ≠ j → v i ⊓ v j = ⊥)
    (hcompat : ∀ i j, tag i = tag j → v i ⊓ v j ≠ ⊥) :
    Function.Injective tag := by
  intro i j h
  by_contra hne
  exact hcompat i j h (hdisj i j hne)

end Erdos1218

#print axioms Erdos1218.eq_of_common_nonroot_label
#print axioms Erdos1218.eq_of_root_activation
#print axioms Erdos1218.injective_of_incompatible_cover
