module

public import Mathlib

/-!
# Pair-transitivity defects

The finite local core of a sufficient reduction for corrected Erdős 1218.
The existence of a family of maps hitting every large set is NOT asserted.
See research/PAIR-TRANSITIVITY-DEFECTS.md.
-/

@[expose] public section

namespace Erdos1218

/-- The two adjacent pair labels agree but the shortcut has a different label. -/
def pairDefect {V A : Type*} (p : V → V → A) (x y z : V) : Prop :=
  p x y = p y z ∧ p x z ≠ p x y

/-- Three specific faces already contradict a defect of the same map. -/
theorem no_three_pairDefects_left {V A : Type*} (p : V → V → A)
    (w x y z : V) (h₁ : pairDefect p w x y)
    (h₂ : pairDefect p w y z) (h₃ : pairDefect p x y z) : False := by
  exact h₁.2 (h₂.1.trans (h₃.1.symm.trans h₁.1.symm))

/-- The other forbidden three-face pattern. -/
theorem no_three_pairDefects_right {V A : Type*} (p : V → V → A)
    (w x y z : V) (h₁ : pairDefect p w x y)
    (h₂ : pairDefect p w x z) (h₃ : pairDefect p x y z) : False := by
  exact h₃.2 (h₂.1.symm.trans h₁.1)

/-- Positive tags may refer to distinct pair maps. The soundness condition alone
    forbids a common positive tag on these three faces, hence on four faces. -/
theorem no_three_same_defect_tag {V A C : Type*} (p : C → V → V → A)
    (d : V → V → V → Option C)
    (hsound : ∀ a b c n, d a b c = some n → pairDefect (p n) a b c)
    (w x y z : V) (n : C)
    (h₁ : d w x y = some n) (h₂ : d w y z = some n)
    (h₃ : d x y z = some n) : False :=
  no_three_pairDefects_left (p n) w x y z
    (hsound w x y n h₁) (hsound w y z n h₂) (hsound x y z n h₃)

/-- Zero denotes no defect; a positive value records the least witness index. -/
noncomputable def firstDefect {V A : Type*} (p : ℕ → V → V → A)
    (x y z : V) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, pairDefect (p n) x y z then Nat.find h + 1 else 0

theorem firstDefect_zero_iff {V A : Type*} (p : ℕ → V → V → A)
    (x y z : V) :
    firstDefect p x y z = 0 ↔ ∀ n, ¬ pairDefect (p n) x y z := by
  classical
  unfold firstDefect
  by_cases h : ∃ n : ℕ, pairDefect (p n) x y z
  · rw [dif_pos h]
    constructor
    · intro hz
      omega
    · intro hn
      exact (hn _ (Nat.find_spec h)).elim
  · rw [dif_neg h]
    exact ⟨fun _ n hn => h ⟨n, hn⟩, fun _ => rfl⟩

theorem firstDefect_sound {V A : Type*} (p : ℕ → V → V → A)
    (x y z : V) (n : ℕ) (hn : firstDefect p x y z = n + 1) :
    pairDefect (p n) x y z := by
  classical
  unfold firstDefect at hn
  by_cases h : ∃ j : ℕ, pairDefect (p j) x y z
  · rw [dif_pos h] at hn
    have heq : Nat.find h = n := by omega
    rw [← heq]
    exact Nat.find_spec h
  · rw [dif_neg h] at hn
    omega

theorem firstDefect_no_positive_four {V A : Type*} (p : ℕ → V → V → A)
    (w x y z : V) (n : ℕ)
    (h₁ : firstDefect p w x y = n + 1)
    (h₂ : firstDefect p w y z = n + 1)
    (h₃ : firstDefect p x y z = n + 1) : False :=
  no_three_pairDefects_left (p n) w x y z
    (firstDefect_sound p w x y n h₁)
    (firstDefect_sound p w y z n h₂)
    (firstDefect_sound p x y z n h₃)

/-- The zero case is impossible on any family with a designated defect witness.
    This conditional statement deliberately does not assert cardinal hitting. -/
theorem not_all_zero_of_pairDefect {V A : Type*} (p : ℕ → V → V → A)
    (H : Set V)
    (hhit : ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, ∃ n, pairDefect (p n) x y z)
    (hzero : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, firstDefect p x y z = 0) :
    False := by
  obtain ⟨x, hx, y, hy, z, hz, n, hn⟩ := hhit
  exact (firstDefect_zero_iff p x y z).mp (hzero x hx y hy z hz) n hn

/-- The local active-profile compression step. The cardinal and club
    arguments supplying these hypotheses are separate paper deductions.
    Equality of the compressed codes across different pivots must
    preserve active support; equality at the same pivot must recover
    the actual active label. -/
theorem no_pairDefect_of_compressed_profile {V A C : Type*}
    (p : ℕ → V → V → A) (q : V → V → C)
    (active : ℕ → V → V → Prop) (x y z : V)
    (hactive : ∀ n, pairDefect (p n) x y z → active n x y)
    (hsupport : ∀ n, q x y = q x z → active n x y → active n x z)
    (hlabel : ∀ n, q x z = q y z → active n x z → p n x z = p n y z)
    (hxyxz : q x y = q x z) (hxzyz : q x z = q y z) :
    ∀ n, ¬ pairDefect (p n) x y z := by
  intro n hd
  exact hd.2 ((hlabel n hxzyz (hsupport n hxyxz (hactive n hd))).trans hd.1.symm)

/-- A homogeneous compressed profile is zero for the least-defect rule,
    once the activity, support and faithful-label hypotheses hold. -/
theorem firstDefect_zero_of_compressed_profile {V A C : Type*}
    (p : ℕ → V → V → A) (q : V → V → C)
    (active : ℕ → V → V → Prop) (x y z : V)
    (hactive : ∀ n, pairDefect (p n) x y z → active n x y)
    (hsupport : ∀ n, q x y = q x z → active n x y → active n x z)
    (hlabel : ∀ n, q x z = q y z → active n x z → p n x z = p n y z)
    (hxyxz : q x y = q x z) (hxzyz : q x z = q y z) :
    firstDefect p x y z = 0 := by
  apply (firstDefect_zero_iff p x y z).mpr
  exact no_pairDefect_of_compressed_profile p q active x y z
    hactive hsupport hlabel hxyxz hxzyz

end Erdos1218

#print axioms Erdos1218.no_three_pairDefects_left
#print axioms Erdos1218.no_three_pairDefects_right
#print axioms Erdos1218.no_three_same_defect_tag
#print axioms Erdos1218.firstDefect_zero_iff
#print axioms Erdos1218.firstDefect_sound
#print axioms Erdos1218.firstDefect_no_positive_four
#print axioms Erdos1218.not_all_zero_of_pairDefect

#print axioms Erdos1218.no_pairDefect_of_compressed_profile
#print axioms Erdos1218.firstDefect_zero_of_compressed_profile
