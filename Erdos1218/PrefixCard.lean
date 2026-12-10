module

public import Erdos1218.TranscriptObstruction
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Cardinality bound for the transcript tree

The counting step of the direct obstruction to Theorem A′
(`research/BOUNDED-NEIGHBORHOOD-OBSTRUCTION.md`, step 1). It is the missing
domination input for `Transcript.unbounded_path`: the tree of all colour
transcripts of length `< ρ⁺` has at most `2 ^ ρ` nodes, so under
`2 ^ ρ < cf κ` every family of transcripts indexed by the tree is dominated
below `κ`. No strong-limit, GCH, Erdős–Rado, or transversal input is used.
-/

@[expose] public section

open Cardinal Set

namespace Erdos1218.Transcript

/-- The tree of all colour transcripts of length `< ρ⁺` has at most `2 ^ ρ`
nodes: each level `α < ρ⁺` contributes at most `ω ^ |α| ≤ 2 ^ ρ` transcripts,
and there are `ρ⁺ ≤ 2 ^ ρ` levels. -/
theorem prefix_card_le {ρ : Cardinal.{0}} (hρ : ℵ₀ ≤ ρ) :
    #(Prefix (Order.succ ρ).ord.ToType) ≤ 2 ^ ρ := by
  have hI : #((Order.succ ρ).ord.ToType) = Order.succ ρ := Cardinal.mk_ord_toType _
  have h2ρ : ℵ₀ ≤ 2 ^ ρ := hρ.trans (Cardinal.cantor ρ).le
  have hsucc : Order.succ ρ ≤ 2 ^ ρ := Order.succ_le_of_lt (Cardinal.cantor ρ)
  have hfib : ∀ i : (Order.succ ρ).ord.ToType, #(↥(Set.Iio i) → ℕ) ≤ 2 ^ ρ := by
    intro i
    have hi : #(↥(Set.Iio i)) ≤ ρ := by
      have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      rw [hI] at h
      exact Order.le_of_lt_succ h
    calc #(↥(Set.Iio i) → ℕ) = ℵ₀ ^ #(↥(Set.Iio i)) := by
            simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id]
         _ ≤ ℵ₀ ^ ρ := Cardinal.power_le_power_left Cardinal.aleph0_pos.ne' hi
         _ = 2 ^ ρ := Cardinal.power_eq_two_power hρ Cardinal.ofNat_le_aleph0 hρ
  calc #(Prefix (Order.succ ρ).ord.ToType)
      = Cardinal.sum (fun i : (Order.succ ρ).ord.ToType => #(↥(Set.Iio i) → ℕ)) :=
        Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : (Order.succ ρ).ord.ToType => 2 ^ ρ) :=
        Cardinal.sum_le_sum _ _ (fun i => hfib i)
    _ = #((Order.succ ρ).ord.ToType) * (2 ^ ρ) := Cardinal.sum_const' _ _
    _ ≤ (2 ^ ρ) * (2 ^ ρ) := by
        refine mul_le_mul' ?_ le_rfl
        rw [hI]
        exact hsucc
    _ = 2 ^ ρ := Cardinal.mul_eq_self h2ρ

#print axioms Erdos1218.Transcript.prefix_card_le

end Erdos1218.Transcript
