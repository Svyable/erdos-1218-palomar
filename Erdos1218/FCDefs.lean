module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Sym.Sym2

/-!
# Definitions from Formal Conjectures used for the GCH glue

Copied with their bodies unchanged from Google DeepMind's Formal Conjectures project
(Apache-2.0, The Formal Conjectures Authors), commit
2e9a436c2d4d8eda08b3ff28dfe73a61ac7549fd:

* `CardinalCountableColorRamsey` in
  `FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean`;
* `Cardinal.GCH` in `FormalConjecturesForMathlib/SetTheory/Cardinal/ContinuumHypothesis.lean`.

They are restated because this repository depends on Mathlib only.

Ported verbatim from `Svyable/erdos-1168` at commit
`ebe3f04a42a0556455d2efc6896295379d694358` (`Erdos1218/FCDefs.lean`),
together with `Erdos1218/EHR1168.lean`, to discharge the `h1168`
hypothesis of `Erdos1218/BlockLiftSupply.lean` in-repo.  A lake
dependency was rejected: both repositories name their library
`Erdos1218`, so their module names would collide.
-/

@[expose] public section

open Cardinal Ordinal

universe u

/--
`CardinalCountableColorRamsey κ` asserts the partition relation
`κ → (κ, 3, 3, …)²_{ℵ₀}` with countably many colors (indexed by `ℕ`).
-/
def CardinalCountableColorRamsey (κ : Cardinal.{u}) : Prop :=
  ∀ col : Sym2 κ.ord.ToType → ℕ,
    (∃ A : Set κ.ord.ToType,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → col s(x, y) = 0) ∧
      #A = κ) ∨
    (∃ (n : ℕ) (x y z : κ.ord.ToType),
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      col s(x, y) = n + 1 ∧
      col s(x, z) = n + 1 ∧
      col s(y, z) = n + 1)

namespace Cardinal

/-- The **Generalized Continuum Hypothesis**: for every ordinal `o`,
$2^{\aleph_o} = \aleph_{o+1}$. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

end Cardinal
