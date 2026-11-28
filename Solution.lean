module

public import Erdos1218

/-!
# Erdős Problem 1218: proofs

Each declaration below has the same name and statement as its counterpart in `Challenge.lean`.
The definitions `Erdos1218.cardinalPartitionRel` and `Erdos1218.targets` come from
`Erdos1218.Defs`, and the proofs from `Erdos1218.LexColouring`.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1218

theorem not_cardinalPartitionRel_of_le_two_pow (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    {lam κ₀ : Cardinal.{0}} (hlam : lam ≤ 2 ^ μ) (hκ₀ : μ < κ₀) :
    ¬ cardinalPartitionRel lam 3 ω (targets κ₀ 4) :=
  Lex.not_rel μ hμ hlam hκ₀

theorem not_cardinalPartitionRel_succ_of_cof_le {κ μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (hμκ : μ < κ) (hcf : κ.ord.cof ≤ μ) (h2 : κ ≤ 2 ^ μ) :
    ¬ cardinalPartitionRel (Order.succ κ) 3 ω (targets κ 4) :=
  Lex.of_not_strongLimit hμ hμκ hcf h2

theorem erdos_1218_komjath_variant :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1) + 1)) 4) :=
  Lex.same_first_target

theorem erdos_1218_of_not_isStrongLimit
    (h : ¬ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).IsStrongLimit) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) :=
  Lex.erdos_1218_of_not_isStrongLimit h

end Erdos1218
