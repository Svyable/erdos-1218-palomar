module

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Erdős Problem 1218: statements

This is the surface a reader should audit. It imports only Mathlib.

[erdosproblems.com/1218](https://www.erdosproblems.com/1218) asks, assuming GCH and writing
`β = ω_{ω+1}`, whether
$$\aleph_{\beta+1} \not\to (\aleph_\beta, 4, 4, \ldots)^3$$
with countably many colours. That question is **not** settled here. This file states four
results proved in ZFC, without GCH:

1. `not_cardinalPartitionRel_of_le_two_pow`: the classical lexicographic colouring
   $2^\mu \not\to (\mu^+, 4)^3$, in the form $\lambda \not\to (\kappa_0, 4, 4, \ldots)^3$
   whenever $\aleph_0 \le \mu$, $\lambda \le 2^\mu$ and $\mu < \kappa_0$.
2. `not_cardinalPartitionRel_succ_of_cof_le`: $\kappa^+ \not\to (\kappa, 4, 4, \ldots)^3$ when
   some $\mu < \kappa$ has $\operatorname{cf}\kappa \le \mu$ and $\kappa \le 2^\mu$.
3. `erdos_1218_komjath_variant`: the formulation with first target $\aleph_{\beta+1}$
   ([Ko25b, Problem 1]) holds outright: $\aleph_{\beta+1} \not\to (\aleph_{\beta+1},4,4,\ldots)^3$.
4. `erdos_1218_of_not_isStrongLimit`: the corrected relation
   $\aleph_{\beta+1} \not\to (\aleph_\beta,4,4,\ldots)^3$ holds when $\aleph_\beta$ is not a strong
   limit. Under GCH, $\aleph_\beta$ is a strong limit, so this does not touch the GCH case.

The two definitions are copied verbatim from Google DeepMind's Formal Conjectures project
(Apache-2.0): `Combinatorics.cardinalPartitionRel` and `Erdos1218.targets`.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1218

universe u

/--
`cardinalPartitionRel μ r γ ν` asserts the multicolour $r$-uniform partition relation
$$\mu \to (\nu_\alpha)_{\alpha < \gamma}^r.$$

For every type `A` with `#A = μ` and every colouring `col` of the $r$-element finite subsets of
`A` by `γ.ToType`, there are a colour `i` and a set `H : Set A` with `#H = ν i` such that every
$r$-element subset of `H` receives colour `i`.
-/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

/-- Targets for a partition relation with $\aleph_0$ colours: colour $0$ has target $\kappa_0$,
and every other colour has target $\kappa$. This is $(\kappa_0,\kappa,\kappa,\ldots)$. -/
noncomputable def targets (κ₀ κ : Cardinal.{0}) : (ω : Ordinal.{0}).ToType → Cardinal.{0} :=
  fun i ↦ if typein (α := (ω : Ordinal.{0}).ToType) (· < ·) i = 0 then κ₀ else κ

/-- **Lexicographic colouring.** If $\aleph_0 \le \mu$, $\lambda \le 2^\mu$ and
$\mu < \kappa_0$, then $\lambda \not\to (\kappa_0, 4, 4, \ldots)^3$. -/
theorem not_cardinalPartitionRel_of_le_two_pow (μ : Cardinal.{0}) (hμ : ℵ₀ ≤ μ)
    {lam κ₀ : Cardinal.{0}} (hlam : lam ≤ 2 ^ μ) (hκ₀ : μ < κ₀) :
    ¬ cardinalPartitionRel lam 3 ω (targets κ₀ 4) := by
  sorry

/-- If some infinite $\mu < \kappa$ has $\operatorname{cf}\kappa \le \mu$ and
$\kappa \le 2^\mu$, then $\kappa^+ \not\to (\kappa, 4, 4, \ldots)^3$. -/
theorem not_cardinalPartitionRel_succ_of_cof_le {κ μ : Cardinal.{0}} (hμ : ℵ₀ ≤ μ)
    (hμκ : μ < κ) (hcf : κ.ord.cof ≤ μ) (h2 : κ ≤ 2 ^ μ) :
    ¬ cardinalPartitionRel (Order.succ κ) 3 ω (targets κ 4) := by
  sorry

/-- With $\beta = \omega_{\omega+1}$, in ZFC:
$\aleph_{\beta+1} \not\to (\aleph_{\beta+1}, 4, 4, \ldots)^3$. -/
theorem erdos_1218_komjath_variant :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1) + 1)) 4) := by
  sorry

/-- With $\beta = \omega_{\omega+1}$, in ZFC: if $\aleph_\beta$ is not a strong limit, then
$\aleph_{\beta+1} \not\to (\aleph_\beta, 4, 4, \ldots)^3$. -/
theorem erdos_1218_of_not_isStrongLimit
    (h : ¬ (ℵ_ (ω_ (ω + 1)) : Cardinal.{0}).IsStrongLimit) :
    ¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4) := by
  sorry

end Erdos1218
