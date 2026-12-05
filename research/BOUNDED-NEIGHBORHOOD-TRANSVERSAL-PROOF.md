# Obstruction to the bounded-common-zero-neighborhood route for 1218

**Status:** paper proof candidate, not Lean-checked, not independently reviewed,
and no priority claim. Developed from the supplied December 5 research note
TRIPLE-1218-ROUTES.md, Section 5, and the free-transversal lemma from the
1168 development. This does not decide Erdős 1218.

## Claim

Let κ be an infinite strong limit cardinal, let ρ be infinite, set
τ = (2^aleph_0)^+, μ = max(τ,ρ), and ν = μ^{++}. Assume 2^ν < cf κ.
There is no coloring c : [κ]^2 → ω satisfying both:

1. Every positive color is triangle-free.
2. For every zero-homogeneous subset W of order type ρ, the common
   zero-neighborhood above sup W is bounded in κ.

For the corrected 1218 parameters κ = aleph_(omega_(omega+1)) under GCH,
cf κ = aleph_(omega+1). For any admissible infinite ρ with 2^ρ < cf κ,
ρ = aleph_n for some finite n, τ = aleph_2, and 2^ν is a finite aleph.
Consequently the additional hypothesis holds. The boundedness property
proposed in Theorem A′ cannot be satisfied at those parameters, even by
non-block colorings.

## Proof

Use the usual ZFC pair Erdős–Rado theorem
(2^χ)^+ → (χ^+)^2_χ for every infinite χ. In particular, no all-positive
subset of size τ can exist for c: applying the theorem with χ = aleph_0
would give a positive monochromatic triangle.

Step 1. Every tail of κ contains a zero-homogeneous set of size ν.
Indeed (2^ν)^+ ≤ κ, the tail has cardinality κ, and the countably many
colors are at most ν. Apply Erdős–Rado at ν, then take a ν-sized subset
of the homogeneous set of size ν^+. Positive colors cannot occur, by (1).

Step 2. If W is any zero-homogeneous set of size ν, there is a bound
b(W) < κ above every element of W such that for every x > b(W),
the set {w ∈ W : c({w,x}) = 0} has cardinality < ρ.

Since ν < cf κ, W is bounded. There are at most 2^ν subsets of W of
order type ρ. Each of their common zero-neighborhoods above its supremum
has a bound by (2). The supremum of those bounds and of W is below κ
because 2^ν < cf κ. If a later x had at least ρ zero-neighbors in W,
the first ρ of those neighbors in the inherited ordinal order would
contradict its bound. Increase the bound if necessary to obtain b(W).

Step 3. Recursively choose zero-homogeneous sets W_i of size ν for i < τ,
with each W_i above all b(W_j) for j < i. This is possible by Step 1
since τ < cf κ. In particular the W_i are pairwise disjoint.

On V = union_i W_i define back(x), for x ∈ W_i, to consist of its
zero-neighbors in the earlier W_j (j < i). By Step 2,
|back(x)| ≤ τ · ρ ≤ μ. There are τ ≤ μ requirements W_i, each of size
ν = μ^{++} > μ^+.

Step 4. Apply the free-transversal lemma
Erdos1218.EHR.exists_free_transversal from the 1168 proof:
for a family of at most μ sets each of size > μ^+, and back sets of size
at most μ, there is a set T meeting every family member such that no
two distinct elements of T are related by back. (Its Lean proof has
been built with standard axioms.) Choose x_i ∈ T ∩ W_i for i < τ.
Disjointness gives a set of size τ. For i < j, x_i is not in back(x_j),
so c({x_i,x_j}) is positive. This contradicts the initial
Erdős–Rado consequence. QED.

## Interpretation and next checks

This obstruction only rules out the sufficient condition in Theorem A′;
it is not a converse to that theorem, does not rule out all lexicographic
stepping-up, and does not decide the original triple relation. It also
does not automatically apply to colorings of actual splitting nodes rather
than just their heights.

Formalization plan:
- Formalize the abstract cross-block free-transversal obstruction first
  with the two positive partition relations stated as explicit hypotheses.
- Discharge those hypotheses from a genuine Lean formalization of pair
  Erdős–Rado, not from an open/sorry statement.
- Establish the ordinal-vs-cardinality subset selection, boundedness
  via cofinality, and recursion on τ; check the precise GCH specialization.
- Use a new Challenge and Solution only after checking whether this
  observation is already known. Keep the existing 1218 Palomar entry
  and the corrected open statement unchanged.

References:
- [Erdős–Rado theorem](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Rado_theorem).
- [1168 free-transversal implementation](https://github.com/Svyable/erdos-1168/blob/d196783782780bfaf9b97e8a1849bda368b471ca/Erdos1218/EHR1168.lean).
- [Erdős 1218](https://www.erdosproblems.com/1218).
- Supplied research bundle research-1218-gch.bundle, head
  851a2fb4f4fc50ed2b1a6d25e05bc2d6030fe11d, Section 5 of
  research/TRIPLE-1218-ROUTES.md.
