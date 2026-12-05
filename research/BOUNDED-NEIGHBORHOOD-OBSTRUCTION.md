# A direct obstruction to Theorem A′ (color-transcript tree)

**Status:** paper proof candidate, not yet kernel-checked or independently
reviewed. No priority claim. This is a stronger and shorter replacement for
the original free-transversal argument in this PR. It does not resolve 1218.

## Theorem (candidate)

Let κ be an infinite initial ordinal and ρ an infinite cardinal, identified
with its initial ordinal. Assume 2^ρ < cf κ. If c : [κ]^2 → ω has no
positive monochromatic triangle, then some zero-homogeneous W ⊆ κ of
order type ρ has an unbounded common zero-neighborhood strictly above
sup W. In particular, conditions (i) and (ii_ρ) in Theorem A′ of the
December 5 research bundle are incompatible under its own hypotheses.

No strong-limit hypothesis, GCH, Erdős–Rado theorem, or free-transversal
lemma is needed.

## Proof

Put θ = ρ^+, a regular cardinal. Consider the tree of all color transcripts
s : α → ω for α < θ. The cardinality of this tree is at most

    θ · 2^ρ = 2^ρ,

since |α| ≤ ρ for every α < θ, ω^|α| ≤ 2^ρ, and θ ≤ 2^ρ.
This bound counts all potential transcripts, not only realized ones.

Construct a family A_s ⊆ κ by transfinite recursion on transcript length.
Set A_empty = κ. For a nonempty A_s let p_s = min A_s, its pivot. At
successors put

    A_(s⌢n) = {x ∈ A_s : p_s < x and c({p_s,x}) = n}.

All children of an empty set are empty. For a limit-length transcript s,
let A_s be the intersection of the A_(s restricted to α) for α < dom s.
These definitions make the sets decrease under extension. Along any
realized path, pivots are strictly increasing.

Assume, toward a contradiction, the boundedness property (ii_ρ): every
zero-homogeneous W of order type ρ has bounded common zero-neighborhood
above sup W.

There are at most 2^ρ pivots and at most 2^ρ bounded A_s. For each bounded
A_s choose an ordinal b_s < κ bounding all its elements. Since
2^ρ < cf κ, a single b < κ bounds all pivots and all these bounds.
Choose x ∈ κ with b < x. Such an x exists since κ is a limit ordinal.

For each α < θ recursively follow the unique transcript of length α
containing x. At a successor, the pivot p_α of A_s is ≤ b < x, so take
the next color n_α = c({p_α,x}). At a limit, x belongs to the intersection
by construction. Every set on this path is unbounded, as x lies above
the bound chosen for every bounded A_s. Every pivot is distinct from x.

For α < β < θ, the successor condition at α gives

    p_α < p_β < x,   c({p_α,p_β}) = c({p_α,x}) = n_α.

If n_α = n_β > 0, then p_α, p_β, x form a positive monochromatic
triangle, contrary to hypothesis. Thus the map α ↦ n_α is injective
on the indices where n_α > 0. There are at most countably many such
indices. Since θ = ρ^+ is uncountable and regular, the set of zero indices
has cardinality θ. Take its first ρ indices, a subset J of order type ρ.
Regularity of θ gives β < θ with α < β for all α ∈ J and β+1 < θ.

Then W = {p_α : α ∈ J} has order type ρ, because the pivot sequence is
strictly increasing. It is zero-homogeneous. Every y in the candidate
set A_s at stage β+1 belongs to all the successor sets at stages
α+1 for α ∈ J. Consequently c({p_α,y}) = n_α = 0 for all α ∈ J.
Also y > p_β ≥ sup W. Hence that entire A_s is contained in the
common zero-neighborhood of W strictly above sup W. This contradicts
(ii_ρ), because the path's candidate sets are unbounded.

Therefore (ii_ρ) fails. QED.

## Consequences and limitations

* For κ = aleph_(omega_(omega+1)) under GCH and ρ = aleph_n, n finite,
  the condition 2^ρ < cf κ holds, so this directly eliminates all
  of the proposed height-colorings.
* Theorem A′ remains a valid conditional statement if its proof is
  correct, but its hypotheses are impossible. It cannot settle 1218.
* This is not an obstruction to arbitrary lexicographic stepping-up:
  the bounded-neighborhood condition was sufficient, not proved necessary.
  In particular, it says nothing definitive about a node-dependent
  coloring of comparable splitting nodes, where the triangle condition
  may apply only to compatible triples.
* The construction actually shows that the failure of the boundedness
  condition is a general structural consequence of the triangle-free
  hypothesis and large cofinality, not a peculiarity of block lifts.
* Do not infer independence of 1218 from the obstruction, or claim
  this is a new theorem until the partition-calculus literature has
  been checked.

## Lean decomposition

1. Define a transcript as (α : Iio ρ^+.ord) paired with a function
   α.ToType → ℕ. Prove its cardinality is ≤ 2^ρ, including the empty
   transcript and limit lengths.
2. Define candidate sets by well-founded recursion on transcript length:
   the empty case, successor child, and limit intersections. Prove
   nesting, pivot minimality, strict growth, and the coloring invariant.
3. Use 2^ρ < cf κ to pick x above all pivots and above bounds for all
   bounded candidate sets. Construct its unique path by recursion.
4. Prove injectivity of positive colors on the path. Use regularity of
   ρ^+ to extract a bounded set of zero indices of order type ρ.
5. Transport the order type to the pivots and show the later candidate
   set contradicts boundedness.

This direct proof supersedes the longer free-transversal proof as the
primary formalization target. That proof is retained separately as a
useful cross-block lemma, with its stronger assumptions and dependencies
explicitly identified.

## Sources

- Supplied research bundle, head 851a2fb4f4fc50ed2b1a6d25e05bc2d6030fe11d,
  research/TRIPLE-1218-ROUTES.md, §5 (condition (ii_ρ)).
- [Erdős Problem 1218](https://www.erdosproblems.com/1218).
- Compare the classical Erdős–Rado tree/end-homogeneous-sequence
  method; priority and exact published variants remain to be investigated.
