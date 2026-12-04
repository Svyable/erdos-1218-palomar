# First-difference stepping-up: what works and what fails

Research note, not a novelty or solution claim. This argument is independent of the existing Palomar submission.

## 1. The positive colors are manageable

Let κ be infinite, and let d color unordered pairs of κ by natural numbers, with no positive monochromatic triangle. Extend d to ordered pairs symmetrically, with zero on the diagonal.

For lexicographically increasing distinct binary sequences x<y<z in 2^κ, put a=δ(x,y), b=δ(y,z), where δ is the least differing coordinate. The labels a and b are distinct, and δ(x,z)=min(a,b). Define a triple color to be zero when d(a,b)=0, and otherwise the pair (d(a,b), a<b), tagged by direction. The palette is countable.

In a four-point set x0<x1<x2<x3, write a,b,c for its consecutive differences. The four triple labels are (a,b), (b,c), (min(a,b),c), (a,min(b,c)). If every triple has the same positive tagged color, the first two comparisons have the same direction. As adjacent differences are distinct, a,b,c are strictly increasing or strictly decreasing. In either case one of the remaining two triples has labels (a,c). This gives a forbidden positive triangle in d.

The local combinatorial statement is implemented in DeltaObstruction.lean; the first-difference identities and global construction have not been formalized here.

## 2. A precise obstruction to lifting from cofinality then stepping up

Suppose κ is a singular strong-limit cardinal, θ=cf κ>2^ℵ₀, and κ is partitioned in its initial-ordinal order into consecutive nonempty intervals (B_i : i<θ) with nondecreasing cardinalities below κ, cofinal in κ, and all at least θ. Such intervals can be chosen from an increasing cofinal sequence of cardinals below κ, by taking ordinal sums. Their sum is κ: each proper initial sum has cardinality <κ, and the full sum has cardinality κ.

Let p:κ→θ be the interval-index map. Suppose e is any symmetric countable pair coloring on θ with no positive monochromatic triangle. Set e(i,i)=0 and d(a,b)=e(p(a),p(b)). This is the usual cofinality-lift form.

**Claim.** The direction-tagged least-difference construction above has a zero-homogeneous set of cardinality κ, so this particular combination of two classical operations does not prove 1218.

Proof:

1. There is some i<θ for which the zero-neighbor set J={j>i:e(i,j)=0} has cardinality θ. Otherwise every vertex has <θ zero neighbors (earlier indices are also <θ). Recursively construct θ vertices having all edges positive: at each stage <θ forbidden sets each have size <θ, and θ is regular. The resulting positive-only countable coloring has a monochromatic triangle by the classical Erdős–Rado theorem (2^ℵ₀)^+→(ℵ₁)^2_ℵ₀, since θ>2^ℵ₀. Contradiction.
2. Choose distinct coordinates t_j in B_i for j∈J, using |B_i|≥θ. For each j, let H_j consist of binary sequences whose restriction to B_i is the indicator of {t_j}, whose restriction to B_j is arbitrary, and whose remaining coordinates are zero.
3. H_j has size 2^|B_j|; the families are disjoint. Each has size <κ by strong limit, and the union H has size κ, since J is cofinal in θ, the sizes of the blocks are cofinal in κ, and θ≤κ.
4. Two distinct elements of H_j first differ in B_j. Two elements from distinct groups first differ in B_i, since i<j for every j∈J and all earlier coordinates agree. For any triple x<y<z in H, if its successive pair differences lie in distinct blocks, one is in B_i and the other is in B_j for some j∈J: if both pairs are internal, they share y and must be in the same group. Hence e assigns zero to the two block labels, either by the diagonal convention or the zero-star property e(i,j)=0. Every triple receives zero. QED.

DeltaObstruction.lean implements the local four-case inference in Step 4 (comb_zero); the cardinal construction and the Erdős–Rado input remain mathematical obligations for full formalization. This obstruction applies only to the stated block-lift and least-difference scheme, not to all stepping-up constructions.

For the corrected 1218 under GCH, θ=ℵ_(ω+1)>2^ℵ₀, so the assumptions on cofinality are the relevant ones. In particular simply tagging the positive colors of the lifted 1168 coloring is insufficient.

## 3. Recent related work

- [Erdős Problem 1167](https://erdosproblems.ai/wiki/problems/set_theory/E1167): the mixed singular/finite pair-to-triple case is recorded as unresolved.
- [December 1 preprint, aiXiv:2612.01035](https://aixiv.online/abs/2612.01035), [Zenodo record](https://zenodo.org/records/24731188): reports three partial cases including singular χ=λ with cf χ≤2^γ for palette γ. The abstract's bound fails for our countable palette under GCH. Full PDF retrieval was unsuccessful, so no claim of verification or comparison with its proof is made.
- [Ordinal stepping-up, Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-08-000003&version=1): related work only.

No claim of priority. Next mathematical task: a construction with genuinely richer intermediate information than the cofinality-block index, or a different proof of the restricted stepping-up implication. Positive quadruple avoidance by itself is not the missing step; controlling zero-homogeneous sets of singular size is.
