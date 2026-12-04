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


## 4. Stronger obstruction: every fixed rule on the two first differences

This strengthens Section 2 beyond block-pulled-back colorings. It is a deduction using classical canonization ideas, not a priority claim. The full statement is not yet formalized.

**Proposition.** Let κ be singular strong limit and θ=cf κ>2^ℵ₀. For any fixed function F from ordered pairs of distinct coordinates below κ to ℕ, color lexicographically ordered triples x<y<z in 2^κ by F(δ(x,y),δ(y,z)). Either there is a positive monochromatic four-set or a zero-homogeneous set of cardinality κ.

Proof.

(A) Assume no positive monochromatic four-set. For coordinates a<b define D({a,b})=(F(a,b),F(b,a)), with distinguished zero (0,0). No triangle of coordinates has constant nonzero D. Indeed for any a<b<c, there exist four lex-increasing binary strings whose consecutive first differences are a,b,c (take successive indicator sets ∅,{a},{a,b},{a,b,c}). Their four triple labels are (a,b),(b,c),(a,c),(a,b) up to listing. Thus if the common first component were positive, these four strings would be homogeneous in that color. For a positive second component use consecutive differences c,b,a (take ∅,{c},{b},{a}). The same computation now uses the reversed pairs. Consequently D is a countable pair coloring with no nonzero monochromatic triangle.

(B) Canonize D on large ordered coordinate blocks. Choose increasing infinite cardinals μ_i (i<θ), each ≥θ, cofinal in κ. Recursively choose regular cardinals λ_i<κ such that λ_i>2^μ_i, λ_i>2^θ, and λ_i>2^|⋃_{h<i}A_h|, with A_i consecutive coordinate intervals of cardinality λ_i. This recursion is possible by the strong-limit property and cf κ=θ; every proper initial sum has cardinality <κ. The ordinal sum of all intervals is κ.

For each j, map y∈A_j to the profile (D({x,y}):x∈⋃_{i<j}A_i). There are fewer than λ_j profiles, by the cardinal bound above (for the empty prefix there is one profile). Regularity yields B_j⊆A_j of size λ_j on which this profile is constant.

For each i, choose one representative y_j∈B_j for every j>i and thin B_i according to the profile (D({x,y_j}):j>i). There are at most (ℵ₀)^θ=2^θ<λ_i profiles, so a set C_i⊆B_i of size λ_i has constant profile. Thus D is constant on C_i×C_j for i<j: its value is independent of y by the first thinning and of x by the second.

By Erdős–Rado, λ_i>2^μ_i implies the existence of a homogeneous subset of C_i of size at least μ_i for the countable D-coloring. Its color is (0,0), since all nonzero colors have no monochromatic triangle. Choose such a subset S_i of cardinality μ_i. We now have internal zero blocks S_i with cofinal sizes, and a countable coloring e of their index pairs, constant across blocks. The coloring e has no nonzero homogeneous triangle (choose one point from each block).

(C) Find i with θ many later zero neighbors J as in Section 2, applying the same Erdős–Rado argument to e. Choose distinct t_j∈S_i for j∈J. In the comb construction use S_i and S_j instead of the full intervals B_i and B_j. Every first difference between groups is in S_i, and every internal first difference is in S_j. Any pair of adjacent difference labels for a triple lies either in a single S_i/S_j or in S_i and S_j; in each case D=(0,0) on the distinct labels. Therefore both orders give F=0. The union has size κ because the μ_j are cofinal in κ and κ is strong limit. This proves the proposition.

### Implications and limits

This excludes **any countable coloring of triples depending only on the two consecutive least-difference coordinates** in the natural lexicographic order, rather than only a particular cofinality-lift coloring. It also excludes a rule depending on the three pairwise least differences, because the third is the minimum of the other two. It does not exclude constructions depending on the actual binary prefixes, nonlocal data, alternative orders, or arbitrary ternary colorings.

The two-stage thinning is the pair case of the classical General Canonization Lemma. Related references:
- [Hajnal–Larson, Partition Relations, Handbook of Set Theory (2010), §7, Theorem 7.2](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MA/MAa/Foreman%20M.%2C%20Kanamori%20A.%20%28eds.%29%20Handbook%20of%20Set%20Theory%20%28Springer%2C%202010%29%28ISBN%209781402048432%29%28O%29%282212s%29_MAa_.pdf#page=181).
- [On certain polarized partitions, canonization lemma](https://www.renyi.hu/~p_erdos/1970-25.pdf#page=21).
- [Classical Erdős–Rado pair theorem, Theorem 2.12](https://spot.colorado.edu/~szendrei/ST_S21/lec-combin.pdf#page=8).

The mathematical argument is recorded for independent scrutiny; exact-source priority is not investigated sufficiently to claim novelty.


## 5. Matching positive construction for small cofinality

For singular strong-limit κ with θ=cf κ≤2^ℵ₀, a least-difference-only rule *does* suffice. This is consistent with the singular small-cofinality case reported in the December 1 preprint above; no claim of novelty.

Partition the coordinates κ into θ consecutive blocks B_i of sizes <κ. Choose an injection i↦f_i from θ into 2^ω. For i≠j let e(i,j)=1+ the least bit where f_i differs from f_j. This is positive and has no positive monochromatic triangle: among three binary values at a given bit, two must agree. Define d(a,b)=0 when a,b lie in the same coordinate block, and otherwise d(a,b)=e(i,j) for their block indices. This is symmetric and has no positive monochromatic triangle, since a positive triangle requires three distinct block indices.

Apply the tagged first-difference rule from Section 1. It has no positive monochromatic four-set. Suppose H is zero-homogeneous with at least two points. Let a be the least first-difference coordinate attained by a pair of H; all points agree below a, and both bits occur at a. If b>a is any first difference of two points of H, those two points agree at a. Adjoin a third point from the opposite side of the split at a. Its lexicographically sorted triple has consecutive difference labels a,b or b,a. Its color is zero, so a,b belong to the same block. This holds for every attained first difference, including a itself. Therefore restriction to that one coordinate block is injective on H: any distinct two points first differ at a coordinate of the block. Hence |H|≤2^|B_i|<κ by strong limit. This proves 2^κ ↛ (κ,4,4,…)³ for this range, without any GCH hypothesis.

Together with Section 4 this gives a classification **within the least-difference-only construction class**, for singular strong-limit κ: a countable rule succeeds iff cf κ≤2^ℵ₀. It is not a classification of arbitrary triple colorings. The lower direction is a constructive mathematical proof, but not yet kernel-formalized.

The same proofs extend to any infinite palette size γ, replacing ℵ₀ by γ, the cutoff 2^ℵ₀ by 2^γ, and binary sequences of length ω by length γ. In the obstruction case γ<θ<κ, so the profile bounds γ^θ=2^θ and γ^|P|≤2^max(γ,|P|,ℵ₀) are below κ, and regular block sizes can be chosen above them. One uses the general Erdős–Rado pair theorem at (2^γ)^+ and at (2^μ_i)^+ for μ_i≥max(θ,γ). The constructive direction uses two tags per positive color, preserving palette cardinality γ. This generalization also needs independent review before formal publication.

## 6. Reusable external infrastructure for completing the formalization

- The 1167 finite-target proof at [pinned source](https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos1167.lean#L374) has the theorem `pos_infinite`. At arity two and all targets three, its upper bound gives the needed monochromatic-triangle threshold for an infinite palette.
- The registered 1219 development has [`erdosRado_unbalanced`](https://github.com/jbaelaw/erdos1219-lean/blob/00e696a9cd2bbd8cad33d2cdc90ad385058c1466/Erdos1219/UnbalancedErdosRado.lean) for two colors: (2^μ)^+ → ((2^μ)^+, μ^+)². Coalesce all positive colors into one; if μ≥θ>2^ℵ₀, the second homogeneous alternative is impossible by the triangle threshold, and the first provides the zero block. This suggests a route to discharge the positive partition input without developing the entire generalized Erdős–Rado theorem anew.
- `PairCanonization.lean` implements the two thinning passes abstractly. It deliberately does not assume the General Canonization Lemma as an axiom.

The external proof repositories use different pinned toolchains and statements. Audit their exact dependencies, licenses, axiom logs and compatibility before reuse. These are leads, not imported or verified dependencies.

## 7. Research direction beyond the obstruction

Any successful lexicographic approach in the large-cofinality range must retain more information than the two coordinate labels. One precise candidate is to color comparable splitting nodes (binary prefixes), not just their lengths. A triple gives two comparable split nodes; direction tags again exclude positive quadruples if the comparable-pair coloring avoids positive monochromatic triangles along chains. A zero-homogeneous family H is exactly one whose splitting nodes have only zero-colored comparable pairs: every comparable pair of genuine splitting nodes is realized by a triple of branches, and every triple produces such a pair. If |H|=κ, its splitting nodes have cardinality κ (otherwise the restriction to the <κ coordinates at which they split injects H into a binary function space of cardinality <κ). The missing construction is therefore a prefix-sensitive coloring with no zero-comparable splitting tree of κ branches. This is a candidate sufficient condition, not a proof of existence.
