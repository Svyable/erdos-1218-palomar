# Route elimination: large common zero-neighbourhoods and link chromatic number

**Status:** paper deductions and a small independent Lean proof draft; no priority
claim, no new registry claim, no resolution of corrected Erdős 1218. The existing
submission snapshot 251e04670db1149ddab4e1ea00a636d0a2c72d20 remains unchanged.

## Setting and provenance

Let κ be singular strong limit, θ = cf κ > 2^ℵ₀, and λ = κ⁺. In 1218 under GCH,
κ = ℵ_(ω_(ω+1)), θ = ℵ_(ω+1), and λ = 2^κ. A PTF pair colouring means
c:[κ]^2→ω with no monochromatic triangle in a positive colour. Write N₀(W)
for the common zero-neighbourhood strictly above every element of W.

Inputs:
- supplied FRONTIER-1218.md (Dec 5 bundle, advertised head ab77dbf1010d93b5a029857e8c32ca39efde8918),
  Theorems 2–4, property Q and θ-fan question;
- [FIRST-DIFFERENCE-OBSTRUCTION.md, §4](https://github.com/Svyable/erdos-1218-palomar/blob/385277853656426ee6444eac8bb38890c0b117c5/research/FIRST-DIFFERENCE-OBSTRUCTION.md#4-stronger-obstruction-every-fixed-rule-on-the-two-first-differences)
  (contains the two-pass canonization and zero-star argument);
- [PairCanonization.lean](https://github.com/Svyable/erdos-1218-palomar/blob/385277853656426ee6444eac8bb38890c0b117c5/Erdos1218/PairCanonization.lean),
  [ErdosRadoCount.lean](https://github.com/Svyable/erdos-1218-palomar/blob/385277853656426ee6444eac8bb38890c0b117c5/Erdos1218/ErdosRadoCount.lean).
  PR #6's latest inspected run 47459434994 failed in ErdosRadoTree and ThinZero.
  Do not describe that entire formalization as checked.
- [Erdős–Hajnal–Rado 1965](https://doi.org/10.1007/BF01886396);
  [Hajnal–Larson, Partition Relations, §§2,7](https://doi.org/10.1007/978-1-4020-5764-9_3).
  Use classical balanced Erdős–Rado (beth_(r−1)(μ))⁺→(μ⁺)^r_μ, μ infinite.

## A. A stronger paper corollary: Q is impossible

**Claim.** For every infinite ρ<κ and every PTF c on κ, there is a
zero-clique W with |W|=ρ and |N₀(W)|=κ. In particular the frontier note's Q
condition fails, without assuming GCH.

Proof (explicit extraction of a consequence of the existing canonization proof):

1. Choose infinite μ_i<κ, i<θ, increasing cofinally, all at least
   max(ρ,θ). Recursively choose consecutive disjoint intervals A_i
   of regular cardinal λ_i<κ, with λ_i>2^μ_i, λ_i>2^θ and
   λ_i>2^max(ℵ₀,|⋃_{h<i} A_h|). All choices are possible since κ is
   strong limit and a proper initial sum over fewer than θ indices has
   cardinality <κ. The ordinal sum of these intervals is κ.

2. For each j, thin A_j to B_j of size λ_j on which all colour profiles
   from earlier A_i are constant. There are at most
   2^max(ℵ₀,|⋃_{i<j} A_i|) profiles, fewer than λ_j. Regularity gives
   the required fibre. Choose a representative of each B_j. For each i,
   thin B_i to C_i of size λ_i with constant profile to the later
   representatives: at most 2^θ profiles. Thus c is constant on every
   C_i×C_j, i<j; denote that colour by e(i,j). The positive colours of e
   are triangle-free, by choosing one point from each of three blocks.

3. Some i has a set J={j>i:e(i,j)=0} of cardinality θ. Otherwise
   transfinite recursion produces θ increasing indices with every
   pair positive: at each stage fewer than θ prior vertices exclude
   fewer than θ later zero-neighbours each. Regularity of θ gives
   another index. Since θ>2^ℵ₀, the classical pair Erdős–Rado theorem
   yields a positive monochromatic triangle, contradiction.

4. Inside C_i take a homogeneous W of cardinality ρ using λ_i>2^μ_i
   and Erdős–Rado. The colour is zero by PTF and ρ infinite. Every
   C_j with j∈J lies strictly above W and is zero-joined to W.
   Since J is unbounded in θ and the λ_j are cofinal in κ, their union
   has cardinality κ. Therefore |N₀(W)|=κ. QED.

The proof does NOT build a κ-sized zero-clique: the choice of W changes
with ρ and intersections of successive large neighbourhoods may shrink.
It does not contradict known negative pair colourings at κ.

### Consequences

- Q fails already at ρ=ℵ_ω; indeed it fails for every infinite ρ<κ.
- Bounded-common-zero-neighbourhood hypotheses at every such ρ fail,
  strengthening the narrower A′ obstruction in PR #8 and the counting
  boundary in the supplied frontier note.
- Take ρ≥θ. Then 2^ρ≥θ, so the frontier note's explicit code/comb proof
  (Theorem 3) produces a zero-homogeneous κ-family in the usual
  direction-tagged lexicographic stepping-up. The θ-fan coding route
  is unnecessary for this negative conclusion. This agrees with the
  earlier arbitrary fixed-two-difference obstruction. It is a
  restriction on the construction class, not a positive answer to 1218.
- Do not claim the more general prefix-sensitive or arbitrary ternary
  approach is ruled out by this result.

The local cardinal step is in large_upperZeroNeighbours_of_blocks.
Formalize the full block selection, two-pass canonization, index zero-star
and internal Erdős–Rado extraction on an axiom-clean branch next.

## B. Lower-link chromatic obstruction for arbitrary ternary colourings

**Classical pair input.** For any well-ordered A of size >κ and any
palette C with |C|<θ, every pair colouring of A by C has a homogeneous
subset of size κ. One tree proof: use the Erdős–Rado predecessor tree.
Each level of height α<κ has at most |C|^|α| codes. Strong limit bounds
each level by κ, so if all heights were <κ the tree would have at most
κ nodes. A node of height ≥κ supplies an end-homogeneous branch of
length κ. Pigeonhole its earlier-vertex colours using |C|<cf κ.
This is precisely the theorem attempted in ErdosRadoCount.lean; the
classical argument is independent of its current Lean build status.

Let d(z,x,y) be any countable triple colouring for x<y<z in λ. Define
the positive lower-link graph G_z on z by an edge {x,y} iff d(z,x,y)≠0.

**Claim.** If κ⁺ many vertices have χ(G_z)<θ, there is a zero-homogeneous
triple family of size κ. No positive-four-set assumption is needed.

Proof. Among κ⁺ many good vertices select A⊆λ of size κ⁺ and a fixed
cardinal γ<θ so that each z∈A has a proper labelling p_z:z→γ of G_z.
This uses the regularity of κ⁺ and the at most θ choices of γ. Define
the pair colour of x<y in A to be p_y(x). By the classical pair input
there is H⊆A of size κ with constant pair colour a. For x<y<z in H,
p_z(x)=a=p_z(y). Properness implies d(z,x,y)=0. QED.

Consequently every potential 1218 witness has χ(G_z)≥θ for all but at
most κ vertices; in the ordinal λ those exceptions are bounded. The
same argument works for upper links by using p_x(y) as the pair colour.
It applies to arbitrary ternary colourings, not only end-pair rules,
and to vertex-specific labellings and arbitrarily varying positive
edge colours. It makes no assumption of coherent ranks.

### Eliminated subroutes

1. Finite, countable or real-valued link labels with equal labels
   forcing zero. More generally every uniformly <θ-sized label scheme,
   even with arbitrary dependence on z.
2. Countably many bipartite positive colour graphs at every lower link
   on an unbounded set of vertices. Combine their proper binary
   labellings into one map into 2^ω; cardinality 2^ℵ₀<θ.
3. Countably many countably chromatic positive colour graphs, or those
   with a uniform chromatic bound μ where μ^ℵ₀<θ. Combine the labels in
   μ^ω. Under GCH at θ=ℵ_(ω+1), this excludes every fixed finite-aleph
   bound μ=ℵ_n. In fact any witness must eventually, at each lower link,
   have sup_(n>0) χ(G_z^n)≥ℵ_ω (G_z^n is the colour-n graph). For each
   finite aleph bound, the exceptional z form a bounded set; take the
   supremum of countably many such bounds below κ⁺. This does not force
   a single colour with chromatic number ≥ℵ_ω.
4. In a PTF lower link, a scheme assigning zero exactly to equal labels
   and positive colours to every pair of distinct realised labels is
   also impossible. If >2^ℵ₀ labels are realised, their representatives
   form an all-positive clique, contradicting pair Erdős–Rado and the
   triangle-free requirement. Thus such links fall under Claim B even
   if the nominal palette is large.

The local reduction and product-palette lemma in LinkCompression.lean
explicitly assume the pair-partition input; they do not encode it as an axiom.
The chromatic cardinal estimates and eventual-bound corollaries above
are paper arguments pending formalization.

## C. Small pair profiles and coherence of the zero mask

**Claim.** Suppose a ternary colouring on λ has no positive
monochromatic four-set and its zero/nonzero mask is determined by a
fixed Boolean predicate of the three pair labels, each from a single
palette of cardinality <θ. Then it has a zero-homogeneous κ-set.

Use the pair theorem from B on the pair labelling p. On a κ-sized
homogeneous set all three labels agree with one constant a, so the
mask of every triple is F(a,a,a). If this mask says positive,
classical triple Erdős–Rado at (beth₂(ℵ₀))⁺≤κ applied to the original
countably coloured triples gives a positive homogeneous four-set,
contradiction. Thus the mask says zero. Positive colours themselves
need not factor through the pair labels. The Lean lemma
zero_triples_of_pair_mask separates the two classical partition inputs
from this inference.

Corollaries (paper):
- Any fixed rule depending on a finite or countable family of pair
  profiles whose product palette has size <θ is obstructed, including
  arbitrary directed pair maps (encode both directions), and vertex
  labels folded into the pair profile.
- A family of at most κ global pair zero-masks, choosing one per
  highest vertex, fails. Pigeonhole κ⁺ vertices using a single
  template, apply the binary pair theorem there, then triple
  Erdős–Rado if the constant mask is positive.
- Eventual stabilization of the zero-mask at each fixed pair x<y
  as z→κ⁺ fails. Recursively select an increasing set A of size κ⁺:
  at each stage there are at most κ earlier pairs and their stabilization
  bounds have supremum below regular κ⁺. Take the next vertex above
  all those bounds. On A the mask is a fixed function of (x,y).
  The preceding binary argument applies. A single cofinal coherent
  family of pair masks likewise fails. No assertion about weaker
  stationarity-only coherence is made.

## D. Why the small-palette bound is a real boundary

The pair theorem used in B cannot be extended to palette θ in general.
Partition the coordinates κ into θ consecutive intervals of size <κ.
On binary strings of length κ, colour each pair by the interval
containing its first difference. Any homogeneous family injects by
restriction into the one interval's binary function space, whose size
is <κ. Thus 2^κ ↛ (κ)^2_θ. Under GCH this is a counterexample at the
actual domain κ⁺. This does not settle the triple question; it shows
why increasing the link-label palette to θ is a meaningful surviving
direction rather than an arbitrary tuning parameter.

## E. Research decisions

| Route | Decision |
|---|---|
| A′ bounded zero-neighbourhood and frontier Q + no fan | Paper-eliminated by A, subject to referee check |
| Standard fixed first-difference stepping-up | Paper-eliminated by A + code/comb, also previous §4 |
| Small-label or bounded-chromatic extremal links | Paper-eliminated by B |
| Countable union of uniformly low-chromatic positive graphs | Paper-eliminated by B/product bound |
| Distinct-label-always-positive PTF link | Paper-eliminated by B + pair Erdős–Rado |
| Small pair-profile factorization of zero mask | Paper-eliminated by C |
| Eventual coherent zero-masks / ≤κ global templates | Paper-eliminated by C |
| Continuation-sensitive prefix rules with high-chromatic links | Survives these obstructions; construction unknown |
| High-chromatic, genuinely vertex-dependent end-pair rules | Survives; collective hitting on thin families remains exact obligation |
| Additional square/scale/club-guessing assumptions | Research candidate only; state and separate assumptions, no independence claim |

The high-priority constructive target is not full vertical range θ (already
obstructed in END-PAIR-APPROACH.md), but a link rule hitting every
κ-sized thin family with a positive pair somewhere. Use the known
negative θ pair input from 1168 for high-chromatic local graphs,
then investigate non-stabilizing local choice, coherent scales or
guessing families. Neither local negative relations nor high chromatic
number alone establish this collective property.

For 1168, the stick-principle route is already in Garti–Hayut–Shelah,
[On a problem of Erdős and Hajnal](https://arxiv.org/abs/2502.16625),
Theorem 3.3; do not claim a rediscovery. Use the existing standalone
draft #2 for formalization, compare its PCF route, and focus on genuine
hypothesis reductions. Keep the historical proof-license gate on #1.
No new cross-repository proof dependency has been added here.

All new mathematics above is an AI-assisted paper deduction from
classical partition calculus and the existing research branch. No
exhaustive novelty audit or independent referee review. No claim that
the main problem is solved. Keep original submission and registry
metadata unchanged; use separate checked claims only if later warranted.
