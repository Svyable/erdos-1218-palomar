# Marker–continuation obstruction to full blockwise probes

Research checkpoint, 2026-12-05. Paper deduction; new local Lean lemma
awaits build. No priority claim, no solution to corrected 1218.

## 1. A stronger obstruction than the one-bit test

Let κ be singular strong limit, θ=cf κ, and suppose B=2^κ. Partition the
coordinates into θ ordered blocks B_i, i<θ, of infinite cardinalities
μ_i cofinal in κ, with θ<μ_i<κ. Within each B_i use any well-order
of initial type μ_i. Fix an ordinal η_i with 0<η_i<μ_i for each i.
A blockwise probe records the first η_i coordinates at which two
branches differ in block i (or the entire difference list if shorter).
Allow also the bits at those coordinates and the common/actual
prefixes through those coordinates in that block. Let P(x,y) be the
entire vector of such data, including the difference-support pattern
across blocks. No cardinal restriction on the vector space is imposed.

**Claim.** Any rank map p(x,y)=F(x,P(x,y)), even with an arbitrary
row-specific additional label of cardinality <κ, fails FullUpperRank.
The external vertex well-order can be arbitrary.

### Construction

For each i reserve an initial segment R_i of B_i large enough to
contain θ disjoint marker chunks M_{i,j}, j<θ, each of cardinality
at least |η_i| and order type at least η_i. For example concatenate
θ chunks each of order type η_i. Their ordinal sum η_i·θ has
cardinality max(|η_i|,θ)<μ_i, so its order type is <μ_i; the remaining
tail T_i has cardinality μ_i. For each group j<θ put marker 1 on
M_{i,j} and 0 on every other point of R_i, for every i.

For H_j keep all these markers fixed and all tails zero except T_j.
On T_j permit every binary assignment. Then |H_j|=2^μ_j<κ;
the groups are disjoint and their cardinalities are cofinal in κ.
Thus H=⋃_{j<θ}H_j has size κ.

For fixed x∈H_j and y∈H_k with k≠j, the first η_i differences in
every block occur in R_i: the two distinct markers already supply
a difference set containing a chunk of order type η_i. All the
recorded bits and prefixes through those differences are determined
by j,k (and i), not by the variable tails. The support pattern is
all θ blocks. Hence the complete probe vector P(x,y) is constant
as y varies over H_k. This remains true when retaining the entire
pivot x. Orientation in the external well-order is irrelevant on
the upper row, where it is fixed. If blockwise lex orientation is
recorded, the first marker disagreement determines it as well.

For each x, at most θ profiles occur outside its group and at most
|H_j| inside. Their sum is <κ. Multiplication by a row-specific
label cardinal <κ preserves <κ, since κ is infinite. So every upper
row on H has image <κ, contrary to FullUpperRank. QED.

The conclusion also applies to any selector choosing a block and
processing its first probe based on the whole vector P, including
arbitrary functions of the pivot and the support mask. The previous
one-bit threshold at θ coordinate orders was only a test-family
success; even retaining the full θ-vector of initial blockwise
differences cannot establish full rank. This includes arbitrary
postprocessing, not just injective encoding. It does not cover
reading entire continuations in selected blocks, noninitial probes,
or pair-dependent probe depths with no fixed upper bound in a block.

The abstract cardinal core not_fullUpperRank_of_group_profiles
is in RankMap.lean. It needs only a group index map with <κ groups,
each <κ, and constancy in other groups. It has no dependence on the
particular binary construction or strong limit assumption. The
marker construction itself remains on paper.

## 2. Ordered refinement: one cross-group profile, and an exact edge test

The construction admits a stronger thinning, assuming the ambient vertex
order is a well-order, as it is on κ⁺. Use marker chunks in increasing
order of their group index j in each block. For j<k the first η_i
disagreements of any x∈H_j and y∈H_k lie wholly in the marker chunk
M_{i,j}. Hence they are independent even of k>j. In the orientation
x first, the bits and both prefixes through those disagreements are
also independent of k. The support mask is constant. We now arrange
that the vertex order agrees with the group order after thinning.

Choose pairwise distinct regular infinite cardinals ν_j with
θ<ν_j≤|H_j|, increasing cofinally in κ (choose block cardinalities
regular and cofinally increasing at the outset and take ν_j=μ_j).
Take the first ν_j vertices of H_j in the given external well-order.
Write δ_j for the supremum of their ordinal ranks. Since ν_j is
infinite regular, cf δ_j=ν_j. To see this, an increasing cofinal
sequence of order type ν_j has no cofinal subsequence of smaller
cardinality: the indices of any shorter family have bounded
supremum in ν_j. Consequently δ_j are distinct.

Apply the classical Dushnik–Miller relation θ→(θ,ω)^2 to the
indices j<θ, coloring a pair j<k by whether δ_j<δ_k. The descending
alternative is impossible for ordinals. We obtain J of size θ
on which δ_j increases. For each j∈J the supremum of the earlier
δ_k is <δ_j, because there are fewer than θ earlier indices and
cf δ_j=ν_j>θ. Retain only the chosen vertices of H_j with rank
above that supremum (for the first block no lower bound is
needed). This discards a bounded initial segment of a ν_j-long
increasing sequence, leaving ν_j points. Call this group K_j.
All points of earlier groups precede all points of later groups,
and K=⋃_{j∈J}K_j still has size κ.

For p(x,y)=F(x,P(x,y)) **without a separately varying extra label**,
for every x∈K_j there is one a_x such that p(x,y)=a_x for every
y in any later group. The assertion holds regardless of how F
compresses the full vector into κ labels. With an additional
row-specific small label the earlier general small-row proof
still applies, but this one-value conclusion need not.

Suppose the pair target c is symmetric and has diagonal zero.
On K the rank-rule d(x,y,z)=c(p(x,y),p(x,z)) is automatically
zero whenever y,z belong to groups strictly later than the
group of x. This includes triples spanning three distinct groups
and triples with the last two vertices in one later group.
The only potentially positive triples are:
- all three in one group;
- the first two in the same group and the third in a later group,
  with value c(p(x,y),a_x).

This yields a precise **two-pattern test** for target-specific
edge hitting. In each nonfinal group, if one can thin to a
cofinally large size while making both the internal triples and
all pairs (x,y) with c(p(x,y),a_x) nonzero disappear, then the
union is a full-sized zero family. Conversely one must not
assume that such thinning is always possible: an obstruction
to that step is exactly a surviving way to hit a positive edge
despite the failure of full row rank. A triple rule whose positive
triples have the pattern (two points in one group, one in a later
group) can avoid positive four-sets while destroying κ-sized
zero families on this particular K. Thus the marker construction
alone does not eliminate all edge-hitting schemes.

This refinement gives a clean ordered test family and a much
more targeted subproblem than looking for κ distinct labels.
It uses the classical Dushnik–Miller theorem (see Hajnal–Larson,
Partition Relations, https://doi.org/10.1007/978-1-4020-5764-9_3).
It is not yet kernel-formalized. No claim of novelty.

## 3. Change of objective: target-specific positive-edge hitting

The full-rank map was sufficient but not necessary. Do not repeat
the error of treating a failed sufficient condition as a proof that
all upper-link constructions fail.

The high-chromatic pair graph from HIGH-CHROMATIC-TARGET.md has
cofinal blocks with internal shift graphs, and cross-block colours
given by the 1168 negative pair colouring e. Its independent
(zero-homogeneous) subsets S are exactly those satisfying both:
(a) their set of occupied block indices is e-zero-homogeneous;
(b) within each block they contain no adjacent shift-graph vertices.

Thus the precise weaker target is: for every H of size κ there is
x∈H such that its upper rank image either contains two block indices
joined positively by e, OR contains two adjacent shift vertices
inside one block. Neither alternative requires image cardinal κ.
The former occurs automatically if θ indices are occupied; the
latter can occur on only two labels. The marker counterexample
only establishes small row cardinalities, not independence in this
specific target. Do not infer that it eliminates this weaker route.

The new lemma upperRankRule_hits_of_row_edge makes the weaker
hypothesis explicit, and transports a positive edge in an upper
row image to a positive ordered triple. Together with
upperRankRule_no_four it isolates the local mathematical interface.
The latter uses a diagonal-zero triangle-avoidance target as usual.
No existence assumption has been discharged.

## 4. Candidate tests and barriers for a next construction

- A construction that only uses blockwise initial probes fails the
  strong full-rank condition by the marker argument. It might still
  hit an edge of the target graph; prove that, do not assume it.
- To make a full-rank selector viable, expose actual varying tails
  even after the early marker differs. Test on marker groups as
  well as one-bit, long-block-flip and comb families.
- To pursue the weaker target, prove a dichotomy: either enough
  occupied target indices in one row (using the 1168 input) or
  two target shift vertices in the same block with matching endpoints.
  A small global label palette cannot suffice by upper ramification.
  Distinguish a row's label count from the chromatic number of its
  induced positive graph; a large palette need not be used properly.
- Do not rely on results about unbounded sets of κ⁺: a κ-sized
  test family is bounded in κ⁺. Eisworth, Getting more colors I,
  JSL 78 (2013), pp.1–16, proves an equivalence concerning
  square-bracket relations on full-sized subsets of the successor,
  not this internal row condition:
  https://www.jstor.org/stable/43303631.
  The more recent survey May the successor of a singular cardinal
  be Jónsson?, Fact 4.8, records external-row rectangular results
  for full-sized sets and distinguishes full order-type range from
  surjectivity: https://doi.org/10.1007/s40574-025-00525-z.
  No cited theorem establishes our weaker target or full-rank
  condition; check their hypotheses before any reuse.

The next experiment should attempt a continuation-dependent map
with the weaker edge-hitting interface, not merely a larger
coordinate profile. The full problem remains open. The original
submitted main and registry declarations remain unchanged.
AI-assisted deductions; independent review and priority search
outstanding.
