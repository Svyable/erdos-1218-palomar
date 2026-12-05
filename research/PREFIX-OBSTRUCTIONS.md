# Prefix-sensitive stepping-up: two further obstructions

Status: mathematical deductions for independent review; no priority claim.
The original 1218 problem remains open. These arguments concern the
sufficient prefix-coloring criterion, not arbitrary triple colorings.

## Definitions

Let κ be a singular strong-limit cardinal, θ=cf κ>2^ℵ₀, and T=2^{<κ}
the binary prefix tree. Write s≺t for proper prefix. A symmetric coloring
d of comparable pairs of nodes by ℕ is **chain-triangle-free in positive
colors** if no chain s≺t≺u has d(s,t)=d(s,u)=d(t,u)>0.

For H⊆2^κ, Splits(H) is the set of actual common prefixes of pairs of
distinct members of H, taken at their first disagreement. The condition
required by PrefixReduction.lean is that every κ-sized H has two comparable
members of Splits(H) with nonzero d-color.

The preceding research note FIRST-DIFFERENCE-OBSTRUCTION.md proves a
restriction for coordinate-only rules. The following results retain some
prefix information.

## 1. Spine combs rule out small-label schemes

Fix a branch b∈2^κ. For a set S of coordinates, let b_a be b with its bit
at a flipped, for each a∈S. The map a↦b_a is injective. If a<c then the
first difference of b_a,b_c is at a and their common prefix is b|a.
Consequently Splits({b_a:a∈S})⊆{b|a:a∈S}.

If |S|=κ and all pairs of spine nodes at levels in S are zero, then these
one-bit flips form a κ-sized family with zero on every comparable split
pair. This contradicts the required avoidance property, even without
using positive-triangle avoidance.

In particular suppose d(s,t)=0 whenever L(s)=L(t) for a node labeling
L:T→C with |C|<θ. On any spine, the κ levels partition into |C|<cf κ
fibers. Some fiber has size κ. The comb above defeats d. Under GCH the
1218 cardinal has θ=ℵ_(ω+1)>2^ℵ₀; even real-valued labels fail if equal
labels force zero. This applies to prefix-dependent label maps, not just
maps on coordinate indices.

The Lean module SpineComb.lean implements this argument using one-bit
updates and Mathlib's cofinal-cardinal pigeonhole theorem. Its axiom
reports must be checked before calling it verified.

## 2. Obstruction to shallow-prefix / deep-length dependence

**Proposition.** Under the cardinal assumptions above, suppose d is
symmetric, chain-triangle-free in positive colors, and satisfies

  d(s,t)=d(s,u) whenever s≺t, s≺u, and len(t)=len(u).

Then there is a family H⊆2^κ of size κ all of whose comparable splitting
pairs have d-color zero. In particular, this prefix-sensitive subclass
cannot meet the avoidance criterion.

This hypothesis allows dependence on the *entire shallower prefix*.
It does not permit dependence on the intervening bits from s to t.

**Proof.**

1. Fix a spine b∈2^κ and color coordinate pairs a<c by
   D(a,c)=d(b|a,b|c). Symmetrize D. Its positive colors contain no
   monochromatic triangle.

2. Choose increasing infinite cardinals μ_i≥θ (i<θ), cofinal in κ.
   Choose consecutive coordinate intervals A_i of regular cardinalities
   λ_i<κ, with λ_i>2^{μ_i}, λ_i>2^θ, and
   λ_i>2^{|⋃_{h<i}A_h|}. This is possible by strong limit and the
   definition of cofinality; each proper initial sum is <κ, and the
   full ordinal sum is κ. All μ_i are at least countable.
   Apply the two-pass cross-block canonization to D, first taking
   constant profiles into the earlier intervals, then constant profiles
   against a representative from each later block. There are respectively
   at most 2^{max(ℵ₀,|⋃_{h<i}A_h|)} and 2^θ profiles, both <λ_i
   (for an empty earlier set there is just one profile).
   Regular-cardinal pigeonhole yields C_i⊆A_i of size λ_i and a
   countable pair coloring e on θ with D constant e(i,j) on C_i×C_j
   for i<j. Because D has no positive triangle, neither does e.

3. Some i has θ many later zero-neighbors J={j>i:e(i,j)=0}.
   Otherwise every zero-neighborhood in θ has size <θ, and by
   regularity one can recursively construct a positive-only clique
   of size θ. The Erdős–Rado pair theorem, with θ>2^ℵ₀, gives
   a positive monochromatic triangle there, contradiction.

4. By Erdős–Rado, λ_i>2^{μ_i} gives a zero-homogeneous subset
   R⊆C_i of cardinality μ_i≥θ. Choose distinct a_j∈R for j∈J.
   Write b^(j) for the spine b with bit a_j flipped. For each j,
   restrict the chain coloring to nodes b^(j)|c, c∈C_j.
   Since |C_j|=λ_j>2^{μ_j}, Erdős–Rado gives a zero-homogeneous
   T_j⊆C_j of size μ_j. It is zero because any positive homogeneous
   set of size at least three contradicts the chain-triangle condition.

5. Let H_j consist of the branches obtained from b^(j) by flipping
   exactly one further coordinate c∈T_j. Let H=⋃_{j∈J}H_j.
   Within H_j a split is b^(j)|c for some c∈T_j. Between H_j and H_k
   it is b|min(a_j,a_k), since all further flips are in intervals
   strictly later than A_i. The families are disjoint and |H_j|=μ_j.
   J is cofinal in regular θ, so the μ_j for j∈J are cofinal in κ.
   Hence |H|=κ.

6. Every comparable pair of realized splits is zero:
   - Two root splits on b have distinct levels in R and color zero by
     the choice of R.
   - Two internal splits of the same group have levels in T_j, giving
     zero by its choice.
   - Internal splits of different groups are incomparable: they disagree
     at the smaller of a_j,a_k, which is below both internal split levels.
   - For a comparable pair consisting of a root split s=b|a (a∈R)
     and an internal split t=b^(j)|c (c∈T_j), the root is shallower.
     Both t and b|c extend s, with the same length c. By the hypothesis,
     d(s,t)=d(b|a,b|c)=D(a,c)=e(i,j)=0.
   This covers every comparable pair and proves the proposition. QED.

The relevant classical ingredients are the Erdős–Rado pair theorem and
the pair case of the General Canonization Lemma. See:
- Erdős–Hajnal–Rado (1965), https://doi.org/10.1007/BF01886396
- Hajnal–Larson, Partition Relations (2010), §§2,7,
  https://doi.org/10.1007/978-1-4020-5764-9_3
- Erdős–Hajnal–Rado, On certain polarized partitions (1970),
  https://www.renyi.hu/~p_erdos/1970-25.pdf

No exact-source novelty claim: the proposition is a deduction from
classical tools. We have not exhaustively searched the literature for
this formulation.

## 3. Implications for a construction

The viable prefix-sensitive rule must exploit the bits between the
shallower and deeper split. Merely attaching a real label to each node
or adding the shallower prefix to the old delta-coordinate rule does
not suffice. A promising representation is d(s,t)=G(s,t restricted to
[len(s),len(t))) with genuine continuation dependence.

The new obstruction does not prove that all such continuation-sensitive
rules fail. Nor does it rule out an arbitrary ternary coloring on κ^+.
One should not interpret negative results about these sufficient
construction templates as evidence of a positive answer to 1218.

## 4. Formalization ledger

- PrefixTree.lean: four principal declarations compiled with permitted
  axioms in https://github.com/Svyable/erdos-1218-palomar/actions/runs/47440546645/job/145416865532.
- PrefixReduction.lean: full Lean build and both principal axiom audits
  passed at ab868159452e9c69ac46d56e70782841bb4b8024:
  https://github.com/Svyable/erdos-1218-palomar/actions/runs/47440987731/job/145418472286.
- SpineComb.lean: draft, CI and axiom audit pending at initial writing.
- Proposition 2: proof on paper; remaining formal work includes an ordered
  two-level comb, the cardinal block construction, and the positive
  Erdős–Rado input. PairCanonization.lean already supplies the abstract
  two-pass thinning.
- The original Palomar submission is independent of this research.
