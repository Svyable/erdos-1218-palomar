# Endpoint decomposition and separated two-level fan reduction

2026-12-07. Paper-level deductions for the corrected 1218 instance.
No priority or solution claim. This attacks the actual residual monotone
families in HEREDITARY-MIXED-DICHOTOMY-COUNTEREXAMPLE.md, not another
safety-only invariant.

Let κ be singular strong limit, θ=cf κ>2^ℵ₀, λ=κ⁺=2^κ, and fix
ANY bijection e:λ→2^κ. Use L for the induced lexicographic order
and Δ(x,y) for the first differing coordinate of the strings.
The given ordinal order on λ is independent of L. Assume a symmetric
pair colouring c:θ×θ→ω, diagonal zero, with no positive monochromatic
triangle and no zero clique of size θ. At the actual GCH parameters
θ=ℵ_(ω+1), this is the established GCH case of #1168:
Garti–Hayut–Shelah, On a problem of Erdős and Hajnal,
Theorem 0.1 (classical input), arXiv:2502.16625. No external proof
code imported.

## 1. Endpoint decomposition of EVERY monotone κ-family

Restrict any κ-sized ordinal-indexed L-monotone H to its first κ
vertices. It is now of order type κ, with no last vertex.
We describe the L-increasing case; complement every bit for the
L-decreasing case. The same coordinate differences work in both.

The lexicographic order on 2^κ has suprema. For a nonempty set
of strings, construct its supremum h by choosing bit 1 at each
successive coordinate when an element extends the current prefix
with bit 1, otherwise choose bit 0. If at a limit prefix no
element extends it, fill the remainder with zero. Every element
is ≤_L h: a first difference putting an element above h would
have forced choice 1 there (and an element matching a dead prefix
cannot exist). For any g<_L h their first difference has h-bit 1;
some original element extended h through that coordinate by the
construction, and hence is above g. This proves leastness.
The dual infimum follows by complementing bits.

Let h=sup_L e[H]. It does not belong to e[H] because H has no
maximum. For x∈H let a(x)=Δ(e(x),h), and write
H_a={x∈H:a(x)=a}. Since each x is below h, its bit at a is 0
and h's is 1. If a<b, every H_a point is below every H_b point
in L, hence also in ordinal order. For x∈H_a,y∈H_b, a<b,

    Δ(x,y)=a.

Thus the nonempty H_a are consecutive ordinal blocks. Each has
size <κ: it is contained in an offshoot cone whose maximum is
strictly below h, so it cannot be cofinal in H. Every proper
bounded initial segment of H has cardinal <κ by type(H)=κ.
For the same reason the set I={a:H_a≠∅} has no largest member.
Its order type has cofinality θ: choosing one point per block
on a cofinal subset of I is cofinal in H, and projecting a
cofinal subset of H onto I is cofinal in I.

Write δ=sup I≤κ. Then cf δ=θ. (I is cofinal in δ without a
last point.) If δ<κ, |I|<κ. In this case the block cardinalities
are unbounded in κ on EVERY tail of I: the union of each proper
initial segment of blocks has size <κ, and a union of <κ sets
whose sizes are uniformly bounded below κ has size <κ. Otherwise
the full H could not have size κ.

## 2. One safe preliminary colour eliminates every unbounded endpoint

Partition κ into θ consecutive intervals of size <κ; let
q:κ→θ be their nondecreasing index map. Thus q maps every
unbounded subset of κ to an unbounded subset of θ. Define
f(a,b)=c(q(a),q(b)). It is symmetric, diagonal zero and has
no positive monochromatic triangle (three equal positive edges
require three distinct q-labels). For an ordinal-increasing
L-monotone triple, use the direction-tagged first-difference
rule:

    r₀(x,y,z)=0 if f(Δ(x,y),Δ(y,z))=0;
    otherwise tag its positive f-colour by the direction of
    the strict inequality Δ(x,y) versus Δ(y,z).

Set r₀=0 on other triples. Adjacent differences of an L-monotone
triple are distinct, and the shortcut is their minimum. If four
faces have the same positive tagged colour, all are L-monotone,
so the four vertices are L-monotone; their consecutive differences
a,b,d are strictly increasing or strictly decreasing by the
common direction. The four faces include all three unordered
pairs of these differences. This gives a positive f-triangle,
impossible. Thus r₀ is safe in the original ordinal order.

If the endpoint I of §1 is unbounded in κ, q[I] is unbounded
in regular θ and hence has size θ. The negative pair input
gives a<b in I with f(a,b)>0. Choose d∈I above b; then choose
x∈H_a,y∈H_b,z∈H_d. Their adjacent differences are a,b, so
r₀ hits H.

Consequently a zero κ-family for the lex peak/valley preliminary
colour and r₀, after restriction to type κ, has an endpoint
δ<κ of cofinality θ and cofinally growing block sizes. This
deduction uses the actual negative pair input, not just the
fact that the cofinality-block lift is an admissible safe rule.

## 3. Separated two-level fans: an exact smaller hitting domain

Fix in advance any increasing sequence of infinite cardinals
ν_i<κ, i<θ, cofinal in κ. One may choose them regular, ≥θ.
Every surviving H from §2 contains the following configuration.

There are strictly increasing a_i∈I, i<θ, and subfamilies
K_i⊆H_(a_i) with pivot h_i∈K_i, all earlier than every member
of K_j for i<j. Each consists of h_i and ν_i earlier offshoots
x_(i,t), t<ν_i. There are strictly increasing inner split
coordinates b_(i,t) with

    Δ(x_(i,t),h_i)=b_(i,t),
    Δ(x_(i,t),x_(i,u))=b_(i,t) for t<u,
    δ < b_(i,t) < γ_i < κ,

where the γ_i can be chosen increasing and all inner coordinates
in block j are strictly above every γ_i for i<j.
For points in distinct K_i,K_j, i<j, their difference is a_i.
The a_i may moreover be chosen cofinal in δ.

Proof. At stage i<θ choose a coordinate bound B<κ above δ
and every previously chosen γ_j (regularity of cf κ).
Choose a cardinal τ<κ with τ>2^max(|B+1|,ν_i^+,ℵ₀).
This is possible by strong limit and the fact that κ is a
limit cardinal. On a tail of I beyond the previous a_j
and the i-th term of a cofinal sequence in δ, choose a_i
with |H_(a_i)|≥τ; §1 guarantees such a block. Partition it
by restriction through coordinate B. There are at most
2^|B+1|<τ classes. Some class has size >2^(ν_i^+):
otherwise the union would have size ≤2^max(|B+1|,ν_i^+,ℵ₀)<τ.
Use the branching-code injection (HEREDITARY-ESCAPE-AND-LEX-FANS.md
§3): in the prefix tree of that class, some member h_i has
at least ν_i^+ branching coordinates, since otherwise there
would be at most 2^(ν_i^+) distinct strings. All branching
coordinates are above B. Choose earlier offshoots relative
to the ordinal order at these coordinates. For a fixed
L-monotone orientation, later offshoots at increasing
coordinates would be strictly decreasing in ordinal order;
only finitely many such branching coordinates can occur.
Thus at least ν_i^+ coordinates admit earlier offshoots.
Take the first ν_i of those, in increasing order, and their
offshoots. Their coordinates are bounded below the next
such coordinate (<κ), so choose γ_i<κ above them.
The offshoots approach h_i in L-order and hence in ordinal
order; their pairwise first differences are the smaller
coordinate, as asserted. Cross-block differences follow
from §1. The recursion continues through θ and the union
K has size κ since the ν_i are cofinal. QED.

This is a canonical RESIDUAL shape, not a generic test example.
For the fixed ν_i, the original negative relation is equivalent
to existence of a safe countable triple colouring r that
hits every such separated two-level fan configuration contained
in an ordinal-indexed L-monotone family, with bounded outer
endpoint δ of cofinality θ.

Forward: any negative witness hits every κ-set, including these.
Reverse: combine the lex preliminary rule, r₀ and r with disjoint
positive tags and first-positive priority. Safety is preserved.
If a κ-set is missed by the first two tests, §1–3 give such a
configuration inside it; r hits it. The combined rule solves
the negative relation. No such r is established here.

In fact the remaining test need only use the ν_i offshoots
and their pivots, with no arbitrary internal block structure.
The inner coordinates occur in disjoint increasing windows
and all lie beyond the bounded outer level δ.

## 4. A fixed cutoff kills each such fan; the uniformity gap

For β<κ, define the fixed-prefix rule t_β(x,y,z)=1 precisely
when e(x)|β=e(y)|β but e(y)|β≠e(z)|β; otherwise zero.
This rule is safe for arbitrary triples, not only monotone:
if all four faces were positive, the first triple would force
different prefix labels for its middle and last vertices,
while the last triple would force equality for those vertices.
Contradiction.

Every configuration in §3 is hit by t_δ: two points within
one K_i share the prefix through δ, since their inner
differences exceed δ; any member of a later K_j has different
prefix at δ since a_i<δ. Choose the first two in K_i and
the third in K_j. So each bounded endpoint has a one-colour
solution individually. A solution requires a uniform
countable safe amalgamation across all possible δ, not the
unrestricted κ-colour family of t_δ.

No countable family of fixed cutoffs suffices on its own or
with the lex preliminary rule: their supremum is <κ, and a
single cone beyond that bound has λ vertices on which every
cutoff test is zero. The classical pair theorem
λ→(κ)^2_2 supplies a monotone κ-subset of that cone. For a
cofinality-lift r₀ added as well, the stronger explicit
obstruction in §5 supplies a zero κ-family even with all
countably many cutoffs.

## 5. Close the external-order loophole for coordinate-only rules

The existing FIRST-DIFFERENCE-OBSTRUCTION.md §4 (PR #6) gives
a zero κ-family in the full lex order for any safe fixed
countable rule F(a,b) on adjacent differences. That proof
does not on its face impose monotonicity in the EXTERNAL
well-order on λ. Here is a repair that works for every
bijection e, and for every countable family of such rules.

For any desired finite list of consecutive first differences
a<b<d (or d>b>a), choose four strings whose consecutive
differences are that list in lex-increasing order.
Truncate at one common coordinate beyond d. The four
prefix cones are disjoint, strictly ordered, and each
has cardinality λ=2^κ. Thus choose representatives in
increasing external ordinal order (each cone is unbounded
in λ). If a rule F is safe even just on L-monotone triples,
this realizes the same four-face calculation as PR #6.
In particular for a<b<d the pair colouring
D({a,b})=(F(a,b),F(b,a)) has no constant nonzero triangle.
For countably many F_n, FIRST combine them into one countable
rule F*: use zero if all F_n vanish and otherwise the first
nonzero index and its colour as a positive tag. This preserves
safety on monotone triples, since a monochromatic positive
four-set would be monochromatic for the selected F_n.
The same D construction for F* is now COUNTABLE, with (0,0)
distinguished. This avoids an unnecessary continuum-sized
product palette and a stronger cofinality inequality.

Apply the two-pass block canonization proof in
FIRST-DIFFERENCE-OBSTRUCTION.md §4 with palette size
≤2^ℵ₀<θ. Explicitly choose consecutive regular blocks A_i
of sizes λ_i<κ exceeding 2^μ_i, 2^θ, and
2^max(ℵ₀,|⋃_{h<i}A_h|), with μ_i≥θ cofinal in κ.
By strong limit these choices are possible, and all
proper partial sums are <κ. Thinning first by profiles
from earlier A_i, then by profiles against representatives
of later blocks, makes D constant across any two retained
blocks C_i,C_j. Erdős–Rado inside each C_i yields S_i of size μ_i
all of whose pairs are D-zero (homogeneous nonzero triangles
are forbidden). On the θ block indices the cross-colour
also has no nonzero homogeneous triangle. Since D is countable
by first-positive priority, θ>2^ℵ₀ is enough for the zero-star
argument, even for countably many original rules.

Thus there is a block i and a cofinal J⊆θ of later indices
with D zero across S_i×S_j, j∈J. To see the zero-star,
if each vertex had <θ later zero neighbours, recursively
choose θ vertices with only nonzero edges, using regularity;
the pair Erdős–Rado bound then gives the contradiction.

Select θ increasing root coordinates a_j in S_i, indexed
by j in the increasing enumeration of J. All these roots
are bounded by the end of A_i. Use a base branch h with
all bits 1. For each j form h_j by flipping the bit at a_j.
For each j choose μ_j increasing coordinates c in S_j.
Make the inner offshoot cone with prefix of h_j through c,
except flip the bit at c from 1 to 0. Within group j the
cones occur in increasing L-order as c increases; across
groups they occur in increasing L-order as a_j increases.
All cones have size λ, even when c is large, since a
bounded prefix leaves κ coordinates free.

Recursively choose one point per cone in that order,
always above all previously chosen points in the external
ordinal order. The number of choices is κ, so λ's
regularity permits this throughout. The resulting family
is L-increasing and ordinal-increasing, has size κ,
and has all its consecutive pair differences exactly
as in the old comb: root/root or inner/inner of one
group, or root/inner of that group. More precisely in
any triple spanning different groups, if both consecutive
pairs cross groups both differences are roots, and if one
pair is internal its difference is in the corresponding
S_j; a triple entirely in one group uses S_j. Hence all
F_n vanish on this family.

To add countably many fixed cutoff tests t_β, start the
block construction beyond their supremum, restricting to
one common prefix through that bound. All constructed
branches then have the same prefix at every cutoff.
The same strong-limit bounds and canonization work in
the remaining tail of coordinates (of order type κ);
all cones are still λ-sized. This also applies to the
particular r₀, which is a single fixed coordinate rule.
Thus neither an arbitrary choice of external order nor
adding countably many constant prefix cutoffs rescues
fixed-coordinate stepping-up at the target parameters.

No claim is made about maps depending on actual continuations,
or pair-dependent cutoffs. The latter are a concrete
surviving direction: one must certify four-set safety
while ensuring a cutoff separates some inner pair from a
later outer block on every separated fan.

## 6. A safe pair-dependent cutoff and its precise limitation

The following construction partially discharges the safety
obligation for a variable cutoff. Let B(x,z)<κ be ANY pair map.
Write E_β(x,y) for equality of the length-β binary prefixes.
For increasing triples define a binary rule

    R_B(x,y,z)=1 iff
       B(x,y)≤B(x,z),
       E_(B(x,z))(x,y),
       not E_(B(x,z))(y,z).

There is no positive monochromatic four-set; in fact the two
faces (w,x,y) and (w,y,z) cannot both be positive. Positivity of
the first implies that w and y have DIFFERENT prefixes at
B(w,y), by transitivity of prefix equality. Positivity of
the second implies that w and y have EQUAL prefixes at
B(w,z)≥B(w,y). Restriction to the shorter prefix contradicts
the first conclusion. The proof does not require L-monotonicity
or any global monotonicity of B.

This gives a concrete sufficient hitting target for separated
fans: for some x<y in K_i and z in a later K_j, find B with

    B(x,y) ≤ B(x,z),
    a_i < B(x,z) ≤ Δ(x,y).

The two prefix comparisons then hold by the known split
coordinates. No such B hitting all separated fans is proved.

There is a useful exact limitation on treating this as a
standalone solution. Define the Boolean pair shadow

    G_B(x,y) iff E_(B(x,y))(x,y).

A positive R_B triple requires G_B(x,y) and not G_B(x,z):
the former follows by restricting the equal prefixes to
B(x,y), the latter by transitivity and the unequal prefix
condition. Hence the upper link is bipartite, separated by
this single shadow. Countably many R_B rules together with
the lex preliminary rule cannot solve 1218 by themselves:
apply the classical pair theorem λ→(κ)^2_γ for γ<θ to the
joint Boolean shadows plus the L-orientation (palette at
most 2^ℵ₀). The resulting κ-set is L-monotone and zero for
all R_B. This DOES NOT rule out using a variable cutoff rule
to hit the residual separated fans after r₀; the pair theorem
does not guarantee that its homogeneous set is r₀-zero.

This shadow formulation can be used to test proposed B maps:
if the map's only novelty is its pair-dependent cutoff,
verify that its Boolean shadow really forces a positive
cross-block pattern on every residual r₀-zero fan, rather
than asserting that safety and high cutoff range suffice.

A related standalone obstruction: for countably many B_n,
if at λ many vertices x each upper-row range of each B_n
is bounded in κ, their countably many bounds have supremum
<κ at each such x. Regularity of λ yields λ vertices with
one common bound β. A single length-β prefix class contains
λ of them (2^|β|<κ). Every corresponding prefix-cutoff test
vanishes there, even without the ordering condition, and a
monotone κ-subset follows by the pair theorem. Again this
does not by itself ensure r₀-zero.

## 7. Next exact obligation and verification

Seek a rule with genuine continuation or endpoint dependence
that hits every separated fan of §3. Section 6 gives one safe pair-dependent selector template,
and proves its precise standalone limitation; its hitting
condition remains unproved on the actual residual domain.
Dropping the comparison B(x,y)≤B(x,z) is not justified by
the safety proof.
The result in §5 rules out the straightforward countable
fixed-coordinate alternatives even in the exact external
order setting.

The endpoint decomposition, fan thinning, and external-order
cone realization are paper proofs, not kernel verified.
Classical ingredients: Erdős–Rado, the pair canonization
argument in PR #6, and the known GCH pair result for #1168.
No claim of novelty, no resolution of corrected 1218.
The registered Palomar package remains unchanged.

References:
- Garti, Hayut, Shelah, On a problem of Erdős and Hajnal,
  https://arxiv.org/abs/2502.16625 (Theorem 0.1, classical input).
- Erdős–Hajnal–Rado, Partition relations for cardinal numbers,
  https://doi.org/10.1007/BF01886396 .
- Prior first-difference canonization:
  https://github.com/Svyable/erdos-1218-palomar/pull/6 .
- Corrected statement:
  https://github.com/google-deepmind/formal-conjectures/pull/8492 .
- Prior HEREDITARY-ESCAPE-AND-LEX-FANS.md and
  HEREDITARY-MIXED-DICHOTOMY-COUNTEREXAMPLE.md on this branch.

AI-assisted research; independent review and novelty comparison outstanding.
