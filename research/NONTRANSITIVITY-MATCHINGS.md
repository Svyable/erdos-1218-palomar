# Nontransitivity, induced matchings, and the exact entropy boundary

2026-12-05. Paper mathematics for the independent Lean agent. This note
responds to the newly reported Lean result for equivalence-like zero
relations. No new Lean code, no claim of priority or resolution.

Notation: μ=ℵ_ω, θ=μ⁺, κ=ℵ_(ω_(ω+1)), cf κ=θ. Assume GCH for
2^μ=θ and for the specific value of the continuum. The structural
lemmas below require only μ strong limit, θ=μ⁺, and 2^ℵ₀<μ.
Let e:θ×θ→ω be symmetric with diagonal zero, no positive
monochromatic triangle, and no θ-sized zero clique. Write G for
the undirected positive graph, with edge iff e(x,y)>0. An
independent set in G is a zero clique. An induced matching is a
family of disjoint positive edges with every cross-edge zero.

## 1. Why equivalence-like zero graphs cannot provide the pair target

If the zero relation is an equivalence relation and every class has
cardinality <θ, regularity of θ gives θ classes. One representative
per class is an all-positive θ-set. Classical pair Erdős–Rado at
(2^ℵ₀)⁺ gives a positive monochromatic triangle, impossible.

More generally, if the entire zero neighbourhood of each of θ many
vertices has cardinality <θ, recursively take θ such vertices,
avoiding the union of earlier zero neighbourhoods at every step.
Again all pairs are positive. Thus in any admissible negative
pair witness all but <θ vertices have θ zero neighbours. The same
statement holds relative to every θ-sized induced subgraph.

This explains why the other agent's equivalence-class lemma is
useful as a local criterion on a matrix, but cannot be discharged
by choosing a globally equivalence-like 1168 witness. It is not
a valid shortcut to 1218. The following theorem gives a much more
quantitative failure of transitivity.

## 2. Abstract three-way graph splitting

Let G be a graph on a set X of size θ=μ⁺, where μ is infinite strong
limit. Suppose G has no independent set of size θ and no clique of
size δ for some infinite δ<μ. Then:

(a) G contains an induced matching of size μ.

(b) For every infinite ν with δ≤ν<μ, G contains an induced matching
of size ν whose endpoints have θ common nonneighbours. If X is
well-ordered with order type θ, the matching can be chosen strictly
before those common nonneighbours.

(c) If additionally a μ-sized set has bounded common
nonneighbourhood (the eventual hitting property EH), the matching
of size μ in (a) cannot have θ common nonneighbours. Thus μ is
exactly the endpoint-cardinality boundary for this common-neighbour
conclusion.

Proof of (a),(b). Use a ternary tree of nested residual sets,
of height τ, with τ=μ for (a) and τ=ν for (b). At a node s with
residual X_s, terminate if X_s is independent (including empty).
Otherwise choose an edge a_s b_s within X_s. For a vertex v in
X_s assign it to exactly one child according to:

  0: v is adjacent to a_s;
  1: v is not adjacent to a_s but is adjacent to b_s;
  2: v is adjacent to neither.

The three child residuals partition X_s. At a limit length take
the intersection along the branch. In the well-ordered version,
discard also the initial segment through both edge endpoints at
each splitting node, before taking its three child residuals.
This removes <θ points at that node. It ensures all subsequent
endpoints and surviving residual vertices are later than both
endpoints. All counting arguments below permit these discarded sets.

Along a branch of length τ, each choice 0 or 1 records a clique
anchor (a_s or b_s, respectively). All subsequent endpoints and
anchors belong to that anchor's neighbourhood. Anchors are
distinct because the selected anchor itself is not in its own
neighbourhood. Thus the set of anchor choices has cardinality
<δ. Every choice 2 records an edge with both endpoints nonadjacent
to every subsequent endpoint. These recorded edges are disjoint
and form an induced matching. Since τ≥δ and τ is infinite, a branch
of length τ has τ many choices 2. Every vertex in its terminal
residual is a common nonneighbour of the recorded endpoints.

For τ=μ, the number of nodes at lengths <μ is at most
    sum_(α<μ) 3^|α| ≤ μ.
Here 3^|α|<μ by strong limit (finite levels are harmless).
Every prematurely terminated residual and every discarded initial
segment has size <θ, hence ≤μ. Their union over at most μ nodes
has size ≤μ. Choose any vertex outside that union. It determines a
full branch of length μ and lies in the terminal residual. This
gives (a), even with a common nonneighbour later than all endpoints
in the well-ordered version. No regularity of μ is used.

For τ=ν<μ, the number of nodes through level ν is at most
    (ν+1)·3^ν < μ < θ.
The discarded and premature-terminal sets together have size ≤μ.
If every level-ν residual also had size ≤μ, their union and the
discarded/premature sets would have size ≤μ, contradicting |X|=θ.
Hence some terminal residual has size θ. Its branch provides the
desired matching and common nonneighbours. QED.

For (c), let A be the union of endpoints of a μ-sized matching.
It has size μ. EH gives a threshold beyond which every vertex has
a positive edge to A. Its common nonneighbourhood is bounded in
θ and has size <θ. This does not require the endpoints to be
independent; EH applies to every μ-sized set.

The argument is self-contained. It can be formalized abstractly
for graphs before specializing to e, with the tree represented by
words into Fin 3 and residuals by transfinite intersections. The
cardinal estimate uses only the strong-limit bound, not a new
partition theorem. A priority comparison with infinite
Ramsey/induced-subgraph literature remains outstanding.

## 3. Application to 1168 and the reported equivalence result

A classical Erdős–Rado consequence gives the clique bound in §2:
take δ=(2^ℵ₀)⁺. An all-positive set of size δ would have a positive
monochromatic triangle in its countably coloured pairs. Under GCH,
δ=ℵ₂<μ. Thus every θ-sized subset of any admissible negative e
contains a μ-sized induced matching in its positive graph.
For every ℵ₂≤ν<μ it also contains ν positive matching edges with
θ common zero-neighbours (relative to that subset).

In particular, in every θ-sized subset there is a positive pair
a,b with θ common zero neighbours. This is much stronger than
mere failure of transitivity. Even the approximation
    e(a,b)>0 implies |N₀(a)∩N₀(b)|<θ
is impossible on every θ-sized induced subgraph. For comparison,
this approximation holds with empty intersection for a zero
equivalence relation. No proof using a bounded-error version of
this approximation can yield an admissible pair target.

For a fixed ν-sized induced matching, the 2^ν ways of choosing
one endpoint of each edge produce distinct zero cliques, each
of size ν. They all share the same θ-sized common zero-neighbourhood
from §2(b). At the critical ν=μ the matching from §2(a) produces
2^μ=θ distinct μ-sized zero cliques in one bounded set of endpoints.
Each has bounded common zero-neighbourhood if EH holds.
The product of binary choices already has the full entropy θ;
no complicated μ-valued lists are necessary to reach the arithmetic
limit.

Caution: the two endpoints of a positive matching edge are NOT an
independent list. This observation does not construct a locally
selectable separated independent list system. In particular it is
not a proof against SL(e). It establishes that a global bound
of <θ on the number of independent μ-subsets of a bounded domain
is impossible, so any matrix-based profile compression must use
the actual structure of the rows or of the independent lists.

## 4. A useful generalization of the two-ended reduction

The two tagged end tests need not use the same target colouring.
Let u and l each have diagonal zero and no positive monochromatic
triangle. Assume l has no θ-sized zero clique. The upper test uses
u(q(x,y),q(x,z)); the lower uses l(q(x,z),q(y,z)).
The same three-face tag proof works separately for the two
targets. If u also has no θ-sized zero clique, all the arguments
extracting separated lists apply with the words 'independent list'
meaning u-zero and 'independent selection' meaning l-zero.

In fact the universal-matrix equivalence in SEPARATED-LIST-COMPACTNESS
generalizes verbatim: every column-small q succeeds iff there is no
separated nonempty bounded u-independent list system of length θ
with l-independent choices on every bounded prefix. If the two
targets are chosen independently this is an extra degree of freedom.
One may choose u with properties specially tailored to the geometry
of l's independent selections. It is not necessary to make l
topologically closed or u transitive on the whole domain.

One can also use countably many upper/lower pair tests, with
distinct positive tags and the first nonzero priority. A bad H
must be zero for all tests. This is equivalent to taking the
intersection of the separate zero relations on each side, encoded
by the least nonzero tagged colour. No positive monochromatic four
set can use multiple tags. The new induced-matching theorem applies
to every such combined negative pair target; countably refining
the global pair graph cannot give globally transitive zero or
eliminate μ-sized zero cliques.

A genuine constructive target is consequently the mixed separated-list
principle SL(u,l), possibly with u designed from l, rather than a
single graph forced to serve both roles. This is a conditional
reduction, not a construction of u,l satisfying it.

## 5. A failed shortcut and an explicit finite obstruction

It is tempting to add the missing middle comparison
    e(q(x,y),q(y,z))
to enforce transitivity among the three labels. Unlike the extremal
comparisons, this is not generally safe. Even restricting it to
triples where both original tests vanish does not work.

On four ordered vertices w<x<y<z, denote their six distinct labels
by a=q(w,x), b=q(w,y), c=q(w,z), d=q(x,y), f=q(x,z), g=q(y,z).
Let the positive pair graph on these labels have precisely the edges
    a-d, a-f, b-g, d-g,
all of one positive colour. It is triangle-free (a path plus
the isolated c). All upper and lower comparisons of the four
triples are zero:
    (a,b),(b,d); (a,c),(c,f);
    (b,c),(c,g); (d,f),(f,g).
Yet all four middle comparisons are positive in one colour:
    (a,d),(a,f),(b,g),(d,g).
So an unqualified third tagged test creates a positive four-set.

This finite pattern is useful for testing any proposed direct
nontransitivity repair. Additional structure on q or a new colour
rule is necessary; the two-ended proof cannot simply be copied
for a middle pivot.

## 6. Handoff and exact open frontier

Suggested formalization order:
1. The equivalence-class impossibility using the classical positive
   triangle bound; arbitrary small zero-neighbourhood variant.
2. Finite six-label counterexample to the middle tag (can be
   verified independently of any cardinal arithmetic).
3. Three-way splitting lemma, first for a finite matching and then
   arbitrary ν≤μ, with common-neighbour bound for ν<μ.
4. Derive the 2^μ independent-set entropy lower bound and mixed
   SL(u,l) equivalence by adapting the existing local tag and
   separated-list proofs.

For the main conjecture, pursue mixed SL(u,l) or a matrix-specific
local restriction theorem, not global transitivity, global profile
compression, or the unsafe middle tag. The strong whole-list
construction remains available for smaller independent lists when
they are also independent in the lower target; for mixed targets
one must check this requirement explicitly (e.g. make u's zero
relation a subset of l's). The critical μ-sized case is still open.

Sources and attribution:
- classical pair Erdős–Rado: Erdős–Hajnal–Rado (1965),
  https://doi.org/10.1007/BF01886396; Hajnal–Larson (2010),
  https://doi.org/10.1007/978-1-4020-5764-9_3.
- corrected problem: https://www.erdosproblems.com/1218 ;
  https://github.com/google-deepmind/formal-conjectures/pull/8492.
- prior note:
  https://github.com/Svyable/erdos-1218-palomar/blob/1d9890d97d42f2af585fce6c71e7ff0d2a48ca99/research/SEPARATED-LIST-COMPACTNESS.md.
The mathematical arguments above are AI-assisted paper deductions,
not independent referee or novelty assessments. Original submitted
main and registry claims unchanged.
