# Pair-transitivity defects: an alternative reduction for corrected 1218

2026-12-06. Research checkpoint; paper proof and a small Lean core awaiting CI.
No claim of priority, no solution of corrected 1218, no change to the original
Palomar statement, comparator, metadata or submitted main snapshot.

## 1. A safe non-extremal test

Let κ=ℵ_(ω_(ω+1)), θ=cf κ=ℵ_(ω+1), λ=κ⁺. Work on the initial ordinal λ.
For an arbitrary map p:[λ]^2→A (no restriction on the palette A), put

    D_p(x,y,z) iff p(x,y)=p(y,z) and p(x,z)≠p(x,y), for x<y<z.

Thus D is the failure of transitivity of a single directed colour class.
For w<x<y<z, D(w,x,y), D(w,y,z), D(x,y,z) cannot all hold:
the equalities imply
    p(w,y)=p(y,z)=p(x,y)=p(w,x),
contradicting D(w,x,y). Similarly D(w,x,y), D(w,x,z), D(x,y,z)
cannot all hold, since p(x,z)=p(w,x)=p(x,y).
In particular D has no four-set all of whose triples are defects.

**Reduction T (proved, conditional on its hitting hypothesis).**
If there are countably many pair maps p_n such that every H⊆λ of size κ
contains an increasing triple satisfying D_{p_n} for some n, then 1218's
negative relation holds. Give a triple colour 0 if it satisfies no defect,
and otherwise 1+ the least defect index. A positive monochromatic four-set
would have all its faces in one D_{p_n}, impossible. Hitting excludes
zero-homogeneous κ-sets. This proof works in ZFC for arbitrary infinite
domain and target cardinals, not only at the GCH parameters.

This is different from the previously unsafe unqualified middle comparison
(NONTRANSITIVITY-MATCHINGS.md, §5, on research/whole-list-transversal).
It uses the outer edge explicitly. It is also different from the
positive-triangle-free extremal link rules: one defect colour can contain
triangles, even complete graphs, in an upper or lower link.

Indeed, at a fixed least pivot x, any graph G on later vertices Y can be
realised exactly as a defect link: use distinct labels a_y for y∈Y and an
extra label *, let p(x,y)=a_y and p(y,z)=a_y if {y,z} is in G, * otherwise.
Then p(x,z)=a_z≠a_y. At a greatest pivot z, use p(y,z)=a_y and
p(x,y)=a_y on graph edges, * otherwise. Both constructions give the
desired local graph. These are LOCAL realizations only, not simultaneous
assignments for every pivot. In particular the old triangle-free-link
restriction is not an intrinsic requirement of this construction.

## 2. Eliminate the unknown pair maps: a component certificate

Let P=[λ]^2 be the pair variables. Seek countably many sets W_n of
designated increasing witness triples. For each n make a graph on P by
joining (x,y) to (y,z) for every (x,y,z)∈W_n. Write ~_n for finite-path
connectivity, including equality.

The following two requirements suffice:

(H) Every κ-sized H contains a triple in at least one W_n.
(S) For every (x,y,z)∈W_n, (x,z) is NOT in the ~_n component of (x,y).

**Exact certificate lemma.** For a given W_n, there exists a pair map
p_n with W_n⊆D_{p_n} if and only if (S) holds.

Necessity: each join forces equality of labels, hence so does any finite
path. The shortcut inequality forces the two components to be distinct.
Sufficiency: label each pair by its connected component. The two joined
pairs have equal labels, and the shortcut has a different label by (S).

Thus (H)+(S) is exactly equivalent to the existence of a countable
family of defect tests as in Reduction T. No prescribed labels, link graphs,
cardinal arithmetic or topology enter this equivalence. The component
palette has at most λ elements. It is not asserted that κ labels suffice.
A useful stronger sufficient condition is that each component, regarded
as a set of edges of the original complete graph on λ, is triangle-free:
a joined two-edge path cannot then have its shortcut in the component.

For a recursive construction, one need only choose a designated triple
from each still-unhit κ-set and a tag n, join its two adjacent pair
variables, and preserve all earlier shortcut inequalities of that tag.
This is a concrete union-find constraint problem, not a proven recursion:
at a limit every conflict has a finite witness, but a successor stage
may have no safe move. Under GCH the κ-sized test sets number λ
(λ^κ=(2^κ)^κ=2^κ=λ), so there are λ requirements. Counting the
requirements does not guarantee their satisfiability.

## 3. Local four-vertex screening is insufficient

The two prohibited three-face patterns in §1 are necessary but not
sufficient for (S). On vertices 0<1<2<3<4 take

    W = {012, 013, 023, 134, 234}.

No four vertices contain either forbidden three-face pattern
(this is checked by the five four-subsets). Nevertheless the joins
01~13~34~23~02 force p(0,1)=p(0,2), contrary to the shortcut
inequality of 012. This is a finite-path obstruction even though W
has no four-set all of whose triples are in W. It also shows the
method is a restricted sufficient route, not an equivalence with
arbitrary K4-free triple colourings.

The example was found by exhaustive enumeration of triple subsets on
five vertices, and the displayed equality chain proves it directly.
Finite tests do not establish a cardinal witness.

## 4. Constraints on this route

(a) The small-palette obstruction still applies. If the product of all
pair-label palettes has cardinal <θ, the classical pair Erdős–Rado
predecessor-tree argument at a singular strong-limit κ gives a
κ-sized subset with a constant joint pair label. Every defect vanishes
on that subset. See ROUTE-ELIMINATION.md §B/C in PR #9 for the precise
partition input; its paper proof does not rely on unverified Lean code.

(b) Column-injective pair maps also fail as a stand-alone countable
defect family. Fix z. In the positive lower link of one defect test,
each vertex y<z has at most one smaller neighbour x because
p(x,y)=p(y,z) and p(-,y) is injective. The graph is a forest: in any
finite cycle the greatest vertex would have two smaller neighbours.
It is bipartite. Countably many such lower links have a proper joint
labelling by 2^ω, which has size <θ at the 1218 parameters. The lower-link
chromatic obstruction of PR #9 §B yields a κ-sized zero family.

More generally, if every column fibre of every p_n is bounded by a
common infinite ν with ν<μ=ℵ_ω, greedy colouring in the ordinal order
uses at most ν⁺ labels per lower link (at most ν earlier neighbours).
The joint palette has size at most (ν⁺)^ℵ₀≤2^(ν⁺)<μ<θ, using that μ
is strong limit under GCH. The same obstruction applies. This does not
exclude arbitrary column-dependent fibres, or bounds growing cofinally
in μ or κ.

(c) Adding the defect test of the SAME column-small matrix q does not
repair a failed separated-list universal target. In the existing
countermatrix q(x,z)=f_j(i) for x in block B_i, z in B_j, i≤j, the
lists F_i are pairwise disjoint. If x and y are in distinct blocks,
q(x,y) and q(y,z) belong to distinct lists, so cannot be equal.
If x and y are in the same block, q(x,z)=q(y,z), so equal adjacent
labels force equality with the shortcut. Hence D_q never holds on
the counterfamily. The same holds for any relabelling injective on the
union of these lists. An independently chosen map, or a noninjective
relabelling, requires a separate analysis.

## 5. Combine with existing certified reductions, without claiming a solution

One may prepend a lower-link test from a negative pair colouring on κ
and injections of predecessors into κ. As in ThinZero/PR #6, any κ-sized
zero family then has order type exactly κ: otherwise some member has κ
predecessors in the family and its injected pair graph supplies a positive
triple. Give its positive colours disjoint tags from the defect indices.
It now suffices to meet (H) only on order-type-κ families surviving that
test; stronger two-ended tests can further restrict this class.
No proof of the resulting path-separation hitting principle is known here.

The concrete next task is to find a separated-component certificate
on the residual families, or to prove that this entire defect route
fails. Do not just check four vertices; enforce finite-path separation.
A construction with only finite or uniformly small column fibres is
already eliminated by §4.

Related sources:
- Corrected statement: https://github.com/google-deepmind/formal-conjectures/pull/8492
- Classical partition calculus: https://doi.org/10.1007/BF01886396
- Existing first-difference and thin-family work: https://github.com/Svyable/erdos-1218-palomar/pull/6
- Existing link-compression/high-chromatic work: https://github.com/Svyable/erdos-1218-palomar/pull/9
- Existing separated-list and unsafe-middle-tag analysis:
  https://github.com/Svyable/erdos-1218-palomar/blob/df57746e1237d504577318a9e47b8e11886cbf8a/research/NONTRANSITIVITY-MATCHINGS.md

This is AI-assisted research. No exhaustive novelty search or independent
referee review. No claim that the hitting condition is a consequence of
GCH; no Palomar registration or upstream status change.
