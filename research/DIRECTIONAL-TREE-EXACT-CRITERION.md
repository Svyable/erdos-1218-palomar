# Directional tree orders: exact criterion for meet-node constructions

2026-12-07. Paper proof; not a resolution, novelty claim, or
Lean verification. Let kappa be singular strong limit and
lambda=2^kappa=kappa^+. Work with a well-order of type lambda
of A subset 2^kappa, |A|=lambda. Let T be its fat prefix tree
and prune A to A* as in FAT-TREE-MEET-NODE-ROUTE.md.
All nodes used as pair meets are splitting nodes of T.
The full cube is a permitted special case.

## 1. Directional orders and realizability

Write p <_e q (e=0,1) iff p^e is a prefix of q, where p^e
means p concatenated with bit e. This is a strict partial
order on splitting nodes. It is transitive because the bit
of q at |p| remains the same in every extension of q.
Every pair of properly comparable nodes belongs to exactly
one of these two orders, with the shorter node first.

For three lex-increasing leaves x<Lex y<Lex z, let
u=x meet y, v=y meet z. Their lengths differ. If |u|<|v|,
then u <_1 v: y,z extend u^1, x extends u^0.
If |v|<|u|, then v <_0 u: x,y extend v^0, z extends v^1.
For lex-decreasing triples reverse the roles of the first
and last leaves; the same two comparable-node cases occur.

Conversely every p <_e q of fat splitting nodes can be
realized as the two adjacent meets of three monotone leaves:
choose two representatives in the two fat children of q,
and one in the opposite child p^(1-e). Their lex order
fixes the increasing or decreasing enumeration. Because
each cylinder contains lambda many representatives, choose
them in that enumeration in increasing given well-order.
Thus every edge in the directional graph is realizable
for either sign of lex monotonicity.

Likewise every p <_e q <_e r can be realized by four
monotone leaves with consecutive meet nodes p,q,r in
one order or the reverse. Use the opposite child cylinders
at p and q, and the two child cylinders at r. All four
cylinders are fat and incompatible. Choose representatives
in the required lex orientation and increasing well-order.
The four triple faces use all three comparable-node pairs
of {p,q,r}. This works for both lex signs.

## 2. Exact safety and hitting criterion within the class

Let a meet-node rule be a triple colouring whose value on
monotone triples is determined by the two ordered adjacent
meet nodes and the sign of lex monotonicity. Outside
monotone triples it may be arbitrary.

There exists a safe meet-node rule hitting all kappa-sized
monotone subsets of A* iff there exist two functions
F_e:{(p,q): p <_e q, p,q splitting in T}->omega satisfying:

(D) For each e, no directional chain p <_e q <_e r has
    F_e(p,q)=F_e(p,r)=F_e(q,r)>0.

(A) For every fat-prefix antichain P of cardinality kappa
    that admits an enumeration increasing or decreasing
    in lex order (order type a well-order), the meet set
    Q(P)={a meet b: a,b in P distinct} contains p <_e q
    with F_e(p,q)>0 for some e.

Proof of necessity. From the meet-node rule define four
edge functions F_{e,s}, one for each e and lex sign s,
using the realization in section 1. They are well-defined
by the meet-node hypothesis. Each satisfies (D): otherwise
the four-leaf realization of its directional triangle
would give a forbidden positive monochromatic four-set.
For each e combine its two sign functions using first
positive source and value, with disjoint countable palettes
and zero iff both vanish. This preserves (D) because a
positive monochromatic triangle in the combined function
would be one in its indicated source.

For any P in (A) choose representatives in lex-monotone
enumeration, increasing in the given well-order; each
cylinder is fat. The meet-node rule hits this kappa-set.
The positive triple's two meet nodes are in Q(P), and
its sign-specific edge value is positive. Hence the
combined F satisfies (A).

Proof of sufficiency. Use disjoint positive palettes:
peak and valley on nonmonotone triples; on monotone triples
use zero for F_e=0, otherwise encode (e,s,F_e(p,q)), where
p is the shorter and q the longer meet node and s the
lex sign. The peak/valley colours are safe.

Suppose four faces have the same positive directional
colour. The four leaves are lex-monotone (a sequence
with every triple monotone has constant pair orientation).
Their three consecutive meet nodes have lengths a,b,c.
A fixed e and sign force the adjacent length comparisons
to agree, so a<b<c or a>b>c. In the former case the
shorter-to-longer meets make a chain in the corresponding
<_e order; in the latter they make the reverse chain.
The minimum identity for monotone leaves shows that the
four faces use all three pairs of the chain. Their common
F_e colour violates (D). This is the safety proof.

If H is a monotone kappa-set, take its first kappa
members in the well-order. For each successor index
i<kappa choose a fat prefix of h_i extending beyond
its first differences with both immediate neighbors
(the successor exists since kappa is an infinite initial
ordinal, hence limit). The cylinder contains no other
member of H by lex convexity. These prefixes form an
antichain P of size kappa admitting the relevant monotone
enumeration. Its pair meets are exactly those of the
chosen successor-index leaves. By (A) some p <_e q in
Q(P) is positive. Choose two P-members meeting at q and
one P-member in the opposite child of p; the latter
exists because p is itself a meet of P-members. Their
adjacent meets in lex order are p,q in one order or
the other. The corresponding H-triple is positive.
All nonmonotone H already hit the peak/valley rule.
This proves sufficiency and the equivalence within the
stated restricted construction class.

In particular (D)+(A) implies corrected 1218 under GCH.
It is not necessary for unrestricted triple witnesses.

## 3. Why this genuinely weakens the earlier sufficient target

The previous sufficient condition (S) prohibited positive
monochromatic triangles on all prefix chains, even those
whose two successive extension bits differ. This is
unnecessary. For example take a fixed chain p<q<r
with q extending p^0 and r extending q^1. Put colour 1
on its three proper comparable pairs, zero everywhere
else, using the same numerical label in both directional
graphs. Neither directional graph has a positive triangle,
because the three pairs do not lie in one directional
order. The unsplit comparable-pair rule nevertheless
has a positive triangle on a prefix chain.

The previous (H) required hitting every meet-closed
kappa-sized system of splitting nodes, while (A) only
tests systems actually generated by fat prefix antichains
with monotone enumerations. These are sufficient and
necessary within the meet-node class, by section 2.
No assertion that (H) and (A) are inequivalent as existence
principles is made.

## 4. On the full cube, one lex orientation suffices

On 2^{<kappa}, define bitwise complement J. It reverses
lex order, preserves meets, and interchanges <_0 and <_1.
If a pair of directional colourings satisfies (D) and (A)
only for lex-increasing well-ordered kappa-antichains,
define mirrored edge functions G_e(p,q)=F_{1-e}(Jp,Jq).
They satisfy (D), and hit decreasing well-ordered
antichains (their complements increase). Combine F and G
by first positive source in disjoint palettes. The result
satisfies (D)+(A) for both signs.

Thus for a sufficient construction under GCH one may
work entirely on the full binary tree and require hitting
only lex-increasing well-ordered kappa-antichains. This
symmetry is not automatic for arbitrary fat subtrees,
which may not be closed under complement.

## 5. Cofinality relation: mandatory local test, not a solution

On any fat one-sided kappa-comb the chain of its meeting
nodes lies entirely in one directional order. The
restriction of F_e must be a witness to the negative
pair relation kappa -/-> (kappa,3,3,...)^2, because
any kappa-sized zero set of those nodes would give a
zero antichain by taking their opposite child prefixes.
The same applies on every kappa-sized subcomb.

Known negative pair colourings at theta=cf(kappa)
can be lifted to the coordinate cardinal kappa by
partitioning kappa into theta blocks of sizes <kappa,
colouring distinct blocks by the negative pair rule
and within blocks zero. A kappa-sized set must meet
theta blocks; triangle safety and hitting follow.
Pulling that colouring back along prefix lengths
does satisfy (D) and the mandatory comb test, for both
directions. But DELTA-ONLY-NO-GO.md shows the resulting
pure level rule fails the antichain test (A) on the
full cube. Hence the cofinality construction must be
used with actual branch-dependent data. The earlier
two-tier counterexample distinguishes branchwise
hitting from antichain hitting.

Next constructive target: directional edge functions
that distinguish branching patterns, not merely a
negative pair colouring on each branch. Exact test:
(D) and one-sided (A) on full cube. A no-go result
for this exact class would eliminate all meet-node-only
constructions (on the particular tested domain), not
arbitrary vertex-dependent colourings. A successful
construction would settle the corrected conjecture.

References:
- Corrected statement and weaker known variant:
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- FAT-TREE-MEET-NODE-ROUTE.md; DELTA-ONLY-NO-GO.md.
- Garti-Hayut-Shelah, related negative pair result:
  https://arxiv.org/abs/2502.16625 (see prior notes for
  hypotheses and distinction between GCH and stick).
No independent referee, novelty audit, or kernel check.
