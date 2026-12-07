# Fat combs and a meet-node graph route to corrected 1218

2026-12-07. Paper-level deductions, no solution, novelty or
kernel-verification claim. Work in ZFC with kappa singular
strong limit, lambda=kappa^+=2^kappa and theta=cf(kappa)>omega.
Under GCH these include the corrected 1218 parameters.
The target is lambda -/-> (kappa,4,4,...)^3.

## 1. Pruning arbitrary large binary images

Let A subset 2^kappa have size lambda, well-ordered in any
order of type lambda. A bounded binary prefix p is fat if
A_p={x in A:p subset x} has cardinality lambda.
There are kappa bounded prefixes in all. Each nonfat prefix
has at most kappa representatives. Remove their union from A,
obtaining A* of size lambda. Each fat prefix still contains
lambda representatives of A*, and every prefix of a member
of A* is fat. Let T be the tree of fat prefixes. A node
splits in T if both immediate binary successors are fat.

For h in A*, encode h by its bit choices at its T-splitting
levels, listed in increasing order. The coding is injective:
if h differs from h', their first differing coordinate is
a T-split, all earlier split levels and choices agree, and
the choices at this split differ. For branches with fewer
than kappa splitting levels the codes have length <kappa.
There are only |2^{<kappa}|=kappa such codes (strong limit).
Hence at most kappa members of A* have fewer than kappa
splitting levels.

In every fat cylinder choose h in A* with kappa splitting
levels. Removing the bounded initial segment of levels
below the cylinder leaves kappa splits. By finite pigeonhole,
for one bit epsilon in {0,1}, h chooses epsilon at kappa
of the remaining splitting levels. Enumerate these levels
increasingly as (a_i:i<kappa), and write u_i=h|a_i.
The cylinders with prefix u_i followed by 1-epsilon
are fat, pairwise disjoint, and arranged monotonically in
lex order as i increases: increasing when epsilon=1,
decreasing when epsilon=0. Any representatives from
distinct cylinders i<j meet at u_i.
The lambda representatives of every cylinder allow choosing
one per cylinder in increasing given well-order, by
recursion of length kappa and regularity of lambda.

This is an arbitrary-image fat-comb theorem; no closed
perfect subtree or full-cube embedding is asserted.

## 2. Necessary branchwise pair obstruction

Consider any safe countable triple colouring d on A
(safe = no positive monochromatic four-set) for which on
triples monotone in lex order and increasing in the given
well-order, the colour is determined by the ordered pair
of actual meet nodes (x meet y, y meet z) and the sign
of lex monotonicity. Off those triples d may be arbitrary.
This class includes level-only rules and prefix-dependent
rules, but not general vertex-dependent rules.

On any fat one-sided comb as in section 1 define f({i,j})
for i<j to be the d-colour of the ordered meet pair
(u_i,u_j) for the comb's fixed lex sign. This is well-defined
because all representatives have the same two meet nodes
when chosen in increasing order from three cylinders
with indices i<j<l.

The pair rule f has no positive monochromatic triangle.
If i<j<l carry a common positive pair colour, choose
four increasing representatives from the cylinders
i,j,l,m where m>l. The four triples have meet pairs
(u_i,u_j), (u_i,u_j), (u_i,u_l), (u_j,u_l),
contradicting safety.

If f has a kappa-sized zero set of indices, choose increasing
representatives on those indices. Every triple has a
zero meet-pair colour; this is a kappa-sized zero set for d.

Consequently, if d solves corrected 1218, EVERY fat
one-sided kappa-comb induces a witness to
kappa -/-> (kappa,3,3,...)^2, also on each kappa-subcomb.
This is stronger than merely requiring one negative pair
colouring on the coordinate cardinal.

Corollary: finite palette on ANY kappa-sized subcomb is
impossible for a successful d of this class. By the
Erdos-Dushnik-Miller theorem kappa -> (kappa,omega)^2,
successively delete each of finitely many positive
triangle-free pair colours by restricting to a kappa-sized
independent subset. The remaining kappa-set is zero.
In particular every finite-colour meet-node rule on an
arbitrary large image fails. This does not rule out
unrestricted finite-colour triple witnesses, nor countable
meet-node rules. The hypothesis concerns the induced
pair palette on a subcomb, not the nominal palette.

## 3. Exact antichain test for meet-node rules after pruning

Let d be as in section 2, restricted to A*. A prefix
antichain P in T of cardinality kappa whose cylinders are
arranged in a well-order or reverse well-order in lex order
can be enumerated in that monotone direction. Choose one
representative per cylinder in increasing given well-order.
All pair meets and lex signs of triples depend only on P.
Thus if every triple of P has zero colour under the
meet-node rule, d has a kappa-sized zero set.

Conversely, suppose H subset A* is a kappa-sized zero set
and is lex-monotone in the given well-order. Pass to a
subset enumerated in order type kappa. For every successor
index i<kappa choose a prefix p_i of h_i extending beyond
both its first difference with its immediate predecessor
and its first difference with its immediate successor
(which exists as kappa is a limit ordinal).
Its cylinder contains neither neighbor, and by lex
convexity contains no other member of H. The p_i are
therefore pairwise incompatible, all fat, and have the
same lex monotonicity as their representatives. For any
three of the prefixes their pair meets equal those of
their representatives. Hence they form a zero prefix
antichain of size kappa for the rule.

This proves an exact hitting test for lex-monotone
kappa-sets on the pruned domain. Combine with the disjoint
peak/valley palette to handle nonmonotone sets. This test
does not claim equivalence for arbitrary d with vertex
dependence. A kappa-antichain without a monotone enumeration
of cardinality kappa is not automatically a counterexample.

## 4. A new sufficient graph construction target

On the full tree 2^{<kappa} (or on the fat tree T) let
F colour unordered pairs of distinct comparable nodes by
omega. Suppose:
(S) on every chain, F has no positive monochromatic triangle;
(H) every meet-closed subset Q of the splitting nodes of
    cardinality kappa has two comparable nodes with positive
    F-value.
Meet-closed here means the meet of every two nodes of Q
belongs to Q; comparability includes proper extension only
for pair colouring. The full tree's nodes all split.

Then define d on ordinal-ordered triples by first using
the classical peak/valley colouring on nonmonotone triples.
On lex-monotone triples put d=0 if F of their two distinct
comparable meet nodes is zero; otherwise encode its
positive value together with the direction of their
lengths (and optionally the lex sign), using disjoint
positive palettes from the peak/valley colours.

Safety: a positive monochromatic quadruple from the
meet-node palette must be lex-monotone, since all four
triples are monotone. If its consecutive meet lengths
are a,b,c, equality of direction tags forces a<b<c
or a>b>c. The consecutive meet nodes then form a chain,
and the four faces use all three pairs of this chain.
Their common positive F-colour violates (S). The
peak/valley palette is safe separately.

Hitting: take a lex-monotone kappa-set H in A*.
Let Q={x meet y:x,y in H distinct}. Each node of Q
splits in T. Q is meet-closed: comparable nodes meet
at the shorter one; for incomparable nodes, select a
leaf of H extending each and their meet equals the
meet of the nodes. Q has cardinality kappa. Upper bound
comes from |H|^2=kappa. If |Q|<kappa, encode each h in H
by its bits at the nodes of Q along its branch (assign
a fixed default to nodes off the branch). At the meet
of any two distinct leaves the bits differ, so this
gives an injection H -> 2^Q, contradicting strong limit.
By (H), choose proper comparable p subset q in Q with
F({p,q})>0. Since q is a meet of two leaves of H and
extends one child of p, choose these two leaves and
a third H-leaf extending the other child of p (exists
because p is a meet). In their lex ordering the two
adjacent meets are p and q in one of the two orders.
Because H is monotone in the given well-order, the
triple is positively coloured. Done.

Thus (S)+(H) suffices for corrected 1218, using a graph
on at most kappa nodes instead of a triple colouring on
lambda vertices. These conditions are NOT proved from GCH.
(H) may be stronger than necessary; section 3 gives
the exact test within the meet-node class instead.

## 5. Next attack and limits

P0: construct F satisfying (S)+(H), or find a meet-closed
kappa-sized zero tree for every chain-triangle-safe F.
Unlike the old level-only route, F may depend on the
entire prefix contents and vary between incomparable nodes.

A potential starting point is to assign local negative
pair colourings on branches using the known cofinality
relation at theta=aleph_(omega+1), but the assignments
must agree on shared initial segments. A separate
negative colouring on each branch is not a well-defined F.
The old two-tier construction shows that using only
coordinate ranks cannot solve the full-cube version.
A new proof must exploit node identity and control
zero meet-closed branching systems, not only long chains.
No claim that (H) follows from branchwise hitting.

P1: test the weaker exact antichain criterion from section
3 if (H) is refuted. P2: retain unrestricted vertex-dependent
colourings as an independent route if meet-node rules fail.

Sources and context:
- corrected statement https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- classical negative stepping-up conjecture, #1167:
  https://erdosproblems.ai/wiki/problems/set_theory/E1167
- Erdős-Dushnik-Miller pair theorem, kappa -> (kappa,omega)^2,
  e.g. https://doi.org/10.1017/S000497272300051X (do not rely
  on this DOI as source without verification); accessible
  theorem statement in https://arxiv.org/abs/2609.02703
- #1168 context: https://arxiv.org/abs/2502.16625
- previous DELTA-ONLY-NO-GO.md and HEREDITARY-ESCAPE-AND-LEX-FANS.md.
No independent review, novelty audit, or Lean validation.
