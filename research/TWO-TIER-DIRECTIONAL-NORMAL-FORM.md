# Two-tier directional normal form

2026-12-07. Paper-level ZFC deductions. Let kappa be singular
strong limit, theta=cf(kappa)>omega, lambda=2^kappa=kappa^+.
Under GCH these include corrected Erdos #1218.
Work in the full binary prefix tree, or the fat tree of a
lambda-sized binary image as defined in FAT-TREE-MEET-NODE-ROUTE.md.
All nodes considered in Q are fat splitting nodes. Notation
p <_e q means q extends p concatenated with bit e.

This note strengthens the exact directional antichain criterion
in DIRECTIONAL-TREE-EXACT-CRITERION.md. It does not prove the
existence of the required colourings.

## 1. Which meet systems arise from well-ordered antichains?

For a prefix antichain P, write Q(P) for its distinct pair meets.
Q(P) is meet-closed: for incomparable nodes of Q(P) choose a
P-member extending each; their meet is the meet of the nodes.
Comparable nodes meet at the shorter one.

If P is lexicographically well-ordered, Q(P) has no infinite
<_0-chain p_0 <_0 p_1 <_0 ... . Otherwise choose a P-member
extending p_i concatenated with 1 for every i; these exist
since p_i is a meet. These members decrease strictly in lex
order because all later ones extend p_i concatenated with 0.

Conversely, let Q be any nonempty meet-closed system of fat
splitting nodes with no infinite <_0-chain. Form P from all
children p concatenated with e (p in Q, e=0,1) whose cylinder
contains no proper extension of p in Q. These are fat prefixes.
They are pairwise incompatible: if one extended another's
missing child, its parent in Q would contradict the missing
child condition (or the two have the same parent, when they
are opposite children). For incomparable parents the meet
of the selected children equals the meet of their parents,
in Q; for the same parent it equals that parent; for comparable
parents it equals the shorter parent, because its selected
child must be opposite to the longer parent. Thus Q(P) subset Q.

Every p in Q has some P-member extending it: keep moving to
a Q-extension through the 0 child if possible. An infinite
sequence would be a forbidden <_0-chain. At termination the
missing 0 child is in P. Applying this inside each of p's two
child cylinders (or using the missing child itself) yields
two members of P meeting at p. Hence Q(P)=Q.

P is lex-well-ordered. Otherwise choice gives an infinite
strictly lex-decreasing sequence of members. For any infinite
tail, take the minimum length of adjacent pair meets in that
tail. All members of that tail share the prefix of that length
(by equality along adjacent pairs), and the crossing from its
1 child to its 0 child occurs exactly once. The minimum is
attained at that crossing. Pass to the infinite tail after
the crossing and repeat. The resulting meets are in Q(P) and
form a strictly increasing <_0-chain, contradiction.

Finally if |Q|=kappa, then |P|=kappa: |P|<=2|Q|, and
|Q|=|Q(P)|<=|P|^2. In the other direction |P|=kappa implies
|Q(P)|=kappa by the strong-limit argument in the prior note
(inject P into binary choices on Q(P), using a default bit
off a branch). Consequently one-sided antichain hitting is
equivalent to hitting all meet-closed kappa-sized systems Q
with no infinite <_0-chain. The statement works for any fat
tree; complement symmetry for the other orientation only
requires the full cube.

## 2. Finite left-rank truncation

For q in such a Q put ell_Q(q)=|{p in Q:p <_0 q}|.
This is finite: an infinite set of these predecessors has
an increasing omega-sequence in prefix order, and it is a
<_0-chain since each predecessor's 0 child contains q.
For p a prefix of q in Q, ell_Q(p)<=ell_Q(q), with strict
increase if p <_0 q. Since cf(kappa)>omega, some finite-rank
level has kappa nodes. Thus Q restricted to ell_Q<=n for
some n<omega has size kappa and is meet-closed (a meet is
a prefix of both nodes). The restriction has left rank
bounded by n even when rank is recomputed internally.

## 3. Right spines in finite-left-rank systems

A nonempty meet-closed system has a unique shortest node,
which is a prefix of every other node (otherwise the meet
would be shorter). In a system of left rank <=n the nodes
of rank zero form a <_1-chain R: incomparable rank-zero
nodes would have a meet in Q and one must extend its 0
child. Comparable rank-zero nodes necessarily extend via 1.

Each node q outside R has a unique first 0-turn ancestor
p in R. Indeed take the shortest p in Q with p <_0 q;
there can be no 0-turn ancestor of p, by transitivity.
For p in R, let Q_p be the nodes in Q extending p^0.
These are disjoint meet-closed systems of relative left
rank at most n-1, and Q is the disjoint union of R and
these Q_p. The same decomposition applies inside each
nonempty Q_p. This gives finite recursion depth.

Lemma: for any infinite regular mu, a meet-closed system
with bounded finite left rank of size >=mu contains a
<_1-chain of size mu. Induct on the rank bound. If the
root spine has >=mu nodes, take a subset. Otherwise there
are fewer than mu offshoot systems; by regularity one has
size >=mu. Apply induction, whose base n=0 is a chain.
QED.

## 4. Two-tier extraction theorem at singular kappa

Let Q be meet-closed, |Q|=kappa, with no infinite <_0-chain.
Truncate as in section 2. There are two possible extracted
subsystems, each meet-closed and of size kappa:

I: a single <_1-chain of size kappa.

II: R union (union_{p in R} C_p), where R is a <_1-chain
of cardinality theta, each C_p is a <_1-chain in the
0-child cylinder of p, every |C_p|<kappa, and
sup_{p in R}|C_p|=kappa. Empty C_p may be allowed.

Proof: at the root of the finite-rank decomposition,
if the spine has size kappa we have I. If an offshoot
system has size kappa, descend into it, lowering the
finite rank bound; repeat. If neither case holds, the
spine has size <kappa and every offshoot has size <kappa.
Their sizes must be unbounded in kappa, since otherwise
the disjoint union would have size <kappa. Recursively
choose theta distinct spine nodes whose offshoot sizes
dominate regular infinite mu_i<kappa increasing cofinally
to kappa. At stage i<theta, previously selected offshoot
sizes have supremum <kappa; choose a new offshoot large
enough. Section 3 yields a <_1-chain C_p of size mu_i
in each selected offshoot. Retain just these spine nodes
and child chains. Meets of nodes in different child
chains are the earlier spine node, and all other meets
are either comparable meets or spine nodes. Hence the
result is meet-closed. Its size is kappa. Finite descent
must terminate, so this proves the dichotomy.

Conversely any system of type I or II is meet-closed,
has size kappa and has no infinite <_0-chain (type II
has at most one 0-turn predecessor per node). Section 1
realizes it exactly as Q(P) of a fat lex-well-ordered
antichain of cardinality kappa. In particular, no
additional hypothesis on the order type of the theta-sized
root spine or the ordering of child sizes is required.

THEOREM: the one-sided directional criterion (A) is
equivalent to hitting every configuration of type I and II.
If a zero counterexample exists, extract a zero subsystem
as above; if a zero configuration exists, realize it as
a prefix antichain. This is exact within the restricted
meet-node setting, and does not assume (D) for the structural
extraction. On the full cube mirror for the opposite sign.

## 5. Exact distributed capacity criterion

Fix directional triangle-safe F_0,F_1 on comparable
splitting nodes. Call a <_1-chain R zero if F_1 vanishes
on all its pairs. For p in a zero root chain R of size theta,
and infinite mu<kappa, call p mu-admissible in R if there
exists a <_1-chain C of at least mu nodes extending p^0
with all the following properties:
  F_1 vanishes on pairs internal to C;
  F_0(p,q)=0 for all q in C;
  F_1(r,q)=0 for all r in R strictly before p and q in C.
These are exactly the zero requirements in the offshoot:
later root nodes and nodes in other child chains are
incomparable with q. We can take C of exactly mu nodes.

Assuming F_1 hits every <_1-chain of size kappa (type I),
type II is excluded iff for EVERY zero root chain R of
size theta there exists an infinite mu<kappa with
  |{p in R: p is mu-admissible in R}| < theta.

Forward implication of the criterion: if a zero type II
exists then for each mu<kappa, theta of its child sizes
are >=mu (otherwise cf(kappa)=theta contradicts cofinal
sizes). Each corresponding root is mu-admissible.
Reverse: if for some R every mu has theta admissible
roots, recursively choose distinct p_i in R and admissible
C_i of regular sizes mu_i increasing cofinally to kappa.
At each stage fewer than theta roots have been used.
Keep R and those child chains; no cross-child conditions
are needed. This is a zero type II.

This replaces arbitrary antichain hitting by two concrete
tests, of which the first is the known cofinality-type
branchwise obstruction and the second is a distributed
capacity bound. It does not prove the bound from GCH.

## 6. Next attacks and scope

P0: construct F_1 with no zero kappa-right-spine, and
F_0,F_1 with directional triangle safety such that the
distributed capacity bound holds on every zero theta-root.
Alternatively construct a zero two-tier system for every
candidate, which would rule out this restricted method.

The exact residual compatibility condition explains why
a branchwise negative pair colouring is insufficient:
the offshoot must be blocked by F_0 at its own root or
F_1 from an earlier root, uniformly enough across the
theta-many roots. For length-only rules the prior
DELTA-ONLY-NO-GO.md supplies a counterexample. No universal
no-go for prefix-dependent F_0,F_1 is proved here.

References: DIRECTIONAL-TREE-EXACT-CRITERION.md,
FAT-TREE-MEET-NODE-ROUTE.md, DELTA-ONLY-NO-GO.md.
Corrected problem:
https://www.erdosproblems.com/1218
https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
No independent review, priority claim, or Lean verification.
