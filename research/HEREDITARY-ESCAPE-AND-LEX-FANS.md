# Hereditary escape is insufficient; lexicographic fan reduction

2026-12-07. Paper-level results under ZFC + 2^kappa=kappa^+,
for singular strong limit kappa with theta=cf(kappa)>omega.
No resolution, priority, or Lean-verification claim.

## 1. Counterexample to the proposed cover route

Fix an injection e:lambda -> 2^kappa, lambda=kappa^+.
Write L for lexicographic order of the images. Define
p(x,y,z)=1 for a strict L-peak at y, 2 for a strict L-valley
at y, and 0 otherwise, with x<y<z in ordinal order.
This is the classical lexicographic colouring for the weaker
version of 1218 (not a new colouring).

It is safe: if all four faces on x<y<z<w were peaks, the
first and last faces would require y>_L z and z>_L y.
Valleys have the reverse contradiction.

There is no ordinal-indexed L-monotone sequence of length
lambda. Indeed, in such a sequence each consecutive pair
crosses the two successor cones of its longest common
prefix. Distinct consecutive pairs cannot cross the same
prefix: after a crossing the monotone sequence cannot return
to the first cone. There are only |2^{<kappa}|=kappa
possible prefixes, contradicting lambda many consecutive
pairs. The decreasing case is identical.

Nevertheless every lambda-sized set contains a kappa-sized
zero-homogeneous subset, by the classical pair theorem
lambda -> (kappa)^2_2 (PR #9), applied to the two possible
L-orientations of an ordinal-ordered pair. Thus p is not a
witness to corrected 1218.

Now take ANY lambda-sized ordered subdomain A and ANY local
ultrafilter representation of p restricted to A as in
LOCAL-ULTRAFILTER-NORMAL-FORM.md (if necessary first normalize
on a stationary set). Let U be a global ordinary ultrafilter
and let X be the vertices in A whose local types it extends.
Suppose |X|=lambda. For every x<y in X, every later z in X
must select the same colour at (x,y), since the pair elements
are fixed and U agrees with the local type at z. Fix x0=min X.
For each y in X above x0 the value p(x0,y,z), together with
the fixed L-orientation of (x0,y), uniquely determines the
L-orientation of (y,z). Therefore that orientation is
independent of z in X above y. Pigeonhole on two orientations
to get lambda many y with the same orientation, producing
an L-monotone sequence of length lambda. Contradiction.

Thus each global U covers fewer than lambda vertices, and
by regularity at least lambda global ultrafilters are needed
to cover the local types; lambda suffice by ordinary
ultrafilter extension. This argument applies to EVERY
lambda-sized subdomain possessing such a representation.
In particular the stationary normalization cannot rescue
the proposed safety-implies-small-cover strategy.

Conclusion: even hereditary maximal escape plus safety is
insufficient for corrected 1218. It is necessary to use the
actual kappa-hitting requirement, not merely escape.

## 2. Exact reduction to monotone families (and arbitrary pair shadows)

Fix e as above. The corrected negative relation is equivalent
to the existence of a safe countable triple colouring r
that hits every L-monotone kappa-sized subset of lambda.
Here safe means no positive monochromatic four-set and hit
means contain a positive triple. Forward is immediate.
Reverse: reserve separate positive colours for p and r,
use p when p is positive and otherwise r. Every positive
four-set would violate safety of its corresponding source.
Every kappa-set either contains a peak or valley, or is
L-monotone in ordinal order (all consecutive orientations
agree on every triple; this forces all pair orientations
to agree). In the latter case r hits it.

More generally, for any countable family of fixed countable
pair colourings q_i, one can require r to hit only the
kappa-sets simultaneously homogeneous for every q_i.
Define a preliminary triple colour as zero when all q_i
have constant colour on the three pairs, and otherwise use
the first failing i and the ordered triple of q_i-values
(a,b,c) on (xy,yz,xz). There are countably many nonconstant
patterns. If all four faces of x<y<z<w have the same
positive (i,a,b,c), shared pair yz gives b=a and shared
pair xz gives c=a, contradiction. So the preliminary
colouring is safe. Zero on every triple of H (|H|>=3)
is equivalent to q_i-homogeneity of H for each i (any
two pairs are connected via shared vertices). Combine
with r in disjoint palettes as above. This is an exact
reduction for any fixed family, not a proof of existence.

Under the current parameters even a countable family of
pair shadows has a joint palette of at most 2^aleph_0<theta,
so the pair theorem supplies a simultaneous homogeneous
kappa-set in every lambda-set. The preliminary colourings
alone cannot solve the problem.

## 3. Structural lemma: arbitrarily large first-difference fans

For distinct binary sequences write delta(x,y) for their
first differing coordinate, via e. Let H be an L-monotone
set of size kappa. For every infinite cardinal mu<kappa
there are h in H and an ordinal-increasing sequence
(x_i:i<mu) in H below h, and strictly increasing
(delta_i:i<mu) in kappa, such that
delta(x_i,h)=delta_i and delta(x_i,x_j)=delta_i for i<j.

Proof. Consider the tree of all prefixes of elements of H.
A branching level on h is a coordinate where both successor
cones occur in H. Encode each h by the binary choices it
makes at its branching levels, in their increasing order.
This coding is injective: for distinct h,h', their first
difference is a branching level of both, with identical
earlier branching levels and opposite choices there.
If every h had fewer than mu branching levels, the number
of codes would be at most |2^{<mu}|<kappa, by strong limit
(and mu<kappa). Contradiction.

Choose h with at least mu branching levels. At each such
level choose an offshoot in H differing from h first there.
For a fixed side of h in L, offshoots at increasing levels
approach h monotonically: those below h increase in L, those
above h decrease. Since H is L-monotone in ordinal order,
offshoots later than h in ordinal order would form a strictly
ordinal-decreasing sequence as the levels increase. There
can be only finitely many such levels; an infinite set of
levels would yield an omega-decreasing sequence of ordinals.
Hence at least mu branching levels admit earlier offshoots.
Choose mu such levels increasingly, and choose their offshoots
x_i. Their ordinal order is increasing, and at delta_i
every later offshoot still agrees with h while x_i differs.
This proves the assertions. QED.

Quantifier warning: this yields fans of each cardinal
mu<kappa, not a single fan of length kappa, nor necessarily
a fan whose levels are cofinal in kappa.

## 4. Safe first-difference lift and its precise limitation

If f:[kappa]^2 -> omega has no positive monochromatic triangle,
define r(x,y,z) on L-monotone triples by a positive colour
encoding the direction (< or >) of delta(x,y) vs delta(y,z)
and f of that unordered pair, when f is positive; otherwise
zero. Set r=0 on nonmonotone triples. For a monotone triple
the two adjacent differences are distinct and the shortcut
difference is their minimum.

Safety: if four faces had the same positive colour, all
are monotone and hence the four vertices are L-monotone.
Writing a,b,c for the three consecutive differences,
the common direction forces a<b<c or a>b>c. In the first
case the faces xyz, yzw, xzw realize f on (a,b),(b,c),(a,c).
In the second case xyz,yzw,xyw do so. This is a forbidden
positive triangle. Thus r is safe.

The fan lemma gives a sufficient hitting condition: if every
monotone kappa-set has some fan whose level set contains an
f-positive pair, r hits it (use x_i,x_j,h for i<j). But one
cannot obtain this simply by selecting a fixed mu<kappa
and requiring f to hit all mu-sized level sets: classical
Erdos-Rado gives kappa -> (mu)^2_omega for every mu<kappa,
since kappa is strong limit. A homogeneous set of size at
least max(mu,3) must be zero by triangle safety.
Thus arbitrary sub-kappa fan sizes alone do not establish
the sufficient condition. This does not refute the whole
first-difference lift: the actual realizable fan level
sets may have extra structure, which would have to be used.

## 5. Next gated task

Determine whether realizable fan-level families, for a
carefully chosen injection e, admit a countable safe
first-difference hitting rule; or prove a general
counterexample to this restricted route. Retain the exact
monotone/pair-shadow reduction for non-delta-dependent
constructions. No further safety-only cover conjecture
should be treated as a solution target.

Sources:
- Corrected problem: https://www.erdosproblems.com/1218
- Classical lex colouring and distinction from corrected target:
  https://erdosproblems.ai/wiki/problems/set_theory/E1218/claims/2026_09_02_li
- Pair input: PR #9; standard Erdos-Rado theorem for the
  sub-kappa assertion.
- Related normal form: LOCAL-ULTRAFILTER-NORMAL-FORM.md.

No independent referee, novelty audit, or kernel check for
these deductions. No claim that any auxiliary sufficient
condition is currently available from GCH.
