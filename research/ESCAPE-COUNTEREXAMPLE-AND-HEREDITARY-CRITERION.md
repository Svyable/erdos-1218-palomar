# Escape counterexample and hereditary coherence criterion

2026-12-07. ZFC paper-level argument at singular strong limit
kappa, theta=cf(kappa)>omega, lambda=kappa^+. Corrected 1218
uses these parameters under GCH. No resolution or novelty claim.

This note tests Section 4 of LOCAL-ULTRAFILTER-NORMAL-FORM.md,
which proposed bounding the global ultrafilter extension-cover
number using four-set safety. That implication is false, even
with the full simultaneous stationary recurrence of Section 1.
We give an explicit counterexample, independent of the classical
lexicographic coloring. In particular no assertion about escape
for the classical coloring is needed or established.

## 1. Counterexample with stationary recurrence

Let S=E^lambda_theta. Choose y0 in S with at least kappa
predecessors in S, and distinct markers a_i in S below y0
for i<kappa. Such y0 exists since S has size lambda and order
type lambda. Put D=S intersect (y0,lambda).

Let P be the family of binary partial functions on kappa
whose domains have size <theta. |P|=kappa by
kappa^{<theta}=kappa (singular strong limit, as in the local
normal-form note).

Partition D into stationary sets D_p indexed by p in P.
This is possible by the stationary splitting theorem at
a regular successor cardinal (Ulam/Solovay; see references).
For each z in D_p choose a distinct total binary function
f_z:kappa -> 2 extending p. To make this precise, well-order
D in increasing order and recursively select an unused extension.
Every p has 2^kappa>=lambda extensions because deleting <theta
coordinates leaves kappa coordinates. At any stage <lambda,
at most kappa functions were used. Thus all f_z are distinct,
and every p is extended by f_z on a stationary subset of D.

On increasing triples of S define
  d(x,y,z)=1 if y=y0, x=a_i for some i<kappa,
              and f_z(i)=1;
  d(x,y,z)=0 otherwise.

The condition mentioning f_z only applies if z>y0, so it is
well-defined. The sole positive color cannot contain a
monochromatic four-set: for x<y<z<w, simultaneous positivity
of (x,y,z) and (x,z,w) would force y=z=y0.

D is a zero-homogeneous set of size lambda, stronger than
the failure of kappa-hitting required for the counterexample.

For each z in S, any <theta pair coordinates below z have
a stationary joint realization set in S. If z<=y0, the
coordinates cannot have second vertex y0, and every later
w in D realizes the all-zero pattern. If z>y0, the only
nonconstant coordinates are (a_i,y0). Restrict f_z to the
<theta many indices appearing; the resulting p belongs to P.
All points of D_p beyond the sup of the vertices realize
the pattern. Removing that bounded initial segment preserves
stationarity. This includes the empty pattern. Thus the exact
stationary recurrence needed for the local ultrafilter
normal form holds already on S, without thinning.

Take the Boolean completion profiles and local types U_z
as in LOCAL-ULTRAFILTER-NORMAL-FORM.md, in P(lambda)/NS_lambda
relative to [S]. For each i, the pair (a_i,y0) has
b_1(a_i,y0) in B_z for every z in D. Both binary values occur
stationarily, by the singleton partial assignments, so each
such b_1 is nontrivial. For z,z' in D distinct there is i
with f_z(i) != f_z'(i). Consequently the two local
ultrafilters disagree on the shared element b_1(a_i,y0).
No global ultrafilter can extend both.

Hence every global ultrafilter extends at most one tail
type U_z, and the minimum extension-cover size is lambda.
The upper bound follows by ordinary ultrafilter extension
for each local type. We have simultaneous recurrence,
positive four-set safety, and maximal escape, but even a
lambda-sized zero set. QED.

Conclusion: the proposed safety-only global extension-cover
bound is impossible in ZFC at exactly the target parameters.
This does not rule out a bound after further hypotheses,
or using hitting itself in a noncircular way.

## 2. Hereditary coherence obstruction

Now let d be an arbitrary successful candidate for corrected
1218, and restrict to any A subset of its domain with |A|=lambda.
Define a graph G_A on A by joining z<w precisely if there
exist x<y<z in A with d(x,y,z) != d(x,y,w).

Claim: chi(G_A)=lambda for every such A.

Proof. If chi(G_A)<=kappa, regularity of lambda supplies an
independent set I subset A of size lambda. For every x<y in I,
define q(x,y) as the common value d(x,y,z) for z in I above y.
Such z exist; independence of any two such z guarantees
equality. The classical pair partition relation
lambda -> (kappa)^2_omega at singular strong limit kappa with
cf(kappa)>omega gives H subset I of size kappa on which q
is constant n. Every triple of H has d-color n. If n=0
this violates hitting, and if n>0 it violates four-set safety.
Contradiction. The upper bound chi<=lambda is trivial. QED.

This graph is defined on raw colorings, without stationarity,
ultrafilters or cardinal arithmetic beyond the classical pair
input. Its edge relation depends on A through the earlier
witness pairs, not merely through restricting vertices.
In particular it is NOT enough to show that G_lambda has
large chromatic number.

In the stationary local-type formulation, for any A subset S,
restrict B_z to the <theta-closed algebra generated by pairs
from A below z and restrict U_z to that algebra. For z<w in A,
the two restricted types agree on their common domain iff
there is no edge of G_A: agreement on generators gives agreement
on all <theta expressions by completeness. The common domain
is the smaller algebra. Any independent family of types has
the finite intersection property as a family of filters:
for finitely many elements chosen from different local types,
their domains are nested and all elements are in the type
with largest domain among those finitely many. The meet is
nonzero. The ordinary ultrafilter extension theorem then
gives a common global extension on the union algebra.
Conversely a common extension implies independence.

Thus the least number of global ultrafilters covering the
A-restricted types equals chi(G_A) (assign each type to one
covering ultrafilter; conversely extend each independent
color class). Every successful candidate must have maximal
cover number hereditarily on lambda-sized A. The counterexample
in Section 1 fails this: taking A=D makes G_A edgeless,
because none of its earlier pairs has second vertex y0.

## 3. Research gates

Established at paper-proof level:
- Full recurrence and safety do not imply a small extension cover.
- Successful witnesses have hereditary chromatic maximality for
  the earlier-pair disagreement graphs.
- These graphs compute the exact restricted-type cover number
  in the local Boolean normal form.

Not established:
- Hereditary chromatic maximality implies kappa-hitting.
- Four-set safety prevents hereditary chromatic maximality.
- The desired partition relation in either direction.

Next attack: study the hereditary graph criterion together with
the size-kappa zero sets (which may be bounded), not the global
cover invariant alone. A construction that distinguishes types
only via a fixed bounded marker set cannot satisfy the criterion.
Do not elevate a necessary condition to an equivalent reduction.

References:
- Ulam/Solovay stationary splitting: Jech, Set Theory, 3rd
  millennium edition, Theorem 8.10; alternatively
  https://caicedoteaching.wordpress.com/2009/04/06/580-partition-calculus-3/
- Classical pair theorem: PR #9.
- Corrected statement: https://www.erdosproblems.com/1218
- LOCAL-ULTRAFILTER-NORMAL-FORM.md.

No Lean check, independent referee report, or priority audit
has been obtained. Existing problem status and registry unchanged.
