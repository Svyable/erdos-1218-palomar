# Unconditional stationary normal form for corrected 1218

Paper-level deduction, 2026-12-06. No new axioms beyond ZFC; apply at the
GCH parameters of corrected 1218. No solution or priority claim.

Let lambda=kappa^+ and let d:[lambda]^3 -> omega have no positive
monochromatic four-set. For each pair x<y and n>0 put
S_n(x,y)={z>y:d(x,y,z)=n}.

## Normal form theorem

There is a club C in lambda such that for x<y<z in C:

(1) If d(x,y,z)=n>0 then S_n(x,y) is stationary.
(2) If S_n(x,y) intersect S_n(x,z) intersect S_n(y,z) is nonstationary,
then no w in C above z belongs to that intersection.

Proof: for each beta<lambda take the union of all nonstationary
S_n(x,y) with x<y<=beta, and all nonstationary triple intersections
with x<y<z<=beta. There are at most max(aleph_0,|beta|)<lambda
sets. The union is nonstationary by lambda-completeness of NS_lambda.
Choose a club E_beta avoiding the union. The diagonal intersection
C of the E_beta is club. For z in C above y use E_y for (1); for w
in C above z use E_z for (2). QED.

In particular, on C, any positive n-triple has a stationary
completion set, and its three pair completion sets have empty
intersection (even in the original domain): any point in their
intersection would be a fourth vertex above z of the same colour.

## Exact unconditional reduction to stationary set systems

The negative relation lambda -/-> (kappa,4,4,...)^3 is equivalent to
the existence of sets T_n(x,y) subset lambda, n>0, x<y<lambda,
satisfying the following conditions.

(A) Each T_n(x,y) is either empty or stationary, and lies above y.
(B) For each pair the sets T_n(x,y) are pairwise disjoint.
(C) If z belongs to T_n(x,y), then
    T_n(x,y) intersect T_n(x,z) intersect T_n(y,z) = empty.
(D) Every H subset lambda of size kappa contains x<y<z with
    z in T_n(x,y) for some n.

Forward proof requires care: simply restricting to C need not
preserve stationarity of a completion set relative to C if the
set was stationary in lambda? In fact stationary sets intersect
every club in a stationary set, so restriction to C does preserve
stationarity. For a stationary S, S intersect C is stationary
relative to the continuous increasing enumeration of C. For a
nonstationary S, (1) ensures its restriction to C above the pair
is empty. Reindex C by its continuous increasing enumeration.
The original d restricted to C retains hitting, disjointness,
and the empty-intersection condition. Its completion sets give
(A)-(D).

Reverse: set d(x,y,z)=n when z belongs to T_n(x,y), otherwise 0.
(B) makes this well-defined, (D) excludes a large zero set, and
(C) excludes a positive four-set. QED.

This equivalence has no pair-defect or triangle-free-link
restriction. It is a normal form, not a proof of existence.

## A Boolean-algebra obstruction

Let b_n(x,y)=[T_n(x,y)] in P(lambda)/NS_lambda.
For any x<y<z with z in T_n(x,y), the meet of the three b_n
values is zero, by (C). By (A) the first value is nonzero.
Thus a candidate cannot have all three pair values equal
at a positive triple.

Suppose the joint Boolean profiles b(x,y)=(b_n(x,y):n>0)
take fewer than theta=cf(kappa) values, where kappa is singular
strong limit. The classical pair partition theorem from PR #9
gives H of size kappa with constant joint profile. If H contains
a positive triple of colour n, its three Boolean values agree
and are nonzero, contradicting the zero meet. Therefore H is
zero-homogeneous.

This argument applies to arbitrary triple witnesses after the
normal-form thinning, not merely to defect maps. It also applies
if the profiles have fewer than theta values on the pairs of
some lambda-sized subset. It is a necessary condition only.

## Remaining exact obligation

Construct a stationary set system satisfying (A)-(D) under GCH,
or derive a contradiction from those four conditions. The new
normal form permits work in the stationary ideal quotient, but
membership of individual z is not determined by a quotient
class. One must not infer (D) from nonzero Boolean values or
stationarity alone: a kappa-sized test set may be bounded.

No claim that the quotient formulation simplifies the global
hitting problem enough to solve it. No independent review or
Lean verification of these deductions. The original submission
and metadata are untouched.

Related: PR #9 (classical pair input), PR #11 (restricted defect
route), ACTIVE-PROFILE-OBSTRUCTION.md.
