# Active-profile compression obstruction for pair-defect hitting

2026-12-06. AI-assisted paper proof; no priority claim or resolution of 1218.
Extends PAIR-TRANSITIVITY-DEFECTS.md on this draft research branch. The
registered-candidate main snapshot, comparator and metadata are unchanged.

## 1. Definitions and partition input

Let kappa be singular strong limit, theta=cf(kappa)>2^aleph_0 and
lambda=kappa^+. For corrected 1218 under GCH, theta=aleph_(omega+1).
Let p_n:[lambda]^2 -> A_n for n<omega, with unrestricted palettes, and
D_n(x,y,z) mean p_n(x,y)=p_n(y,z) != p_n(x,z), for x<y<z.

Fix A subset lambda of size lambda. All pairs and completions below are
restricted to A, with its induced well-order of type lambda. Put

    E_n(x,y) = {z in A : y<z and D_n(x,y,z)}.

For either of the following ideals on A define a pair (x,y) to be n-active
when E_n(x,y) does not belong to the ideal:
- I_b: bounded sets (equivalently sets of cardinal <lambda);
- I_ns: nonstationary sets under the increasing enumeration lambda -> A.

Use the tagged disjoint union of palettes, and let

    r_y(x)(n) = Some(p_n(x,y)) if (x,y) is n-active, None otherwise,
    R_y = {r_y(x) : x in A, x<y},
    s_y(x) = {n : r_y(x)(n) != None}.

Activity is a property of the pair, not just its label. In particular
E_n(x,y) may be small even when the outgoing fibre of p_n(y,-) at
p_n(x,y) is large. The support records precisely which coordinates
are active.

We use the classical pair partition relation

    lambda -> (kappa)^2_gamma  for every gamma<theta.

This is the predecessor-tree input recorded in ROUTE-ELIMINATION.md,
section B, in PR #9. The strong-limit condition bounds the number of
tree codes at each level of height <kappa by kappa; a tree with lambda
nodes therefore has a branch of length kappa, end-homogeneous for
the earlier-vertex pair colour. Since gamma<cf(kappa), some colour
occurs on kappa of the branch vertices. No new formalization of
that cardinal input is claimed here.

## 2. Main theorem (bounded completion version)

Suppose B={y in A : |R_y|<theta} has size lambda, with activity
defined using I_b. Then there exists H subset A of size kappa
on which every D_n vanishes.

Proof.

<1>1. Uniformize profile sizes.
Since lambda is regular and theta<lambda, there is B0 subset B of
size lambda and a fixed infinite gamma<theta such that |R_y|<=gamma
for y in B0. Choose an injection e_y:R_y -> gamma independently
for each y in B0. This step does not require globally comparable labels.

<1>2. Remove all inactive completions.
Recursively choose an increasing sequence C of lambda elements of B0.
At stage alpha<lambda there are <lambda earlier pairs and countably
many n. For each earlier pair (x,y) and n for which E_n(x,y) is bounded,
avoid that entire E_n(x,y). The union is bounded in lambda by regularity.
Choose the next vertex of B0 above all excluded bounds and earlier
vertices. Thus on C,

    D_n(x,y,z) implies n in s_y(x).

Note that the profile activity was computed relative to A, not recomputed
on C. The assertion only uses the implication just established.

<1>3. Compress incoming profiles.
Colour the pairs x<y of C by

    q(x,y) = (e_y(r_y(x)), s_y(x)).

The joint palette has cardinal <=gamma * 2^aleph_0 <theta. The
support coordinate is essential because e_y can vary with y.
The pair partition input yields H subset C of size kappa on which
q is constant.

<1>4. Contradiction.
Suppose x<y<z in H satisfies D_n(x,y,z). By <1>2, n is in s_y(x).
Equality of q(x,y) and q(x,z) implies n is in s_z(x).
Equality of q(x,z) and q(y,z), together with injectivity of e_z,
implies r_z(x)=r_z(y). Their active n-coordinate therefore gives

    p_n(x,z) = p_n(y,z) = p_n(x,y),

contradicting the shortcut inequality. QED.

Consequently a stand-alone countable family hitting every kappa-set
must, on EVERY A of size lambda, have |R_y|>=theta for all but a
bounded subset of y in A (using the induced order). Indeed, if the
exceptions were unbounded, regularity of lambda would give lambda
exceptions. This theorem needs no positive-four-set hypothesis.

## 3. Stronger ideal: stationary completion version

Compute activity using I_ns instead. Suppose the good set B defined
in section 2 is stationary relative to A. Then the same conclusion holds.

Identify A with lambda by its increasing enumeration. For each y,
the union U_y of E_n(x,y) over x<y in A and inactive n is
nonstationary: there are <lambda such sets, and the nonstationary
ideal is lambda-complete. Choose a club C_y disjoint from U_y.
The diagonal intersection of the C_y is club (in the induced ordinal
index). For x<y<z in that club, an inactive pair (x,y) cannot have
z as a defect completion. Thus the implication of <1>2 holds.

Intersect B with this club; the intersection has size lambda.
Uniformize profile sizes on this intersection as in <1>1; no
stationarity of the uniformized set is needed. Apply <1>3 and
<1>4 verbatim.

Therefore for a successful stand-alone defect family, on every A of
size lambda there must be a relative club of y with at least theta
distinct stationary-active incoming profiles. This is stronger than
merely requiring large outgoing fibres. Stationarity refers to the
order type of A, not necessarily stationarity of A in ambient lambda.

## 4. Useful consequences and limits

Define L_n(y) to be the set of labels a realized by an n-active
incoming pair x<y. Each a in L_n(y) must have an ideal-positive
outgoing fibre {z in A:y<z and p_n(y,z)=a}, since it contains
E_n(x,y). The converse need not hold. We always have

    |R_y| <= product_{n<omega}(1+|L_n(y)|).

Thus any uniform bound nu on the numbers of relevant active labels
per row per tag with (1+nu)^aleph_0 <theta suffices for elimination,
even when every original A_n has size lambda. Under GCH at 1218,
every nu<aleph_omega satisfies this inequality. In the stationary
version, a successful family must therefore have
sup_n |L_n(y)| >= aleph_omega on a relative club in every A of
size lambda. In the bounded version it must hold eventually on
every such A. The sup condition is necessary, not sufficient.
For finitely many tests, the analogous bound instead forces at
least one |L_n(y)| >=theta on the relevant club/eventual tail.

Examples of eliminated classes:
- arbitrary row-injective maps: no label can have unbounded
  outgoing fibre;
- countably many maps with a uniformly small number of large
  outgoing fibres, regardless of the number of rare labels;
- arbitrary maps whose active incoming labels realize only a
  small number of joint profiles, even if the product of the
  nominal palette sizes is huge;
- stationary version: arbitrary maps with few stationary
  outgoing fibres, even if they have many unbounded
  nonstationary fibres.

No claim that every family has small active profiles. In particular
stationary partitions alone do not produce the needed hitting
property. Nor does this argument rule out using a defect family to
patch a different ternary rule: the extracted H might not be zero
for that other rule. For such a combined strategy one must prove
the extracted H can be chosen inside the residual zero families.

## 5. Next constructive target

Work with matrices whose active incoming profiles are provably
large on relative clubs, not merely with large global labels.
The exact remaining positive obligation is still (H)+(S) in
PAIR-TRANSITIVITY-DEFECTS.md. Large active-profile cardinality is a
necessary condition only. A constructive step would need to couple
relative stationary activity to hitting all residual kappa-sized
families; such families themselves need not be stationary or
unbounded in lambda. Do not confuse these quantifiers.

Sources:
- Corrected problem: https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- Classical partition calculus: https://doi.org/10.1007/BF01886396
- Existing partition and link obstruction: https://github.com/Svyable/erdos-1218-palomar/pull/9
- Existing component-separation reduction: https://github.com/Svyable/erdos-1218-palomar/pull/11

This note is a paper-level deduction from the classical pair theorem
and standard club/ideal facts. No independent referee review, no
exhaustive novelty audit, no claim of kernel verification of the full
cardinal argument. It is not an upstream or registry submission.
