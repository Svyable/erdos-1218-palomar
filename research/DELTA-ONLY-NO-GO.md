# No-go theorem for pure first-difference colourings on the full cube

2026-12-07. Paper proof, not independently reviewed or Lean-verified.
This eliminates a restricted construction class, not corrected 1218.
Let kappa be singular strong limit, theta=cf(kappa)>(2^aleph_0),
and lambda=2^kappa=kappa^+. Well-order the FULL binary cube
2^kappa in any order of type lambda. Write <_L for lex order and
delta(x,y) for the first differing coordinate. The corrected
1218 parameters under GCH satisfy these hypotheses.

## 1. Canonical block lemma for triangle-safe pair rules

Let f:[kappa]^2 -> omega have no positive monochromatic triangle.
There exist ordered disjoint coordinate blocks Z_i (i<theta)
such that |Z_i|=mu_i, where the infinite cardinals mu_i>=theta
increase cofinally to kappa; f is zero inside each Z_i; and
f is constant, say g(i,j), on Z_i x Z_j for i<j.

Proof. Fix the mu_i first. Recursively choose ordered intervals
X_i in kappa of regular successor cardinality rho_i<kappa,
large enough that rho_i exceeds all of:
  2^(aleph_0 + sum_{j<i}rho_j),
  2^theta,
  2^mu_i.
The supremum of previously used coordinates is below kappa at
every stage i<theta. Strong limit and singularity let us choose
the required regular successor rho_i and fit its interval
above that supremum below kappa. For each i partition X_i
according to the vector of f-values to every point of all
earlier X_j. The number of vectors is at most
2^(aleph_0 + sum_{j<i}rho_j)<rho_i. By regularity choose Y_i
of size rho_i in one cell. Hence for every x in an earlier
X_j, f(x,y) is constant as y ranges over Y_i.
For each i partition Y_i according to the vector of these
constant values to every Y_j for j>i. There are at most
omega^theta=2^theta<rho_i vectors. Choose a cell of size rho_i.
By the classical Erdos-Rado theorem (2^mu_i)^+ ->
(mu_i^+)^2_{mu_i}, this cell has an f-homogeneous subset
of size mu_i; its colour must be zero by triangle safety.
Call it Z_i. The two thinning steps ensure all cross-block
rectangles are constant. QED.

In particular g has no positive monochromatic triangle.
Some row i has an unbounded set J subset theta of later j
with g(i,j)=0. Otherwise each row's zero neighbors above it
are bounded; regularity of theta allows a recursion of
length theta choosing an all-positive clique (not necessarily
monochromatic). The Erdos-Rado theorem
(2^aleph_0)^+ -> (aleph_1)^2_aleph_0, with
(2^aleph_0)^+<=theta, yields a positive monochromatic triangle,
contradiction. Since J is unbounded in regular theta,
|J|=theta and the mu_j for j in J are cofinal in kappa.

## 2. Two-tier zero tree, without a kappa-sized zero coordinate set

Enumerate J increasingly as (j_t:t<theta). Choose strictly
increasing coordinates a_t in Z_i for t<theta.
For each t enumerate Z_{j_t} increasingly, or take an increasing
subsequence (b_{t,s}:s<mu_{j_t}) of it. All a_t precede
all b_{u,s}. Define the bounded prefix P_{t,s} of length
b_{t,s}+1 to be identically 1 except for zeros at a_t and
b_{t,s}. The prefixes are pairwise incompatible.

Ordered by (t,s) lexicographically (first t, then s),
their cylinders are strictly increasing in <_L.
For any representatives of two cylinders:
  delta(P_{t,s},P_{u,v})=a_t if t<u;
  delta(P_{t,s},P_{t,v})=b_{t,s} if s<v.
Here delta refers to the common first-difference coordinate
of any representatives, not to an undefined comparison
of prefixes of different lengths.

There are sum_{t<theta} mu_{j_t}=kappa cylinders and the
order of their indices is a well-order. Every bounded-prefix
cylinder in the FULL cube has cardinality 2^kappa=lambda:
the remaining coordinate set has size kappa. Recursively
choose one representative per cylinder, following the
index order, strictly increasing in the given well-order.
At each step the supremum of previously chosen ordinal
indices is below lambda by regularity, and the cylinder
has lambda many representatives. Call the resulting family H.
It is increasing in both orders and has cardinality kappa.

For every triple x<y<z in H, the two adjacent first-difference
coordinates are distinct and form an f-zero pair. If all
three representatives belong to different groups t, both
differences are in Z_i. If they belong to one group, both
are in Z_{j_t}. If exactly two share a group, the differences
lie in Z_i and Z_{j_t}, and the rectangle is zero by choice
of J. These exhaust the cases since group indices increase.

This does NOT require f to have a zero-homogeneous
coordinate set of size kappa. The construction uses a common
root block and many distinct successor blocks, not one
globally zero set of coordinates.

## 3. Entire pure-delta class, not just a sufficient safety recipe

Suppose d:[2^kappa]^3 -> omega is safe (no positive
monochromatic four-set), and on triples increasing both in
the given well-order and in lex order its value depends
ONLY on the ordered pair of adjacent first differences
(a,b), with a!=b. It may be arbitrary on other triples.
Write F(a,b) for this function. Define f_up({a,b})=F(a,b)
and f_down({a,b})=F(b,a) for a<b.

Both pair rules must be triangle-safe. If a<b<c have a
common positive f_up colour, realize an increasing-in-both-
orders quadruple with consecutive differences (a,b,c).
Use four disjoint bounded-prefix cylinders: sequences all
1 except respectively for a single zero at a, b, c, and
no zero, truncated at c+1. Choose representatives in
increasing well-order. The four faces have ordered
difference pairs (a,b), (a,c), (a,b), (b,c), by the
minimum identity for monotone triples (the order of the
faces is xyz, xyw, xzw, yzw; more explicitly xyw has
(a,b) and xzw has (a,c)). All faces are the same positive
colour, contradiction. For f_down use four cylinders
with all-zero prefix and then prefixes with single ones
at c, b, a, respectively; consecutive differences are
(c,b,a). Again all face-pairs are the three decreasing
ordered pairs on those coordinates. Thus a positive
monochromatic triangle in either rule violates safety.

Combine the two pair rules into f by taking zero when
both are zero, and otherwise recording the first nonzero
rule and its positive colour (disjoint countable palettes).
A positive monochromatic triangle for f would be one
for the recorded source, so f is triangle-safe.
Apply Sections 1-2. On H both f_up and f_down vanish for
every pair of adjacent differences of every triple.
Consequently d is identically zero on [H]^3.

THEOREM: Every safe countable triple colouring on the full
binary cube whose restriction to increasing-in-both-orders
triples depends only on the two ordered adjacent first
differences has a zero-homogeneous kappa-set. In particular,
adding a peak/valley preliminary colouring, direction
tags, or any countable family of individually triangle-safe
pure-delta pair lifts cannot solve corrected 1218 on the
full cube. The countable-family version combines rules by
first positive source as above.

## 4. Scope and next target

The theorem uses the full cube (a bijection), or more
generally an image containing lambda representatives in
each cylinder needed in Section 2, and the needed finite
patterns in Section 3. It does not show the same result
for an arbitrary injection into the cube: a lambda-sized
image can omit specific cylinders. Nor does it rule out
rules depending on branch identity, prefix content,
ordinal labels, or other data beyond the two differences.
Combining with arbitrary unrelated pair shadows is not
covered.

The next high-value attack is the arbitrary-image version:
can one obtain a sufficiently fat zero tree inside every
lambda-sized subtree of 2^kappa? If not, identify which
subtree restriction allows a delta-only construction.
Alternatively move to prefix-dependent rules and retain
actual branch information. Do not infer a positive
partition relation for unrestricted triple colourings.

## Sources and provenance

- Corrected #1218: https://www.erdosproblems.com/1218 ;
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- Classical lexicographic method: HEREDITARY-ESCAPE-AND-LEX-FANS.md.
- The negative pair relation at theta=aleph_{omega+1}
  is classical under GCH (#1168), as discussed in
  https://arxiv.org/abs/2502.16625 ; it does not contradict
  this theorem because the two-tier tree need not use
  a globally zero set of kappa coordinates.
- Standard Erdos-Rado pair partition theorem is the only
  imported combinatorial theorem in the proof.
No novelty audit or formal proof; no change to problem registry.
