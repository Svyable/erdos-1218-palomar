# Ultrafilter escape is not the missing invariant

2026-12-07. Paper deductions. This is a counterexample to the
proposed safety-only cover target in LOCAL-ULTRAFILTER-NORMAL-FORM.md,
not a solution of corrected #1218.

Let kappa be singular strong limit, theta=cf(kappa)>omega,
lambda=kappa^+, and assume 2^kappa=lambda. Use the classical
pair theorem lambda -> (kappa)^2_2 (ROUTE-ELIMINATION.md, PR #9).

## 1. Hereditary maximal escape without hitting

Fix a bijection f:lambda -> 2^kappa (binary strings), and
order its range lexicographically. The classical valley colouring
is d(x,y,z)=1 iff f(y)<lex f(x) and f(y)<lex f(z), for x<y<z;
otherwise d=0. It is safe: on four increasing indices the first
and last consecutive triples cannot both be valleys because
they require opposite comparisons of the middle two strings.

Call A coherent if for all x<y in A, the value d(x,y,z) is
constant as z ranges over A above y. We claim every coherent
A has cardinality at most kappa.

First, a strictly lex-increasing or lex-decreasing ordinal
sequence of distinct strings has cardinality at most kappa.
For each consecutive pair in the sequence, record its common
prefix up to the first difference. Each prefix determines
one cut between its 0 and 1 extensions, and can occur for at
most one consecutive pair in a monotone sequence. There are
at most sum_{alpha<kappa} 2^|alpha| = kappa prefixes by the
strong-limit assumption. An infinite sequence of cardinality
greater than kappa would have more than kappa consecutive
pairs. This proves the bound in both directions.

Now partition a coherent A into three classes:
* y with no earlier x in A satisfying f(x)>lex f(y);
* remaining y with every later z in A satisfying f(y)<lex f(z);
* all other y.

The first class is strictly lex-increasing in index order.
For a y outside the first class, choose an earlier x with
f(x)>lex f(y). Coherence for this pair makes the predicate
f(y)<lex f(z) constant over later z in A. Thus the third
class has every later z below f(y) in lex order. The second
class is increasing and the third decreasing. At a last
vertex the universal condition for the second class is
vacuously true, which does not affect the argument.
Each class has size <=kappa, hence so does A. QED.

In contrast, every A of size lambda contains a zero-homogeneous
H of size kappa: colour its pairs by whether the index order
and lex order agree. The classical pair theorem yields a
monotone H of size kappa. Monotone triples are never valleys.

Now apply the stationary recurrence and Boolean local-type
normal form of LOCAL-ULTRAFILTER-NORMAL-FORM.md to d. Its
construction of B_z and U_z uses recurrence, not hitting,
so it applies to this example. For any A subset S of size
lambda, any global ordinary ultrafilter on B_* extending
U_z for z in A' subset A forces A' to be coherent: for
x<y<z in A', the colour is the unique b_n(x,y) in that
global ultrafilter, independent of z. Thus |A'|<=kappa.
A union of <=kappa such extension sets cannot cover A.
By ordinary ultrafilter extension each U_z is individually
extendible; the minimum cover cardinal is exactly lambda.

The argument also works after reconstructing the local
algebras on any size-lambda subdomain for which local
evaluation is well-defined. In particular the obstruction
survives every further lambda-sized thinning of the original
normal-form domain. It does not depend on which recurrence
domain S was chosen.

Conclusion: even the full stationary recurrence, local
<theta-completeness, four-set safety, and hereditary maximal
extension-cover cardinality together DO NOT imply hitting.
Safety cannot force a cover of size <=kappa, even after
passing to a lambda-sized subset. The positive-direction
cover target in the earlier note is therefore false as
stated. The necessary escape theorem in that note remains
valid; its converse fails.

## 2. Why the cover threshold cannot simply be lowered

Assume the known negative pair input at kappa under GCH,
c:[kappa]^2 -> omega with no zero kappa-set and no positive
monochromatic triangle (the cofinality block lift of the
known 1168 pair input, as recorded in the prior research).
Define d(x,y,z)=c(x,y) for x<y<z<kappa.

This triple colouring is fully coherent. If a four-set
is positive monochromatic n, its first three vertices
form a c-monochromatic n triangle, impossible. If a
zero-homogeneous set has size kappa, take a subset of
order type kappa (hence without a maximum). Each pair
in this subset extends to a later triple, so the subset
is c-zero, impossible.

Thus at the smaller domain kappa even perfect coherence
and four-set safety do not guarantee a zero kappa-set.
This is a domain-kappa example, NOT a construction on
lambda. It explains why merely finding a coherent
kappa-sized family in the larger domain would not finish
a positive proof: the induced pair colouring could be
a negative witness. A coherent family of size lambda
would finish by the classical pair theorem, but section 1
rules out forcing it using safety alone.

## 3. Research decision and unresolved target

Do not spend further time trying to bound extension-cover
cardinality from safety and local recurrence alone, nor
treat maximal escape as a sufficient constructive certificate.

The next constructive obligation is to destroy all
kappa-sized zero families that survive the classical valley
colouring. Such families can be reduced to monotone ones:
if a family has no valley, every vertex with an earlier
lex-larger vertex must be larger than every later vertex.
Partition into prefix records (increasing) and the remaining
vertices (decreasing); one part of a kappa-sized set has size
kappa. Thus a separate safe colouring hitting every monotone
kappa-family suffices when combined with the valley colouring
by disjoint positive palettes and priority. This is sufficient,
not necessary for arbitrary witnesses. Existing fixed
two-first-difference obstruction and small pair-profile
obstructions must be respected. No successful new hitting
rule is claimed.

Sources / context:
* Classical valley construction and corrected statement:
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
* https://erdosproblems.ai/wiki/problems/set_theory/E1218
* Pair input and connection to 1167:
  https://erdosproblems.ai/wiki/research/erdos_1219/connections
  (section Problem 1218; theorem provenance as given there).
* Original research branch: LOCAL-ULTRAFILTER-NORMAL-FORM.md;
  PR #9 ROUTE-ELIMINATION.md.

No independent referee review, Lean verification, or novelty
claim. Original submission and registry metadata unchanged.
