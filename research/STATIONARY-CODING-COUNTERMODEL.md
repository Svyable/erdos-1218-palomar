# A stationary coding countermodel to safety-only profile compactness

2026-12-07. Paper-level ZFC construction assuming 2^κ=κ⁺, as in
the corrected GCH instance. This tests the proposed next target in
PREFIX-ESCAPE-AND-NONISOLATION.md §6 rather than assuming it true.
No priority claim or solution of corrected 1218.

## 1. Statement and precise scope

Let κ be singular strong limit, θ=cf κ>ω, λ=κ⁺=2^κ,
E={z<λ:cf z=θ}. There is a binary triple colouring d on λ with:

1. No positive monochromatic four-set.
2. Every positive pair-completion set is stationary (or empty),
   including after restriction to any club or to E intersect a club.
3. On every such club restriction A, or A=E intersect a club,
   the prefix profile tree T(A) of PREFIX-ESCAPE §3 has no cofinal
   branch, and some bounded level has λ distinct profiles.
4. On a tail of every such A, every partial local pattern on fewer
   than κ pairs has stationary realization and λ pairwise disjoint
   stationary competing continuation classes, each specified by
   a further pattern on a fixed κ-sized set of earlier pairs.
5. Nevertheless d has a zero-homogeneous set of size λ.

Thus even simultaneous four-set safety, stationary completion
normal form, branch escape, maximal width and strong stationary
non-isolation do not imply κ-hitting. Nor does safety alone force
a branch or small-pattern isolation on the recurrent domain E,
even after arbitrary club thinning. The theorem does NOT rule
out a safety-only compactness claim with an existential choice of
an arbitrary λ-sized or stationary subset: property 5 in fact
provides such a trivial subset for this example.

The only cardinal arithmetic needed by the construction is
λ=κ⁺=2^κ and regular θ<λ (the strong-limit hypothesis places it
in the existing 1218 setting).

## 2. Stationary universal injective binary codes

Let Q be the family of all partial functions s:κ ⇀ {0,1}
such that |κ\dom s|=κ. Include the empty function. There are
exactly λ such partial functions:
at most 3^κ=2^κ=λ; at least 2^κ by partitioning κ into two
sets of size κ and taking all binary functions on the first.
Every s has λ total extensions because its complement has size κ.
In particular Q contains all partial functions of domain size <κ.

The standard stationary splitting theorem (Ulam for successor
cardinals, Solovay more generally) partitions E into λ disjoint
stationary sets. Index them by Q. Call the stationary cell for s
S_s. Independently partition E into κ+1 disjoint stationary types
L_i (i<κ) and R, by grouping pieces of another such partition.
The types and the pattern cells need not be the same partition.

Recursively choose f_z∈2^κ for every z<λ so that all f_z are
distinct and, when z∈S_s, f_z extends s. At stage z fewer than λ
codes have been used; each specified cylinder contains λ codes.
For z outside E choose any unused code. This is ordinary
transfinite recursion in ZFC, not an appeal to a guessing axiom.

For each s∈Q, {z∈E:f_z extends s} contains S_s, and hence
is stationary. Intersecting it with a club, or removing a
bounded initial segment, preserves stationarity. At the same
time each full code f_z occurs exactly once in the sequence.
No regularity of κ is needed.

## 3. The colouring

For x<y<z define

    d(x,y,z) = f_z(i)   if x∈L_i and y∈R,
               0        otherwise.

Only eligible pairs (x,y), with x in one of the L_i and y in R,
can support colour 1. The last vertex is unrestricted.

Four-set safety: if w<x<y<z had all four triples colour 1,
then d(w,x,y)=1 would force x∈R, and d(x,y,z)=1 would force
x∈L_i for some i. Disjointness makes this impossible. In fact
these two faces cannot both be positive.

Completion normal form: for an eligible pair of index i,
the completion set is {z>y:f_z(i)=1}; it is stationary by the
singleton pattern in Q. Otherwise it is empty. Its restriction
to E or any club (or both) is stationary if nonempty. This
also gives the empty-threefold-intersection condition from the
unconditional stationary normal form, by the safety proof.

Large zero set: R is stationary and hence has size λ. No pair
with first vertex in R is eligible, so every triple of R is zero.
Indeed any one L_i is also a λ-sized zero set. Thus the construction
deliberately fails κ-hitting and is NOT a negative partition witness.

## 4. Every club restriction has a branchless maximal-width tree

Fix a club C⊆λ and either A=C or A=E∩C. For every i<κ choose
x_i∈C∩L_i and y_i∈C∩R with x_i<y_i. These choices exist because
all types are stationary and unbounded, and both points lie in A.
Choose β<λ above all the x_i,y_i (regularity of λ and κ<λ).
Write a_i=(x_i,y_i); these are distinct pair coordinates.

For every z∈A with z≥β, P_z(a_i)=f_z(i) for all i<κ.
The entire bounded prefix P_z↾[A∩β]^2 therefore determines f_z.
Different later z have different prefixes, so the level at β
has exactly λ nodes.

Suppose g:[A]^2→2 has every prefix realized by a later P_z.
At β the values g(a_i) specify one total binary code, so at most
one z≥β can realize that prefix. If no such z exists we are done.
Otherwise take a larger prefix ordinal β'>z. Realization there
would require another z'≥β' with the same total code, impossible.
Thus no global prefix branch exists. This is stronger than merely
having no exact local-type chain.

This works simultaneously for every club C, not just one fixed
stationary set of earlier pairs.

## 5. Every small local pattern has maximal stationary divergence

Keep A and β from §4. Fix z∈A above β, and any F⊆[A∩z]^2
of size <κ. On ineligible pairs the profile is constantly 0.
The eligible pairs in F restrict f_z on a set I⊆κ of <κ indices.
All pairs of the same eligible index are controlled by the same
bit, so there is no inconsistent demand. Write s=f_z↾I.
Then s∈Q, and all sufficiently late w∈A with f_w extending s
have P_w↾F=P_z↾F. This occurs stationarily in λ.

Partition κ\I into two sets J,K each of size κ. For each
binary pattern t:J→2, s∪t is in Q, since K remains free.
Consequently the sets

    B_t={w∈A:w>z and f_w extends s∪t}

are stationary, pairwise disjoint, and there are 2^κ=λ of
them. Every member of every B_t agrees with P_z on F.
The earlier pairs a_i (i∈J) distinguish the B_t, because their
profile values are exactly t(i). In particular for any one
j∈J, both agreement and disagreement with P_z(a_j) occur
stationarily among completions of the pattern on F.

This strengthens the necessary θ-sized first-deviation fan
of PREFIX-ESCAPE §5 to λ stationary continuation classes in
this countermodel. The classes fix all κ coordinates of J,
not the full bounded-prefix profile; the latter is injective
on the tail. There is no stationary fibre of a FULL profile
on [A∩β]^2. Do not conflate these two statements.

This gives explicit failure of safety-only local isolation even
for all partial patterns on <κ pairs, considerably larger than
the previous <θ threshold. No appeal to closure of the
stationary ideal under long intersections is being made:
each large cylinder is assigned a stationary cell in §2.

## 6. A complementary necessary incompatibility condition

The stationary construction explains why arbitrary profile
entropy is too weak. Here is a constraint that actually uses
κ-hitting, for arbitrary candidate countable triple colourings.

Work on the stationary-completion normal form of the existing
branch, with λ=κ⁺, κ singular strong limit, θ=cf κ>2^ω.
For n>0 and x<y let b_n(x,y) be its completion class modulo
NS_λ; actual positive triples have b_n(x,y)≠0 and the three
pair classes of a positive n-triple have meet zero.

For any A⊆λ of size λ suppose that, for each n>0, the nonzero
classes b_n(x,y) for x<y in A can be covered by γ_n many
families with the following property: the meet of any three
members of a family (allow repetitions) is nonzero.
Call these 3-wise compatible families. Assume
    ∏_{n>0}(1+γ_n)<θ.
Then d has a zero κ-set.

Proof: for each pair record, for every n>0, a distinguished
inactive tag if b_n=0, and otherwise the index of a compatible
family containing b_n. Use choice if several families contain
it. The product bound and classical pair theorem
λ→(κ)^2_γ for γ<θ give H⊆A of size κ with constant full tag.
If x<y<z∈H has positive colour n, its three pair classes
must be nonzero and all in one compatible family, contrary
to the zero-meet condition. Hence H is zero. QED.

In particular a successful witness cannot have such covers on
ANY λ-sized A. At the actual GCH parameters θ=μ⁺, μ=ℵ_ω,
it is impossible that all n have compatible covers of sizes
bounded by one ν<μ: the countable product is bounded by
(1+ν)^ω<θ. For finitely many positive colours, at least one
must require ≥θ compatible families on every λ-sized A.
The same proof works with the ideal quotient replaced by
actual completion sets and nonempty triple intersections,
provided positivity implies activity on that normal form.

This criterion is not merely a bound on the number of possible
Boolean values: a single compatible family may contain
arbitrarily many distinct classes. It captures a form of
incompatibility of completion sets rather than their entropy.
Do not infer a large antichain from the absence of a small
3-wise compatible cover; those are different combinatorial
conditions. A version using only pairs of Boolean elements
would not suffice without an additional intersection law.

For our binary countermodel the nonempty completion classes
are all in ONE 3-wise compatible family: to realize the meet
of finitely many positive eligible coordinates, prescribe bit
1 on their indices in Q. The same holds for all <κ many such
coordinates. Thus the new necessary condition correctly
rejects this maximally divergent safe example.

## 7. Revised frontier and audit

Do not try to deduce profile compactness solely from local
four-set safety on a club or on E∩club; the example refutes it.
A viable next target must couple incompatibility of completion
classes to global hitting, or exploit the freedom to choose
arbitrary large subsets rather than only clubs. Specifically
one can investigate whether every safe completion system admits,
on some λ-sized subset, 3-wise compatible covers with joint
palette <θ; the construction here neither proves nor refutes
that stronger existential claim. It is a sufficient route
to the positive partition relation, not an equivalent condition.

Proofs here are paper-level; no new Lean declarations are
claimed, no priority or independent review. Prior Lean core
at 284500ce0ac0fb29c331f9e4ff97e7005820e72a built successfully
(8939 jobs), including the audited pair-defect declarations;
the original comparator job passed. At inspection documentation
was still running. Evidence: run 47819257322, Lean job
146629234431, comparator job 146629234730. Comparator only
certifies its configured original statements, not this note.

References:
- Stationary splitting (Solovay), Theorem 8.10, Thomas Jech,
  Set Theory, Springer Monographs in Mathematics (2003),
  https://doi.org/10.1007/3-540-44761-X .
  See also https://caicedoteaching.wordpress.com/2009/04/06/580-partition-calculus-3/ .
- Previous branch notes PREFIX-ESCAPE-AND-NONISOLATION.md and
  UNCONDITIONAL-STATIONARY-NORMAL-FORM.md.
- Classical pair partition input: PR #9,
  https://github.com/Svyable/erdos-1218-palomar/pull/9 .
- Corrected statement:
  https://github.com/google-deepmind/formal-conjectures/pull/8492 .

AI-assisted research. The registered candidate snapshot, original
Challenge/Solution, comparator and submission metadata are untouched.
