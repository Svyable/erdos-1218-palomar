# Prefix escape and stationary non-isolation

2026-12-07. Paper-level deductions; applies to arbitrary triple colourings,
not merely pair defects. No priority claim or resolution of corrected 1218.
Extends LOCAL-ULTRAFILTER-NORMAL-FORM.md and
UNCONDITIONAL-STATIONARY-NORMAL-FORM.md on this branch.

## 1. Setup and partition input

Let κ be singular strong limit, θ=cf κ>ω, λ=κ⁺. At the corrected
1218 parameters under GCH, θ=ℵ_(ω+1) and λ=2^κ.
Suppose d:[λ]^3→ω is a candidate witness: no zero-homogeneous κ-set
and no positive monochromatic four-set. For z<λ put
P_z(x,y)=d(x,y,z) for x<y<z. Write P_z↾[A]^2 for its restriction
to pairs in A⊆z. We use the classical input λ→(κ)^2_ω, by the
Erdős–Rado predecessor-tree argument at a singular strong limit
with ω<cf κ (ROUTE-ELIMINATION.md §B, PR #9). No new partition
axiom is being assumed.

## 2. Prefix escape: stronger than exact global extension escape

**Theorem.** For every A⊆λ of cardinality λ and every global
pair colouring g:[A]^2→ω, there is β<λ such that NO z∈A
with z≥β satisfies

    P_z↾[A∩β]^2 = g↾[A∩β]^2.

Proof by contradiction. If no such β exists, recursively choose
an increasing sequence (z_α:α<λ) in A. At stage α, regularity
of λ bounds all previous vertices below some β<λ; choose z_α≥β
with the indicated agreement. On C={z_α:α<λ}, every triple
x<y<z satisfies d(x,y,z)=g(x,y). The pair partition input gives
H⊆C of size κ with g constant n. Then d is constant n on [H]^3,
contradicting the witness condition whether n=0 or n>0. QED.

In particular, the prefix-agreement sets decrease with β and
eventually become empty, not merely nonstationary. This does not
assert that agreement on an arbitrary fixed finite or small set
is impossible. It sharpens the bounded exact-extension set of
LOCAL-ULTRAFILTER-NORMAL-FORM.md §3: a global pair pattern must
already fail at a bounded initial stage, even if it never agrees
with any entire P_z. The proof uses no stationarity or GCH.

**Uniform escape.** For a family of at most κ global profiles on A,
take the supremum of the individual escape ordinals (and if needed
increase it by one). It is below λ. No later P_z agrees even on
this one prefix with any profile in the family.

## 3. A profile-tree dichotomy, including phantom branches

For every A⊆λ of size λ form the tree T(A) with level β<λ:

    T_β = {(β, P_z↾[A∩β]^2) : z∈A, z≥β}.

Order by extension of functions at increasing levels; retain β
as part of the node even if the underlying domain repeats.
Every level is nonempty, and a node has exactly one predecessor
at each earlier level. Thus it is a tree of height λ. It has
NO cofinal branch: a branch would unite to a global pair profile
g whose every prefix occurs at a later vertex, contrary to §2.
This excludes phantom branches, not just chains of actual local
types at their own vertex levels.

Hence if all levels have size <λ, T(A) is a λ-Aronszajn tree
(by definition). Consequently, under the ADDITIONAL tree
property at λ, every candidate witness and every A of size λ
must have some bounded β with |T_β|≥λ. There are at most λ
nodes at any level even in ZFC, since every node is induced by
some z<λ. Therefore |T_β|=λ. Strong limit ensures |A∩β|=κ
at such a level: on a smaller infinite domain ν<κ there
are at most ω^ν≤2^ν<κ profiles (finite domains are harmless).

In the GCH instance λ=2^κ this is maximal possible profile
entropy on κ many vertices. In particular, at models of the
tree property one cannot seek a witness whose bounded-prefix
profiles are always compressible into ≤κ possibilities.

The tree property is NOT inferred from GCH. The conclusion is
a necessary condition under that extra hypothesis, not an
independence result or a proof of either direction of 1218.
An Aronszajn tree alone does not provide a witness: both the
positive-four obstruction and hitting must still be proved.
Likewise absence of a branch is not sufficient for hitting
all κ-sized families.

## 4. Stationary local types cannot be isolated by small patterns

A stronger unconditional restriction follows from the simultaneous
recurrence theorem in LOCAL-ULTRAFILTER-NORMAL-FORM.md §1.
Choose its stationary S⊆E^λ_θ such that, for every z∈S and
F⊆[S∩z]^2 with |F|<θ, the set

    R_z(F) = {w∈S : w>z, P_w↾F = P_z↾F}

is stationary. Removing the bounded initial segment through z
does not affect stationarity. The recurrence proof uses only
strong limit and θ=cf κ: for each bounded β there are at most κ
patterns on <θ pairs below β, since κ^ν=κ for 0<ν<θ.
Every such F is bounded in z since cf z=θ.

**Non-isolation theorem.** There is a club C⊆λ such that for
every z∈S∩C and every F⊆[S∩z]^2 of size <θ, there exists a
pair a∈[S∩z]^2 outside F for which BOTH sets below are stationary:

    {w∈R_z(F) : P_w(a)=P_z(a)}
    {w∈R_z(F) : P_w(a)≠P_z(a)}.

Proof. Call z bad if some small F has no such split. The first
set is stationary for EVERY a by recurrence on F∪{a}.
Consequently for a bad z choose F_z witnessing that the second
set is nonstationary for every a. There are at most κ such a,
so λ-completeness of NS_λ implies

    U_z = {w∈R_z(F_z) :
                   P_w↾[S∩z]^2 ≠ P_z}

is nonstationary. Choose a club D_z disjoint from U_z.

If the bad set is stationary, Fodor's lemma bounds all F_z
on a stationary subset B by one fixed β<λ: since cf z=θ
and |F_z|<θ, choose β_z<z bounding its pair vertices.
There are at most κ choices of the pair set F_z and its
colour pattern below β. By λ-completeness of NS_λ,
thin B to a stationary B' with identical F and pattern.
Extend D_z to all z<λ by using λ for indices where none
was chosen. Intersect B' with the diagonal intersection of
these clubs. The resulting A is stationary.

For z<w in A, w belongs to R_z(F) and D_z, hence
P_w↾[S∩z]^2=P_z. These are coherent local profiles along
an unbounded set. Their union supplies a global g on [A]^2
whose prefixes are realized at every sufficiently late z
in A, violating §2. (Alternatively directly apply the pair
partition input to their union.) Thus bad is nonstationary.
Take C disjoint from bad. Finally a splitting pair cannot
belong to F by definition of R_z(F). QED.

This is a local strengthening of the global extension-cover
lower bound: the obstruction is not simply that many global
profiles are needed. On a club of the recurrent stationary
domain, EVERY small partial pattern around the actual local
type has a stationary competing continuation detectable
on a single earlier pair coordinate.

## 5. A θ-sized stationary deviation fan at each good point

Fix z∈S∩C and any F₀⊆[S∩z]^2 of size <θ. Recursively choose
distinct pairs a_i (i<θ) outside F₀ and all earlier chosen
pairs, applying §4 to F_i=F₀∪{a_j:j<i}. It has cardinal <θ
by regularity. Define

    B_i = {w∈S : w>z, P_w↾F_i=P_z↾F_i,
                                P_w(a_i)≠P_z(a_i)}.

Each B_i is stationary. If i<j, B_j agrees on a_i, while B_i
disagrees there. So these θ stationary sets are pairwise
disjoint. By countable completeness of the ideal one can
thin each B_i to a stationary subset with one fixed
alternative colour at a_i, if useful.

Consequences:
- every small cylinder around P_z has at least θ distinct
  extensions to profiles on the full bounded prefix [S∩z]^2;
- there are θ disjoint stationary first-deviation classes,
  all sharing the initial F₀ pattern;
- a local type cannot be uniquely determined, even modulo
  the stationary ideal, by fewer than θ pair coordinates.

No claim that the B_i carry constant FULL prefix profiles:
they are stationary cylinders, not necessarily stationary
fibres of the full profile. No claim of a binary splitting
tree with arbitrary stationary intersections at limit
stages. Such intersections can fail, so the fan cannot
automatically be expanded to 2^θ or λ many stationary
full profiles. The width θ is a lower bound, not a
contradiction at the actual parameters.

## 6. Concrete frontier

These deductions apply to every candidate 1218 witness
and do not require triangle-free links, pair labels or
component restrictions. The next positive-direction
target is a profile compactness theorem: force either a
cofinal branch or small-pattern stationary isolation using
the four-set safety law. The next negative-direction target
is a witness combining the θ-fan local divergence with
global κ-hitting. Neither follows just from the number of
stationary sets, GCH, or a high-chromatic graph.

Formalization scope: the branch-extraction and stationary
diagonalization are paper proofs. No new Lean declarations,
no full kernel verification, no independent referee review
or exhaustive novelty audit. The Palomar statement, metadata
and comparator are not modified.

Sources:
- Previous note LOCAL-ULTRAFILTER-NORMAL-FORM.md, §1 and §3.
- Classical pair partition theorem in PR #9:
  https://github.com/Svyable/erdos-1218-palomar/pull/9
- Corrected problem: https://github.com/google-deepmind/formal-conjectures/pull/8492
- Classical partition calculus: https://doi.org/10.1007/BF01886396
