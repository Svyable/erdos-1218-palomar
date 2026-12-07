# Local activation and the failure of fixed-quotient compatible covers

2026-12-07. Paper-level ZFC deductions at the corrected GCH parameters.
This directly tests the next target in STATIONARY-CODING-COUNTERMODEL.md.
No solution or priority claim.

Write κ=ℵ_(ω_(ω+1)), θ=cf κ=ℵ_(ω+1), λ=κ⁺=2^κ under GCH.
More generally, the elimination theorem below assumes only singular
strong-limit κ and θ>ω. The counterexample assumes λ=2^κ.

## 1. Counterexample to the existential FIXED-QUOTIENT cover target

Identify λ bijectively with all binary strings of length κ. For x<y
let p(x,y) be the least coordinate at which their strings differ.
For three distinct strings their three first-difference labels cannot
all be equal: at that common binary coordinate three distinct bits
would be required. This statement holds for any external vertex order.

Partition λ into κ disjoint stationary sets S_i (i<κ), by the standard
stationary splitting theorem. Let t(z)=i iff z belongs to S_i. Set

    d(x,y,z)=1 iff p(x,y)=t(z), for x<y<z,
    d(x,y,z)=0 otherwise.

Four-set safety: if all four faces of w<x<y<z had colour 1,
the three faces ending at z would force
    p(w,x)=p(w,y)=p(x,y)=t(z),
contradicting the binary first-difference property.
In fact every positive lower link is triangle-free.

Every pair completion set is S_(p(x,y)) minus a bounded initial
segment, hence stationary. Its class modulo NS_λ is exactly
[S_(p(x,y))]. Different labels give disjoint nonzero classes.

For EVERY A⊆λ of cardinality λ the pair-label range p[[A]^2] has
cardinality κ. Otherwise its set of coordinates I has size ν<κ;
restriction of each string in A to I is injective, since the
first differing coordinate of any two lies in I. Hence
λ=|A|≤2^ν<κ, contradiction. Thus the fixed ambient completion
classes of pairs from A include κ pairwise incompatible elements.
A 3-wise compatible family allowing repetitions can contain at most
one of them. Its minimum compatible-cover number is exactly κ.
No A of size λ gives the small joint palette in the previous target.

Nevertheless d has a λ-sized zero set. Fix any i<κ. Within the
stationary set S_i, partition vertices by their bit at coordinate i.
One part has size λ, by regularity (indeed one part is stationary).
On that part p(x,y)≠i for every pair, whereas t(z)=i. All triples
are zero. QED.

**Scope warning.** This refutes the existential subset conjecture
with the FIXED ambient Boolean classes b_n(x,y), exactly as it was
formulated in STATIONARY-CODING-COUNTERMODEL.md §6–7.
It does not refute a conjecture that first restricts the colouring to
A, then recomputes stationarity and completion classes in the induced
order of A. Indeed on the zero set just exhibited the recomputed
positive classes all vanish. Do not conflate these formulations.
Nor does the example refute the original positive or negative
partition conjecture.

## 2. Correct local representation for arbitrary triple colourings

Let d:[λ]^3→ω be arbitrary. For n>0 put
S_n(x,y)={z>y:d(x,y,z)=n} and b_n(x,y)=[S_n(x,y)] in P(λ)/NS_λ.
There is a club C⊆λ such that, whenever x<y<z lie in C:

(a) if d(x,y,z)=n>0, then b_n(x,y)≠0;
(b) if x',y'<z also lie in C, x'<y', and
    b_n(x,y)=b_n(x',y'), then
    d(x,y,z)=n iff d(x',y',z)=n.

Proof: for each β<λ collect all nonstationary S_n(x,y) with
x<y≤β, and all symmetric differences of equal-class S_n(x,y),
S_n(x',y') with all pair endpoints ≤β. There are at most
max(ℵ₀,|β|)<λ such sets. Their union is nonstationary. Choose
a club disjoint from that union and take the diagonal intersection
over β. For z above all the endpoints, the required nonstationary
sets have been avoided. This establishes (a),(b). QED.

For z∈C define its active set of TAGGED completion classes by

    M_z = {(n,b_n(x,y)): x<y<z in C and d(x,y,z)=n>0}.

The tags are important: classes from different positive colours
need not be compared. For any x<y<z in C and n>0,

    d(x,y,z)=n iff (n,b_n(x,y))∈M_z.                 (R)

The forward implication is the definition, the reverse uses (b)
on the pair realizing the same tagged class. Zero classes never
belong to M_z by (a). Thus M_z captures exactly the active positive
classes on the predecessor section. There are at most λ possible
tagged classes globally, even though the quotient algebra may be
much larger.

We may also define M_z using only earlier pairs in a chosen
A⊆C, for z∈A; (R) still holds for triples in A.

## 3. Delta-system lemma at the exact small-support threshold

**Lemma.** Let κ be singular strong limit, θ=cf κ>ω, λ=κ⁺.
Any λ-indexed family of sets M_α, each of size <θ, whose union
has size ≤λ, has a subfamily indexed by λ many distinct indices
with pairwise intersections all equal to a fixed root.

This includes repeated sets. Encode the union into λ. For
0<ν<θ, κ^ν=κ: a ν-sequence of ordinals below κ has bounded range
by cofinality, and each bounded alphabet gives at most
2^max(ℵ₀,|alphabet|,ν)<κ functions by strong limit.
Consequently |[β]^{<θ}|≤κ for every β<λ (finite cases harmless).

There is a club D⊆λ such that for α<β∈D,
M_α⊆β. For instance the closure points of
α↦sup(M_α)+1 suffice, because each M_α has size <λ.
Restrict indices to D∩E^λ_θ, which is stationary.
For each such β, M_β∩β has size <θ=cf β and hence is bounded
below β. Fodor's lemma gives a stationary subfamily with one
fixed bound γ<λ. There are at most κ possibilities for M_β∩β
within that bound. Since NS_λ is λ-complete, one such root R
occurs stationarily often. For α<β among these indices,
M_α⊆β, so M_α∩M_β⊆M_β∩β=R, and R is contained in both.
This is the required delta-system. QED.

The same result applies to a family indexed by a λ-sized
subset A via its increasing enumeration; no stationarity of A
in the original λ is required.

## 4. Main elimination theorem: small local activation is impossible

**Theorem (paper).** In the normal form of §2, suppose A⊆C has
size λ and for λ many z∈A the set M_z computed using earlier
pairs in A has size <θ. Then d has a homogeneous set of size κ.
If d has no positive monochromatic four-set, this homogeneous
set has colour zero.

Proof. Restrict to the λ many indices with small M_z, keeping
their original sets (do not need to recompute them). Apply §3
to obtain B⊆A of size λ and a fixed root R such that
M_z∩M_w=R for all distinct z,w∈B. In particular every tagged
class outside R belongs to at most one M_z among z∈B.

For each pair x<y of B define g(x,y)=n>0 if
(n,b_n(x,y))∈R; otherwise g(x,y)=0. This is well-defined:
there cannot be two distinct n with root membership, because
a later z∈B contains the root and (R) would force two colours
on the same triple. Every pair has later vertices in B.

For a fixed pair x<y and positive n whose tagged class is
outside R, at most one later z∈B has d(x,y,z)=n, by (R)
and pairwise disjointness of the petals. The union of these
exceptional completions over countably many n has size ≤ω.
Recursively select an increasing sequence of λ elements of B
avoiding all exceptional completions of all previously chosen
pairs. At any stage there are <λ earlier pairs, so the union
of all these exceptional sets has size <λ and is bounded
by regularity of λ. Choose the next vertex above the bound.
Let B' be the resulting set. For every x<y<z in B',

    d(x,y,z)=g(x,y).

Indeed positive root membership forces that colour by (R);
any positive nonroot occurrence was avoided; if no positive
root member exists only zero remains.

Apply the classical pair partition relation λ→(κ)^2_ω
(the strong-limit predecessor-tree argument in PR #9)
to g on B'. A κ-sized homogeneous set for g is also
homogeneous for d. If its colour were positive it would
contain a positive monochromatic four-set. QED.

**Necessary condition for every successful witness.**
On the club C, and for EVERY λ-sized A⊆C, all but a bounded set
of z∈A activate at least θ DISTINCT TAGGED completion classes
on earlier pairs from A. If there were λ many exceptions,
the theorem would produce a zero κ-set. Regularity of λ turns
fewer than λ exceptions into a bounded set.

This is not a bound on the nominal palette, global quotient
density, number of local profiles, or number of actual pairs
coloured positive. It counts distinct active tagged classes
realized by earlier pairs at the SAME vertex. In particular
large global antichains can coexist with only one active class
at a vertex, as in §1; such a configuration is now eliminated.

## 5. A complementary bounded-intersection obstruction

Fix an infinite cardinal δ<θ. Suppose for each positive n
the nonzero b_n(x,y) (on the whole domain or restricted to
pairs from a λ-sized set in the normal form) have the property
that the meet of ANY δ distinct classes is zero. Here δ-meets
exist in P(λ)/NS_λ because δ<λ, and are represented by actual
δ-fold intersections. This is stronger than saying the
family has no large pairwise compatible subfamily; do not
conflate the two.

Then d has a homogeneous κ-set, necessarily zero under
positive-four safety.

For the whole-domain case: for each β<λ and n enumerate all
δ-element sets of distinct classes arising from pairs with
endpoints ≤β. Choose one representative completion set for
each class among those pairs. The number of such families
is at most κ^δ=κ<λ. Their δ-fold intersections are nonstationary
by hypothesis. Choose a club avoiding their union, and
diagonally intersect over β (and countably many n). Intersect
with C from §2. For z in this club of cofinality ≥θ, no δ
distinct active classes of one colour can occur: choose δ
witness pairs for the active classes; their endpoints have a
common bound β<z by δ<θ≤cf z. Class equality (b) implies
z belongs to the selected δ-fold intersection, contradiction.
Therefore fewer than δ classes of each n are active there.
The total tagged activation is at most δ·ω=δ<θ. There are
λ such z (stationarily many of cofinality θ), so §4 applies.

For a hypothesis restricted to A of size λ: if A is not
stationary, the ambient club used in this proof might miss A.
One may instead use the analogous argument with classes
and normal form recomputed in the induced order of A.
Alternatively the ambient proof applies directly if A is
stationary of cofinality ≥θ on the relevant club. Do not
assert the unrestricted ambient-quotient version for
arbitrary A without this extra condition.

More explicitly, if a stationary set of high-cofinality vertices
is retained, use the same β-bounded representative count on its
earlier pairs and intersect with the resulting club. The conclusion
about small activation then holds for those vertices relative to
the given pair domain.

Special case: if for each n any two DISTINCT nonzero completion
classes are incompatible, take δ=ω (an infinite δ is convenient;
already any two active classes at a good vertex are impossible).
So countably many layers of disjoint stationary cells cannot be
a successful negative witness, regardless of how many cells each
layer has. The proof handles countably many partitions at once:
it does not assume countable intersections of stationary cells
are stationary.

Contrapositive for a successful witness: for every infinite
δ<θ some positive colour has δ distinct completion classes
with nonzero common meet (stationary simultaneous realization).
Moreover the same statement holds after restricting to any
λ-sized A and RECOMPUTING the stationary normal form in the
induced well-order. This is a genuine complement to the
previous compatibility-cover obstruction: the system must
have both large cover complexity and arbitrarily large
compatible collections (up to every δ<θ). It does not assert
one fixed colour works for all δ; regularity of θ does imply
some colour has such families of unbounded sizes below θ
if θ is a limit cardinal, while at θ=μ⁺ it suffices to take
δ=μ. Under GCH here μ=ℵ_ω, so some colour has a stationary
simultaneous intersection of μ distinct classes.

## 6. A sharper remaining target

The fixed-quotient existential compatibility-cover theorem is false.
Retire that formulation, not the proved compatibility-cover
SUFFICIENT condition. The new local-activation theorem rules out
the antichain-based counterexample automatically.

A successful negative witness must simultaneously:
- on every λ-sized restriction, fail the small compatible-cover
  bound (with normal form recomputed when needed);
- on its recurrence club activate ≥θ distinct tagged classes at
  all but boundedly many vertices of every full-size subset;
- admit δ-wise jointly compatible collections for every infinite
  δ<θ, even after recomputing the normal form on every full-size
  restriction;
- meet the actual κ-hitting condition, not merely these necessities.

Potential positive-direction target: derive a mixed compactness
theorem saying safety forces either a small compatible cover or
a λ-sized family of small local activation sets. This is NOT
established, and the two properties need not exhaust all safe
colourings. Seek counterexamples before investing in a proof.
Potential negative-direction target: construct a system with
large local activation and high cover complexity that couples
their interaction to κ-hitting. Merely combining disjoint
stationary cells with arbitrary binary code entropy is not proof.

## 7. Verification and attribution

The previous CompletionCompatibility.lean module built at
c8a7b906cff6ca6d7ebeb8540e1797d3bc4e52a9, job 146651590992,
8940 total jobs. All four named axiom reports are clean:
three without axioms, eq_of_code_coordinates uses Quot.sound.
The original comparator job 146651590962 passed; documentation
was still running at inspection. These certify local lemmas and
the configured original statements, not the cardinal arguments above.

This note is AI-assisted paper mathematics, not a Lean proof or
independent novelty assessment. No original Palomar statement,
metadata or registered snapshot is changed.

References:
- Classical strong-limit pair partition input: PR #9,
  https://github.com/Svyable/erdos-1218-palomar/pull/9 .
- Standard stationary splitting and pressing down:
  Thomas Jech, Set Theory, Springer (2003),
  https://doi.org/10.1007/3-540-44761-X .
- Classical partition relations:
  https://doi.org/10.1007/BF01886396 .
- Prior notes STATIONARY-CODING-COUNTERMODEL.md and
  UNCONDITIONAL-STATIONARY-NORMAL-FORM.md, same branch.
