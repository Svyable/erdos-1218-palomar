# Two-ended lifting and local coherence

Research checkpoint, 2026-12-05. Paper deductions and local Lean
proof drafts; no resolution or priority claim. Keep the original
Palomar submission unchanged.

Let κ be singular strong limit, θ=cf κ>ω, λ=κ⁺. Let c be a countable
pair colouring on κ with no κ-sized zero clique and no positive
monochromatic triangle (extend symmetrically with diagonal zero).
The 1168 cofinality lift supplies such a c under GCH at 1218.
The high-chromatic target is an optional stronger choice of c.

## 1. Combine the two ends, not the full-rank requirement

Choose injections e_z:z→κ for each z<λ, and p(x,z)=e_z(x).
On increasing triples x<y<z use the first nonzero of these two
tests, retaining a distinct tag for its side:

    U(x,y,z) = c(p(x,y),p(x,z))
    L(x,y,z) = c(p(x,z),p(y,z)).

If both vanish assign zero. If four vertices have one positive
tagged colour from U, their three faces containing the least
vertex yield a positive monochromatic triangle in c. If the
tag is L, use the three faces containing the greatest vertex.
The tag and priority never create a positive monochromatic
four-set. This is a countable palette.

Consequently a zero family H of size κ must have both independent
upper row images and independent lower column images. Column
injectivity and the negative pair target already imply every
proper predecessor section H∩z (z∈H) has size <κ. Hence H has
order type exactly the initial ordinal κ and no maximum
(ThinZero.lean, five declarations checked on the earlier #6 run).

This does not require full upper rank. It is enough to establish
that no such simultaneously zero matrix exists.

## 2. A sufficient local gluing property

Suppose for a κ-sized zero H there is a subset X⊆H of size κ and
a proposed value f(x)∈κ for each x∈X with the property:

    for every x,y∈X there is z∈H above both such that
    e_z(x)=f(x) and e_z(y)=f(y).

Then f is injective by column injectivity, and c(f(x),f(y))=0
for distinct x,y by the lower zero condition. Thus f[X] is a
κ-sized zero clique, contradiction. The property is pairwise:
no single column has to realize all the f-values. In particular
it holds when each x∈X is eventually constant along a common
cofinal subsequence of H. This gives a new concrete sufficient
target for a lower-link construction, without full-rank maps.

TwoEnded.lean proves the tagged rule's local four avoidance
and the gluing implication (the Lean lemma takes X as its H;
one may restrict the earlier-vertex set and separately enlarge
the set of realizing columns in a follow-up generalization).

### Compactness upgrade: finite choices, no stabilization needed

Assume both tests are zero on H. If κ many x in H have finite
upper-row ranges on a common cofinal J⊆H, then the same gluing
argument works with no eventual constancy assumption.

For such x, let F_x be the finite nonempty set of e_z(x) for
z∈J above x. The compact product ∏ F_x has closed conditions,
one for each pair x≠y: the chosen labels must be distinct and
c-zero. For finitely many conditions choose a single z∈J above
all their vertices (H has no maximum and J is cofinal). The
column e_z realizes all these conditions by injectivity and
the lower zero assumption; fill other coordinates arbitrarily.
By compactness the conditions have a simultaneous solution f.
This yields a κ-sized zero clique in c.

An equivalent proof uses an ultrafilter on H extending the
tail filter and concentrated on J. A finite partition of a
tail has one selected cell; for two rows the selected cells
intersect above both pivots.

**Necessary consequence for this particular two-ended template:**
in any κ-sized zero family, for every common cofinal J⊆H,
fewer than κ rows have finite images on their upper J-section.
This is stronger than demanding just one infinite row. It is
not enough for a solution by itself. The analogous compactness
argument for arbitrary infinite discrete lists is invalid:
do not infer a global compatible assignment merely from finite
satisfiability with infinite lists.

## 3. A sharp obstruction to naive coherence

The preceding gluing property suggests coherent injection families.
A globally uniformly small discrepancy condition is impossible,
and even a bound depending on the earlier column alone is impossible.

**Proposition.** There is no family of injections e_z:z→κ, z<λ,
such that for each y<λ there is μ_y<κ with

    |{x<y : e_y(x)≠e_z(x)}| ≤ μ_y   for every z>y.

Proof. Partition λ into λ consecutive blocks B_i of cardinality κ
(e.g. intervals [κ·i,κ·(i+1)); κ·λ=λ). Let y_i be the right
endpoint of B_i, still <λ, and A_i=e_{y_i}[B_i], of size κ.
For i<j, the image of B_i under e_{y_j} is disjoint from A_j
by injectivity, while it differs pointwise from e_{y_i}|B_i
on at most μ_{y_i} points. Hence |A_i∩A_j|≤μ_{y_i}.

For each i choose S_i⊆A_i of size μ_{y_i}⁺ (if needed take an
infinite successor cardinal above μ_{y_i}), bounded in the
initial ordinal κ. Such a subset exists: for any ρ<κ a
κ-sized subset of κ has a bounded subset of size at least ρ;
otherwise a cofinal sequence of θ initial segments would
cover it by sets of size <ρ, giving cardinal ≤max(θ,ρ)<κ.
The strong-limit singular cardinal κ is a limit cardinal,
so the desired successor is <κ. If S_i=S_j with i<j,
then |A_i∩A_j|≥|S_i|>μ_{y_i}, contradiction. But there are
only κ bounded subsets of κ, by strong limit:
|⋃_{α<κ} P(α)|≤κ·κ=κ. We have λ distinct such subsets.
Contradiction. QED.

A bound depending only on the later column is also impossible:
regularity of λ yields an unbounded subfamily of endpoints
with a common bound <κ; take λ disjoint κ-sized blocks below
these endpoints, and repeat the proof. The fixed global
uniform bound is an immediate special case.

Thus one must not postulate globally small-disagreement
injections as a GCH consequence. Pair-dependent discrepancies
of size <κ are not excluded by this proof. Nor does it exclude
local coherence *on the test family*, along a suitably chosen
cofinal subsequence, or coherence of the pair colours rather
than exact labels.

## 4. A genuinely localized constructive target

For H of order type κ, let (z_i:i<θ) be an increasing cofinal
sequence in H. A sufficient condition is that the set of x∈H
for which e_{z_i}(x) eventually stabilizes has size κ.
For example, it suffices that

    |⋃_{i<j<θ} {x∈H∩z_i : e_{z_i}(x)≠e_{z_j}(x)}| < κ.

Outside this union, every x eventually lies below z_i and all
later values agree. The proposition in §3 rules out deriving
this by a single global uniform or endpoint-only bound.
A localized result along a subsequence, perhaps using square,
scale or covering-matrix structure, is a substantive target.
For the two-ended template it need only hold when all upper
row images are c-zero. In the finite-choice variant it is
enough to obtain κ rows with finite range along one common
cofinal sequence. Neither property has been established.

The two-ended template can thus kill stabilized or finitely
varying rows using the lower links, even when full upper rank
fails. It preserves the ability to exploit mixed triple
patterns from the marker test. The open construction is to
force this dichotomy globally: a positive upper-row edge OR
enough local simultaneous realizability to force a lower edge.

## 5. Provenance and next checks

- Corrected statement: https://www.erdosproblems.com/1218 and
  https://github.com/google-deepmind/formal-conjectures/pull/8492.
- Classical pair input: EHR65, https://doi.org/10.1007/BF01886396,
  1168 GCH variant. No third-party proof code imported here.
- For coherent functions, compare the classical coherent
  injections on ω₁ and the discussion of larger families:
  https://mathoverflow.net/questions/506247/coherent-families-of-injections.
  This is a related question, not a source for the proposition
  above. No theorem giving the required localized coherence
  at κ⁺ was established in this search.
- See Todorčević, Coherent Sequences (Handbook of Set Theory),
  for the general coherence framework. Square or stronger
  hypotheses must be explicit, not silently inferred from GCH.
- Compare the new local theorem with ThinZero.lean and
  RankMap.lean. Keep the conditional mathematical statements
  separate from the registry claims.

No complete solution; local Lean drafts require exact-head CI.
AI-assisted mathematical development; independent review and
novelty search outstanding.
