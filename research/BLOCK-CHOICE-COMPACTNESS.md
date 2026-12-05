# Block-choice compactness and the ordinal-topology barrier

Research checkpoint, 2026-12-05. The corrected Erdős 1218 is still open.
These are paper deductions and small Lean proof drafts; no priority claim.

## 1. Simplify the target: exact labels are unnecessary

Let κ be singular strong limit, θ=cf κ, λ=κ⁺. Fix increasing infinite
cardinals μ_i<κ (i<θ) cofinal in κ. A matrix q(x,z)∈θ for x<z<λ
is column-small if

    |{x<z : q(x,z)=i}| ≤ μ_i.

Such matrices exist without additional axioms: for each z choose
an injection e_z:z→κ and take its block index in a partition of κ
into blocks of sizes μ_i. Let e:[θ]^2→ω be the negative pair
colouring from the GCH case of 1168 (diagonal zero). Use the
separately tagged upper/lower tests of TWO-ENDED-COHERENCE.md with
q and e in place of p and c. Positive four-sets are excluded by
the pair triangle law, and a zero family has both row and column
index sets e-zero.

Every zero family H of size κ has order type κ. Indeed, for
z∈H the occupied predecessor block indices form an e-zero set
of size <θ, hence bounded in regular θ; the union of their
fibres has size <κ. Thus each predecessor section has size
<κ. A well-ordered set of cardinality κ with that property
has order type exactly κ. Choose J⊆H cofinal of size θ.

**Finite block-choice lemma.** If a subset X⊆H of size κ has
finite row index sets

    F_x = {q(x,z) : z∈J, x<z}

for every x∈X, then H cannot be zero-homogeneous.

Proof: the F_x are nonempty finite discrete compact spaces.
On ∏_{x∈X} F_x impose the closed conditions e(f(x),f(y))=0
for distinct x,y. Every finite set of conditions is realized
by one sufficiently late z∈J, using the lower zero condition.
Tychonoff compactness yields a simultaneous assignment f.

For each i, every x with f(x)=i has some realizing column in J.
Column smallness gives

    |f⁻¹(i)| ≤ |J|·μ_i = max(θ,μ_i) < κ.

Therefore the range of f has size θ: fewer than cf κ many
fibres of size <κ could not cover X. The range is an e-zero
set of size θ, contrary to the negative pair theorem. QED.

No injectivity or finite *exact-label* range is needed.
Only block indices must have finite choices. Indeed upper
zero is used to identify the two-ended setting, not in this
finite-list deduction itself. The lower test suffices once
the finite-list property has been established.

More generally, it suffices that |X|=κ and f:X→θ has pairwise
simultaneous realizations in J, because the same capacity
argument applies. Compactness is a convenient sufficient
mechanism, not a necessary condition.

BlockChoice.lean isolates two reusable formal steps: the
zero-range argument and the cardinal bound for the fibre of
a chosen index. The full compactness theorem and the
cofinality extraction are paper arguments, not yet formalized.
The finite-choice condition on every possible zero H remains
an open construction problem.

## 2. A tempting compactness shortcut — and why it fails

Every upper-row index set in a zero family is e-zero, hence
has size <θ and is bounded in θ. If the zero relation of e
were closed in θ×θ with the ordinal order topology, then
we could remove the finite-list assumption entirely.

Indeed choose the compact closure K_x of each bounded
nonempty F_x. A bounded subset of θ lies in a compact ordinal
interval [0,b] with b<θ. The same finite intersection argument
would yield f(x)∈K_x with e(f(x),f(y))=0. For each i with
f(x)=i, some value of F_x lies in [0,i] (an open neighbourhood
of i in θ). The size of the union of all the capacities up
to i is <κ, because i<cf κ. The fibre f⁻¹(i) therefore has
size ≤ |J|·sum_{j≤i} μ_j <κ. Again range f has size θ and
contradicts the negative pair theorem.

This would prove the desired triple relation from 1168 with
arbitrary column-small matrices. However, the topological
assumption is impossible, even much more weakly.

**Proposition.** Let θ be regular >2^ℵ₀. For a symmetric
countable pair colouring e of θ with diagonal zero and no
positive monochromatic triangle, if each zero-neighbourhood
N₀(x) is closed in the ordinal topology of θ, there is an
e-zero set of size θ.

Proof: the set B of x for which N₀(x) is bounded has size <θ.
Otherwise recursively choose θ increasing elements of B,
each above all the earlier zero-neighbourhood bounds.
All pairs are positive, contradicting Erdős–Rado at
(2^ℵ₀)⁺≤θ and positive triangle avoidance. Thus θ\B is
co-bounded, and for x there N₀(x) is club. Recursively choose
θ increasing vertices from θ\B, at each stage in the
intersection of the <θ previous zero-neighbourhood clubs.
Regularity ensures their intersection is club. All pairs
are zero. QED.

**Stationary strengthening.** For every stationary S⊆θ,
a negative pair witness as above has stationarily many
x∈S for which N₀(x) has a limit point δ∈S with δ∉N₀(x).
If not, remove from S a club-disjoint exceptional set and
the bounded set B. The remaining stationary S' consists of
good x with N₀(x) containing every point of S' in its
closure. Since N₀(x) is unbounded, its limit points form a
club. Recursively choose θ increasing vertices in S' and
the intersections of these clubs. This again gives a zero
clique. Thus even closure restricted to a stationary set
cannot be assumed as a general property of a negative pair
target.

The obstruction concerns ordinal-topological closure. It
does not prohibit other compact spaces or localized
compatibility on selected finite lists. Do not silently
replace a discrete infinite list by a compact set while
assuming the edge relation remains closed.

## 3. The constructive obligation after simplification

It is enough to choose a column-small θ-valued matrix q such
that whenever all its upper and lower e-tests vanish on a
thin κ-family H, there is a common cofinal J⊆H and κ rows
whose q-index choices on J are finite. We no longer need
a κ-valued rank selector, exact injection-label stabilization,
or a globally coherent family of injections. The first
test only needs to force enough local compactness to make
the second impossible.

This is not known from GCH. One may seek boundedness and
stabilization properties from covering matrices or
subadditive colourings, but their conventional principles
on κ⁺-sized families do not imply this on bounded κ-sized
families. In particular, the reverse ultrametric inequality
q(y,z)≤max(q(x,y),q(x,z)) for all x<y<z cannot hold for a
column-small q on λ: fix x, find λ many later vertices
with a constant q(x,-)=i, then every pair among them has
rank ≤i. A sufficiently late column in that set violates
its bound sum_{j≤i} μ_j <κ. Thus don't posit global
second-sided boundedness of that form.

Possible next target: a local compactness/coherence
dichotomy only on e-zero matrices, or a pair-dependent
construction of the lower links not factoring through a
single fixed target. A construction on every bounded H,
not just a cofinal κ⁺ family, is mandatory.

References:
- Corrected target: https://www.erdosproblems.com/1218;
  https://github.com/google-deepmind/formal-conjectures/pull/8492.
- Classical pair Erdős–Rado and cofinality: Hajnal–Larson,
  Partition Relations, https://doi.org/10.1007/978-1-4020-5764-9_3.
- Lambie-Hanson–Rinot, Knaster and Friends III: Subadditive
  Colorings, https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C.
  Relevant vocabulary only; no asserted matching construction.
- Prior research: TWO-ENDED-COHERENCE.md, HIGH-CHROMATIC-TARGET.md.
  No external proof code imported.

AI-assisted deductions. Independent review and novelty search
remain outstanding. The original Palomar submission is unchanged.
