# A constructive high-chromatic target graph

Research draft, Dec 5, 2026. This is an actual construction in the
pair setting; it does not solve the global triple problem. No priority
claim. It is motivated by the upper-link threshold in
[UPPER-LINK-RAMIFICATION.md](https://github.com/Svyable/erdos-1218-palomar/blob/ef5131a2f66b3d504a851522f35ff88fcc01f455/research/UPPER-LINK-RAMIFICATION.md).

## 1. Replace the low-chromatic cofinality lift

Let κ be singular strong limit, θ=cf κ, and suppose a negative pair
colouring e:[θ]^2→ω exists with no zero homogeneous θ-set and no
positive monochromatic triangle. At the corrected 1218 parameters
under GCH, this is the known GCH case of 1168. A plain blowup along
the cofinality blocks gives a negative pair colouring on κ but its
positive union graph has chromatic number at most θ. Pulling that
graph back to upper links of κ⁺ cannot work, by ramification.

**Proposition (paper construction).** Under the stated negative
pair hypothesis, there exists a countable pair colouring c on κ
having all of the following:
- no zero homogeneous κ-set;
- no positive monochromatic triangle;
- one positive colour whose graph has chromatic number exactly κ.

Choose infinite ν_i<κ, i<θ, increasing cofinally to κ. Partition κ
into blocks B_i of sizes μ_i=(2^ν_i)^+<κ. This is possible since
their cardinal sum is κ by strong limit and cofinality. On B_i
transport the shift graph on increasing pairs of the initial
ordinal μ_i, which has μ_i vertices. In a shift graph, (a,b) is
joined to (b,c). A forward path of two edges cannot close to a
triangle; ordering the first coordinates of three vertices proves
triangle freedom. Every proper labelling into a palette C induces
an injective map a↦{labels of (a,b):a<b} into Set C: if a<b,
the label of (a,b) belongs to the earlier row but cannot appear in
the later row. Thus μ_i≤2^|C|, so χ of this shift graph exceeds ν_i.

Set c(x,y)=1 on internal shift edges, zero on other internal pairs;
for points in different blocks i,j set c(x,y)=2 e(i,j).
There is no monochromatic triangle of colour 1 (it would lie in a
single block). A positive even triangle must use three distinct
blocks, and would give a positive e-triangle. A κ-sized zero set
would meet θ blocks, because the union of fewer than θ blocks has
size <κ. Its block-index set would be zero-homogeneous for e,
impossible. Finally, the single colour-1 graph contains shift
graphs of cofinally growing chromatic number, so χ≥κ; since it has
κ vertices, equality holds. QED.

This is a transparent combination of classical shift graphs and
the known cofinality lift. We have not performed a novelty search
for this exact formulation. The Lean module ShiftGraph.lean
implements the elementary shift-graph local argument and profile
injection; the full block-sum construction remains a paper result.

## 2. A sharply specified constructive target

A sufficient independent rank-map condition for a solution is:

(*) There exists p:[κ⁺]^2→κ such that for every H⊆κ⁺ of size κ
some x∈H has |{p(x,y):y∈H, x<y}|=κ.

If (*) holds, define d(x,y,z)=c(p(x,y),p(x,z)) for x<y<z,
using c above extended symmetrically with zero on the diagonal.
A positive monochromatic four-set would give a positive
monochromatic triangle in c on the three labels seen by its
least vertex (positive edges force distinct labels).
For any H of size κ choose x by (*). Its full-sized label image
is not zero homogeneous in c, so two later points y,z yield a
positive triple. This would prove the desired negative relation.

This implication is a paper reduction, not a proof of (*).
It is stronger than necessary: hitting a single positive edge
of c in one row would suffice. Do not assume (*) is consistent
or a theorem of GCH without proof. The previous ramification
argument rules out replacing κ by any smaller palette; it does
not rule out (*) as stated. The ordinary first-difference or
prefix-code maps on binary strings admit the previously
constructed two-level combs and are not evidence for (*).

Unlike the plain θ-colour lift, the new target graph c has
chromatic complexity κ, so it does not automatically fail the
upper-link screening theorem. Whether a family of maps realizing
the required collective hitting exists is now a concrete question.

## 3. Search boundaries

Compare the precise quantifiers with modern strong colorings:
Lambie-Hanson–Rinot, Knaster and Friends III: Subadditive
colorings, JSL 88 (2023), §3.2, Lemmas 3.12–3.13:
https://papers.assafrinot.com/paper36.pdf .
Their locally small maps have palette cf κ and the cited U
principles concern families of size κ⁺; that alone does NOT
establish (*) on κ-sized sets. The ramification theorem explains
why directly using those smaller palettes in the upper links
must fail. Investigate non-compressible κ-valued ranks or the
weaker positive-edge hitting condition, not an appeal to U
without a checked bridge. The paper's exact construction details
and potential consequences for (*) require further review.

Classical shift graph background: Erdős–Hajnal graph-colouring
arguments; the elementary proof above is self-contained.
Known pair input: the GCH 1168 variant, separate proof project
https://github.com/Svyable/erdos-1168/pull/1 (merged, CI green on
pre-merge head; historical licensing and registry checks still
required before copying or submitting third-party proofs).
No external proof code has been imported here.

The original Palomar submission, comparator and metadata remain
unchanged. The new Lean module awaits CI. AI-assisted research.
