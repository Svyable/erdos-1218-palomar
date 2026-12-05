# Full-rank maps: exact contract and a probe obstruction

Research checkpoint, 2026-12-05. The corrected 1218 is open.
No claim that the remaining rank map exists; all new cardinal arguments
below are on paper pending independent review and formalization.

## 1. Exact obligation

For κ singular strong limit, θ=cf κ, λ=κ⁺=2^κ under GCH, seek
p:[λ]^2→κ such that for every H of size κ there is x∈H with
|{p(x,y):y∈H,x<y}|=κ. Here x<y is the external well-order of λ.

The new RankMap.lean makes this quantifier order explicit (FullUpperRank),
isolates the obstruction by a single large family with row-specific
small palettes, and proves the ordered-rule transport to the positive
triple hitting and positive-four avoidance conditions, assuming the
rank map and negative pair target. It does not assert their existence.
The previous HIGH-CHROMATIC-TARGET.md constructs the required pair graph
on paper from 1168 and shift graphs. To connect the ordered rule to the
actual Finset partition statement use the existing generic transport
negative_triples_of_ordered_rule in the separate #6 development when
verified, with an explicit tag. No dependency on #6 in this module.

## 2. Eliminate first-split profiles, even with arbitrary pivot dependence

Let B=2^κ, fix a branch b, and for each a<κ let b_a be b with its bit
at a flipped. H={b_a:a<κ} has size κ. Fix ANY external well-order of B
of type λ. For any well-order <_i of the coordinates of type κ, and
a≠t, the first differing coordinate of b_a,b_t in order i is exactly
min_i(a,t). The actual common prefix in that order is the restriction
of b to the segment before min_i(a,t).

Consider an arbitrary collection I of coordinate orders with |I|<θ.
For fixed a, each first-split coordinate in order i lies in its initial
segment through a; that segment has cardinal ν_i(a)<κ. The first-split
node, pairwise orientation, and the two bits at the split have at most
max(ℵ₀,ν_i(a)) possible combined values up to a finite factor. Because
|I|<cf κ, there is a common infinite bound ν<κ on these cardinalities
and on |I|. The number of possible complete vectors in that row is at
most ν^|I|≤2^(ν·|I|)≤2^ν<κ. This is a bound on the row for fixed a, not
on the global palette.

Therefore any p computed from the entire pivot branch x together with
such a vector, and optionally an arbitrary row-specific label of y
from a palette of size <κ, fails FullUpperRank: on H the x-row image
has cardinality <κ. Multiplying by the row-specific label cardinal
preserves <κ. This proof works for every external vertex order since
restricting to its upper sections can only decrease the row images.
It does not need the cross-block canonization or simultaneous-order
thinning arguments for the earlier ternary obstruction.

**Consequence:** more complicated first-difference *postprocessing* or
adding the actual common-prefix bits, or even the entire earlier vertex,
does not rescue this sufficient rank-map route. It must distinguish
different continuations of y within the same split cone with genuinely
large local range, or use a different representation.

## 3. Arbitrarily long but fixed discrepancy probes in one order

A further obstruction works even if the map retains more than the
first split. Fix an ordinal 0<η<κ and one coordinate well-order of
type κ. Partition its coordinates into κ consecutive disjoint blocks
of order type η (η·κ=κ as ordinals: each proper partial sum has
cardinality <κ and the sums are unbounded). Let b_a flip every bit in
block a and no others. The two differing blocks for b_a,b_t are
exactly blocks a,t, and the first η discrepant coordinates are the
entire earlier block. Thus a row for fixed a has at most |a|+1 distinct
first-η discrepancy words. The bits at each listed discrepancy are
also determined by the base branch, the earlier block and whether
the pivot is the branch that flips that block. The entire prefix
through these first η discrepancies is similarly determined.
Arbitrary postprocessing with the full earlier vertex, and an optional
row-specific label of cardinality <κ, still yields <κ row values.

So replacing the first difference by the first million, first ω,
or any one fixed ordinal η<κ of differences does not prove the
rank-map property. This argument does not exclude a pair-dependent
choice of probes that examines genuinely unbounded continuations,
or selecting a non-initial set of discrepancies. In particular it
would be wrong to infer that the original 1218 conjecture is false.

## 4. The threshold is sharp on the one-bit test family only

The preceding simultaneous-first-split bound cannot be extended to
θ coordinate orders just by counting. Partition κ into θ disjoint
blocks B_i of size <κ. For order i, list B_i first, then its complement
in the original coordinate order. Each order has type κ. Fix a and
consider t outside a's block. In the order that lists t's block first,
the first difference between b_a and b_t is t. Thus the vector of
first differences has distinct values for distinct t outside a's
block: that vector lists t somewhere and every entry belongs to {a,t}.
For each pivot, every κ-sized subset of the one-bit family therefore
has κ possible vectors across its upper section, provided the upper
section itself has size κ. Such pivots exist (take the least member).
In fact one can encode those vectors on this test family into κ labels,
because each is determined by a pair of coordinates, and κ²=κ.

This is **not a rank map on all of B**: the global vectors of blockwise
first differences can have too many possibilities. In fact, if each
B_i is infinite, choosing one differing coordinate in every block
produces ∏_i |B_i| possibilities; for suitably chosen cofinally growing
blocks this product can be κ⁺ under GCH. No injection into κ is then
possible. A lossless encoding of the full profile is not the answer.
A selective map would have to preserve full row range on *every*
κ-sized family while compressing into κ colors. That is the real
obligation, not just separating the one-bit family.

## 5. Literature and next experiment

Eisworth's strong coloring theorem at successors of singulars
(https://arxiv.org/abs/1001.0194) controls **unbounded** subsets
of κ⁺. A κ-sized H is bounded in the regular κ⁺, so that theorem
does not give the full-rank condition. Likewise the U-principles in
Lambie-Hanson–Rinot, Knaster and Friends III
(https://doi.org/10.1017/jsl.2022.24; also
https://papers.assafrinot.com/paper36.pdf) concern full-sized
disjoint families and often cf κ-valued maps. Verify exact hypotheses
before using them; a large global range need not appear in one row.
The Sierpiński/onto framework in Inamdar–Rinot, Was Ulam right? II
(https://doi.org/10.1007/s00012-024-00843-x) is a useful related
language, but its row pivot may be outside the tested set and the
ideal may be different. No theorem matching FullUpperRank was
established by this limited literature check.

Next productive target: exploit the θ-block representation without
injectively encoding every blockwise profile. Investigate a genuinely
pair-dependent selector that, for every κ-sized H, chooses κ distinct
coordinates across a single upper row. Test candidate selectors on:
(1) one-bit flips; (2) disjoint η-block flips for arbitrary η<κ;
(3) families with differences in unboundedly many blocks; (4) the
earlier two-level comb. Passing these tests is not a proof. A weaker
positive-edge hitting property into the high-chromatic target might be
more tractable than full row range, so do not conflate failure of this
sufficient condition with failure of every upper-link construction.

Maintain the separate verification gates: #9 prior CI passed the four
LinkCompression lemmas only; the ShiftGraph addition and this RankMap
addition require their own exact-head build and axiom audit. Comparator
still covers the original registry candidate only. No Palomar changes.
AI-assisted research; no novelty or solution claim.
