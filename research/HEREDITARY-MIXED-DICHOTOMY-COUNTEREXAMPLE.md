# The mixed compatibility/activation dichotomy is false, even hereditarily

2026-12-07. Paper-level proof at singular strong-limit κ with
θ=cf κ>ω and λ=κ⁺=2^κ (in particular the corrected GCH instance).
This closes the proposed dichotomy in LOCAL-ACTIVATION-DELTA-SYSTEM.md §6.
No claim of a solution, novelty, or kernel verification of the cardinal proof.

## 1. Construction and exact zero families

Fix a bijection e:λ→2^κ and let <_L be the induced lexicographic
order. For increasing ordinal triples x<y<z, put d(x,y,z)=0 if
the three points are L-monotone (increasing or decreasing).
Otherwise give the triple one of four distinct positive colours
according to its permutation of lexicographic ranks:

    132: x <_L z <_L y
    231: z <_L x <_L y
    213: y <_L x <_L z
    312: y <_L z <_L x.

The labels denote the ranks of (x,y,z) and can be encoded by
1,2,3,4. Every positive pattern makes the middle ordinal
vertex a strict L-peak or L-valley. If all four faces of an
increasing four-set had one positive colour, the first and last
consecutive triples would force opposite comparisons of the
middle two vertices, impossible. In particular the refinement
does not create a positive monochromatic four-set.

A set of size at least three is d-zero iff it is L-monotone
in ordinal order: every triple having the middle vertex
between its endpoints forces the orientation of all pairs to
be the same. The classical strong-limit pair partition relation
λ→(κ)^2_2 (PR #9) applied to the L-orientation of pairs gives
a κ-sized d-zero set in EVERY A⊆λ of size λ. This construction
is therefore not a negative witness. Its finite colouring is a
refinement of the classical peak/valley colouring, not claimed
as a new partition colouring.

## 2. Stationary cones on arbitrary full-sized restrictions

Fix ANY A⊆λ of size λ. Use its increasing enumeration to
transport stationarity to A. In particular stationarity in
this section is RELATIVE to A, not an assumption about A's
stationarity in the original domain.

A cone [s] is the set of binary strings extending a prefix
s∈2^{<κ}; write A_s={a∈A:e(a) extends s}. There are exactly
κ possible prefixes, by strong limit and cardinal summation.
Let N be the union of all A_s which are nonstationary in A.
The relative nonstationary ideal is λ-complete, so N is
nonstationary. The set B=A\N contains a relative club and has
size λ. Every prefix cone containing a B-point is stationary
in A. Further, A_s∩B is stationary whenever A_s is stationary.

**Disjoint-cone lemma.** For each infinite ν<κ there are ν
pairwise disjoint prefix cones stationary in A.

Proof. Use the prefix tree of the strings e[B]. For a string
h in e[B], call a coordinate branching if both successor
cones of its prefix there contain e[B]-points. If every h
had fewer than ν branching coordinates, encode h by the
sequence of bits it chooses at those branching coordinates,
in increasing order. The sequence has order type <ν, since ν
is an initial ordinal and there are fewer than ν coordinates.
This coding is injective: the first difference of any two
strings is a branching coordinate of both, and their earlier
branching coordinates and bits agree. Hence
    |B|≤|2^{<ν}|≤2^ν<κ,
contradicting |B|=λ. Some h has at least ν branching coordinates.
At each of ν such coordinates take the opposite successor
cone (relative to h). These offshoot cones are pairwise
disjoint, contain B-points, and so are stationary in A. QED.

Inside any stationary cone A_s there are three strictly
L-ordered, pairwise disjoint stationary subcones. Indeed
choose three distinct B-points in A_s, sort their strings
lexicographically, and take their prefixes at a common
length strictly beyond all three pairwise first differences.
That length is <κ; the resulting cones extend s and contain
B-points. They are L-ordered and stationary in A.

## 3. Exact compatible-cover complexity on every recomputed quotient

For positive pattern 132 the completion class of x<y is,
when x<_L y, the class modulo the relative NS ideal of

    {z∈A:z>y and x<_L z<_L y}.

Otherwise the completion set is empty. Let K(A) be the family
of NONZERO such classes, after recomputing in the induced
order of A.

For every infinite ν<κ, apply the disjoint-cone lemma. Inside
each of the ν stationary cones choose three stationary
subcones, L-left, L-middle, L-right, as above. Choose x from
the left and y from the right with x<y in ordinal order;
this is possible because both subcones are unbounded in A.
All members of the middle subcone beyond y are completions
of type 132. Thus the corresponding class is nonzero.
Moreover its completion set is contained in the parent cone,
by convexity of prefix cones in lexicographic order.
Different parents yield disjoint nonzero classes.

Consequently any 3-wise compatible cover of K(A) needs at
least ν families, for every infinite ν<κ: two disjoint
nonzero classes cannot be in one family (repetitions are
allowed in the threefold compatibility requirement).
Hence the minimum cover cardinal is at least κ. We do NOT
need one κ-sized antichain; antichains of every smaller size
suffice for this cardinal bound.

The reverse bound also holds. Every nonempty open L-interval
is the union of prefix cones contained in that interval:
for an interior point, take a prefix beyond its first
differences with both endpoints. There are at most κ such
cones. If an interval's completion class is nonzero, at least
one of its contained cones is stationary in A, by λ-completeness
of the relative NS ideal. Assign each nonzero 132 class one such
cone, using choice and one representing pair if necessary.
Classes assigned the same cone have nonzero common meet for
every nonempty finite subfamily, since the cone is stationary
and the endpoint bounds removed by the completion sets are
bounded. This is a 3-wise compatible cover with ≤κ families.

Thus the exact answer is

    cov_3(K(A)) = κ    for EVERY A⊆λ with |A|=λ,

even though every such A contains a κ-sized zero set.
In particular the joint cover palette from the earlier
sufficient theorem can NEVER be <θ for this colouring on
any recomputed full-sized domain.

For the fixed ambient quotient version, first take a club
C of λ avoiding the union of all ambient nonstationary
prefix cones (there are at most κ). For A⊆C of size λ,
the same branching argument applied to A supplies disjoint
cones containing A-points; these cones, and the three
subcones chosen using A-points, are stationary in the
AMBIENT domain. The 132 completions in the ambient domain
contain those middle subcones minus bounded sets. Therefore
the same lower bound κ holds for the fixed ambient classes
of pairs from every A⊆C of size λ. This extra club is
available before the class-equality normalization.

## 4. Hereditary failure of small local activation

Call I coherent if for each pair x<y in I the value d(x,y,z)
is constant for later z∈I. There is no coherent I of size λ.
Indeed fix x₀=min I. For y>x₀ in I, the L-orientation of
(x₀,y), together with d(x₀,y,z), determines the L-orientation
of (y,z): for colour zero they agree, while a positive
permutation determines both. By coherence, the orientation
of (y,z) is constant over later z∈I. Pigeonhole the two
orientations to obtain a λ-sized L-monotone sequence.

No such monotone sequence exists: each consecutive pair of
a monotone sequence crosses the split of its longest common
prefix, and the same prefix cannot be crossed twice in that
direction. There are only κ prefixes, but a well-ordered
sequence of cardinality λ has λ consecutive pairs (for
example restrict to its first λ terms). Contradiction.

Now apply LOCAL-ACTIVATION-DELTA-SYSTEM.md §2–4 on ANY
full-sized restriction A, using its induced well-order and
recomputed completion classes. Take the class-equality
normalization club. The proof in §4 actually produces a
coherent λ-sized family BEFORE invoking the pair partition
theorem. Therefore there cannot be λ many vertices on that
club whose tagged active class sets (computed on earlier
pairs from that domain) have size <θ. On every full-sized
subset of the normalized domain, all but boundedly many
vertices activate at least θ distinct tagged classes relative
to earlier vertices in that subset. Otherwise the same
delta-system and petal-avoidance proof would yield a coherent
λ-sized family, impossible. The fixed ambient version after
normalizing the original domain follows identically.

This argument relies on the previous paper delta-system
theorem, not on a new assumption of joint stationarity.
It shows the new colouring simultaneously violates BOTH
alternatives in the proposed mixed dichotomy, including
the more generous interpretation with recomputed quotients.

## 5. More consequences: why the invariant strategy has hit a wall

The example has:
- hereditary maximal 132-compatible-cover number κ;
- hereditary large local activation after class-equality normalization;
- hereditary absence of coherent λ-families;
- hereditary prefix escape, since the proof of PREFIX-ESCAPE §2
  actually gives a coherent λ-family from a phantom branch;
- arbitrarily large jointly compatible collections of distinct
  completion classes below θ after recomputation and normalization:
  otherwise the bounded-intersection argument of LOCAL-ACTIVATION
  §5 would give small local activation and then a coherent λ-family;
- simultaneous stationary recurrence and local non-isolation after
  the existing recurrent thinning. The proof of non-isolation in
  PREFIX-ESCAPE §4 uses the absence of a coherent λ-family at its
  final step, so it applies here as well.

It still has a zero κ-set in every full-size restriction.
This closes the safety-only mixed compactness target, not
just each alternative separately. Retain the earlier proved
sufficient elimination theorems; retire the proposed assertion
that four-set safety forces one of those hypotheses. No claim
that these are all conceivable necessary invariants.

## 6. Revised gap ledger and a noncircular next step

The following conjectural implications have been refuted:
- Safety ⇒ profile branch or small-pattern isolation after club thinning.
- Safety ⇒ small global ultrafilter cover even hereditarily.
- Safety ⇒ small compatible cover on some full-size restriction,
  even after recomputing classes.
- Safety ⇒ small compatible cover OR small local activation
  on some full-size restriction, even after recomputing classes.

The last two are closed by this note. The earlier positive
implications under the explicit small-cover or activation
hypotheses remain valid.

Return to the exact residual monotone-family reduction in
HEREDITARY-ESCAPE-AND-LEX-FANS.md §2. With this fixed safe
refined colouring d, the corrected negative relation is
equivalent to existence of another safe countable triple
colouring r hitting EVERY ordinal-indexed L-monotone κ-set.
Forward: any negative witness hits these sets. Reverse:
use disjoint positive tags, giving priority to d when positive
and otherwise using r. Each positive monochromatic four-set
would be monochromatic in its source. Every κ-set either
is not L-monotone, and so is hit by d, or is hit by r.

This is not a new existence proof. It is the actual gap
to close. The already documented obstruction to fixed
first-difference and shallow-prefix rules must be respected.
A proposed r needs a verified mechanism that hits the
specific bounded κ-sized monotone families, not merely
complexity on full-sized subsets or stationary classes.
The present note does not construct such an r and does not
exclude a positive answer to the partition relation.

## 7. Verification

The stationary cone, cover-number and hereditary arguments
are paper proofs; no full Lean verification or independent
novelty/referee audit. The construction uses only the
classical pair theorem, elementary binary tree combinatorics,
and λ-completeness of the relative nonstationary ideal.
No stationary splitting theorem is needed in this note.
The original Palomar registration and statement are unchanged.

References:
- Classical partition calculus: Erdős–Hajnal–Rado (1965),
  https://doi.org/10.1007/BF01886396 .
- Prior pair theorem and link obstruction:
  https://github.com/Svyable/erdos-1218-palomar/pull/9 .
- Prior branch notes LOCAL-ACTIVATION-DELTA-SYSTEM.md,
  HEREDITARY-ESCAPE-AND-LEX-FANS.md,
  PREFIX-ESCAPE-AND-NONISOLATION.md.
- Corrected problem:
  https://github.com/google-deepmind/formal-conjectures/pull/8492 .

AI-assisted research. No priority claim or resolution of 1218.
