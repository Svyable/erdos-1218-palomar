# Hereditary block-lift obstruction and exact Boolean-shadow reduction

2026-12-07. Paper-level deduction, not a priority claim or solution of
corrected 1218. Extends ENDPOINT-SEPARATED-FANS.md. In particular this
addresses the previously unclosed gap: whether the cutoff obstruction
survives COMBINATION with the cofinality-lift preliminary rule r₀.

Let κ be singular strong limit, θ=cf κ>2^ℵ₀, λ=κ⁺=2^κ.
Fix any bijection e:λ→2^κ; L denotes its lexicographic order,
Δ the first differing coordinate. Partition κ into θ consecutive
nonempty intervals I_i of cardinality <κ, and write q:κ→θ for
the interval index. Let c:θ×θ→ω be symmetric, diagonal zero,
with no positive monochromatic triangle. The theorem in §1–4
does NOT require c to have no zero θ-clique. Let r₀ be the safe
direction-tagged rule on L-monotone triples using
c(q(Δ(x,y)),q(Δ(y,z))) (zero if c is zero, and zero on other triples).
The corrected GCH parameters satisfy all these hypotheses.
For the endpoint reduction of the preceding note, one additionally
takes the known GCH negative pair witness at θ from #1168.

## 1. Main hereditary theorem

For EVERY A⊆λ of size λ, there exists H⊆A of size κ, increasing
in the external ordinal order and either increasing or decreasing
in L, on which r₀ is identically zero.

More precisely, fix any infinite cardinals ν_l<κ (l<θ) cofinal in κ.
One can find θ consecutive groups of sizes ν_l, with cross-group
first differences in a SINGLE bounded coordinate interval I_i
and within-group first differences in intervals I_(j_l), where
j_l>i are strictly increasing and cofinal in θ and c(i,j_l)=0.
Every group is itself monotone in the SAME lex direction as the
group sequence. The result is hereditary for arbitrary full-sized
subsets A; it is not merely a choice of favorable enumeration
of the full cube.

This closes a genuine gap in earlier marker and cutoff arguments:
one may now apply the block-lift obstruction AFTER thinning to
a λ-sized set selected by a separate pair-shadow constraint.

## 2. Large-cone tree and directional richness

For a binary prefix s of length <κ put A_s={a∈A:e(a) extends s}.
There are κ such prefixes, by strong limit and cardinal summation.
Remove from A the union of all A_s of size ≤κ. This removes at
most κ points. The remaining set X has size λ. Its prefix tree T
contains exactly the prefixes realized by X. For every s∈T,
the cone X_s has size λ: A_s has size λ and at most κ points
were removed. In particular X_s is unbounded in the external
ordinal order, whatever the original bijection e.

For a branch h∈e[X] and interval index i, a branching coordinate
a∈I_i means both successor prefixes at h|a belong to T.
Its OFFSHOOT BIT is the bit b=1-h(a) of the opposite successor.
Let N_b(h,i) be the cardinality of these branching coordinates
with offshoot bit b, for b∈{0,1}. On a branch, offshoot cones
at increasing coordinates with bit 0 are strictly L-increasing;
those with bit 1 are strictly L-decreasing. This direction
distinction is essential: the two directions must agree in
the outer groups and all inner groups.

For a successor node t at a branching coordinate in I_i, let
b be the last bit of t. Call t GOOD if for every infinite
μ<κ and every j₀<θ there exist j>max(i,j₀) and h'∈e[X_t] with

    c(i,j)=0 and N_b(h',j)≥μ.

In other words the cone t admits arbitrarily large directional
fans in arbitrarily late coordinate intervals zero-joined to i.
Otherwise call t BAD. A bad t admits an infinite threshold
μ_t<κ and bound j_t≥i such that for every j>j_t with c(i,j)=0
and every h'∈e[X_t], N_b(h',j)<μ_t.

All branchings of a branch through t at coordinates later than
I_i occur inside X_t, because their successor cones extend t.

## 3. If enough good offshoots exist, construct H

Suppose some h∈e[X] and i<θ have at least θ branching coordinates
in I_i whose opposite successor is GOOD. By regularity of θ,
at least θ of them have the same offshoot bit b. Choose θ such
coordinates a_l in increasing order, l<θ, and let t_l be the
opposite successor prefix at a_l. Their cones are disjoint and
monotone in L in the direction given by b.

Recursively choose j_l>i above all earlier chosen j indices,
and h_l∈e[X_(t_l)] with N_b(h_l,j_l)≥ν_l, using goodness.
For each l select ν_l branching coordinates in I_(j_l) on h_l
with offshoot bit b, in increasing order, and take their
opposite successor cones. All these inner cones are contained
in t_l and have size λ. They are in the SAME L direction
as the outer cones, because their offshoot bit is the same b.

List the inner cones group-by-group, and within a group in
increasing splitting-coordinate order. This list has order
type κ: every proper initial sum of the ν_l (fewer than θ
indices) has cardinality <κ and the sizes are cofinal in κ.
Even without this exact ordinal observation the list has
cardinality κ and order type <λ. Choose one representative
from each cone in increasing EXTERNAL ordinal order. Every
cone is unbounded in λ, so recursion through this list is
possible by regularity of λ. The result H has size κ and is
L-monotone in the external order.

Differences of points in distinct groups lie in I_i, and
differences within group l lie in I_(j_l). For any triple,
its two adjacent difference indices are either equal or are
i and j_l for one of the groups. Hence c gives zero: equal
indices use the diagonal, and c(i,j_l)=0 by goodness. Thus
r₀ vanishes on H. The outer roots have bounded coordinates,
and inner intervals are increasing cofinally as required.

## 4. Counting proves that enough good offshoots MUST exist

Suppose, for contradiction, that every h∈e[X] and i has
fewer than θ good opposite successors at branching coordinates
in I_i. Call this the no-good-fan hypothesis.

Fix one h∈e[X] and b∈{0,1}. Say h has a BAD b-CHOICE in
I_i if, at some branching coordinate in I_i, it chooses the
successor of bit b and that successor is bad (as defined
in §2 with its own bit b).

**Claim.** There exist an infinite μ_b<κ and i_b<θ such that
for every i>i_b,

    N_b(h,i)≥μ_b  implies h has no bad b-choice in I_i.

If not, for arbitrarily high thresholds μ<κ and arbitrarily
late i, both N_b(h,i)≥μ and a bad b-choice occur. Recursively
select strictly increasing indices i_α, α<θ, and bad chosen
successors t_α on h in those intervals, so that i_α exceeds
every earlier j_(t_β) and N_b(h,i_α)≥μ_(t_β) for β<α.
This is possible: the earlier bounds are bounded in θ by
regularity, and the supremum of <θ earlier thresholds is
<κ by cf κ=θ. For β<α the branch h passes through t_β.
If c(i_β,i_α)=0, badness of t_β would give
N_b(h,i_α)<μ_(t_β), contradiction. The indices form an
all-positive θ-clique. Since θ>2^ℵ₀, classical pair
Erdős–Rado gives a positive monochromatic triangle there,
contradicting c. This proves the claim, separately for
each bit b.

Choose an infinite cardinal μ<κ with μ≥θ,μ₀,μ₁ and a
bound i*<θ beyond both i_b. For each i≥i*, declare offshoot
side b RICH if N_b(h,i)≥μ, otherwise POOR. In a side-b-rich
interval no chosen branching successor of bit b is bad.
The direction is intentional: the count N_b counts
OPPOSITE bits b, whereas the prohibition concerns CHOSEN
bits b. This is why the following case analysis is needed.

We encode the branch h after its initial prefix through
the beginning of I_(i*) by four possible modes and short
binary words, one per interval. The mode records which
of the two offshoot sides are rich.

- BOTH POOR: record all bits h chooses at branching
  coordinates of I_i. There are N₀+N₁<μ such coordinates.
  Between branchings the unique child is forced.
- BOTH RICH: h must choose a good child at every branching.
  If exactly one child is good, the choice is forced;
  if both are good, record the chosen bit. Every such
  decision has a good opposite successor. By the no-good-fan
  hypothesis there are fewer than θ≤μ decisions.
  Both children bad cannot occur along this branch in this
  mode.
- EXACTLY SIDE b RICH: at a branching where the b-child
  is bad, h is forced to choose 1-b. At a branching where
  the b-child is good, record h's chosen bit. The number of
  these recorded decisions is less than μ: choosing b
  contributes to N_(1-b)(h,i)<μ, because its opposite bit is
  1-b, while choosing 1-b contributes a good opposite
  successor and happens fewer than θ times. The sum of
  these two cardinals is <μ. At a nonbranching coordinate
  the only child is always forced, regardless of goodness.

In each case the word of recorded choices has order type
<μ, because the decision coordinates are well-ordered and
their cardinality is <μ. The coding is injective for fixed
μ,i*, initial prefix, and the sequence of modes and words.
Indeed two different branches have a first difference;
their common prefix fixes the tree, the mode, the two
children and their goodness status. The rules either force
the same bit or consume the same next recorded bit.
A first difference is impossible. This argument does not
assume the large-cone tree is closed at limits: it is an
injectivity argument for branches known to exist.

For fixed μ,i*, initial prefix there are at most

    (4·|2^{<μ}|)^θ ≤ (2^μ)^θ = 2^μ < κ

possible codes, since μ≥θ and κ is strong limit. There are
at most κ choices of μ, i*, and initial prefix together
(the set of all prefixes has size κ). Hence at most κ
branches could satisfy the no-good-fan hypothesis. But
X has λ=κ⁺ branches. Contradiction. This proves §3 must
occur, completing the hereditary theorem. QED.

No use is made of a perfect-subtree theorem, closure of
large cones under limit intersection, or a guessing axiom.
The count is over compressed branching decisions, NOT
their coordinate positions; the latter would reach κ^θ
and would not prove the result.

## 5. Exact Boolean-shadow normalization of variable cutoffs

For arbitrary B:[λ]^2→κ recall the safe rule R_B from
ENDPOINT-SEPARATED-FANS.md:

    R_B(x,y,z)=1 iff B(x,y)≤B(x,z),
                     E_(B(x,z))(x,y),
                     not E_(B(x,z))(y,z),

where E_β is equality of length-β prefixes. Let its Boolean
pair shadow be G_B(x,y)=E_(B(x,y))(x,y). Every positive
R_B triple has G_B(x,y)=true and G_B(x,z)=false.

Conversely, given ANY Boolean pair shadow g, define a
canonical selector

    B_g(x,y)=0                if g(x,y)=true,
              Δ(x,y)+1        if g(x,y)=false.

This lies below κ because κ is an infinite limit ordinal.
Then for every increasing triple,

    R_(B_g)(x,y,z)=1 iff
         g(x,y)=true, g(x,z)=false,
         Δ(x,y)>Δ(x,z).

Proof: necessity of the shadow pattern was already proved.
In that pattern B_g(x,y)=0 and B_g(x,z)=Δ(x,z)+1.
Equality of the x,y prefixes at this length is equivalent
to Δ(x,y)>Δ(x,z). Since x,z disagree at that length,
equality for x,y forces inequality for y,z. QED.

Include both g and its complement to detect either change.
For a pair colouring p:[λ]^2→2^ω, apply this to each bit
and its complement, and combine the countably many safe
binary tests by first-positive disjoint tags. The resulting
safe rule detects EXACTLY the triples satisfying

    Δ(x,y)>Δ(x,z) and p(x,y)≠p(x,z).

Thus arbitrary pair-dependent numeric thresholds have no
additional expressive power for the present template:
every R_B is contained in the canonical rule of its shadow,
and the canonical two-way rule of a real-valued shadow
is itself realizable by countably many R_B.

## 6. Exact residual pair-homogeneity problem

Assume now the actual negative pair input c at θ, so
the endpoint and separated-fan reduction of the preceding
note applies. Fix the prescribed cofinal inner sizes there.

The following are equivalent:
(A) Countably many variable-cutoff rules R_B, combined with
    the lex preliminary rule and r₀, solve corrected 1218.
(B) There exists a pair colouring p:[λ]^2→2^ω such that
    no lex-monotone r₀-zero κ-set is p-homogeneous.
(C) There exists such a p with no p-homogeneous separated
    fan of the precise residual shape in the preceding note.

(A)⇒(B): take the vector of Boolean shadows of the cutoff
rules. On a p-homogeneous residual family every shadow
is constant and no cutoff rule can be positive.
(B)⇒(C) is immediate since the separated fans under
consideration are residual r₀-zero monotone families.
(C)⇒(A): take the canonical two-way cutoff rule of §5.
Suppose a κ-family is missed by the lex rule, r₀ and all
these cutoff tests. Thin it to a separated residual fan
K=⋃_(i<θ)K_i, with its pivots, by the preceding note.
For x in K_i other than its final pivot, choose any y in
K_i above x and any z in a later group. Then
Δ(x,y)>Δ(x,z)=a_i. The canonical rule being zero forces
p(x,y)=p(x,z). Fix one such inner y and one such later z:
all later same-group and all later cross-group pair labels
in the row of x must therefore agree. Remove all θ pivots
(leaving κ vertices). The resulting pair colouring is
end-homogeneous, with its value determined by the first
vertex. Since |2^ω|<θ=cf κ, pigeonhole on these row values
to get a p-homogeneous subset of size κ. It is still
lex-monotone and r₀-zero, so the separated-fan theorem
extracts a p-homogeneous residual fan, contrary to (C).

This is an exact equivalence for the restricted class
of solutions (lex + r₀ + variable cutoffs), not for all
possible solutions of 1218. It replaces the numerical
threshold selection by a sharply specified TWO-variable
partition problem with an already fixed ternary shadow.
No claim that (B) is true or false for arbitrary p.

## 7. New eliminated classes, INCLUDING combination with r₀

The hereditary theorem now permits actual new obstructions
to the combined strategy, not merely standalone cutoff
obstructions.

**Local-constant shadow lemma.** Suppose p has palette
size ≤κ (in particular p takes real values), and there
are λ many vertices x such that for some β_x<κ and some
value a_x, the following holds: apart from at most κ
exceptional later vertices y, whenever e(y)|β_x=e(x)|β_x
we have p(x,y)=a_x. Then p is constant on the pairs of
some λ-sized subset A.

Proof: regularity of λ lets us fix β_x=β and a_x=a on
λ many of these vertices (at most κ choices). Restrict to
one common length-β cone containing λ of them, since
there are fewer than κ cones at this level. For each
earlier chosen x avoid its at most κ exceptions when
choosing the next point. At a stage <λ the union has size
≤κ and is bounded in λ; recursion yields λ vertices with
all pairs coloured a. QED.

By §1 this A contains an r₀-zero monotone κ-family.
The endpoint reduction gives a p-homogeneous residual
fan inside it. Hence such a p FAILS condition (B)/(C).
The same conclusion holds if there is already a λ-sized
end-homogeneous subset for p: uniformize its row values
and use §1. These are sufficient elimination conditions,
not necessary conditions for failure.

**Bounded row cutoff corollary.** Let B_n be countably
many arbitrary pair selectors. Suppose λ many x have,
for every n, a bound β_(x,n)<κ on B_n(x,y) for later y
in a prefix neighborhood of x, apart from ≤κ exceptions
per n. Here each neighborhood can depend on x,n.
For each such x take the supremum of the countably many
bounds and neighborhood lengths, still <κ since θ>ω,
and enlarge it if needed. In the resulting neighborhood
all Boolean shadows G_(B_n) equal true except on the
union of the exceptional sets (size ≤κ). Thus the joint
shadow satisfies the local-constant lemma.
It follows that NO such family of cutoffs solves 1218
even combined with r₀ and the lex rule.

In particular row-bounded cutoffs, vertex-only cutoffs,
and shadows depending in each row on a bounded prefix
of the later vertex, on λ many rows, are now eliminated
for the full combined strategy. More generally if for
each of countably many row shadows the locally constant
condition holds at every x in a common λ-sized set, the
joint condition follows by taking a supremum and the
union of exceptions.

The theorem also works for countably many cofinality-block
lift preliminary rules: take a common refinement of their
consecutive interval partitions (the union of countably
many boundary sets has size θ, is cofinal, and has order
type θ if each original boundary set has order type θ:
below any bound, each has <θ points; regular uncountable
θ bounds the countable union). Insert coordinate 0 if
needed. The intervals between successive boundaries have
size <κ; at limit boundaries use the increasing closure
of this set (still order type θ). On refined indices
pull back each original c and combine them by first-positive
tags. Each positive color is triangle-free; the hereditary
proof applies to this countable combined pair target.
The resulting monotone family is zero for every original
lift. This does not cover arbitrary non-block coordinate
rules on a restricted domain.

## 8. Remaining task and verification

The next precise target is (B): construct a real-valued
pair colouring with no homogeneous r₀-zero monotone κ-set,
or prove the mixed pair-homogeneity relation for every p.
The hereditary theorem alone does NOT prove the latter.
Classical pair Erdős–Rado provides a p-homogeneous κ-set,
but not necessarily an r₀-zero one; §1 provides an r₀-zero
monotone κ-set, but not necessarily a p-homogeneous one.
Combining the two arbitrary κ-sized outcomes is invalid.

One can no longer rescue the cutoff method by using bounded
row thresholds or locally constant shadows. Genuine
nonlocal row variation must interact with the block-lift
residual geometry. The conclusion is about a restricted
method, not a proof or disproof of the corrected conjecture.

Paper proofs only. Independent review, priority search,
and full cardinal Lean formalization outstanding. The
registered statement, original comparator and Palomar
submission are unchanged. No external proof code imported.

References:
- Classical pair Erdős–Rado: Erdős–Hajnal–Rado (1965),
  https://doi.org/10.1007/BF01886396 .
- Known GCH #1168 input: Garti, Hayut, Shelah, On a problem
  of Erdős and Hajnal, https://arxiv.org/abs/2502.16625 .
- Prior ENDPOINT-SEPARATED-FANS.md, §1–6;
  FIRST-DIFFERENCE-OBSTRUCTION.md (PR #6).
- Corrected statement:
  https://github.com/google-deepmind/formal-conjectures/pull/8492 .

AI-assisted research. No priority or resolution claim.
