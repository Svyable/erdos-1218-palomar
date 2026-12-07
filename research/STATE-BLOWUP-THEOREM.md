# State-blowup theorem: eliminate the high-chromatic meet-node shortcut

2026-12-07. AI-assisted paper proof, no priority or solution claim.
This attacks the meet-node route of FAT-TREE-MEET-NODE-ROUTE.md and the
high-chromatic block-sum candidate from PR #9. It is stronger than
the <cf κ label theorem in the other agent's MEET-PALETTE-THRESHOLD.md:
the fixed state space may have ANY cardinality strictly below κ,
including cf κ or much larger. Internal state graphs may have
unbounded chromatic numbers. The conclusion is hereditary on every
full-sized binary image. No implication for unrestricted triple
colourings is claimed.

## 1. The theorem

Let κ be singular strong limit, θ=cf κ>2^ℵ₀, λ=κ⁺=2^κ.
Let A⊆2^κ have cardinality λ and be well-ordered in any order
of type λ. After pruning small cones, as in the fat-tree note,
work with X⊆A of size λ and its prefix tree T, so every realized
prefix cone X_s has size λ. Work on the splitting nodes of T;
for simplicity a state map may be defined on all T.

Let F colour proper comparable pairs of nodes in T by ω,
with no positive monochromatic triangle on a chain.
Let ℓ:T→C with |C|=ρ<κ (no requirement ρ<θ).
Let c:C×C→ω be symmetric, diagonal zero, with no positive
monochromatic triangle. Assume

(Cross) If s≺t, ℓ(s)≠ℓ(t) and c(ℓ(s),ℓ(t))=0, then F(s,t)=0.

Partition C into two types (a state can satisfy both):
(Free) for every comparable pair in this state, F is zero;
(Small) on EVERY realized full branch h in X, fewer than κ
        nodes of that state occur on h.

Internal F on Small states is otherwise arbitrary, subject
only to the original chain-triangle law. In particular it
need not have bounded chromatic number below κ uniformly.

**Theorem.** There exists H⊆X of size κ, monotone in lex order
with respect to the given external order, whose actual pair
meets form a meet-closed set Q of size κ with F(s,t)=0 on
every proper comparable pair in Q.

More precisely Q comes from θ disjoint inner combs of prescribed
cofinally growing sizes ν_l<κ, with outer roots on one branch
in a bounded coordinate interval, and inner roots on branches
in opposite cones, lying in strictly increasing coordinate
intervals above the outer one.

Consequently no direction-tagged meet-node stepping-up rule
supported by such an F can hit all residual κ-families.
The assertion still holds if the original image is any
λ-sized subset and the external well-order is arbitrary.
This is a theorem about the stated structured class, not about
all F or all 1218 colorings.

Two important cases:
- ANY fixed-palette pullback F(s,t)=c(ℓ(s),ℓ(t)) with ρ<κ:
  every state is Free, regardless of the sizes of its fibers.
- Blow up a triangle-safe table on θ states into arbitrary
  state blocks of size <κ and arbitrary triangle-safe internal
  graphs; injectively index the tree nodes into those blocks.
  Every state is Small. This includes the high-chromatic
  shift-graph block-sum target in PR #9 when used as a
  meet-node graph. It does NOT eliminate that target's
  unrestricted upper-link rank-map use.

## 2. Good successors: use the actual state, not its ordinal rank

Partition κ into θ consecutive nonempty coordinate intervals
I_i of size <κ, cofinal in κ. Let ν_l (l<θ) be any prescribed
cofinal sequence of infinite cardinals below κ, with ν_l≥θ.
Let τ=(2^θ)^+<κ, by strong limit and κ limit.

A coordinate a∈I_i on a branch h∈X is a branching coordinate
if both successors of the prefix h|a occur in T. The
opposite successor has bit b=1-h(a); its parent has state
u=ℓ(h|a). Define N_(b,u)(h,i) as the number of such coordinates
in I_i with opposite bit b and parent state u.

Write u~v if c(u,v)=0 and either u≠v or u is Free.
Whenever states are ~-related, all proper comparable
pairs with those states are F-zero, by Cross and Free.
If u is Small but not Free, u is NOT ~-related to itself.

A successor t of a splitting node with state u in I_i,
whose own bit is b, is GOOD if for every infinite η<κ
and j₀<θ there exist j>max(i,j₀), a state v with u~v,
and a branch h'∈X_t such that N_(b,v)(h',j)≥η.
Thus arbitrarily large directional fans in arbitrarily
late intervals are available in a compatible state.
Otherwise t is BAD: there are η_t<κ infinite and j_t≥i
such that for every j>j_t, every v with u~v and every
h'∈X_t, N_(b,v)(h',j)<η_t.

The state v is allowed to CHANGE with the witness. Requiring
it to stabilize would introduce an unnecessary and potentially
false hypothesis.

## 3. If there are enough good opposite successors, we win

Suppose some branch h, interval I_i and category (b,u)
have at least τ good opposite successors. Their parent
nodes lie on the same chain. By classical Erdős–Rado
(2^θ)^+→(θ^+)²_θ and the chain-triangle law for F,
choose θ of their parents with F-zero on all pairs,
in strictly increasing coordinate order a_l (l<θ).
Use the corresponding good opposite successor cones t_l.
They are disjoint and lex-ordered with direction b:
increasing for b=0, decreasing for b=1.

For each l, by goodness choose a strictly later interval
I_(j_l), above all previously chosen inner intervals,
a state v_l with u~v_l, and a branch h_l through t_l
with at least (2^ν_l)^+ branching coordinates of category
(b,v_l) in I_(j_l). These cardinals are <κ. Apply the
same pair Erdős–Rado theorem on this chain, now with
parameter ν_l, and the F chain-triangle law, to select
ν_l of those inner split nodes pairwise F-zero.
Take their opposite successor cones, all contained in t_l.

Every inner cone has λ representatives in X; they are ordered
in the SAME lex direction b, both within and across groups.
Choose one representative per cone, group-by-group and
within each group by increasing inner coordinate, in the
external well-order by recursion (λ regular, κ choices).
The resulting H has size κ.

Its pair meets consist ONLY of selected outer parents and
selected inner parents, possibly omitting the last selected
inner node if its group has a last point. In fact each ν_l
is infinite as an initial ordinal and has no last point;
the same is true for θ. So every selected node is a genuine
pair meet by using a later cone in the same or a later group.
Q is meet-closed. All comparable pairs are F-zero:
- outer/outer by the outer Erdős–Rado thinning;
- inner/inner within one group by its inner thinning;
- inner/inner across groups are incomparable;
- any comparable outer/inner pair has states u,v_l with
  u~v_l, so is zero by the assumptions.

This establishes the theorem if the good-fan case occurs.
No perfect-tree closure or ability to choose a particular
full branch in advance is required.

## 4. The adaptive rich-label argument forces good fans

Assume for contradiction that the good-fan case never occurs.
For every branch and every interval the number of good
opposite successors is then at most

    σ=max(ρ,τ,ℵ₀)<κ,

because there are at most 2ρ categories and each has <τ.
Using ≤σ rather than a strict bound avoids a regularity issue.

Fix h∈X and a bit b. A bad b-choice of state u in I_i
means that at some branching node in I_i of state u, h
CHOOSES its b-child and that child is bad. Notice that
N_(b,u) counts OPPOSITE choices b; a bad b-choice is the
actual choice b. Both notions are needed.

**Adaptive claim.** There are an infinite cardinal η_b<κ
and a tail index i_b<θ such that for all i>i_b and ALL u∈C,

    N_(b,u)(h,i)≥η_b  ⇒  no bad b-choice of state u in I_i.

Suppose this fails. Then for every η<κ infinite and every
i₀<θ there is a later interval i and a possibly NEW state u
with N_(b,u)(h,i)≥η and a bad chosen b-child of state u.
Recursively select θ many strictly increasing i_α and
corresponding u_α,t_α on h. At stage α choose i_α above every
earlier bad-child cutoff j_(t_β), and the richness threshold
at least every earlier η_(t_β). Also choose the threshold
strictly larger than the total number of nodes of state
u_β on h for each earlier non-Free state u_β.
All of these latter cardinalities are <κ by Small.
These requirements can be bounded below κ at stage α<θ
because cf κ=θ; the earlier cutoffs are bounded in θ.

For β<α, h passes through t_β. If u_β~u_α, badness of t_β
would give N_(b,u_α)(h,i_α)<η_(t_β), contrary to richness.
Thus u_β is NOT ~-related to u_α. They cannot be equal:
if their common state is Free, it is ~-related to itself;
otherwise the chosen richness threshold exceeds the total
number of nodes of that state on h. Consequently the
u_α are distinct and c(u_β,u_α)>0 for every β<α.

This gives an all-positive θ-clique in the countable pair
table c. Since θ>2^ℵ₀, pair Erdős–Rado at (2^ℵ₀)^+ supplies
a positive monochromatic triangle, contradiction.
This proves the claim UNIFORMLY over all states for each
of the two bits. It is not a separate bound per state:
taking a supremum over ρ≥θ separate bounds would be invalid.

## 5. Compress the entire branch

For h choose an infinite REGULAR cardinal μ<κ strictly above
σ,ρ,θ,η₀,η₁; possible since κ is a limit cardinal.
Choose i* beyond the two tail bounds. Record the initial
binary prefix through the beginning of I_(i*).
For each subsequent interval record, for every u∈C,
which of its two categories (b,u) are rich, i.e. N≥μ.
Record also a single ordered word of selected decision bits.

At a splitting node of state u:
- BOTH POOR: record the chosen bit. There are <μ such
  branchings of this state in the interval, since each
  opposite category is poor.
- BOTH RICH: the chosen child must be good, by the adaptive
  claim. If exactly one child is good, force that bit;
  otherwise record the chosen bit. A recorded choice has
  a good opposite successor, so at most σ decisions of
  this kind in the entire interval (in particular <μ
  for each state).
- EXACTLY ONE rich category (b,u): if the b-child is bad,
  force choice 1-b, because choosing b is forbidden by the
  adaptive claim. Otherwise record the chosen bit. A choice
  of b contributes to the poor opposite category (1-b,u),
  so there are <μ such choices of this state. A choice of
  1-b has a good opposite successor, so there are at most
  σ. Thus <μ recorded decisions of this state.

At any nonsplitting node the only existing child is forced.
There are ρ<μ states; μ is regular, so the union of the
recorded decision sets over all states in an interval has
size <μ. Record the bits in increasing coordinate order,
NOT their coordinates or state identifiers. The rich-mode
table and that decision word have at most

    4^ρ · |2^{<μ}| ≤ 2^μ

possibilities per interval. All θ intervals together
have at most (2^μ)^θ=2^μ<κ possible codes.

For fixed μ,i*,initial prefix this coding is injective.
At the first difference of two branches with the same code,
the common prefix determines the tree node, its state,
the goodness of its children, the mode and whether a bit
must be consumed. Either the choice is forced identically,
or the same next bit is consumed. All earlier consumed bits
agree because their prefixes agree, also at limit stages.
A first difference is impossible. This is an injectivity
argument for realized branches, not a tree reconstruction
assuming closure at limits.

There are at most κ choices of μ,i*,initial prefix together:
the number of bounded binary prefixes is κ. Consequently
there are at most κ possible branches under the no-good-fan
hypothesis. But |X|=λ. Contradiction. The good-fan case in
§3 must occur. QED.

## 6. Application to the high-chromatic route and parallel work

The high-chromatic target from PR #9 has states given by the
cofinality blocks, cross-state graph c on θ, and arbitrary
internal shift graphs of chromatic numbers cofinal in κ.
For any injective assignment of the meet nodes into its
κ vertices the state fibers have size <κ and the graph
satisfies Cross and Small. Thus it CANNOT provide the desired
meet-node graph, regardless of how node identities are
injected into the target. The same is true of any stronger
internal graph satisfying the chain-triangle law. This is
new relative to the earlier level-only and <θ label no-gos.

A countable family of fixed-state pullbacks of palettes
ρ_n<κ is also eliminated. Their combined state space
has size <κ: cf κ>ω gives sup_n ρ_n<κ and strong limit
bounds the countable product. Combine the c_n by disjoint
first-positive tags; triangle safety is preserved, and
same-state edges vanish. The theorem yields a common
zero meet family. In particular any fixed block lift r₀
can be included as one factor. For a blow-up with internal graphs and a fixed block lift,
the naive refinement by coordinate block index is insufficient:
two different refined states can belong to the same original
Small state, where internal edges are uncontrolled. The
exception-cluster extension in §6A below supplies the necessary
additional argument and proves the simultaneous version.

This distinction matters: the theorem eliminates the
high-chromatic MEET-node application, not the earlier
upper-link construction d(x,y,z)=c(p(x,y),p(x,z)) with
arbitrary rank map p. It also does not cover a genuine
pair-dependent state of (s,t), or a fixed state palette
of size κ (the branch code count would fail). Such
pair-dependent continuation is exactly where to invest
constructive effort now.

## 6A. Stronger directed-table and exceptional-cluster version

The counting proof in fact has a more powerful formulation.
Let C be ANY state set of cardinality <κ. Let R⊆C×C be a
fixed DIRECTED compatibility relation; R(u,v) need not imply
R(v,u). Let C also carry a family of disjoint exceptional
clusters (subsets of C), and possibly states outside all
clusters. For each cluster D assume:

    |{s on h : ℓ(s)∈D}|<κ   for every realized branch h.

Assume the following two conditions for proper comparable s≺t:

(Z) If R(ℓ(s),ℓ(t)), then F(s,t)=0.
(P) If not R(ℓ(s),ℓ(t)), and their states do NOT belong to
    the same exceptional cluster, then F(s,t)>0.

Inside a cluster the actual graph may be arbitrary subject
to chain-triangle safety. One may simply set R false on
all pairs in a cluster, so (Z) makes no extra restriction
there. Outside clusters no global triangle law, symmetry,
diagonal condition, or color consistency is required of R.
Only the zero/nonzero support is fixed by the endpoint
states. The individual positive color of F may depend
on the ENTIRE pair of nodes.

**Stronger theorem.** Under these hypotheses, the same
hereditary zero-comb conclusion of §1 holds.

Proof: in §2 replace u~v by R(u,v). The good-fan construction
is unchanged: whenever an outer root and an inner root
are comparable, the former is strictly earlier in the
prefix order, so (Z) supplies the needed zero edge in
exactly that direction. Root and inner chain thinning use
only the actual F triangle law.

In the adaptive bad-choice recursion of §4, let s_β denote
the parent of t_β. In addition to exceeding earlier badness
thresholds, demand the new richness threshold exceed the
total number of nodes on h in EVERY earlier exceptional
cluster containing ℓ(s_β). There are <θ such bounds,
each <κ, so this is possible. The later parent s_α,
chosen from a rich category, cannot be in any of those
same clusters: the total number of nodes of that entire
cluster on h is smaller than its richness threshold.

Badness forces not R(ℓ(s_β),ℓ(s_α)) for β<α, just as before.
The selected parents s_β,s_α are proper comparable on h.
They do not belong to the same exceptional cluster.
Therefore (P) gives F(s_β,s_α)>0. We now have an all-positive
θ-clique in the ACTUAL graph along h, with its actual
countable colors. Pair Erdős–Rado contradicts chain safety.
No table triangle condition is needed. The rest of the
adaptive bound and decoder is exactly §§4–5. QED.

The original theorem has a weaker Cross hypothesis in one
respect: c-positive pairs need not actually be F-positive.
Its separate global c triangle law provides the contradiction
in that case. Thus the two formulations are complementary;
the new proof does not silently strengthen Cross.

**Application 1 (arbitrary support table).** If all cross-state
zero/nonzero decisions are determined by states (not necessarily
symmetrically in the prefix orientation), and each state with
uncontrolled internal edges is branchwise small, take those
states as singleton exceptional clusters. This eliminates
even cross-state tables with no global triangle-safe coloring,
as long as the actual F is chain-safe.

**Application 2 (full simultaneous high-chromatic block-sum
plus coordinate lift).** Let F₁ be the actual pullback of
the high-chromatic block-sum graph in PR #9, via any injection
of T into its κ vertices. Its original state a(s) is the
target block, each block containing <κ nodes in total.
Let F₂ be any fixed cofinality-block lift on meet nodes:
F₂(s,t) is a countable triangle-safe table of q(len s),
q(len t), with q:κ→θ the coordinate block index.
Combine F₁,F₂ into F by disjoint first-positive tags.
Its chain safety follows immediately from theirs.

Use the refined state ℓ(s)=(a(s),q(len s)), with at most
θ·θ=θ<κ states. Put all refined states with the same
original target block a into an exceptional cluster D_a.
Each D_a is small even globally by injectivity into that
original block. Across DISTINCT original blocks, the exact
positive support of F₁ is its original cross-block table,
and that of F₂ is its coordinate table. Therefore F is
zero iff both tables are zero. Define R by that conjunction
across distinct clusters, and false inside clusters.
Conditions (Z),(P) hold. The stronger theorem gives a
κ-sized monotone family with BOTH F₁ and F₂ zero on all
comparable meet pairs. Hence the high-chromatic meet-node
shortcut is eliminated even when combined with r₀,
regardless of injection and arbitrary full-sized image.

The same argument permits countably many such block-sum
pullbacks, even from different partitions of target
vertices: use the joint state vector (size <κ by cf κ>ω).
For two joint states, if some component shares an
uncontrolled Small block, the support of that component
may not be determined. Instead of disjoint clusters,
use a family of exceptional sets D_{n,a}, one for each
component n and its block a. Every realized branch has
<κ nodes in each such set. Each state belongs to at most
countably many exceptional sets. Set R false whenever
two states share ANY exceptional set; otherwise use the
conjunction of exact cross-table zeros (including any
Free-state factors). In the adaptive recursion, avoid
all exceptional sets containing any earlier chosen state,
by increasing the richness threshold above their node
counts. At each stage α<θ there are at most |α|·ω<θ
such sets, so cf κ=θ still permits this. The other proof
steps are identical. This yields a common zero meet
family for countably many such blowups and fixed lifts.

More generally disjointness of clusters was not required:
the proof works for an arbitrary family of exceptional
sets with <θ memberships per state and branchwise <κ
occupancy of each exceptional set. This is a genuine
strengthening of the scope, not a claim that every
chain-safe F admits such a representation.

## 7. Most valuable remaining construction gates

P0: build a chain-safe F(s,t) using the actual segment of
the branch between s and t, with no fixed <κ-state blowup
representation, and prove hitting of the separated residual
fans. Merely increasing the chromatic numbers of internal
state blocks cannot achieve it.

P1: the unrestricted upper-link high-chromatic target
remains logically independent. Seek target-specific edge
hitting rather than requiring full upper row rank.

P2: the exact arbitrary nonlocal real-valued pair-shadow
problem from HEREDITARY-BLOCK-LIFT-AND-SHADOWS.md is still open.
The present theorem does not eliminate arbitrary pair shadows.

This note closes a substantial restricted construction class
and identifies a sharp resource boundary of the proof
(ρ<κ). It does not show that a κ-state construction exists,
nor prove that this boundary is sharp for success, nor
resolve either direction of corrected 1218. No new Lean
declarations. Paper-level verification and independent
novelty audit outstanding. The original registration is unchanged.

References:
- Parallel <θ meet-label theorem:
  https://github.com/Svyable/erdos-1218-palomar/blob/359c9ab62231bc6a7eee7fdb73c8c9c38124f01c/research/MEET-PALETTE-THRESHOLD.md
- Fat-tree graph route:
  https://github.com/Svyable/erdos-1218-palomar/blob/f8eedff06d0498de52677ea71c98eef0f86b948a/research/FAT-TREE-MEET-NODE-ROUTE.md
- Prior hereditary block-lift:
  https://github.com/Svyable/erdos-1218-palomar/blob/460402d8e0065b3e006c29685bc521078023ac30/research/HEREDITARY-BLOCK-LIFT-AND-SHADOWS.md
- High-chromatic target:
  https://github.com/Svyable/erdos-1218-palomar/blob/d1d214046c0553a9c36d2ef5025fcdbe2f264382/research/HIGH-CHROMATIC-TARGET.md
- Classical pair Erdős–Rado: https://doi.org/10.1007/BF01886396 .
- Corrected 1218: https://github.com/google-deepmind/formal-conjectures/pull/8492 .

AI-assisted paper mathematics. No external proof code copied.
