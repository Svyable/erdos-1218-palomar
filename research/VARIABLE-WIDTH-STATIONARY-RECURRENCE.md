# Variable-width whole-list hitting and stationary recurrence

2026-12-06. Paper research handoff for the independent Lean agent.
No new Lean files, no claim of priority or resolution. The original
submitted main, Challenge, Solution, comparator and metadata are unchanged.

Notation: μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺.
Assume 2^μ=θ for the pair-target construction (in particular GCH).
Let capacities m_i<κ for i<θ be increasing infinite cardinals,
≥θ and cofinal in κ. Let q:[λ]^2→θ be column-small in the
cumulative sense:
    |{x<z:q(x,z)≤i}| ≤ m_i.
Let e be symmetric with diagonal zero, no positive monochromatic
triangle, and no θ-sized zero clique. Use its separately tagged
upper and lower triple tests as in the earlier notes.

Parent:
https://github.com/Svyable/erdos-1218-palomar/blob/a76a000d33924e685f7739dace945c45bcdf703e/research/CLOSED-CUT-DICHOTOMY.md
Whole-piece lemma:
https://github.com/Svyable/erdos-1218-palomar/blob/ab0d48699675413589c67dd2457d2b0d19f3525f/research/WHOLE-LIST-TRANSVERSALS.md

## 1. Enlarge the class of admissible whole-list requirements

For a family F of μ disjoint nonempty sets of size ≤μ, put
    s_F(n)=|{A∈F:|A|≤ℵ_n}|.
Call F wide if for arbitrarily large n<ω,
    s_F(n)>ℵ_(n+1).
The old whole-list hypothesis (uniform member size <μ) implies
wide, but the converse fails. For example one can take ℵ_(n+2)
members of size ℵ_n at each n, obtaining a wide family with
no uniform member bound. A family may include members of size μ;
these members do not contribute to s_F(n).

**Theorem (variable-width whole-list hitting).**
Under 2^μ=θ there is a negative pair colouring e as above such that
for every wide F of μ pairwise disjoint nonempty e-zero cliques,
each of size ≤μ, all sufficiently large b<θ satisfy
    |{A∈F : ∀ a∈A, e(a,b)>0}|=μ.       (VW)

No assertion that the hit member has size μ is made. In particular
this theorem does not handle a family all of whose members have
size μ. Its application to such lists will use truncations.

### Construction

Enumerate all families of μ disjoint nonempty subsets of θ of size
≤μ, as in the original note. The support of each has size μ and
is bounded in θ, and θ^μ=θ. At ordinal b, the due requirements are
those whose enumeration index and support lie below b. There are
at most μ due requirements. Inject them into μ and use the
increasing buckets D_n(b) of size ≤ℵ_n, exhausting the due list.

For each n use raw back-neighbourhoods R_n(x), x<b, of size ≤ℵ_n.
A due requirement in D_n(b) is eligible when it has >ℵ_(n+1)
candidate members, each of size ≤ℵ_n and internally free for
the raw back-neighbourhoods of colour n+1.

Apply the whole-piece free-transversal lemma with ν=ℵ_n:
there are ≤ν requirements, each supplies >ν⁺ pairwise disjoint
nonempty b-free pieces of size ≤ν, and the back sets have size ≤ν.
The resulting R_n(b)⊆b contains one whole eligible piece for
every eligible requirement, has size ≤ν, and is free for
the same raw back relation. This is exactly the earlier lemma;
only the eligibility predicate has changed. Set e(x,b) to
the least n+1 with x∈R_n(b), or zero. Extend symmetrically
with diagonal zero. Raw freedom excludes each positive
monochromatic triangle.

For a final wide family of e-zero cliques, every member is
internally free in every raw colour: a raw edge would imply a
positive final edge. For b beyond the support and enumeration
index of F, F belongs to every sufficiently high D_n(b).
Choose one of its arbitrarily high wide scales n. It is eligible
and therefore R_n(b) contains an entire member of F. This proves
eventual whole-list hitting for every wide F.

### Upgrade from one hit to μ hits

Every wide F can be divided (or partially divided, ignoring the
unused remainder) into μ pairwise disjoint wide subfamilies.

Choose strictly increasing n_k<ω with s_F(n_k)>ℵ_(n_k+1).
At stage k, the family of members of size ≤ℵ_(n_k) has at least
ℵ_(n_k+2) elements. Previously allocated members number
<ℵ_(n_k+2). Choose ℵ_(n_k+2) fresh members, and partition them
into ℵ_(n_k) groups of size ℵ_(n_k+2) each, indexed by
ξ<ℵ_(n_k). This uses the equality
ℵ_(n_k)·ℵ_(n_k+2)=ℵ_(n_k+2).
For ξ<μ take the union of its groups from all stages at which
ξ<ℵ_(n_k). Each such subfamily is wide (every sufficiently late
stage contributes >ℵ_(n_k+1) small members) and has cardinality μ.
The subfamilies are pairwise disjoint.

Each subfamily has an eventual hitting threshold. There are μ
thresholds, so their supremum is <θ. Every b above that bound hits
at least one distinct member per subfamily, hence μ members in all.
This proves (VW).

Singleton requirements are wide, so the construction has the
ordinary eventual hitting property EH:
    for A∈[θ]^μ, every sufficiently large b is positive to
    at least one a∈A.
It is therefore a negative pair witness. The original WL is also
retained, with the strengthened conclusion of μ hits.

### Why the strict successor-width threshold is natural

The abstract whole-piece free-transversal lemma cannot in general
replace >ν⁺ by ≥ν⁺, even with singleton pieces and triangle-free
back-edge graph. Take two disjoint sets of size ν⁺, order their
union in type ν⁺, and use the complete bipartite graph between them,
orienting edges towards earlier vertices. Every back set has size
≤ν since every proper initial segment of ν⁺ has size ≤ν.
The two requirements offer their respective singleton families of
size ν⁺. No free set meets both. This is a counterexample to that
general lemma at the equality threshold, not a proof that a more
special pair-target construction cannot improve it.

## 2. Attack μ-sized lists by depth profiles rather than exact labels

Let (F_i:i<θ) be a separated locally selectable system for e:
each F_i is a nonempty bounded e-zero clique, with
sup F_i<min F_j for i<j; every bounded prefix admits an independent
selection. By the earlier WL theorem, if such a system exists it
can be thinned so every list has size μ.

Fix any index set I⊆θ of size μ (necessarily bounded) and for
each i∈I choose nested nonempty truncations
    A_i(n)⊆F_i, |A_i(n)|≤ℵ_n, ⋃_(n<ω)A_i(n)=F_i.
For a depth bound h:I→ω define the μ disjoint candidate pieces
    A_i(h(i)).
Say h has slack if
    |{i∈I:h(i)≤n}|>ℵ_(n+1)
for arbitrarily large n. Such a bound includes every constant
bound and every bound that is uniformly finite on μ coordinates,
but it also includes some unbounded size distributions.

If h has slack, the truncated family is wide. By VW there is
t_h<θ such that every b>t_h is positive to all members of
A_i(h(i)) for μ distinct i∈I. Thus if f is an independent selection
from (F_i:i∈I) compatible with b (all e(f(i),b)=0), then
    |{i∈I:f(i)∉A_i(h(i))}|=μ.          (D)

In particular f cannot be dominated by h even modulo a set of
<μ coordinates, using the depth d_f(i)=min{n:f(i)∈A_i(n)}.

This applies to selections on later prefixes: choose j above all
I and so late that min F_j>t_h. Every independent selection on
a prefix through j has a selected b∈F_j, hence satisfies (D).
It also applies to matrix profiles: take μ separated rows from a
hypothetical zero H, use their bounded independent upper lists,
and a later separated row whose list lies above the threshold.
Every sufficiently late common column yields b from that later row.

**New sufficient matrix-specific criterion.**
For every hypothetical zero H, find μ separated rows I, a common
cofinal sequence of columns J, truncations of their independent
row lists as above, and a fixed slack depth bound h such that
cofinally many columns select values inside A_i(h(i)) for all
but <μ of the rows i∈I. The criterion contradicts (D). It does not
ask for <μ total range on κ rows, or <θ exact joint profiles.
One may have μ labels in every row and θ distinct joint profiles.

No construction of such a matrix has been established.

### Tight depth distributions are a real arithmetic obstruction

The negation of slack is precisely the eventual inequality
    |{i:h(i)≤n}|≤ℵ_(n+1) for all sufficiently large n.
It is not impossible to realize this pattern on μ coordinates:
partition μ into chunks of sizes ℵ_n and give chunk n depth n.

Stronger, under 2^μ=θ there exists a sequence (d_b:b<θ) of
functions μ→ω such that:
(i) |{i:d_b(i)≤n}|≤ℵ_n for every n,b;
(ii) for every fixed I⊆μ of size μ and every h:I→ω,
all sufficiently late b satisfy
    |{i∈I:d_b(i)>h(i)}|=μ.

Proof. Enumerate the pairs (I,h) in length θ (there are at most
2^μ·ω^μ=θ). Fix d_* with (i) from the chunk partition. At stage b,
there are at most μ tasks (I,h) with index ≤b. For each task choose
μ fresh distinct points of its I, with no points reused across
tasks. This is done by well-ordering the ≤μ×μ choices in type
≤μ; before each choice fewer than μ points have been used.
At each chosen point i raise d_*(i) to at least h(i)+1 for that task.
At other points leave d_* unchanged. No depth is infinite.
Raising depths preserves (i), and each due task has μ witnesses.
This proves (ii).

So even the stronger avoidance of every fixed depth bound is
consistent with elementary cardinal arithmetic at the exact GCH
threshold. This example is just a family of functions, not a
locally selectable system or a counterexample q. It identifies the
missing use of graph compatibility or the actual matrix structure.
One must not claim a contradiction merely from (D) and cf μ=ω.

## 3. Stationary recurrence in escaping families

Let H be a κ-sized zero family for both tests of the robust e.
The lower test and column capacities give type(H)=κ, no last point,
and cofinality θ, as in the earlier notes. Fix ANY increasing cofinal
J={z_α:α<θ}⊆H of order type θ. For each x∈H define the stationary
row list
    S_x = {a<θ : {α<θ:x<z_α and q(x,z_α)=a} is stationary in θ}.

Here stationary means club-meeting in the index ordinal θ, not
stationarity of H in its ambient supremum. The latter may fail,
which is exactly the nonstationary escaping case.

Each full row range F_x is e-zero by the upper test, hence has
size <θ and is bounded. Consequently S_x is nonempty:
otherwise fewer than θ nonstationary fibres would cover a tail
of θ, contradicting θ-completeness of the nonstationary ideal.
More precisely there is a club C_x⊆θ such that for every α∈C_x
with x<z_α, the label belongs to S_x. Intersect the clubs avoiding
the nonstationary fibres. Each S_x is independent and bounded.

**Theorem (maximal stationary recurrence).**
For every such J, fewer than κ rows x∈H have |S_x|<μ.
Consequently κ many rows have exactly μ distinct stationary
label fibres, on every cofinal sequence of order type θ.

Proof. For any i<θ, fewer than κ rows meet [0,i] in their stationary
list: each such row occurs in some cumulative low section of a
column in J, so the number is at most θ·m_i<κ.

If κ rows have |S_x|<μ, recursively extract θ of these rows with
successively separated stationary lists (using the same capacity
argument as before). By regularity of θ=μ⁺, retain θ lists with a
uniform bound ℵ_n on their sizes. For any bounded prefix of the
selected pivots, there are fewer than θ clubs C_x to intersect,
and the pivots are bounded in H since cf H=θ. Choose α in their
common club above all pivots. The column z_α supplies an independent
selection from the stationary lists, using lower zero. Thus these
lists form a locally selectable separated system. The original WL
(or VW) excludes it. QED.

The same proof applies to cofinally recurring labels by replacing
clubs with tails. The stationary version is stronger. It says that
transient values, and even values that recur unboundedly but only on
nonstationary index sets, cannot account for the maximal-list
obstruction.

This supplies a second, genuinely weaker matrix target: on every
potential zero H, exhibit a cofinal sequence J of type θ on which
κ rows have fewer than μ stationary labels. Finite ranges, bounded
oscillation, or sufficiently tame stationary recurrence would
suffice; no such construction is claimed here.

## 4. Exact stationary partition representation and the distributivity barrier

The preceding argument extracts θ separated rows x_i with independent
stationary lists S_i, each of size μ after discarding the exceptional
rows. For a∈S_i put
    B_(i,a)={α:x_i<z_α and q(x_i,z_α)=a}.

For each i these are disjoint stationary sets, and their union contains
a club modulo a bounded initial segment. They form a maximal antichain
in the Boolean algebra of subsets of θ modulo the nonstationary ideal
(NS_θ): any stationary set has stationary intersection with some
B_(i,a), since there are μ<θ pieces and the remainder is nonstationary.
If i≠j and e(a,b)>0 then B_(i,a)∩B_(j,b) is empty: a common column
would give a positive lower triple. In particular the intersections
are nonstationary.

Conversely, given separated independent lists F_i and families of
stationary sets B_(i,a) for a∈F_i forming disjoint partitions modulo
NS_θ, with complement nonstationary and positive edges implying
nonstationary intersections, a locally selectable separated system
follows. For each bounded prefix, the total number of pieces and of
forbidden intersections is ≤μ (each list and the prefix have size
≤μ). Intersect clubs avoiding all forbidden intersections, all
within-row overlaps, and all uncovered complements. At a point of
that common club, select the unique label of each row. No positive
edge occurs. This also holds when some rows use only a sublist.

Conversely any locally selectable separated system is represented
this way: choose independent prefix selections f_j, j<θ, assign
B_(i,a)={j≥i:f_j(i)=a}, and discard its nonstationary cells. Each
remaining sublist is nonempty, and the disjoint cells cover modulo NS.
Positive edges between distinct lists have disjoint cells. Thus
the existence of a bad separated-list system is equivalent to this
stationary-antichain representation (allowing replacement of each
list by its nonempty stationary sublist). Under WL the critical
sublist sizes are μ after thinning.

**Joint recurrence obstruction from EH.**
Take ANY μ distinct indices I among these separated rows.
For every choice a_i∈S_i, the intersection of B_(i,a_i) over i∈I
is bounded in θ. If it were cofinal, the μ distinct chosen labels
would be independent. EH gives a threshold for their set. Take a
later separated row whose entire list is above that threshold,
and a column in the cofinal intersection beyond all these pivots.
That column gives a label simultaneously zero to the μ chosen labels,
contrary to EH. The same argument works for abstract stationary
representations with intersections nonstationary instead of empty:
if the intersection is stationary, choose a point also avoiding
the ≤μ forbidden intersections with the later row. For that
abstract version conclude nonstationary, not necessarily bounded.

In particular no stationary set simultaneously refines the antichains
of μ separated rows modulo NS_θ. If one existed, subtract the union
of its μ nonstationary exceptions to obtain a stationary actual
intersection, contradicting the previous paragraph.

Thus a matrix proof can target the existence of such a local
stationary common refinement. It must use more than indiscriminate
distributivity of the whole quotient algebra. In fact the unrestricted
distributivity at μ fails under 2^μ=θ: choose an injection
b↦r_b from θ into 2^μ; each of the μ coordinates gives a binary
partition of θ. Discard its nonstationary pieces. There is no
simultaneous stationary refinement of all μ partitions, since
θ-completeness of NS would turn it into a stationary set of points
with identical binary codes, impossible by injectivity.
This is just an arithmetic counterexample to blanket distributivity;
it does not produce the required labelled antichains compatible
with e, nor disprove the matrix-specific condition.

## 5. Integration with the closed-cut attack

The cut theorem restricts escaping cuts to cofinality θ, and for
stationary H at its supremum forces a divergence point of a closed
two-sided matrix. Closed subadditivity alone does not exclude a
nonstationary zero family. Section 3 above changes the domain of
stationarity: it operates on the index θ of any cofinal sequence
inside even a nonstationary H. It rules out a much wider class of
row behaviours than finite-range compactness, without presuming
that H itself meets any ambient club.

The variable-width theorem handles many unequal-size truncations
of the critical μ-sized lists. The depth and stationary recurrence
conditions give two distinct specific tests for candidate matrices.
Neither is automatic from closedness, subadditivity or GCH.
The previously constructed block countermodel remains conditional
on failure of SL; the stronger target may rule out some such
countermodels but it has not been proved to satisfy SL.

## 6. Formalization handoff (math only)

1. Reuse the earlier whole-piece lemma, changing eligibility from
   μ small candidate pieces to >ℵ_(n+1). Show wide requirements
   become eligible for arbitrarily large n once due.
2. Prove wide-family splitting using fresh members on an unbounded
   subsequence of scales; then take the supremum of μ thresholds.
3. Derive depth exclusion with VW as an explicit hypothesis first.
   Separately construct tight escaping functions to mark the
   limitation of cardinal arithmetic alone.
4. For stationary recurrence, prove the club selection lemma for
   <θ nonstationary fibres, the capacity bound, and separated
   extraction. The local-selection transport is unchanged.
5. If useful, formalize the antichain representation at the level
   of sets and club intersections before introducing any Boolean
   algebra or forcing machinery. The latter is not needed for the
   proof. Distinguish bounded intersection in a real q-matrix from
   nonstationary intersection in the abstract representation.
6. Main open targets: solve SL for maximal μ-sized independent
   lists, or construct q with the depth or stationary recurrence
   criterion on all potential zero families. Neither has been
   discharged. Do not represent this as a complete proof of 1218.

References and source boundary:
- Original corrected problem and current formulation:
  https://www.erdosproblems.com/1218
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- EHR65, Partition relations for cardinal numbers,
  https://doi.org/10.1007/BF01886396.
- Existing 1168 development, https://github.com/Svyable/erdos-1168 .
  The new proof uses the abstract whole-piece lemma from our
  previous research note; no external proof code is copied.
- Lambie-Hanson–Rinot, Knaster and Friends III: Subadditive colorings,
  for the distinction between matrix closure and divergence:
  https://arxiv.org/abs/2106.10730.
- Eisworth, Getting more colors II, and Garti–Shelah, A polarized
  partition relation and failure of GCH: related successor-singular
  colouring and polarized machinery, not proofs of VW or SL.
  https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/getting-more-colors-ii/0BBD470F1D1B23FBBD936A8A5B58B544
  https://doi.org/10.4064/fm-155-2-153-160

The above are self-contained AI-assisted paper deductions; independent
review, priority search and kernel verification remain outstanding.
The corrected problem remains open. No submission changes.
