# Critical-profile exclusion and a sharp injective countermodel

2026-12-06. Research mathematics only, for the independent Lean agent.
No new Lean code, no priority or resolution claim.

Notation: μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺.
Assume 2^μ=θ and, where stated, μ is strong limit. The robust pair
target from VARIABLE-WIDTH-STATIONARY-RECURRENCE.md has (VW):
for every family of μ disjoint nonempty independent lists with
arbitrarily large n at which >ℵ_(n+1) lists have size ≤ℵ_n,
every sufficiently late b is positive to every member of μ of those
lists. This is a paper construction based on whole-piece transversals,
not a verified imported theorem.

We use a column-small matrix q with cumulative capacities m_i<κ
increasing, infinite, ≥θ, cofinal in κ. The two separately tagged
tests are e(q(x,y),q(x,z)) and e(q(x,z),q(y,z)) for x<y<z.
An independent set in e is a zero clique. The target e is symmetric,
diagonal zero, no positive monochromatic triangle and no θ-sized
zero clique. Corrected 1218 asks λ↛(κ,4,4,...)³ under GCH.

## 1. A smaller and more directly testable constructive target

Let H be a hypothetical κ-sized two-ended zero family. The lower
test and capacity show type(H)=κ, cf H=θ, and H has no last point.
Fix any increasing cofinal sequence J⊆H of type θ.

Extract θ rows x_i with successively separated full row ranges
F_i={q(x_i,z):z∈J, x_i<z}. Each is nonempty, independent and
bounded in θ by the upper test. Extraction uses the estimate
|{x∈H : some q(x,z)≤b for z∈J above x}|≤θ·m_b<κ,
and regularity of θ. The pivots need not be in the same order as
their separated lists; lower zero is symmetric in the two earlier
pivots and works in either order.

**Critical-profile exclusion.** Let I be ANY μ indices among these
separated rows. For each i∈I choose nonempty A_i⊆F_i. If the family
(A_i:i∈I) is wide in the sense of VW, then every sufficiently late
z∈J satisfies

    |{i∈I:q(x_i,z)∉A_i}|=μ.                   (1)

Proof. VW gives a threshold t<θ for the disjoint independent
pieces A_i. Since |I|=μ<θ, choose an additional row y whose full
list lies entirely above t (and which is distinct from all x_i).
The μ+1 pivots are bounded in H since cf H=θ. For every z∈J
above all of them, b=q(y,z)>t. VW gives μ distinct indices i
such that all points of A_i are positive to b. Lower zero implies
q(x_i,z)∉A_i for each such i. QED.

In particular, A_i may have any common size bound ν<μ, not just
finite size. No need to control κ rows or θ separated rows:
one set of μ separated rows plus one extra pivot suffices.
This is a convenient strengthening/reformulation of the depth
criterion in the parent note, not an assertion that it always
holds for a particular matrix.

### Profile-template version

Let P be any nonempty set of <μ functions I→θ. Then every
sufficiently late z∈J satisfies

    |{i∈I:q(x_i,z)∉{p(i):p∈P}}|=μ.

For the proof put A_i=F_i∩{p(i):p∈P} and add one element of
F_i when necessary to make it nonempty. Sizes are uniformly
<μ. Apply (1). In particular P may be <μ earlier observed
column profiles. A fixed family of fewer than μ templates
cannot even approximate the columns coordinatewise modulo
<μ exceptions. The templates need not themselves be coherent
or arise from the matrix.

One may simultaneously impose ≤μ fixed wide truncation tests:
take the supremum of their ≤μ many pivot bounds in H, still
below sup H because cf H=θ. This gives a useful matrix-specific
test much weaker than full row rank, eventual stability of κ
rows, or finite list ranges on κ rows.

A possible completion of 1218 is therefore to construct a q
and show that for every potential zero H, some μ separated
rows admit cofinally many columns approximated by <μ fixed
templates modulo <μ exceptions. Equation (1) would contradict
that. The actual construction has not been established.
The next two sections show why cardinal arithmetic, injectivity,
and mere negative-pair compatibility are insufficient.

## 2. A strong anti-compression system of injective columns

**Theorem.** Under 2^μ=θ, for any infinite μ and θ=μ⁺, there
exist injections f_j:j+1→μ (j<θ) with the property:

For every I⊆θ of cardinality μ and every family
(A_i:i∈I) of subsets of μ of cardinality <μ, all sufficiently
large j<θ satisfy I⊆j+1 and

    |{i∈I:f_j(i)∉A_i}|=μ.                    (AC)

No uniform upper bound on the sizes of A_i is needed, and no
assumption on cf μ is needed for this construction.

Proof. There are at most θ tasks (I,(A_i)): the support choices
number at most θ^μ=(2^μ)^μ=θ and all list assignments are bounded
in number by (2^μ)^μ=θ. Enumerate tasks injectively in θ.
At column j, a task is due if its index is ≤j and I⊆j+1.
There are at most μ due tasks, each with a μ-sized domain.

For each due task t choose W_t⊆I_t of size μ, with all the W_t
pairwise disjoint. To see this, well-order the product of the
due task set with μ in order type ≤μ, and at each stage choose
a fresh point from that task's I. Fewer than μ points have been
used at any proper stage; hence a choice exists even when μ is
singular. The selected points for each task number μ.
(If there are no tasks, skip this step.)

Well-order j+1 in order type ≤μ. Recursively choose f_j(i) in
μ, avoiding all previously chosen values and, if i∈W_t, the
forbidden set A_(t,i). There is at most one such t, and the
union of the previously chosen values and this forbidden set
has cardinality <μ. The resulting f_j is injective and meets
every due task on its μ designated witnesses.

Since I is bounded in θ and every task has an index below θ,
each task is due at all sufficiently large j. QED.

This is stronger than the tight depth-function example in the
parent note: it permits any small forbidden set at each coordinate,
uses θ rows and increasing column domains, and preserves exact
injectivity of each column. It does not solve a graph compatibility
condition by itself.

### Stationary version

Fix ANY increasing cofinal sequence j_α (α<θ) in θ and ANY
stationary S⊆θ of column indices α. For a row i, let

    L_i(S)={a<μ : {α∈S:i≤j_α, f_(j_α)(i)=a}
                  is stationary in θ}.

Every row has a nonempty L_i(S), because the tail of S is
partitioned into μ<θ cells. Moreover fewer than μ rows have
|L_i(S)|<μ.

For if there were μ such rows, take them as I and their L_i(S)
as the A_i in (AC). For each row there is a club avoiding
all its nonstationary cells in S, by θ-completeness of NS.
Intersect these μ clubs and a sufficiently late tail.
At any α in the resulting club∩S, all chosen values on I
are in their A_i, contradicting (AC). Hence all but <μ rows
have μ stationary labels, on EVERY stationary restriction
of EVERY cofinal column sequence.

Thus strong stationary splitting and maximal recurring
label ranges are arithmetically possible even in injective
column systems. General arguments that try to force μ-row
compression from GCH plus column injectivity alone cannot
work. The graph e must do additional work.

## 3. An unconditional-in-the-pair-input counterexample to bare SL

The earlier special-Aronszajn-tree construction required an
extra tree hypothesis. There is a much simpler construction
that requires only an ordinary negative pair witness e_0 on θ.
In particular this applies under 2^μ=θ at the 1168 parameters,
using the classical negative pair input. No square or tree
hypothesis is needed. The example deliberately FAILS EH
and is not a counterexample to the robust VW construction.

Order V=θ×μ row-by-row (lexicographically). Its order type is θ,
since μ·θ=θ. Identify V with θ in that order. Define

    e((i,a),(j,b)) =
        e_0(i,j)   if a=b,
        0          otherwise.

Take e_0 symmetric and diagonal zero. Then e has the same
properties. Any positive monochromatic triangle has all three
slot labels equal, so gives a positive monochromatic triangle
in e_0. If an e-zero set has cardinality θ, pigeonhole over
the μ slots gives a θ-sized subset with a fixed slot, whose
row projection is an e_0-zero clique of size θ. Impossible.

Each entire row F_i={i}×μ is independent. To ensure strict
separation rather than adjoining endpoints, use rows
t_i=2·i for i<θ, with G_i=F_(t_i). At successor steps there
is an unused row between consecutive G_i; at limits the
strict inequality between earlier suprema and later minima
also holds.

For each j<θ choose f_(t_j) from §2 and define a prefix
selection
    a_i(j)=(t_i,f_(t_j)(t_i)) ∈ G_i       (i≤j).
All chosen slots are distinct, so the selection is e-zero.
Thus the separated list principle SL(e) fails. This is an
explicit negative pair target with locally selectable
separated μ-sized lists and no global selection.

In contrast to the previous conditional special-tree example,
this construction uses no additional set-theoretic hypothesis
beyond e_0 for the bare SL failure. For bare SL failure alone
even the strong property AC is unnecessary: arbitrary
injections f_j suffice. AC strengthens the countermodel
with a stringent anti-compression behavior.

### A bad matrix with maximal stationary recurrence

Choose capacities as in §1, and consecutive blocks B_i
partitioning κ with |B_i|=ν_i=m_(min G_i). These cardinalities
are cofinal in κ; every proper partial ordinal sum is <κ,
and the total ordinal sum is κ. Define on H=κ,

    q(x,z)=a_i(j)  for x∈B_i, z∈B_j, x<z.

Here identify the tuple labels with their ordinals in θ as
above. The column ranks lie in disjoint G_i for distinct
source blocks; the cumulative capacity holds because each
source block contributing a rank ≤b has ν_i≤m_b, and there
are ≤θ such blocks. Upper zero follows from independence
of G_i. Lower zero follows from distinct slots of the
prefix selections (equal source groups use the same label,
whose diagonal colour is zero). Extend columns above κ by
any column-small assignments, independently. This is an
actual bad column-small matrix at λ for the negative target e.

Take any cofinal sequence J⊆H of type θ. Its block indices
are cofinal in θ; they may repeat within a block. Apply AC
to any μ distinct source groups and to arbitrary small
slot lists for those groups. Since the witness columns
f_(t_j) have indices cofinal in θ, every sufficiently late
column z∈J escapes those lists on μ groups. Therefore
no small fixed profile-template family controls a cofinal
subsequence on μ distinct source groups.

The proof of stationary recurrence transfers without requiring
the block index function to be injective: each J-column
above all the selected pivots is in some late block j,
and AC holds in every sufficiently late block. If μ groups
had small stationary label lists on J, intersect μ clubs
and contradict AC. Thus fewer than μ groups have fewer than
μ stationary labels. Their union has cardinality <κ because
there are <θ of them and each block has size <κ. All other
groups have μ stationary labels, so κ many rows have exactly
μ stationary labels on every common cofinal J. The same
argument applies after restricting to any stationary subset
of the index ordinal of J.

This realizes the qualitative maximal-stationary-recurrence
obstruction and strong anti-compression on a genuine negative
pair target and bad matrix. It does NOT realize the robust
EH/VW compatibility: those are essential differences, not
consequences of the bare negative pair relation.

Indeed take a single row F_i and omit one slot a. The remaining
set has size μ, and every vertex with slot a in any later row
has zero edge to every member of that set. Hence EH fails
on an unbounded set of later vertices. More generally every
later vertex has at most one positive edge into F_i, whereas
EH implies eventually μ positive neighbours in every μ-set
(by partitioning it into μ disjoint μ-sets). So the equality-slot
countermodel cannot satisfy even the ordinary eventual hitting
property, much less VW. This pinpoints a real extra constraint
for the constructive route.

## 4. A limited but useful obstruction to sparse whole-piece scheduling

One tempting route to hitting entire μ-sized lists is to serve only
countably many full-piece requirements at each vertex b, on the hope
that some separated list system will eventually contain a directly
scheduled piece at one of its later vertices. This cannot be
guaranteed by the sparse schedule alone.

**Lemma.** Suppose for every b<θ a schedule S_b consists of fewer
than μ nonempty subsets of b. There is a set X⊆θ of size θ such
that for b∈X no member of S_b is a subset of X.

Proof. Since μ=ℵ_ω and θ is regular, thin the domain to a θ-sized
Y on which the schedule sizes have a common bound ν=ℵ_n<μ.
Choose one representative r(b,A)∈A for every A∈S_b, b∈Y.
Recursively color vertices of Y with ν⁺ colours, avoiding the
colours of the ≤ν earlier representative vertices that lie in Y.
Every step has an available colour. By ν⁺<θ and regularity of θ
one colour class X has size θ. For b∈X each scheduled A has
a representative either outside Y or of different colour; hence
A is not contained in X. QED.

For an admissible pair target on θ under GCH, every θ-sized set
contains a μ-sized independent set by the three-way splitting
theorem in NONTRANSITIVITY-MATCHINGS.md. Recursing θ times
inside X above previous suprema thus gives θ successively
separated independent μ-lists contained in X. For every b in
any of these lists, no entire listed set can be exactly one of
the directly scheduled pieces at b.

This is ONLY a barrier to a proof by sparse direct scheduling:
it does not say a scheduled piece cannot contain such a list
as a proper subset, nor that the union of scheduled pieces
cannot cover a list, nor that the resulting family is locally
selectable. It does not rule out eventual whole-list hitting
in the final graph. It explains why replacing μ simultaneous
requirements by a countable direct schedule needs a genuinely
new coverage argument.

## 5. Prioritize the actual remaining hypotheses

- The strengthened target VW rules out coordinatewise template
  compression failure in the sense of (1) on any μ separated
  rows of a zero family. To solve 1218 through this matrix route,
  show a particular q forces that compression on such rows.
  It is now enough to handle μ pivots plus one later-list pivot,
  rather than κ rows.
- The explicit AC+slot countermodel demonstrates that generic
  injection, cardinal arithmetic, and even bare negative target
  compatibility do not force it. A useful proof must exploit
  EH/VW or a feature of the specific matrix not shared by AC.
- A proof of maximal-list SL for a robust EH/VW target would
  still settle the universal-matrix route outright. Sparse direct
  scheduling alone cannot provide the missing whole-list hitting.
- Strong-colouring results at successors of singulars, such as
  Eisworth's Pr1 theorem, quantify over successor-sized families
  of disjoint sets of size less than the predecessor cofinality.
  They do not directly imply the needed μ-list (or bounded
  κ-sized H) statement. No new matching theorem from the
  literature was found in this limited search.

Lean handoff: formalize (1) with VW and the separated-row
extraction explicit; prove fresh distinct representatives for
≤μ families of μ-sets and the greedy injection with forbidden
sets; derive AC from the enumeration; prove the slot-product
negative-pair lemma and the bounded-prefix witness independently
of AC. Stationary recurrence and the sparse schedule lemma are
separate corollaries. The proof notes suffice without adding
new Lean files or modifying the other agent's branches.

Sources:
- corrected statement, https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- Erdős–Hajnal–Rado (1965), https://doi.org/10.1007/BF01886396.
- Eisworth, A coloring theorem for successors of singular cardinals,
  https://arxiv.org/abs/1001.0194.
- parent note:
  https://github.com/Svyable/erdos-1218-palomar/blob/df57746e1237d504577318a9e47b8e11886cbf8a/research/VARIABLE-WIDTH-STATIONARY-RECURRENCE.md
- nontransitivity and induced matching proof:
  https://github.com/Svyable/erdos-1218-palomar/blob/c4fbe2b3b341e67c1b8b14f867d84bc429e68fd9/research/NONTRANSITIVITY-MATCHINGS.md

These are AI-assisted paper deductions, awaiting independent review
and kernel formalization. The corrected 1218 remains open.
