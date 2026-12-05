# Separated-list transversal compactness: exact boundary of the two-ended method

2026-12-05. Paper research only; handoff for the independent Lean agent.
No resolution, priority claim, or change to the existing Palomar submission.

## 1. Notation and the exact question

Put μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺.
Let e:θ×θ→ω be symmetric, diagonal zero, with no positive
monochromatic triangle and no zero clique of size θ.
Call a set independent if all its distinct pairs have e-colour zero.

Fix increasing infinite capacities m_i<κ (i<θ) cofinal in κ.
A map q:[λ]^2→θ is column-small if
    |{x<z:q(x,z)=i}|≤m_i
for all z<λ and i<θ. Such maps exist by embedding each z in κ
and partitioning κ into blocks of the indicated sizes.

For x<y<z use the first positive value of the tests
    e(q(x,y),q(x,z)),  e(q(x,z),q(y,z))
with distinct side tags; if neither is positive assign zero.
This is a countable triple colouring d_q. Positive four-sets
are excluded by the triangle law in e (three faces sharing
the appropriate extremal pivot).

Source for the previous reductions:
https://github.com/Svyable/erdos-1218-palomar/blob/ab0d48699675413589c67dd2457d2b0d19f3525f/research/WHOLE-LIST-TRANSVERSALS.md
This note gives an exact reformulation and a new obstruction
to trying to settle the critical case by ordinary tree compactness.

## 2. The separated-list property

Call (F_i:i<θ) a separated independent list system if every F_i
is a nonempty bounded independent subset of θ and
    sup F_i < min F_j  (i<j).
Call it locally selectable if for each α<θ there is a selection
    f_α ∈ ∏_{i≤α} F_i
whose image is independent. No coherence among f_α is required.

Property SL(e): there is NO locally selectable separated
independent list system of length θ.

**Theorem (exact universal-matrix criterion).**
For fixed e and the capacities above, the following are equivalent:

(A) For every column-small q, d_q has no zero family of size κ.
(B) SL(e).

The theorem needs no WL or GCH hypothesis except those involved
in the existence of the given target e. It is an equivalence for
the universal quantifier over q, not for existence of one good q.

### (B) implies (A)

Suppose H⊆λ is a d_q-zero family with |H|=κ. For z∈H the set
of column labels q[H∩z,z] is independent by the lower test.
It has size <θ and hence is bounded in regular θ. By the
capacity bound, |H∩z|<κ. Thus H has exactly order type κ
and cofinality θ. Fix J⊆H increasing cofinal of type θ.

For x∈H write F(x)={q(x,z):z∈J, x<z}. It is nonempty
and independent by the upper test; it is bounded in θ.

For any b<θ the number of rows x∈H whose F(x) meets [0,b]
is bounded by θ·sum_{i≤b}m_i<κ, using column smallness.
Recursively select x_i∈H, i<θ, with F(x_i) lying entirely
above all previously selected lists (increase the previous
bound strictly; regularity of θ ensures it stays below θ).
The selected rows are distinct. Write F_i=F(x_i).

For any α<θ, choose z∈J above all x_i for i≤α, using
cf H=θ. Set f_α(i)=q(x_i,z). These are choices in F_i,
and their image is independent by lower zero. This is a
locally selectable separated system, contradicting SL(e).

### (A) implies (B)

Suppose (F_i:i<θ) is a locally selectable separated system.
Its minima are cofinal in θ. Put ν_i=m_(min F_i).
Then ν_i are infinite, <κ, and cofinal in κ. Partition the
initial ordinal κ into consecutive groups B_i of cardinality
ν_i, i<θ (the ordinal sum is κ: each proper partial sum has
cardinality <κ and the sums are cofinal). Take H=κ⊆λ.

For each j choose an independent selection f_j on all
F_i with i≤j. For x<z in H, x∈B_i, z∈B_j, define
    q(x,z)=f_j(i).
Here i≤j, including the within-block case. For fixed z
in B_j, distinct source blocks use distinct labels since
the lists are disjoint. A fibre of q(-,z) is contained
in one B_i and has size ≤ν_i≤m_(f_j(i)).
Hence these columns are small. All x<z with z<κ are
already assigned, so for z≥κ choose any column-small
assignment independently. This extends q to [λ]^2.

For fixed x∈B_i, all subsequent row values in H belong
to the independent list F_i. For fixed z∈B_j all earlier
column values in H belong to the independent image of f_j.
Both tests vanish on [H]^3. Thus (A) fails. QED.

This reverse construction is important: if a target fails
SL, the failure is not merely an abstract compactness problem.
It yields an explicit bad column-small matrix on λ. It does
NOT say every matrix for that target fails.

## 3. Synthesize with the robust whole-list target

Assume now the eventual hitting property EH:
    for each A∈[θ]^μ, all sufficiently large b<θ have
    some positive edge to A.
This is established by the original 1168 hitting construction
and by singleton instances of the proposed WL target.

Assume additionally WL from the previous note:
for every family of μ pairwise disjoint nonempty independent
sets with a uniform bound <μ on their cardinalities, all
sufficiently late b are positive to every point of at least
one member of the family.

If a locally selectable separated system existed, fewer
than θ of its lists could have size <μ. Otherwise regularity
of θ and cf μ=ω yield θ lists with a single uniform bound
ℵ_n. Take μ of those lists and apply WL, then take one later
list entirely above the resulting threshold. Local selection
on a prefix containing all these lists contradicts WL.
Thus a bad system may be thinned so every list has size μ.

**Important equivalence for this robust target.**
SL(e) reduces EXACTLY to excluding a separated sequence of
θ independent lists, each of cardinality μ, with independent
choices on every bounded prefix. One may discard the bounded
set of smaller lists. If the maximal-list property can be
proved, every column-small q yields the desired triple
relation. In particular no special q, PCF map, exact-rank
selector or coherence construction is then necessary.

The stronger all-μ-piece version of WL would suffice, but
it is not necessary: SL only asks for one failed bounded
prefix, not an eventual whole-list hit from every late vertex.
This is a meaningful weakening of the last research target.

## 4. Maximal entropy is forced by the ordinary hitting property

For a locally selectable separated system form the tree
    T_α = {f∈∏_{i<α}F_i : ran(f) is independent},  α<θ,
ordered by restriction. Every level is nonempty. A cofinal
branch would yield a θ-sized independent subset of θ,
contradiction. However this need NOT be a θ-Aronszajn tree
in the standard narrow-level sense.

**Proposition.** Assume EH. For every μ≤α<θ, every particular
f∈T_α has extensions only to a bounded set of levels <θ.
Indeed |α|=μ and the lists are disjoint, so |ran f|=μ.
EH gives a threshold t for this independent set. Any
sufficiently late list F_j lies above t; a chosen value in F_j
cannot be zero to all of ran f. Thus f cannot extend through j.

Since every level is nonempty and θ is regular, necessarily
    |T_α|≥θ  for every μ≤α<θ.
Otherwise the supremum of the <θ individual extension bounds
would contradict nonemptiness of all levels. Under 2^μ=θ,
each |T_α|≤μ^μ=θ, hence equality.

More strongly, let S_α⊆T_α be the restrictions of any chosen
family of witnesses f_j at cofinally many j≥α. Every f∈S_α
occurs only boundedly often, so |S_α|=θ as well.

This applies also directly to the q-matrix extracted in §2.
Choose any μ of the separated rows x_i, and take their joint
profile z↦(q(x_i,z)) on any cofinal subsequence of J after all
these pivots. Every profile occurs on a bounded set of columns:
otherwise its μ-sized set of distinct labels is independent,
and choosing a later row list above its EH threshold followed
by a column with the repeated profile gives a positive lower
test. Thus there are exactly θ profiles under 2^μ=θ.

Consequences:
- A proposed matrix that admits a μ-row separated system with
  fewer than θ joint profiles on a cofinal sequence defeats the
  putative zero family without exact label coherence.
- A profile determined by finitely many coordinates with each
  ≤μ possibilities has ≤μ possibilities, and is impossible.
- More generally any profile encoding with a uniformly bounded
  (<μ) alphabet and <μ coordinates has fewer than μ possibilities
  by the strong limit property of μ. It too is impossible.
- Merely bounding each individual list by μ does not suffice:
  the total product on μ rows has exactly θ possibilities.
  At α of size μ the arithmetic reaches its exact boundary.
- The tree property at θ only addresses trees with levels <θ.
  Here all critical levels have size θ, even after retaining
  restrictions of one witness per cofinal level. One cannot
  infer a cofinal branch by invoking the tree property.

The proposition uses only EH, not the stronger WL or a
special matrix construction. It provides an independent
formalization target for the other agent.

## 5. Why the bare negative pair relation is insufficient for SL

The following is a CONDITIONAL counterexample illustrating
the distinction between a negative target and a robust one.
Suppose there is a special θ-Aronszajn tree T: height θ,
nonempty levels of size ≤μ, with a specializing map s:T→μ
injective on chains. By Jensen's theorem, weak square
square*_μ is equivalent to this additional tree assumption.
Do not infer weak square from GCH.

Given any ordinary negative pair colouring e_0 on θ,
well-order T level-by-level (within levels use any well-order
of order type ≤μ). This order has type θ, since proper
initial segments have size ≤μ and the height is θ.
Identify T with θ in this order. Define e_T(u,v)=e_0(ht u,ht v)
for incomparable nodes at distinct levels, and zero otherwise.

A positive monochromatic triangle requires three distinct
heights and would give a positive triangle for e_0.
If an independent set had size θ, regularity gives θ nodes
with one fixed specializing label, hence pairwise incomparable.
Because levels have size ≤μ, these nodes occupy θ distinct
heights. Taking one at each height would produce an independent
θ-set for e_0. Impossible. Thus e_T is a genuine negative
pair target.

But the level sets (or separated subsets of levels after
thinning to a cofinal set of levels to guarantee strict
sup F_i<min F_j) are independent lists, and the predecessors
of any node at a later level give an independent selection
on any bounded prefix of levels. Hence e_T fails SL. The
reverse construction in §2 gives a bad column-small matrix.

This example requires the extra tree hypothesis. It shows
that one cannot replace the strengthened target by an
arbitrary witness to the 1168 negative relation. In fact
this tree-modified colouring fails EH: restrict T to nodes
with unboundedly high extensions, choose such a node at height
μ (existence follows by regularity and small levels), and
take its μ predecessors. All unboundedly high extensions
are zero to that entire predecessor set, violating EH.
It does not contradict §4 or disprove the robust WL route.

References for the tree assumption:
- Jensen, The fine structure of the constructible hierarchy
  (1972); see the discussion of weak square and special trees
  in Club stationary reflection and the special Aronszajn tree property,
  https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/club-stationary-reflection-and-the-special-aronszajn-tree-property/EFC83747E36349C9F23DE8BB817AF0CC
- Lambie-Hanson and Lücke, Aronszajn trees, square principles,
  and stationary reflection, https://arxiv.org/abs/1605.05489 .
The conditional construction above is a self-contained deduction,
not a claim that the cited papers establish SL or its negation.

## 6. Next attack: exact obligations and formalization

The other agent can formalize three standalone implications first:
(i) from a bad q extract separated locally selectable lists,
(ii) from a separated locally selectable system build a bad q,
(iii) EH forces θ many restrictions on every μ-sized prefix.

Use explicit capacity assumptions and an explicit ordinal sum
construction. The local two-ended colour tag theorem already
exists separately. No new Lean implementation in this branch.

For mathematical work, the best target is now either:
- construct an EH+WL negative e with no maximal-list locally
  selectable system (SL), without needing all-μ-piece eventual
  hitting; or
- choose q so its separated μ-row systems have joint complexity
  <θ on a suitable cofinal subsequence (a weaker property than
  finite or <μ choices in every selected row).

These are two distinct routes. Neither is proved by this note.
Any solution using square, tree compactness or PCF must discharge
the exact quantifiers; tree property alone does not bridge the
maximal-width restriction tree. No independence or priority claim.
1218 remains open.

Original statement:
https://www.erdosproblems.com/1218
https://github.com/google-deepmind/formal-conjectures/pull/8492
Classical negative pair input under 2^μ=μ⁺:
Erdős–Hajnal–Rado 1965, https://doi.org/10.1007/BF01886396 ;
existing implementation https://github.com/Svyable/erdos-1168 .
