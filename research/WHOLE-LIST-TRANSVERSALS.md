# Whole-list free transversals: attack the critical block-choice case

2026-12-05. AI-assisted mathematical paper draft for the other agent to formalize.
No new Lean files; no solution or priority claim. Do not change the submitted
main, Challenge, Solution, comparator, or registry metadata.

## 0. Context and source boundary

Write μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺. Assume GCH,
or the explicitly needed 2^μ=θ for the construction on θ.
The earlier two-ended block-choice argument is in
https://github.com/Svyable/erdos-1218-palomar/blob/966a8741535afd4a4378b193c454b0ade0bfe066/research/BLOCK-CHOICE-COMPACTNESS.md
and TwoEnded.lean on the same research branch.

The ordinary 1168 construction uses small back-neighbourhoods,
free transversals and enumeration of μ-sized requirements. I inspected
the existing proof at the live 1168 main (19215ff4855a5f19d3471f49394da6b198b1f026):
https://github.com/Svyable/erdos-1168/blob/19215ff4855a5f19d3471f49394da6b198b1f026/Erdos1218/EHR1168.lean
especially exists_free_transversal, mk_Req_le, Due and the bucket recursion.
The argument credits Ian Qvist's earlier development and EHR65.
No third-party proof code is copied here. The generalization below is a
paper deduction, not an independently refereed novelty claim.

References:
- Erdős–Hajnal–Rado (1965), Corollary 7,
  https://doi.org/10.1007/BF01886396
- Garti–Hayut–Shelah, On a problem of Erdős and Hajnal,
  https://arxiv.org/abs/2502.16625, for the related stick route.
- Corrected 1218: https://www.erdosproblems.com/1218 and
  https://github.com/google-deepmind/formal-conjectures/pull/8492.
We do not use the superseded same-first-target formulation.

## 1. Generalized whole-piece free-transversal lemma

Let ν be infinite, V a set, b:V→P(V) with |b(v)|≤ν for every v.
A set A is b-free if distinct x,y∈A satisfy y∉b(x).
Let I have |I|≤ν. For each i∈I let ℱ_i be a family of >ν⁺
pairwise disjoint, nonempty b-free sets of size ≤ν.
Then there is a b-free T⊆V of size ≤ν containing a whole member
of every ℱ_i.

Proof (adapt the existing free-transversal proof, but use pieces instead
of points).

For α<ν⁺⁺, recursively select A_(α,i)∈ℱ_i for each i such that
A_(α,i) is disjoint from all points previously used at strictly earlier
stages and from their b-neighbourhoods. Put P_α=⋃_{i∈I} A_(α,i).
Before α, the union of earlier P_β and their b-neighbourhoods has size
≤ν⁺: each stage contributes at most ν points plus ν neighbours per point,
and |α|≤ν⁺. A pairwise disjoint family of >ν⁺ candidate pieces cannot
all meet that forbidden set. Thus choices exist. Within a single stage
different requirements may select overlapping pieces; this is harmless.

Distinct stages have disjoint P_α. For β<α, declare a conflict if
some point of P_β belongs to b(v) for v∈P_α. There are at most ν such
earlier conflicting stages for each α, since P_α has size ≤ν, its
combined back-neighbourhood has size ≤ν, and the earlier supports are
disjoint. Greedily colour stages with ν⁺ colours, avoiding earlier
conflicts. A colour class has cardinality ν⁺⁺ (regularity of ν⁺⁺).
Choose different stages of that class for each i∈I, and take the union
of the corresponding A_(α_i,i). Each piece is internally free, and
between pieces there are no edges in either direction: earlier-to-later
by freshness, later-to-earlier by the stage colour. The union has size
≤ν and contains an entire chosen piece of every requirement. QED.

Empty I is trivial. All selected pieces are nonempty so intersection
counting is meaningful. No assumption that candidate families of
different requirements are disjoint is needed.

Suggested Lean interface:
  exists_free_whole_transversal
  (hν : ℵ₀ ≤ ν)
  (back : V → Set V) (hback : ∀ v, #(back v) ≤ ν)
  (hI : #I ≤ ν) (F : I → Set (Set V))
  (hlarge : ∀ i, ν⁺ < #(F i))
  (hpieces : ∀ i A, A ∈ F i →
    A.Nonempty ∧ #A ≤ ν ∧
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ back x)
  (hdisjoint : ∀ i A B, A ∈ F i → B ∈ F i → A ≠ B → Disjoint A B)
  : ∃ T : Set V, #T ≤ ν ∧
      (∀ i, ∃ A ∈ F i, A ⊆ T) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ back x

This is pseudocode, not a compiled theorem. Reuse Stage and the
existing cardinal-union and greedy-stage-colouring infrastructure.
Prove piece disjointness and stage conflict bounds before adapting
the recursion. Do not import a historical third-party source.

## 2. A robust version of the 1168 negative pair target

**Proposition (paper proof).** If 2^μ=θ, there is a symmetric
e:θ×θ→ω, diagonal zero, with no positive monochromatic triangle,
such that:

(WL) For every family ℱ of μ pairwise disjoint nonempty e-zero cliques
of a uniform size ≤ℵ_n (some n<ω), all sufficiently large b<θ
are positively joined to every point of some A∈ℱ. The positive colours
of edges from b to A may differ.

Singleton requirements imply that e is a negative witness for
θ↛(θ,(3)_ω)^2 and, more precisely, for every μ-sized S⊆θ,
all sufficiently large b have some positive edge to S.

### Enumeration

There are at most θ^μ=(2^μ)^μ=θ families of μ pairwise disjoint
nonempty subsets of θ with each member size ≤μ. Restrict the list to
families with a uniform bound ℵ_n for some n<ω.
Enumerate all such requirements by distinct ordinals below θ.
Every requirement is supported on a set of size μ, hence bounded in θ.
At b call it due if both its index and every support point are below b.
There are at most μ due requirements.

For each b, inject the due requirements into μ, and let D_n(b) consist
of those whose slot is below ℵ_n. These buckets increase and exhaust
the due requirements, with |D_n(b)|≤ℵ_n.

### Recursion

Recursively choose R_n(b)⊆b of size ≤ℵ_n. Raw back-neighbourhoods
for colour n+1 below b are R_n(x), x<b. At step (b,n), among D_n(b)
retain a requirement if its family contains μ members which have
size ≤ℵ_n and are internally free with respect to x↦R_n(x).
Use those eligible members as the disjoint candidate family.
The lemma in §1 with ν=ℵ_n applies: μ>ν⁺. It yields R_n(b) containing
one full candidate piece for each retained requirement and free
with respect to the raw back-neighbourhoods. If none are eligible
take the empty set. All choices take place below b.

For a<b put e(a,b)=n+1 for the least n with a∈R_n(b), and zero
if none exists. Extend symmetrically, with e(a,a)=0.

Positive triangle avoidance: a<b<c all of colour n+1 would imply
a,b∈R_n(c) and a∈R_n(b), contrary to the free choice of R_n(c).

### Proof of (WL)

Let ℱ be a family as in (WL) in the final colouring. All its members
are internally free for every raw R_n: any raw edge would imply a
positive final edge, whether or not its colour is n+1. Choose b
above the support and enumeration index of ℱ. For all sufficiently
large n (depending on this b), ℱ belongs to D_n(b) and its member
size bound is ≤ℵ_n. It is therefore eligible for that bucket, and
R_n(b) contains an entire A∈ℱ. Every point of A has a positive
final edge to b. This proves (WL), including the eventual quantifier.

This strengthening requires no new cardinal arithmetic beyond the
original local power equality. It is *not* proved in Lean at present.
An unrestricted claim for pieces of size μ is not justified:
the whole-piece lemma needs a uniform small bound ≤ν, while
the candidate family size must exceed ν⁺.

## 3. Application to the two-ended block-index matrix

Fix increasing infinite μ_i<κ for i<θ, cofinal in κ.
Let q(x,z)∈θ for x<z<λ be column-small:
  |{x<z:q(x,z)=i}|≤μ_i.
Use the robust e from §2 in the two-ended rule:
  U(x,y,z)=e(q(x,y),q(x,z)),
  L(x,y,z)=e(q(x,z),q(y,z)).
Assign the first positive value with a distinct end tag, or zero.
The existing triangle argument excludes a positive homogeneous
four-set. Assume H is a zero family of size κ for this combined rule.

Every predecessor section H∩z, z∈H, has size <κ:
its occupied index set is e-zero, hence has size <θ and is bounded
in θ. The column capacities over bounded indices sum to <κ.
Consequently H has order type the initial ordinal κ, with cf H=θ.
Fix any increasing cofinal J⊆H of order type θ. For x∈H set
  F_x={q(x,z):z∈J, x<z}.
Each F_x is nonempty and e-zero by the upper test, hence bounded in θ.

**Small-list exclusion.** For every such J, fewer than κ rows x∈H
have |F_x|<μ. Thus κ many rows have |F_x|=μ.

Proof. For i<θ, the rows meeting the initial index segment [0,i]
have cardinality bounded by
  |J|·sum_{j≤i} μ_j < κ.
Indeed each such row is in the bounded-index fibre of some z∈J,
and the sum over ≤|i|+1<θ capacities is <κ by cf κ=θ.
If κ many rows have |F_x|<μ, recursively choose θ of those rows
with F_x wholly above the union of all earlier lists. At each step
the earlier lists have a common ordinal bound <θ by regularity,
and fewer than κ rows meet that bound. This gives θ nonempty
pairwise disjoint, successively ordered e-zero lists of size <μ.
By regularity of θ and μ= sup_n ℵ_n, pass to a subfamily of size θ
whose lists have one uniform size bound ℵ_n.

Take the first μ lists as ℱ, and let t<θ be a threshold for (WL).
Choose another list F_y in the ordered subfamily entirely above t.
The μ+1 corresponding pivots in H are bounded in H because cf H=θ.
Choose a single z∈J above all these pivots. Its values on the
earlier pivots select one point from each A∈ℱ. The value b=q(y,z)
belongs to F_y and is above t. By (WL), b is positive to *all*
points of some A∈ℱ, including the point selected in column z.
This is a positive lower test, contradiction. QED.

This strengthens the finite-choice compactness obstruction to all
lists of cardinality strictly below μ. No compactness theorem is
needed for this stronger proof. The strengthened target e must be
used: the original arbitrary negative colouring need not satisfy WL.

In particular the statement to try next is not eventual stabilization.
It is enough to arrange a common θ-cofinal J on which κ rows
have fewer than μ block choices. Even ℵ_n choices per row are
allowed, with n depending on the row. Alternatively hit the
remaining maximal-size lists directly.

## 4. New information about the μ-sized critical case

The ordinary 1168 hitting construction (already implied by singleton WL)
has a second useful consequence:

(MH) For every A⊆θ of size μ, all sufficiently large b<θ satisfy
  |{a∈A:e(a,b)≠0}|=μ.

Partition A into μ disjoint sets of size μ. For each piece the
ordinary hitting property supplies a threshold. Their supremum is
<θ since μ<cf θ. Beyond that common threshold b has a positive
neighbour in every piece. Thus there are μ distinct positive
neighbours in A. No stronger triangle-free claim is involved.

Apply this to any critical row x with |F_x|=μ. Let t_x be the
threshold in MH for F_x. For y≠x and b∈F_y above t_x define the
joint range
  R_(x,y,b) =
    {q(x,z): z∈J, x<z, y<z, q(y,z)=b}.
Lower zero implies R_(x,y,b)⊆F_x∩N₀(b).
Consequently |F_x\R_(x,y,b)|=μ.

In particular no such b can have joint range missing fewer than μ
of the labels of F_x. An exact product rectangle of joint row
choices is also impossible. The capacity estimate in §3 ensures
fewer than κ rows have lists meeting [0,t_x], so there are κ
candidate y with F_y above t_x whenever H is zero and |H|=κ.

This gives a precise alternate positive-edge criterion that works
even when row lists have size μ: force one b sufficiently high
whose conditional range covers all but <μ of a critical row list.
No proof that such a pair exists for a column-small q is given.

Warning: MH does not say every μ-sized subset of F_x is hit by
every b beyond t_x. Thresholds depend on the subset, and there
can be θ such subsets. Do not infer a uniformly positive edge
to arbitrary μ-sized conditional ranges.

## 5. Formalization and research handoff

1. Generalize the existing free-transversal lemma from single
   points to whole disjoint pieces. Test singleton specialization.
2. Build WL with bounded raw back-neighbourhoods and explicit
   eligible-bucket predicates. Keep diagonal zero and least-colour
   triangle avoidance separate. Prove enumeration cardinal bound.
3. Prove the bounded-index row capacity bound and the disjoint-list
   extraction. Derive small-list exclusion with WL as a hypothesis
   first; then specialize to the constructed target.
4. Derive MH using only eventual hitting of μ-sized sets; derive
   the joint-range complement lemma from MH and lower zero.
5. Research the remaining case |F_x|=μ: a column-small q forcing
   a common cofinal J with κ small lists, or a large joint rectangle
   in two critical rows, would finish this two-ended construction.
   A full-piece lemma for μ-sized pieces is not available by the
   stage argument: it would exhaust the μ-sized candidate family.
   A countable fusion, PCF or alternate construction would have to
   genuinely address that obstruction. Do not claim GCH gives it.

These are bounded, precise paper results. The first three are
independent of the current Lean CI errors in the ramification branch.
No verified final resolution, registry submission, or external
priority assertion. The other agent owns Lean implementation;
this branch intentionally contains research notes only.
