# Cut dichotomy and closed subadditive countermodels

2026-12-06. Paper-level research handoff; no Lean edits. No resolution or priority
claim. This develops the escaping-family case of SUBADDITIVE-ESCAPE.md
(pinned parent 1476a29c92d05bba42eb6cd42cb873caa6bce0c9).

Notation: μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺.
More generally κ singular, θ=cf κ uncountable, m_i (i<θ) increasing
infinite capacities ≥θ, <κ and cofinal in κ. Let q:[λ]^2→θ,
D_i(z)={x<z:q(x,z)≤i}, |D_i(z)|≤m_i.
Let l be a symmetric countable pair target on θ, diagonal zero,
no θ-sized zero clique. For the full triple application it must also
have no positive monochromatic triangle; the cut dichotomy alone
does not require that. Lower zero on H means
    l(q(x,z),q(y,z))=0   whenever x<y<z in H.
Use both subadditive inequalities S1, S2 as in the previous note.
They give the exact transport law:
    q(y,z)<q(x,z) ⇒ q(x,y)=q(x,z).

## 1. A cut dichotomy, independent of the size of H

**Theorem.** Let H be lower-zero for q and δ<λ any nonzero
accumulation point of H (i.e. sup(H∩δ)=δ). Exactly one holds:
(a) There is j<θ with H∩δ⊆D_j(δ).
(b) For every i<θ, H∩D_i(δ) is bounded in δ.

In case (b), cf δ=θ. No bound on |H∩δ| is needed for the
dichotomy, and no GCH, closedness, or upper test is used.

Proof. Suppose (b) fails, so J=H∩D_i(δ) is cofinal in δ for
some i. Write X={x∈H∩δ:q(x,δ)>i}. For x<y in X take z∈J
above y. Transport twice gives q(x,z)=q(x,δ) and
q(y,z)=q(y,δ). Therefore the external label image
R={q(x,δ):x∈X} is l-zero. Equal labels are harmless because
the diagonal is zero. If R were unbounded in θ it would
have size θ, contrary to the target. Hence R is bounded,
and the remaining ranks are ≤i. Taking a bound for both
proves (a). Alternatives are disjoint by cofinality of H∩δ.

If cf δ<θ, a cofinal sequence in H∩δ of length <θ has
bounded rank image by regularity of θ. Thus (b) fails.
If cf δ>θ, the θ bounded sets in (b) would have bounded
union in δ, yet their union is H∩δ, impossible. Hence
(b) implies cf δ=θ. QED.

### Consequences

- For a full κ-sized zero family H, earlier lower-column
  bounds imply type(H)=κ. In particular δ*=sup H<λ,
  cf δ*=θ and H has no largest point. At δ* alternative
  (a) is impossible by column capacities, so (b) holds.
  This recovers the previous external-column escape lemma.
- Every internal accumulation cut of H of cofinality
  different from θ has **all**, not merely cofinally many,
  preceding H-ranks in a single bounded-rank section.
- At any δ∈H∩acc(H), alternative (a) holds by lower zero
  directly, even if cf δ=θ. Thus all escaping cuts lie
  outside H.
- Any arbitrary family (even of cardinality far below κ)
  containing a cut with unbounded rank image but a cofinal
  bounded-rank subsequence cannot be lower-zero. This is
  a local sufficient test for a positive triple.
- With cumulative capacities, (a) additionally entails
  |H∩δ|≤m_j for some j<θ.

Suggested Lean interface (schematic):
  lower_zero_cut_dichotomy
    (q : V → V → I) (l : I → I → ℕ) (δ : V) (H : Set V)
    (hcof : IsCofinal (H ∩ Iio δ) in Iio δ)
    (hS1 ...) (hS2 ...) (hLower ...)
    (hTarget : every l-zero set in I is bounded) :
    (∃ j, ∀ x∈H, x<δ → q x δ≤j) ∨
    (∀ i, {x∈H | x<δ ∧ q x δ≤i} is bounded below δ)
The first implication is local order theory and does not need
the ordinal cofinality calculation. Prove the latter separately.
No compiled code is being supplied here.

## 2. Closedness and divergence: a sharper restriction on stationary candidates

Say q is closed if D_i(z) is closed in the ordinal z for each i,z.
For an accumulation ordinal δ define
    ∂(q) = {δ : ∀ z<λ ∀ i<θ, sup(D_i(z)∩δ)<δ}.
This is the established divergence notion of Lambie-Hanson–Rinot,
Knaster and Friends III, Definition 3.21. Their Lemma 3.22 identifies
it for weak second-kind subadditivity by just considering z=δ.
For exact S2 the identification is immediate: if z>δ and
D_i(z)∩δ is cofinal, S2 puts it in D_max(i,q(δ,z))(δ).
For z<δ it is bounded automatically.

**Stationarity consequence.** Suppose q is closed and two-sided,
H is lower-zero, and δ∈acc(H) has cf δ=θ. If H∩δ is stationary
in δ and the rank image q[H∩δ,δ] is unbounded in θ, then
δ∈∂(q).

Proof. The cut dichotomy gives bounded H∩D_i(δ) for every i.
If any D_i(δ) were cofinal in δ, closedness would make it a club.
Stationarity of H∩δ would then give unbounded intersection, a
contradiction. (Stationarity in δ is the ordinary club-meeting
property; at cf δ=θ>ω, every final segment of a club is club.)
Thus all D_i(δ) are bounded, and the divergence characterization
above applies.

In particular for a full-sized zero H with δ*=sup H, either
H is nonstationary in δ* or δ*∈∂(q). At a nondivergent δ*
with a closed q, every κ-sized H stationary in δ* is defeated
by the lower rule alone. This is a real reduction for stationary
test families, not a solution of the partition relation: the
latter quantifies over arbitrary κ-sized sets, not stationary ones.

A stationary divergence set is connected to nonreflection in
Lambie-Hanson–Rinot (Lemma 3.31). Do not conflate the earlier
relative escape condition along H with the global ∂(q) condition
or infer absence of the latter from GCH.

## 3. Closedness does not repair a failed universal SL target

The preceding stationarity consequence motivates trying a closed
two-sided matrix. We now show that **closedness itself does not
change the universal-matrix separated-list criterion**.

**Proposition (paper).** Let u,l be as in the mixed separated-list
criterion (both symmetric diagonal-zero negative pair targets).
Assume SL(u,l) fails, and assume the class of globally closed,
column-small two-sided subadditive matrices on λ with cumulative
capacities m_i is nonempty. Then there is a matrix in that same
class for which the two-ended triple colouring has a κ-sized
zero family. The same proof preserves closedness plus S1 alone
if that is the starting class.

This is a conditional preservation theorem. It neither claims
the closed two-sided class is nonempty under GCH nor refutes
existence of some particularly successful matrix in that class.

### A. Choose separated lists and diagonally minimal columns

From failure of SL(u,l), take successively separated nonempty
bounded u-zero lists F_i, i<θ, with l-zero selections f_j on
every prefix through j. As in the previous note, thin by choosing
indices t_i and witness columns s_i≥t_i recursively:
t_i>sup_{h<i}s_h when i>0, and s_i realizes the least element
of {f_s(t_i):t_i≤s<θ}. Put G_i=F_(t_i), a_i(j)=f_(s_j)(t_i)
for i≤j. Then:
  a_i(j)∈G_i;
  {a_i(j):i≤j} is l-zero;
  a_i(i)≤a_i(j) for all j≥i.
The same choice works if only S1 is needed (diagonal minimality
is then optional). Separation gives sup G_i < min G_j for i<j,
and the minimum labels are cofinal in θ.

### B. Build closed blocks with boundary points

Let ν_i=m_(min G_i). The ν_i are infinite, increasing and cofinal
in κ. Define δ_0=0, δ_(i+1)=δ_i+(ν_i+1) using ordinal addition,
and δ_i=sup_{h<i}δ_h at nonzero limits. Then δ_θ=κ:
every partial sum for i<θ has cardinality <κ, so is an ordinal
<κ, and the sums have cofinally large cardinalities.

Let B_i=[δ_i,δ_(i+1)), an interval of order type ν_i+1 and
cardinality ν_i. Unlike the previous construction, each block
has a final point, so its right boundary is a successor ordinal.

At every nonzero limit i<θ, designate the first point δ_i
as a marker, not part of the proposed zero family. Define
    b_i = sup_{h<i} sup G_h <θ.
For every j≥i,
    sup_{h<i} a_h(j) = b_i.
Indeed each a_h(j)≤sup G_h, and every sup G_h is strictly
below a_k(j) for h<k<i; taking suprema gives equality.

Also b_i≤min G_i, by separation. Define H to be all points
of κ except the designated markers. |H|=κ; every block loses
at most one point. The set {δ_i : 0<i<θ, i limit} is club in
κ (θ uncountable regular), so H is nonstationary in κ.
This explains why the stationary restriction in §2 is not
enough.

### C. Local matrix, including the markers

For x<z<κ let i,j denote their respective block indices, i≤j.
Define
    q_H(x,z) = b_i     if x=δ_i is a designated marker,
                a_i(j) otherwise.

For x,z∈H, the earlier row is always assigned from G_i.
Therefore all upper tests on H vanish by u-independence of G_i.
In a column z∈H all labels are drawn from the l-independent
selection a_i(j), i≤j, so all lower tests vanish.

Verify the cumulative capacity for EVERY z<κ, including markers:
each ordinary group with q_H(x,z)≤b has a_i(j)≤b, hence
ν_i=m_(min G_i)≤m_b. There are ≤θ groups, each contributing
≤m_b vertices. The markers contribute at most θ≤m_b further
points. Thus |D_b(z)|≤m_b.

Verify S1 and S2. For x<y<z:
- If x is a marker its rank to every later point is constant,
  so both inequalities are automatic.
- Otherwise, if x and y lie in distinct blocks i<j,
  q_H(x,y),q_H(x,z)≤sup G_i. The rank q_H(y,z) is either
  in G_j or is b_j≥sup G_i, hence dominates both.
- If x,y lie in the same block i and x is ordinary, y cannot
  be its first point/marker. Thus q_H(x,z)=q_H(y,z).
  S1 holds and S2 follows from a_i(i)≤a_i(k), where z∈B_k.
These cases include z a marker, and all three within one block.

Verify closedness. Fix z<κ in block j and b<θ. For this
column the ranks are nondecreasing in x: group separation
orders the ordinary labels and each marker value lies between
all earlier group ranks and the ordinary rank in its own group.
Let η<z be a nonzero limit point of D_b(z). If η lies strictly
inside a block i, the earlier blocks are bounded by δ_i, so
cofinally many predecessors within B_i have rank a_i(j)≤b.
The ordinary point η has the same rank and belongs to D_b(z).
If η=δ_i, then i must be a nonzero limit (successor block
boundaries are successor ordinals). By monotonicity and
cofinality of the low-rank predecessors, all points below
η have rank ≤b. Consequently
    q_H(η,z)=b_i=sup_{h<i}a_h(j)≤b.
Thus η belongs to D_b(z) in all cases. This proves closedness
in the ordinal z. No continuity of e, u or l is assumed.

### D. Closed global extension

Define r(x) for x∈B_i by
    r(x)=b_i if x is a designated marker,
         sup G_i otherwise.
Then r is nondecreasing, its cumulative low sections are
closed in κ by exactly the argument above, and they are
bounded in κ because the sup G_i are cofinal in θ.
Also |{x<κ:r(x)≤b}|≤m_b (ordinary groups use ν_i≤m_b,
markers contribute ≤θ). For x<y<κ we have q_H(x,y)≤r(y),
including marker endpoints by separation and the definition
of b_i.

Take the assumed globally closed column-small S1/S2 matrix c.
Keep it for pairs with both endpoints ≥κ, keep q_H below κ,
and for x<κ≤z set
    q(x,z)=max(r(x),t(z)),
    t(κ)=0, t(z)=c(κ,z) for z>κ.
S1, S2 and capacities are preserved by the same mixed-triple
calculation as in SUBADDITIVE-ESCAPE.md:
- x<y<κ≤z: q(x,z)≤q(y,z) and q(x,y)≤q(y,z).
- x<κ≤y<z: apply the corresponding inequality for t
  inherited from c (with the trivial y=κ case), then
  take max with r(x).
- unmixed triples use their local matrices.
For z≥κ the two cumulative low sections have size ≤m_b
each, so their union does too.

For closedness at an external column z≥κ: the part below κ
is either empty or {x<κ:r(x)≤b}, closed and bounded in κ.
The part at or above κ is D_b^c(z)∩[κ,z), closed in z.
The first part, being closed and bounded below κ, is closed
also in z; the union of these two closed sets is closed.
For z<κ use C. Thus q is globally closed. H remains zero
for both original tests. QED.

In fact κ∈∂(q) in this extension, since D_b(κ) is bounded
and S2 gives the divergence identification. Every external
column has bounded low-rank intersection with H (indeed
with all of κ). It is a genuine escaping countermodel,
not a bounded-coherence example in disguise.

## 4. What this does and does not say

The exact universal equivalence is now preserved under the
additional global closedness axioms, whenever the matrix
class being quantified over is nonempty. Thus the following
programs cannot independently remove the maximal-list gap:
- require first-kind subadditivity;
- require both kinds;
- also require closedness of the low-rank sections.

A particular canonical matrix may nevertheless work: the
countermodel replaces its initial segment with a specially
engineered one. To prove success for a specific construction,
one must use features not invariant under this replacement.

The divergence theorem restricts the stationary case, but
our zero-family countermodel is explicitly nonstationary.
Therefore a club or stationary-reflection argument for all
zero families needs a new combinatorial step that forces
stationarity or detects nonstationary families directly.

The next concrete target: find an additional property of q
that prevents independent row/column lists on the large
gaps between an arbitrary club in δ=sup H. This is distinct
from asking for a bounded-rank cofinal set in every H
(which the previous note proved impossible). It must be
localized to zero families or exploit a non-subadditive
construction. Alternatively, strengthen the small-cardinal
pair target to SL and then no special matrix is needed.

## 5. Handoff and sources

Prove the transport/cut dichotomy first with abstract bounded
zero ranges; prove cf δ=θ and stationarity as separate
corollaries. For closed countermodels, formalize the ordinal
block intervals of length ν_i+1 and the marker-sup identity.
Then the local q_H definition, capacity, S1/S2 and closedness
are modular lemmas. The max-extension proof can reuse the
previous subadditive extension, adding only closedness.

Sources:
- Lambie-Hanson and Rinot, Knaster and Friends III:
  Subadditive colorings, JSL 88 (2023), Definition 3.21,
  Lemmas 3.22, 3.26 and 3.31; closed/subadditive principles
  and their hypotheses are discussed in §4.
  https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C
- Prior proof note:
  https://github.com/Svyable/erdos-1218-palomar/blob/1476a29c92d05bba42eb6cd42cb873caa6bce0c9/research/SUBADDITIVE-ESCAPE.md
- Corrected problem https://www.erdosproblems.com/1218 and
  https://github.com/google-deepmind/formal-conjectures/pull/8492.

The cut application and closed block countermodel are
AI-assisted paper deductions, not claims of literature
priority. They have not been independently refereed or
formalized. No solution to 1218 is claimed.
