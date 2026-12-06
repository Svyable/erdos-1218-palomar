# Subadditive matrices, external-column escape, and the genuine remaining gap

2026-12-05. Research notes only, for the separate Lean agent.
No new Lean code; no resolution or novelty claim. The original submitted
main, Challenge, Solution, comparator and metadata are unchanged.

## 1. Setting and synthesis

Let μ=ℵ_ω, θ=μ⁺=cf κ, κ=ℵ_(ω_(ω+1)), λ=κ⁺. Let u,l be symmetric
countable pair colourings on θ, diagonal zero, each with no positive
monochromatic triangle and no zero clique of size θ. Use the upper
and lower tests on increasing triples:
    U(x,y,z)=u(q(x,y),q(x,z)),
    L(x,y,z)=l(q(x,z),q(y,z)).
Keep distinct positive tags. A zero family H of size κ is independent
in every upper row and every lower column. Positive four avoidance
is already handled by the extremal-pivot proof.

Choose increasing infinite capacities m_i<κ, i<θ, cofinal in κ, with
m_i≥θ. We use the stronger cumulative column bound
    |D_i(z)|≤m_i, D_i(z)={x<z:q(x,z)≤i}.
For monotone capacities ≥θ this is equivalent to the single-fibre
bound used previously, since a sum of at most θ cardinals ≤m_i
is ≤m_i.

Read the exact mixed separated-list criterion SL(u,l) in
NONTRANSITIVITY-MATCHINGS.md, §4 and SEPARATED-LIST-COMPACTNESS.md,
§2, on this branch. SL says there is no sequence of nonempty
successively separated bounded u-zero lists F_i (i<θ) admitting an
l-zero transversal of every bounded initial segment.

Important simplification: allowing distinct u and l is a design
convenience, not strictly more expressive for the existence of a
universal-matrix target. Define e to be the first positive tagged
colour of u,l, or zero if both are zero. Then e is again diagonal-zero,
symmetric, countable and positive-triangle-free, because a positive
monochromatic triangle would already exist in one tagged input.
If SL(u,l) holds, SL(e,e) holds: any e-zero list is u-zero and
any e-zero transversal is l-zero. Conversely take u=l=e.
So asymmetric targets may help construct a witness, but are not a
new existence principle beyond SL. The same applies to countably
many tagged upper/lower tests by merging all target colourings.

## 2. Two-sided subadditivity gives an exact high-rank transport law

The standard first and second subadditive inequalities are:
    (S1) q(x,z)≤max(q(x,y),q(y,z)),
    (S2) q(x,y)≤max(q(x,z),q(y,z))   (x<y<z).

If q satisfies both, then
    q(y,z)<q(x,z)  ⇒  q(x,y)=q(x,z).
Proof: S1 forces q(x,y)≥q(x,z), and S2 gives the reverse.
Equivalently, the two earlier-vertex ranks q(x,y),q(x,z) agree
whenever either exceeds q(y,z). This is the usual high-rank
agreement implicit in ℓ∞-coherence; see Lambie-Hanson–Rinot,
Knaster and Friends III, Lemma 3.26(2):
https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C

The following application uses the lower test alone.

**External-column escape lemma (paper).** Suppose q is two-sided
subadditive and column-small. Let H⊆λ, |H|=κ, have every lower test
zero on increasing triples. For every δ<λ strictly above all
members of H and every i<θ, the set H∩D_i(δ) is bounded in H.
In particular q(z,δ) eventually exceeds every i as z increases
along H. This includes δ=sup H.

Proof. Each H∩z for z∈H has size <κ, because its q-label image
is l-zero, hence bounded in θ; then use the cumulative capacity.
Thus H has order type κ, has no maximum, and cf H=θ.
Suppose J=H∩D_i(δ) is cofinal. Set X=H\D_i(δ); |X|=κ
since |D_i(δ)|<κ. For x,y∈X, x<y, choose z∈J above y.
Since q(z,δ)≤i<q(x,δ),q(y,δ), high-rank transport gives
    q(x,z)=q(x,δ), q(y,z)=q(y,δ).
Lower zero gives l(q(x,δ),q(y,δ))=0. So the rank image
q[X,δ] is l-zero. Its cardinal is θ: if smaller, it is bounded
by some j<θ and X⊆D_j(δ), contradicting |X|=κ.
This is the forbidden θ-sized l-zero clique. QED.

No GCH beyond the hypotheses on the available pair target is needed.
The proof is substantially simpler than earlier finite-list gluing:
there is one external rank map supplying all compatible labels, though
the internal realizing column may differ by pair.

Corollary: if one can choose a two-sided subadditive q such that every
κ-sized H of order type κ has an external δ≥sup H and a cofinal subset
J⊆H on which q(-,δ) is bounded, the LOWER rule alone would solve the
desired negative triple relation. This is a sufficient condition only.

A related internal criterion: if J⊆H is cofinal of order type θ
and q(y,z)≤i for all y<z in J, then H cannot be lower-zero.
For x∈H choose any y∈J above x. If q(x,y)>i it persists in
every later J-column by high-rank transport. If q(x,y)≤i, S1
keeps all subsequent J-values ≤i. The rows of the second kind
are covered by ⋃_{z∈J}D_i(z), of size ≤θ·m_i<κ. Thus κ rows
have eventual constant labels along J. The joint realization and
capacity proof from BlockChoice yields a θ-sized l-zero range.
This applies without requiring upper zero or any compactness axiom.

## 3. Why the external boundedness shortcut cannot be automatic

For any column-small q and the particular external column δ=κ,
there is H⊆κ of order type κ such that q(x,κ) tends to θ along H.

Indeed choose consecutive-in-order subsets B_i⊆κ (i<θ) with
sizes ν_i<κ increasing cofinally in κ. At step i choose B_i
above all earlier selected points and outside D_i(κ).
There are κ eligible vertices, since the earlier bounded cutoff
and D_i(κ) have size <κ. Choose the first ν_i of them; their
supremum is still <κ because the eligible set has order type κ.
At limit i<θ, the earlier suprema remain bounded since cf κ=θ.
The union has size and order type κ, and eventually avoids
D_i(κ) for each i. For a two-sided q, at every δ>κ high-rank
transport makes q(x,δ)=q(x,κ) for all sufficiently late x∈H:
eventually q(x,κ)>q(κ,δ), and S1/S2 force equality.
Consequently this H escapes every bounded rank in every external
column δ≥κ.

Thus the external boundedness sufficient condition from §2 is
actually IMPOSSIBLE for any globally two-sided subadditive
column-small q. It can only be a localized property of families
that are zero for the lower test (or both tests). The constructed
escaping H is NOT claimed to be lower-zero. This distinction
prevents a false proof using general covering or reflection.

The sharp matrix-specific question becomes: can we arrange that
each escaping H has a positive lower or upper edge? Equivalently
we may use the escape lemma to restrict the search exclusively
to families tending to θ in every external column. This is a
testable constraint not supplied by generic subadditivity.

## 4. Subadditivity does not resolve the universal-matrix problem

The following strengthens the reverse direction of the mixed
SL equivalence. It is important because standard matrix existence
theorems provide subadditivity of the first kind in ZFC, but not
necessarily both kinds.

**Proposition (paper).** If SL(u,l) fails, there is a column-small
S1 matrix on λ producing a κ-sized two-ended zero family, provided
one has a column-small S1 matrix on λ to start with. Moreover,
if a column-small two-sided subadditive matrix exists on λ,
there is a counterexample matrix satisfying both S1 and S2.

We may use fixed monotone capacities m_i≥θ as above for which
the starting matrix meets the cumulative bounds.

### Local construction on H=κ

Take separated u-zero lists F_i with l-zero selections on every
bounded prefix. Choose one selection f_j on the initial segment
through j, for each j<θ. For the first-kind case these choices
are arbitrary. For the two-sided case use the following thinning.

Recursively choose indices t_i and witness columns s_i≥t_i
for i<θ. Choose t_i above all prior s_h (possible by regularity).
Choose s_i≥t_i realizing the least value among
    {f_s(t_i):t_i≤s<θ}.
This minimum exists because labels are ordinals. Set G_i=F_(t_i)
and a_i(j)=f_(s_j)(t_i) for i≤j. Then a_i(i)≤a_i(j) for every
j≥i. Every column of a is l-zero, and every row stays within G_i.
The lists remain separated and cofinal in θ. For the first-kind
case simply put G_i=F_i, a_i(j)=f_j(i); diagonal minimality
is not needed.

Put ν_i=m_(min G_i) and partition κ into consecutive sets B_i
of these cardinalities, taking ordinal intervals of initial type ν_i.
Their ordinal sum is κ, since proper partial sums have cardinality
<κ and the sums are cofinal. For x<z<κ in groups B_i,B_j define
    q_H(x,z)=a_i(j)   (i≤j).
A column uses distinct labels for different source groups, because
G_i are disjoint. If its labels ≤b, all contributing groups have
ν_i≤m_b; at most θ such groups contribute, so |D_b(z)|≤m_b.
Upper zero follows from u-zero G_i; lower zero follows from
the l-zero selections. Hence H is zero for both tests.

For x<y<z in groups i≤j≤k, if i<j then the label q_H(y,z)
in G_j exceeds q_H(x,y),q_H(x,z) in G_i. Both subadditive
inequalities follow. If i=j then q_H(x,z)=q_H(y,z)=a_i(k).
S1 holds automatically; S2 requires a_i(i)≤a_i(k), ensured
by the thinning. This includes all three points in one group.

### Extend to λ while preserving the size bounds and subadditivity

Choose strictly increasing r_i<θ with r_i≥sup G_i,
possible by separatedness (e.g. r_i=sup G_i). Set r(x)=r_i
on B_i. For all x<y<κ:
    r(x)≤r(y), q_H(x,y)≤r(y).
Also |{x<κ:r(x)≤b}|≤m_b by the capacity arithmetic above.

Let c be the assumed starting S1 (or two-sided) matrix on
λ, with the cumulative capacities m_i. Keep c on pairs with
both endpoints ≥κ. Put t(κ)=0 and t(z)=c(κ,z) for z>κ.
For x<κ≤z define
    q(x,z)=max(r(x),t(z)).
For pairs below κ use q_H; for both endpoints ≥κ use c.

Verify mixed triples:
- x<y<κ≤z: q(x,z)≤q(y,z) and q(x,y)≤q(y,z);
  both inequalities hold.
- x<κ≤y<z: S1 for t gives t(z)≤max(t(y),c(y,z)),
  including y=κ. Taking max with r(x) gives S1 for q.
  If c also satisfies S2, t(y)≤max(t(z),c(y,z)),
  giving S2 for q.
Unmixed triples inherit their local inequalities.
For z≥κ the low-rank predecessors below κ have size ≤m_b,
and those at or above κ also have size ≤m_b. Their union
has size ≤m_b since m_b is infinite. Thus all capacities hold.
H=κ remains zero. QED.

### Consequence

The exact universal-matrix criterion from the earlier notes
does not change when we quantify only over column-small
first-kind subadditive matrices (as long as the class is
nonempty), or even both-kind matrices when that class exists.

For regular increasing m_i cofinal in κ, the first-kind class
is nonempty in ZFC by the strong locally small version of
Shelah's construction stated in Lambie-Hanson–Rinot,
Knaster and Friends III, Lemma 3.13. That paper also distinguishes
the additional hypotheses needed for two-sided subadditivity
and shows limitations on small-cardinality coherence (Lemma 3.33).
See the article linked in §2. We have not assumed the two-sided
class is nonempty merely from GCH.

This is NOT a disproof of the existence of a successful
particular subadditive q. It refutes a shortcut: if a target
fails SL, adding only the standard subadditivity axioms cannot
guarantee success for every matrix satisfying them. A proof using
a specific matrix must exploit more of its construction.

## 5. A safe third test, with a precise limitation

The previous unrestricted middle comparison is unsafe (finite
six-label example in NONTRANSITIVITY-MATCHINGS.md). However a
single new positive tag is safe if used only for the equality
violation
    q(x,y)=q(y,z) and q(x,z)≠q(x,y).
On four points w<x<y<z, positivity of wxy and wxz gives
q(w,x)=q(x,y)=q(x,z), contradicting positivity of xyz.
Thus any four-set has some face not receiving this tag. Combine
it with the two existing tags using priority. A zero family now
has every monochromatic rank class transitive as an ordered
relation. This is not a claim that the zero relation of e
is an equivalence relation.

But the §4 local counterexample survives this extra tag:
on three distinct groups, the first and second short labels
belong to disjoint lists; if the last two points share their
group but the first does not, the same is true. If the first
two share their group, q_H(x,z)=q_H(y,z), so equality of the
short labels already implies equality of the long label.
The same argument includes triples wholly in one group.
Hence this extra transitivity test alone does not eliminate
bad separated systems.

This supplies a simple finite Lean theorem and a regression
test for attempts to use equality transitivity as a third tag.

## 6. Handoff

Suggested Lean order, with no need to wait for the hard WL
construction:
1. high_rank_transport from S1 and S2;
2. external_column_escape (first with the existence of a
   full-size image under the cumulative capacity explicit);
3. internal bounded-cofinal criterion;
4. diagonal-minimum selection thinning using regularity;
5. local block-matrix subadditivity, then the max-extension lemma;
6. safe equality-violation tag and its block-matrix counterexample;
7. tagged union equivalence of mixed and symmetric SL existence.

The next serious mathematical target is either SL itself at
maximal μ-sized lists, or a particular first/second-kind matrix
that forces a positive edge on escaping families. The above
results rule out purely universal subadditivity arguments.
Neither the exact maximal-list case nor a construction of
a successful fixed matrix is supplied. Erdős 1218 remains open.

Sources:
- Lambie-Hanson–Rinot, Knaster and Friends III: Subadditive
  colorings, JSL 88 (2023), especially Lemmas 3.13, 3.26, 3.33,
  https://arxiv.org/abs/2106.10730 and the Cambridge article in §2.
- Eisworth, A coloring theorem for successors of singular cardinals,
  https://arxiv.org/abs/1001.0194. Its disjoint-family theorem uses
  members of size <cf μ, which is ω at μ=ℵ_ω, not μ-sized lists.
  No bridge from this theorem to SL is asserted.
- Corrected problem and weaker variant:
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB1218%C2%BB/
- Prior research notes on this branch:
  https://github.com/Svyable/erdos-1218-palomar/blob/1d9890d97d42f2af585fce6c71e7ff0d2a48ca99/research/SEPARATED-LIST-COMPACTNESS.md
  https://github.com/Svyable/erdos-1218-palomar/blob/c4fbe2b3b341e67c1b8b14f867d84bc429e68fd9/research/NONTRANSITIVITY-MATCHINGS.md

The above are self-contained AI-assisted paper deductions inspired
by classical machinery, not literature-verified priority claims.
Independent referee review and Lean verification remain necessary.
