# Upper-link ramification: the full strong-limit threshold

Research draft, 2026-12-05. No solution or priority claim. This note builds on
the classical Erdős–Rado predecessor-tree proof already developed on this
branch, not on a claimed new partition theorem. The original Palomar main
and its registered/submitted claims remain unchanged.

## 1. A sharper necessary condition

Let κ be infinite strong limit, λ=κ⁺, and d:[λ]^3→ω. For x<λ let U_x be the
graph on successors of x in λ whose edge {y,z} (x<y<z) is present precisely
when d({x,y,z})≠0.

**Proposition.** If λ many x have χ(U_x)<κ, then there is H of size κ with
d identically zero on [H]^3. No hypothesis on positive monochromatic
four-sets is necessary.

Proof. Since λ is regular and there are at most κ choices of smaller
cardinal, choose A⊆λ of size λ and one palette C, |C|<κ, into which each
U_x for x∈A has a proper vertex labeling p_x. Color ordered pairs x<y
in A by p_x(y). The classical ramification argument yields an H⊆A
of size κ on which the pair color depends only on the earlier vertex.
For x<y<z in H, p_x(y)=p_x(z), so properness forces d({x,y,z})=0.

For clarity, here is the ramification input. The predecessor tree on A
has a linearly ordered predecessor set at each node. The ordinal height
and the word of predecessor colors determine the node uniquely, by
induction on the height. Hence at height α there are at most |C|^|α|
nodes. For α<κ this is at most 2^(|C|·|α|)<κ by strong limit (empty
palette or empty word handled by the same inequality). If every height
were <κ, the tree would have at most κ nodes, contradicting |A|=λ.
Take κ predecessors of a node of height ≥κ. The color of x<y among
those predecessors equals the color from x to the node. Thus the word
is constant in the later argument, as required. This does not require
|C|<cf κ; the usual final pigeonhole step would require that inequality
only to make the earlier-vertex colors constant too.

**Corollary.** Any witness to corrected 1218 must have χ(U_x)≥κ for all
sufficiently large x (the exceptional set has size <λ and is bounded).

When cf κ>ω, at each such x at least one positive-color graph U_x^n
has chromatic number ≥κ. Otherwise choose a common infinite bound μ<κ
on the countably many chromatic numbers; the product of their proper
labelings colors their union with at most μ^ℵ₀≤2^(μ·ℵ₀)<κ colors,
contradiction. This contrasts with the lower-link obstruction in #9:
the upper-link threshold is κ, not merely cf κ. No symmetry of the
well-order should be assumed.

In particular **all upper-link rank-pullback schemes with palette <κ**
fail, including every θ-sized cofinality coloring with θ=cf κ. For any
p:[λ]^2→θ there is a κ-sized family on which p(x,y) depends only on x.
A putative upper-vertical full-range condition is therefore impossible
even when the palette is θ. This is a genuine obstruction to a plausible
dual of the previously excluded lower-vertical route.

## 2. The finite lexicographic patch cannot repair coordinate stepping-up

Paper corollary (requires independent review). Under κ singular strong
limit with θ=cf κ>2^ℵ₀, the canonization proof in
FIRST-DIFFERENCE-OBSTRUCTION.md §4 gives zero blocks S_i of cofinal sizes
and a root block S_i with θ many later zero-neighbour blocks S_j.
Replace the binary subcubes in its comb by one-bit flips in each later
block: take points supported on {t_j,c}, c∈S_j, with distinct t_j∈S_i.
All first differences are in the same internal block or the root block,
so the fixed two-coordinate rule is zero on the entire family. Every
group is reverse well-ordered lexicographically by its internal coordinate;
the groups are reverse well-ordered by their root coordinates. Thus
the reverse lexicographic order of the whole family is a well-order,
of cardinality κ.

For any external well-order ≺ on the vertices, Dushnik–Miller
κ→(κ,ω)^2 gives κ points on which ≺ agrees with this reverse lex order:
the disagreement alternative would be an infinite descending sequence
in ≺. The classical valley triple color used to settle the weaker
same-first-target relation is zero on a monotone sequence. Iterating
the same argument finitely many times preserves cardinality κ.
Consequently finitely many such valley-color patches, with arbitrarily
chosen external well-orders, cannot rescue the fixed-coordinate rule.
This statement assumes the fixed-rule obstruction's hypotheses and
applies to the full binary domain (under GCH, of size κ⁺). It does not
assert a countable iteration preserves size, and does not cover general
prefix-sensitive rules.

## 3. Next constructive target: large upper graphs and thin families

The necessary upper threshold is a screening criterion, not a
sufficient condition. A lower-link construction built from the negative
pair theorem at cf κ may still be viable, because the predecessor tree
argument controls the earlier vertex, not the later one. In a direct
ternary construction one may allow positive triangles inside lower links,
provided the fourth face of the corresponding quadruple never carries the
same positive color. This is strictly more permissive than insisting
every positive lower-link graph be triangle-free.

Prioritize this exact problem: choose lower-link positive edge sets
E_z^n for z<λ, n≥1 such that for every earlier n-colored triple
{x,y,w}⊂z, not all three pairs belong to E_z^n, while hitting some pair
from H∩z for some z∈H in every κ-sized thin H. Impose disjointness
(or use least positive color) and maintain the upper chromatic threshold.
This formulation permits cross-link information rather than relying on
a fixed triangle-free link template. It is a design criterion, not an
existence proof. A free-transversal construction that only yields small
upper labels or small supports must be rejected by §1.

The original statement remains open; do not claim a new independence
result from failure of these specific constructions.

## References and verification

- Erdős, Hajnal, Rado, Partition relations for cardinal numbers (1965),
  Lemma 1 (ramification), Lemma 3 (canonization),
  https://doi.org/10.1007/BF01886396.
- Hajnal–Larson, Partition Relations, Handbook of Set Theory (2010), §2,
  https://doi.org/10.1007/978-1-4020-5764-9_3.
- Dushnik–Miller theorem, classical κ→(κ,ω)^2 (see the same survey).
- Corrected formal statement and weaker variant:
  https://github.com/google-deepmind/formal-conjectures/pull/8492.
- Existing PR #6 CI at 3852778 failed in Erdős–Rado tree induction and
  ThinZero. This commit supplies explicit induction motives and repairs
  the logged subtype and successor-order API errors. It extracts the
  common chain-counting theorem, then separately derives the pair and
  upper-link conclusions. The Lean changes await fresh CI; no passed
  proof claim until actual build and printed axioms are checked.
AI-assisted mathematical deductions and proof development. No exhaustive
priority search or independent peer review.
