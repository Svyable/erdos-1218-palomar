# Simultaneous order thinning and the least-difference obstruction

Research deduction, pending independent review and formalization. No novelty or priority claim. The corrected Erdős 1218 under GCH remains open.

## Proposition (simultaneous agreement of coordinate orders)

Let κ be singular strong limit, θ=cf κ, and let A have cardinality κ. Suppose a nonempty family (<_i : i∈I) of well-orders of A, each of order type the initial ordinal κ, has |I|<θ. Then some S⊆A of cardinality κ has the property that every <_i induces the same well-order on S.

Proof:

1. Fix one reference order <_0 in the family. For each i let r_i:A→κ be its order isomorphism. Choose an increasing cofinal family of infinite cardinals κ_ξ<κ for ξ<θ. Let
   A_ξ={x∈A : ∀i∈I, r_i(x)<κ_ξ}.
   These increasing sets cover A: for fixed x, the fewer than θ bounds on its ranks have supremum below κ. Each A_ξ is bounded in every order and has size at most κ_ξ. More generally, after deleting any set of size <κ, the intersections with A_ξ have cardinalities unbounded in κ. Otherwise the union of θ sets with sizes bounded by one μ<κ would have size at most max(θ,μ)<κ, contrary to its size κ.

2. Choose infinite cardinals μ_ξ<κ increasing cofinally to κ, with μ_ξ≥max(|I|,ℵ₀). Construct S_ξ by recursion on ξ<θ, each of size μ_ξ, bounded in every order by some common rank bound κ_{j_ξ}. At stage ξ, fewer than θ previous common rank bounds have supremum below κ. Choose a common rank bound b<κ above all of them. Delete U={x:∃ i∈I, r_i(x)<b}; |U|≤|I|·|b|<κ. Every surviving point is above every previously selected point in every order.

3. By strong limit choose (2^μ_ξ)^+<κ. By Step 1 take a set B of size (2^μ_ξ)^+ in some A_j\U. On [B]^2, ordered by <_0, color {x,y} (x<_0 y) with the Boolean profile (x<_i y : i∈I). There are at most 2^|I|≤2^μ_ξ possible profiles. To use the usual Erdős–Rado pair theorem with palette bounded by μ_ξ, choose instead μ_ξ≥2^|I| (still <κ, by strong limit). The theorem (2^μ_ξ)^+→(μ_ξ^+)²_{μ_ξ} gives a homogeneous subset of B of size μ_ξ. Its profile must be constantly true: if any component were false, an increasing ω-sequence in <_0 would be a strictly decreasing sequence in a well-order. Call this subset S_ξ and record j_ξ=j.

4. Let S=⋃_{ξ<θ}S_ξ. The sets are disjoint, their sizes are cofinal in κ, and all earlier points precede all later points in every order. Within each block the orders agree. Thus |S|=κ and the orders agree on S. QED.

## Consequence for Erdős 1218

Assume additionally θ>2^ℵ₀, as in the corrected 1218 under GCH. The earlier least-difference-only obstruction (FIRST-DIFFERENCE-OBSTRUCTION.md) applies to the common order on S, which has order type κ because it is a κ-sized subset of an initial ordinal κ.

For each coordinate order i, order the binary sequences lexicographically and write δ_i(x,y) for the first coordinate where distinct branches differ. On the family of sequences supported on S (all coordinates outside S set to zero), all lexicographic orders coincide and every δ_i is the same coordinate. This family has cardinality 2^κ.

Hence any countable triple coloring determined entirely by the vectors of two successive first differences in these fewer than θ coordinate orders, even using an arbitrary fixed function of the vectors, restricts to a single-coordinate-order rule on S. It must have a zero-homogeneous κ-set or a positive monochromatic four-set. This includes a first-nonzero combination of countably many separately tagged coordinate-only constructions.

This consequence does not exclude a family of at least θ coordinate orders, rules retaining actual prefix bits, nonlocal vertex-dependent rules, or arbitrary ternary colorings. In particular it is not a disproof of 1218.

## Formalization plan

- Prove abstract regular/cofinal rank-bound lemma for a family of maps A→κ. Reuse Order.exists_cof_eq and cardinal-union bounds from the existing Lean modules.
- Prove the orientation-profile homogenization lemma with the explicit Erdős–Rado pair theorem as a hypothesis initially; replace that hypothesis only by a pinned axiom-clean proof. The relevant pair theorem and the canonization method are discussed in [Hajnal–Larson, Partition Relations, §2 and §7](https://doi.org/10.1007/978-1-4020-5764-9_3).
- Implement transfinite block selection and common-order restriction.
- Compose with the full coordinate-only obstruction when the latter is formalized.
- The new PrefixTree.lean development instead retains prefix nodes and investigates the genuinely stronger tree criterion.

Related classical background: Erdős–Hajnal–Rado (1965), https://doi.org/10.1007/BF01886396; Erdős–Hajnal (1970), https://www.renyi.hu/~p_erdos/1970-25.pdf. The exact proposition above has not been checked for priority or independent prior occurrence.
