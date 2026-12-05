# End-vertex pair rules: a route without binary trees

Status: mathematical reductions and construction tests. No solution to
corrected 1218 or priority claim. The existing Palomar submission is unchanged.

Let μ=κ^+, κ be singular strong limit, θ=cf κ. On the initial ordinal μ,
assign to every z<μ a pair coloring d_z on [z]^2 by natural numbers.
Define the triple color on x<y<z by C(x,y,z)=d_z(x,y).

## 1. A sufficient criterion

If each positive color in each d_z is triangle-free, C has no positive
monochromatic quadruple. For w<x<y<z, the three triples containing z
would give d_z(w,x)=d_z(w,y)=d_z(x,y)>0, a contradiction.

Therefore it suffices to choose d_z so that for every H⊆μ of cardinality
κ there is some z∈H with a positive pair in H∩z. This is not a necessary
condition for all solutions: a general triple coloring may have positive
link triangles without a positive four-set.

The theorem negative_triples_of_end_pair_rule in EndPair.lean formalizes
the sufficient criterion for the exact finite-set partition relation.
The proof is independent of any choice of prefix order.

## 2. Why unbounded vertical rank images cannot be the whole argument

A natural attempt is to use the known negative pair relation on θ:
let e color [θ]^2 by ℕ, with no θ-sized zero set and no positive
triangle. For each z choose a map p_z:z→θ, define d_z(x,y)=0 if
p_z(x)=p_z(y), and otherwise e(p_z(x),p_z(y)).
The triangle condition holds automatically.

It would suffice if every κ-sized H had some z∈H with
|p_z[H∩z]|=θ. But that property is impossible, for **any** such family
of maps, even when κ^+ is replaced by any ordinal containing κ.

More generally, for any palette C with |C|<κ and any pair map
p(x,y)∈C for x<y<κ^+, there is H of size κ such that

    |{p(x,z): x∈H∩z}| < θ    for every z∈H.

Proof:
1. Choose cofinally increasing infinite μ_i<κ for i<θ, all at least
   max(θ,|C|,ℵ₀). In an initial interval of size κ choose disjoint
   consecutive blocks A_i of regular sizes λ_i<κ such that
   λ_i>2^μ_i, λ_i>2^θ, and λ_i>2^{|⋃_{h<i}A_h|}. Increase λ_i
   further if needed to dominate 2^max(|C|,|⋃_{h<i}A_h|,ℵ₀).
   All choices are possible by strong limit; each prior sum is <κ.
2. The pair case of the General Canonization Lemma, or the elementary
   two-pass proof in PairCanonization.lean, gives B_i⊆A_i of size λ_i
   and a fixed color e(i,j) for every i<j on B_i×B_j.
3. Since |C|≤μ_i and λ_i>2^μ_i, the classical Erdős–Rado pair theorem
   gives a homogeneous T_i⊆B_i of size μ_i. Write q_i for its color.
4. Let H=⋃_{i<θ}T_i, of cardinality κ. For z∈T_j, its vertical color
   set is contained in {e(i,j):i<j}∪{q_j}; its size is at most |j|+1,
   strictly below regular infinite θ. QED.

This does not rule out the end-pair construction d_z=e∘p_z, since e can
already have positive pairs in smaller sets. It rules out the particular
proposed sufficient argument based on full-sized vertical images.

The abstract theorem small_vertical_images_of_blocks in EndPair.lean
isolates the result from cardinal arithmetic: its explicit hypotheses
are regular block sizes, profile bounds, within-block thinning,
cofinal homogeneous block sizes and small earlier index segments.
The full specialization needs the Erdős–Rado input and cardinal
block construction. CI is required for the abstract theorem.

## 3. Relation to modern strong colorings

Strong unboundedness U and Pr_1 principles at successors of singulars
are related tools, but their quantifiers do not imply the impossible
vertical property above. In particular a global unbounded set of
pair colors is not the same as one vertex with an unbounded vertical
image. Nor is a guarantee for κ^+-sized families a guarantee for
κ-sized families.

Relevant sources:
- Hajnal–Larson, Partition Relations (2010), §§2,7,
  https://doi.org/10.1007/978-1-4020-5764-9_3
- Eisworth, A coloring theorem for successors of singular cardinals,
  https://arxiv.org/abs/1001.0194
- Lambie-Hanson and Rinot, Knaster and Friends III: Subadditive
  colorings, https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C
- Strong colorings over partitions,
  https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/strong-colorings-over-partitions/B263075E070C1ADB33C37AD2F609C54C

## 4. Refined research target

Seek a family of triangle-free positive link colorings d_z with a
**collective** hitting property on every κ-sized H, rather than imposing
a full-sized color image in one link. This might use coherent injections,
scales, covering matrices or local rank patterns; none has yet been shown
to meet the precise condition.

Do not equate the conditional end-pair criterion with a solution.
The prefix-sensitive approach remains separate and may need genuine
continuation dependence. The existing small-cofinality theorem is a
complete result in a different parameter range.
