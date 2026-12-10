# GCH bundle audit and next attack (research only)

## Provenance and scope
Incoming standalone Git bundle head f3f39a246bba83807271f48ad06a75a1eacd7f62 (Lean 4.35.0-rc2). Supplied Comparator logs report acceptance by Lean, NanoDa and con-ron for four variants, with standard axioms. Independent replay is outstanding. This branch is based on the existing cofinality-lift research branch, not an import of the standalone bundle. The separate local integration bundle has research commit 8f4c03a63d2d40547074c6a4661458aa2e35ecb3; it stages a fifth Comparator target for the already-present restricted-step equivalence. Do not treat either artifact as a new registration or as a proof of the open problem.

## Exact spec
Let κ = ℵ_(ω_(ω+1)), θ = cf κ = ℵ_(ω+1). Under GCH the exact original goal is:
```lean
¬ cardinalPartitionRel (ℵ_ (ω_ (ω + 1) + 1)) 3 ω (targets (ℵ_ (ω_ (ω + 1))) 4)
```
The supplied pair theorem establishes the failure of the corresponding positive pair relation under GCH. Consequently the restricted stepping-down implication is equivalent to the open target, not a simpler target. Independently replay the equivalence with exact statement/definition comparison and standard axiom audit; do not count it as a solution.

## Barrier
The small-cofinality construction requires a map κ → (ℕ → Bool) with all fibres of cardinality less than κ. Under GCH the label space has cardinality ℵ₁ < θ. A union of fewer than cf κ sets of size < κ has size < κ, so no such map exists. This rules out widening the original construction without changing its structural invariant.

More generally, if zero is an equivalence relation and positive pair colours are constant on distinct quotient classes and triangle-free, Erdős–Rado (2^ℵ₀)^+ → (ℵ₁)^2_ℵ₀ bounds the quotient by the continuum. Thus even an arbitrary triangle-free countable colouring of the quotient cannot repair this strategy. This is an informal mathematical argument; no new kernel certification is claimed.

## Ranked gap / next attack
1. Compare existing pair-transitivity, shadow-comb, prefix-cardinality and whole-list-transversal branches before starting another attack.
2. Work with a symmetric nontransitive zero relation and countably many triangle-free positive colours on κ. Stepping up by consecutive first differences plus direction handles positive four-sets using the existing no-four lemma.
3. For a zero-homogeneous H, every ancestor-descendant pair of splitting coordinates in its binary prefix tree has zero pair colour: choose two leaves across the descendant split and one leaf across the ancestor split. Prove a leaf-count bound < κ for all trees satisfying this constraint under a chosen colouring. Bounding individual zero cliques or branch lengths does not by itself establish the required bound.
4. Formalize only after the precise tree predicate and cardinality bound are pinned; search for counterexamples. Certify the full composition with independent kernel replay, not just the local tree lemmas.

Both #1168 in ZFC and corrected #1218 under GCH remain open. No new Palomar submission is authorized by this research note.
