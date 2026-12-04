# Research checkpoint: 1168 → 1218

Status: exploratory branch. The existing submission commit 251e04670db1149ddab4e1ea00a636d0a2c72d20 is unchanged. No new Palomar submission, priority claim, or solution to the corrected GCH problem is made.

## Existing prerequisite

- [EHR65](https://doi.org/10.1007/BF01886396), classical conditional pair result.
- [Left to Solve record](https://lefttosolve.com/p/Erdos1168.erdos_1168.variants.under_GCH).
- [Actual proof PR, migrated repository](https://github.com/lefttosolve2/open-math-agents/pull/3357), head cd327916891d07f63014969bb94386fb16dfb99b, recorded merge 106e6f6f3ea35952f30139190026ef51a2ab0dfa.
- [Upstream 1168 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1168.lean).

The retrieved PR adds 550 lines, using free transversals of bounded set maps and transfinite recursion. It proves the GCH variant, not the unconditional problem. The site reports a kernel check; we have not independently replayed its proof or checked its axiom dependencies and license. No external proof code has been copied.

## Cofinality transfer

For any infinite cardinal k, let t = cf(k). Take a cofinal subset S of the initial ordinal of k of cardinality t. Choose p(x) in S with x ≤ p(x). Every subset H of the initial ordinal of cardinality k is cofinal, hence p[H] is cofinal in the initial ordinal and has cardinality t. Transfer a pair coloring on S to the original ordinal using color zero on pairs with equal image and the original color otherwise.

A zero-homogeneous k-set projects to a zero-homogeneous t-set. A positive monochromatic triangle has three distinct images and projects to the forbidden positive triangle. This proves the negative relation at k from the negative relation at t.

CofinalityLift.lean contains the abstract pullback, existence of the map, cofinality specialization to 1218, and a separate conditional reduction for the exact Finset partition relation. All six printed axiom reports at commit 72e31726c3a1ba417d2a8509e62fced0918568c7 passed (only propext, Classical.choice, Quot.sound) in [the build log](https://github.com/Svyable/erdos-1218-palomar/actions/runs/47436203925/job/145402021848). The local cardinal-arithmetic equation suffices for the conditional reduction; the standalone Mathlib project does not define the upstream GCH predicate. The later PairBridge.lean and DeltaObstruction.lean additions still require their own CI checks. The Sym2 pair Ramsey definition is generalized from the body of the upstream FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean (Apache-2.0; The Formal Conjectures Authors).

## Remaining bridges

1. Replay the pinned external proof, audit axioms, and verify licensing before importing or adapting it.
2. The needed one-way representation bridge is now drafted in PairBridge.lean, using a zero-preserving injection Nat → omega.ToType and Finset.card_eq_two. A positive finite-set relation implies the positive Sym2 relation. Check the new build and axiom audit before claiming the bridge.
3. Combine the existing 1168 result and cofinality transfer once kernel checked.
4. Prove the restricted stepping-down implication of 1167, or find another valid construction. This is the genuine open obligation. Merely providing it as a hypothesis does not solve 1218.

## Related work

- [Problem 1219 connections](https://erdosproblems.ai/wiki/research/erdos_1219/connections) already records the mathematical reduction; credit it neutrally.
- [Ordinal stepping-up, Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-08-000003&version=1) is related work; no claim about subsumption.
- [Problem 1219, Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000003&version=1) is related work.
- [1167 finite-target Lean proof](https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos1167.lean#L990) proves a different case, not the mixed singular/finite target needed here.

## Verification

Run lake build on this branch and check the six printed axiom reports. Do not merge on a failed build or an axiom audit outside propext, Classical.choice and Quot.sound. The original Palomar submission remains independent of this work; do not resubmit it.
