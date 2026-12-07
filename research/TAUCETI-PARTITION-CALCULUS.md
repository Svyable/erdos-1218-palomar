# Tau Ceti integration opportunity: partition calculus and strong-limit ramification

2026-12-07. Source inspection and a paper-level generalization; no Lean
changes, dependency changes, or registry changes. Independent Lean agent
owns the integration. No claim that Tau Ceti resolves 1218.

## 1. Reproducible source pins

The user identified the v4.37.0-rc1 tag. Inspection of that exact tag and
of the subsequently developed main snapshot found different relevant
library coverage:

| | Tag | Inspected main snapshot |
|---|---|---|
| Lean | leanprover/lean4:v4.37.0-rc1 | same |
| TauCeti | e0e414ce57522ba17560057ad0d7f2edab91bf0c | b00e16c69acfe395aea8d3a470d1b0f2724cc291 |
| Mathlib | 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 | 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52 |

Pinned source:
- https://github.com/TauCetiProject/TauCeti/tree/e0e414ce57522ba17560057ad0d7f2edab91bf0c
- https://github.com/TauCetiProject/TauCeti/blob/e0e414ce57522ba17560057ad0d7f2edab91bf0c/lake-manifest.json
- https://github.com/TauCetiProject/TauCeti/tree/b00e16c69acfe395aea8d3a470d1b0f2724cc291
- https://github.com/TauCetiProject/TauCeti/blob/b00e16c69acfe395aea8d3a470d1b0f2724cc291/lean-toolchain
- https://github.com/TauCetiProject/TauCeti/blob/b00e16c69acfe395aea8d3a470d1b0f2724cc291/lake-manifest.json

The tag resolves to the indicated commit; the GitHub releases endpoint
returned no releases in this inspection. Do not treat a tag as a verified
GitHub Release publication record or claim the tag is the latest without
checking tags separately. The relevant ErdősRado.lean file is absent
at the tag (tree inspection and exact-file lookup returned no file)
and present on the inspected development commit. The current repository
main has Lean v4.35.0-rc2; do not change the registered proof environment.
The two new dependency tuples differ even though Lean's version agrees.

## 2. Actual relevant declarations inspected, not just roadmap promises

At b00e16c69acfe395aea8d3a470d1b0f2724cc291:

- TauCeti/SetTheory/Cardinal/Partition/Basic.lean:
  TauCeti.IsHomogeneousOn, TauCeti.IsEndHomogeneousOn,
  TauCeti.isEndHomogeneousOn_def,
  Cardinal.PartitionRel, Cardinal.PartitionRel.mono,
  Cardinal.PartitionRel.exists_subset_isHomogeneousOn,
  Cardinal.partitionRel_iff_powersetCard,
  Cardinal.partitionRel_iff_of_mk_eq.
  Colourings use Fin n ↪o I (increasing tuples); PartitionRel is
  the symmetric same-target relation, NOT the asymmetric countable
  target function in Erdos1218.Defs. Bridge the conventions explicitly.
- TauCeti/SetTheory/Cardinal/Partition/EndHomogeneous.lean:
  TauCeti.exists_isEndHomogeneousOn, for arbitrary finite arity ≥2;
  TauCeti.exists_forall_eq_of_apply_zero_eq, for pairs.
  The internal private treePred and coding/counting lemmas implement
  the classical Erdős–Rado tree.
- TauCeti/SetTheory/Cardinal/Partition/ErdosRado.lean:
  Cardinal.erdos_rado, Cardinal.erdos_rado_beth,
  Cardinal.erdos_rado_beth_add_one, Cardinal.partitionRel_beth_add.
- TauCeti/SetTheory/Cardinal/Partition/Pigeonhole.lean:
  Cardinal.partitionRel_one_of_lt_cof, Cardinal.partitionRel_one_of_isRegular,
  Cardinal.partitionRel_succ_one, TauCeti.exists_isCofinal_fiber,
  TauCeti.exists_isCofinal_fiber_Iio_omega_one.
- TauCeti/SetTheory/Cardinal/DeltaSystem.lean:
  TauCeti.exists_isDeltaSystem (finite sets, regular uncountable cardinal);
  TauCeti.exists_isDeltaSystem_forall_apply_eq.
  Do NOT infer a Δ-system theorem for μ-sized sets at μ⁺ from this API.
- TauCeti/SetTheory/Cardinal/Cutoff.lean:
  Cardinal.IsStrongPrelimit.prod_lt_of_le, and IsCutoff results.
  Check their exact strong-limit/cofinality assumptions before reuse.

Links:
https://github.com/TauCetiProject/TauCeti/tree/b00e16c69acfe395aea8d3a470d1b0f2724cc291/TauCeti/SetTheory/Cardinal
https://github.com/TauCetiProject/TauCeti/blob/b00e16c69acfe395aea8d3a470d1b0f2724cc291/TauCeti/SetTheory/Cardinal/Partition/EndHomogeneous.lean
https://github.com/TauCetiProject/TauCeti/blob/b00e16c69acfe395aea8d3a470d1b0f2724cc291/TauCeti/SetTheory/Cardinal/Partition/ErdosRado.lean
https://github.com/TauCetiProject/TauCeti/blob/b00e16c69acfe395aea8d3a470d1b0f2724cc291/TauCeti/Examples/SetTheory/Cardinal/Partition.lean

These are source-level observations. Neither the imported modules
nor their axiom dependencies have been rebuilt/audited in our project.
The inspected main tree listing was truncated; the explicit Cardinal
directory and file lookups above succeeded. We did not establish an
existing formalization of 1168, PCF, maximal-list SL, or the particular
stationary-refinement principle needed by the research programme.

## 3. Highest-leverage mathematical extension: strong-limit end-homogeneity

TauCeti.exists_isEndHomogeneousOn currently assumes an infinite lam,
at least (2^lam)⁺ vertices and a palette of size ≤lam, and gives
end-homogeneous size ≥lam⁺. Merely applying this for each lam<κ
does NOT give one κ-sized set. The following proposed generalization
uses the actual internal code, rather than a cofinality limit of
homogeneous-set existence.

**Paper theorem.** Let κ be an infinite strong-limit cardinal,
|J|>κ with J well-ordered, and |D|<κ. For each fixed finite r≥2,
every colouring c:(Fin r ↪o J)→D has an end-homogeneous H of
cardinality at least κ. No restriction on cf κ. This is an
extension of the earlier pair-only ramification counting argument.

Proof strategy using the classical tree in EndHomogeneous.lean:
treePred(c,x) is end-homogeneous, and the tree's predecessor
sections are coherent. Suppose all predecessor sets have size <κ.
For each x enumerate insert x (treePred c x) increasingly, with
order type γ_x+1<κ, where γ_x is the order type of treePred c x.
The cardinal of each such section is <κ. (κ is an infinite
initial ordinal and hence a limit ordinal; adding a point does
not exceed κ.) Encode x by γ_x and the colours of all increasing
r-tuples of the section of length γ_x+1. The tree reconstruction
argument is precisely the existing injectivity of code in the
private exists_lt_mk_treePred proof. It uses treePred_eq_of_mem_insert,
the order embeddings, range_eq_of_heq and the final comparison of
the terminal nodes; it does not need the fixed cardinal lam bound.

For each γ<κ, the cardinality of the domain of the tuple-colouring
code is ≤ |γ+1|^r. Take an infinite ν<κ dominating |γ+1| and |D|
when κ>ℵ₀. The code count is ≤ν^ν=2^ν<κ. If κ=ℵ₀, each level
has finite section and palette, so the code count is finite.
There are κ possible lengths, hence at most κ codes in total.
Injectivity contradicts |J|>κ. Some treePred set has size ≥κ;
its existing end-homogeneity proof gives H. QED.

Technical formalization strategy: generalize the private
exists_orderEmbedding_Iio helper from an upper bound lam on
predecessor cardinalities to a strict bound κ, with index type
κ.ord.ToType; then generalize the dependent sum of code fibres
from (Order.succ lam).ord.ToType to κ.ord.ToType. Prove fibre
bound ≤κ using the strong-limit assumption, and total bound
κ·κ=κ. Retain the existing injectivity proof where possible.
Handle κ=ℵ₀ separately or initially state the uncountable version,
which suffices here. Private declarations cannot just be referenced
from a downstream import: propose an upstream generalization or
an appropriately attributed adaptation, after checking licence
and contribution policy. Do not silently copy code.

Suggested statement (pseudocode, not checked Lean):

theorem exists_isEndHomogeneousOn_strongLimit
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hSL : κ.IsStrongLimit)
    {J D : Type u} [LinearOrder J] [WellFoundedLT J]
    (hJ : κ < #J) (hD : #D < κ) {n : ℕ}
    (c : (Fin (n + 2) ↪o J) → D) :
    ∃ H : Set J, κ ≤ #H ∧ TauCeti.IsEndHomogeneousOn c H

Audit actual Mathlib notation and strong-limit definitions at
9a422c5 before implementing.

### Application to the actual frontier

For r=2, this directly supplies the strong-limit upper-link
ramification input: proper labels on upper links with a common
palette <κ lead to an end-homogeneous κ-set, on which all triples
are zero. It also supplies the base for the existing small-palette
pair relation when the palette is <cf κ, after pigeonhole on the
earlier-vertex colour. Do not use that last pigeonhole with
palette ≥cf κ to infer a κ-sized homogeneous set.

For r=3 with a countable palette, every colouring d of [κ⁺]^3
has a κ-sized end-homogeneous subset H. Trim H to order type κ.
Define an induced pair colour c(x,y)=d(x,y,z) for any z∈H above
y, well-defined by end-homogeneity. A positive monochromatic
triangle x<y<z in c extends by any later w∈H to a positive
monochromatic quadruple in d. A κ-sized zero clique in c is
a κ-sized zero triple family for d. Thus a negative triple witness
necessarily induces a negative pair witness on some κ-sized H.

This recovers a necessary relation, not the desired sufficient
stepping-up theorem. 1168 supplies negative pairs via cofinality
under GCH, so this deduction by itself leaves the strong-limit
case open. The maximum-list and escaping-family blockers in
our recent notes are unaffected. The main value is replacing
fragile foundational Lean work by a reusable classical theorem.

## 4. Isolated integration instructions

Use a scratch branch/worktree outside the registry candidate and
outside active Lean-agent branches. Pin Lean to v4.37.0-rc1, TauCeti
to b00e16c69acfe395aea8d3a470d1b0f2724cc291, and Mathlib to
9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52. TauCeti's lakefile
requests Mathlib master; the manifest supplies its exact build
revision. Explicitly pin the root project's Mathlib and ensure
the resolved manifest contains the exact intended revision and
the corresponding transitive dependencies. Do not rely on an
unrestricted lake update of existing production manifests.

A scratch lakefile.toml dependency stanza can use:

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

[[require]]
name = "TauCeti"
git = "https://github.com/TauCetiProject/TauCeti"
rev = "b00e16c69acfe395aea8d3a470d1b0f2724cc291"

Check upstream cache instructions and the resolved manifest before
building. Use narrow imports; the project's root TauCeti.lean
intentionally re-exports nothing. First smoke-test:

import TauCeti.SetTheory.Cardinal.Partition.ErdosRado

#check Cardinal.erdos_rado
#check Cardinal.PartitionRel.exists_subset_isHomogeneousOn
#check TauCeti.exists_isEndHomogeneousOn
#check TauCeti.exists_forall_eq_of_apply_zero_eq
#print axioms Cardinal.erdos_rado
#print axioms TauCeti.exists_isEndHomogeneousOn

Run lake env lean on the smoke file; record exact output and hashes.
Require no sorryAx or unapproved axioms. Then prototype the
strong-limit variant and the tuple-to-existing-relation bridge.
Compare proof maintenance, build cost and reproducibility against
the current Mathlib-only branch. No benchmark or CI pass is claimed.

Only after a separate successful build and axiom audit decide
whether to adopt TauCeti for research. Confirm Palomar's dependency
policy and Formal Conjectures upstream acceptance separately;
do not update the registered proof or formal_proof link on the
strength of this source inspection. Preserve Apache-2.0 attribution
for reused code (TauCeti LICENSE inspected). Consider upstreaming
the generalized end-homogeneity lemma as a reusable library result
if its roadmap/review policy permits.

Project docs: https://taucetiproject.org/
Roadmap:
https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/HanfNumbers/README.md
The relevant Layer 0 roadmap is already implemented in the inspected
development snapshot, but roadmap statements alone are not evidence
of kernel verification. Exact-head local audit remains outstanding.
