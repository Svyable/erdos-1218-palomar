# Erdős Problem 1218: negative partition relations in ZFC

[![CI](https://github.com/Svyable/erdos-1218-palomar/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Svyable/erdos-1218-palomar/actions/workflows/ci.yml)
[![Palomar registry](https://img.shields.io/badge/Palomar-2026--12--05--000069-blue)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000069&version=1)

A Lean 4 formalization, recorded in the
[Palomar registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000069&version=1), of the classical
lexicographic colouring $2^\mu \not\to (\mu^+, 4)^3$ and its consequences for
[Erdős Problem 1218](https://www.erdosproblems.com/1218) at
$\beta = \omega_{\omega+1}$.

Proved in ZFC, with no `sorry` and only the standard axioms:

- $\lambda \not\to (\kappa_0, 4, 4, \ldots)^3$ whenever $\aleph_0 \le \mu$,
  $\lambda \le 2^\mu$ and $\mu < \kappa_0$.
- $\kappa^+ \not\to (\kappa, 4, 4, \ldots)^3$ when some infinite $\mu < \kappa$
  has $\operatorname{cf}\kappa \le \mu$ and $\kappa \le 2^\mu$.
- $\aleph_{\beta+1} \not\to (\aleph_{\beta+1}, 4, 4, \ldots)^3$, the
  same-first-target formulation of Komjáth's list (Problem 1).
- $\aleph_{\beta+1} \not\to (\aleph_\beta, 4, 4, \ldots)^3$, the corrected
  statement, when $\aleph_\beta$ is not a strong limit.

**Not resolved:** the corrected statement when $\aleph_\beta$ is a strong
limit, which covers every model of GCH. That is the open content of Problem
1218. The colouring argument is classical; no novelty is claimed for it.

The open statement itself is recorded in Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
project (`FormalConjectures/ErdosProblems/1218.lean`), from which the
definitions here are copied.

## Repository map

- `Challenge.lean`: the statements to audit. It imports only Mathlib.
- `Solution.lean`: the same declarations, proved.
- `Erdos1218/Defs.lean`: `cardinalPartitionRel` and `targets`.
- `Erdos1218/LexColouring.lean`: the proof development.
- `comparator.json`: the declarations Comparator checks.
- `formalization.yaml`: provenance, automation, fidelity and review metadata.

## Checks

```text
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
(cd docbuild && lake build Erdos1218:docs)
```

`lake comparator` needs Lean `v4.35.0-rc2` or later and `bwrap`.

## Submission

Read the
[Palomar submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md),
then [open the submission form](https://submit.palomar-registry.org/) with the
full 40-character commit SHA.

## Citing

See [CITATION.cff](CITATION.cff), and name the commit you used.

## Licence and credits

Apache-2.0. Built from the
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) starter.
The proofs were developed with AI assistance from Claude and ChatGPT.
