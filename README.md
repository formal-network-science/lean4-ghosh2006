# Ghosh, Boyd 2006, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-ghosh2006/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-ghosh2006/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Arpita Ghosh and Stephen Boyd (2006), "Growing Well-connected Graphs", Proceedings of the
45th IEEE Conference on Decision and Control, 6605–6611, <https://doi.org/10.1109/cdc.2006.377282>. It belongs to
the hub [lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity)
(Connectivity optimization), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The algebraic connectivity of a graph is the second smallest eigenvalue `λ₂` of its Laplacian matrix `L`. The paper
asks which `k` edges, from a set of candidates, increase it the most. It relaxes the problem to a semidefinite
program, and proposes a greedy heuristic: add, one at a time, the candidate edge `(i, j)` with the largest
`(v_i - v_j)²`, where `v` is a unit eigenvector for `λ₂`, the Fiedler vector. For one new edge with edge vector `a`, it
bounds `λ₂(L + a aᵀ)` from both sides by increasing functions of `(v_i - v_j)²`.

Every mathematical claim of the paper is formalized and proved, and so is every result of other works that it cites
for them. Nothing is assumed. The claims that do not hold as printed are proved in the closest correct form, with a
theorem that refutes the printed one. The numerical examples are not formalized.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section I: the algebraic connectivity, cuts, the mixing rate, the problem | proved |
| Section II: the convex relaxation and the semidefinite program | proved |
| Section III: the greedy heuristic and the derivative of `λ₂` | proved; the supergradient, one more edge and the number of edges needed in corrected form (E1 to E3) |
| Section III.B: graphs that are not connected; the bounds for one more edge | the bounds are proved as printed; the claim on components, the interlacing and the secular equation in corrected form (E4 to E6) |
| Sections III.C and III.D: spectral partitioning and linear embedding | proved |
| Section V: costs, and the removal of edges | proved |
| Sections III.A and IV: numerical methods and examples | not formalized |

## Main results

`G` is a graph with `n` nodes and Laplacian matrix `L`, with eigenvalues `0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n`, and `λ₂` is isolated if
`λ₁ < λ₂ < λ₃`. All of these are in the Challenge, [`palomar/Ghosh2006/Challenge.lean`](palomar/Ghosh2006/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| §I | [`algebraicConnectivity_le_cut`](Ghosh2006/Introduction/Connectivity.lean#L47) | `λ₂ ≤ n \|E_c\| / (\|X\| \|Xᶜ\|)`, for the set `E_c` of the edges between a set `X` of nodes and its complement |
| §I | [`mixing_rate`](Ghosh2006/Introduction/Mixing.lean#L42) | `λ₂` is the mixing rate of the Markov chain with unit rates on the edges |
| (3) | [`boolean_form`](Ghosh2006/Introduction/Problem.lean#L86) | the problem in Boolean variables |
| (5) | [`relaxation`](Ghosh2006/Relaxation/Relaxation.lean#L56) | the convex relaxation has a solution, and its value is an upper bound |
| (6) | [`semidefinite_program`](Ghosh2006/Relaxation/Relaxation.lean#L138) | the semidefinite program with the same value |
| §II | [`concaveOn_relaxedValue`](Ghosh2006/Relaxation/Relaxation.lean#L150) | the value of the relaxation is a concave function of `k` |
| (7) | [`partial_derivative`](Ghosh2006/Heuristic/Derivative.lean#L195) | if `λ₂` is isolated, it is an analytic function of the weights of the edges, with the partial derivatives `(v_i - v_j)²` |
| §III | [`isGreedyChoice_iff`](Ghosh2006/Heuristic/Derivative.lean#L211) | the heuristic chooses the edge with the largest increase of `λ₂` to first order |
| §III | [`least_edges_to_increase`](Ghosh2006/Heuristic/Multiplicity.lean#L174), [`greedy_multiplicity`](Ghosh2006/Heuristic/Multiplicity.lean#L247) | if `λ₂ > 0` has multiplicity `r` and the graph is not complete, then `r` is the least number of new edges that increase it, and the number that the heuristic needs if all the candidates together increase it |
| §III.B.1 | [`greedy_connects`](Ghosh2006/Heuristic/Components.lean#L95), [`greedy_components`](Ghosh2006/Heuristic/Components.lean#L179) | on a graph with `r` components, the heuristic joins two components at each step, and connects the graph with the edge number `r - 1`, if the candidates can connect it |
| (8) | [`lower_bound`](Ghosh2006/Heuristic/Bounds.lean#L266) | `λ₂(L + a aᵀ) ≥ λ₂ + (v_i - v_j)² / (6 / (λ₃ - λ₂) + 3/2)`, if `λ₂` is isolated |
| (9) | [`upper_bound`](Ghosh2006/Heuristic/Bounds.lean#L277) | `λ₂(L + a aᵀ) ≤ λ₂ + (v_i - v_j)² / (1 + (2 - (v_i - v_j)²) / (λ_n - λ₂))`, if `λ₂` is isolated |
| (10) | [`weak_upper_bound`](Ghosh2006/Heuristic/Bounds.lean#L287) | `λ₂(L + a aᵀ) ≤ λ₂ + (v_i - v_j)²` |
| (11) | [`secular_equation`](Ghosh2006/Heuristic/Secular.lean#L218) | a number that is not an eigenvalue of `L` is an eigenvalue of `L + a aᵀ` exactly when it is a root of the secular equation |
| (13) | [`linear_embedding`](Ghosh2006/Heuristic/Embedding.lean#L48) | the least sum of squares of the lengths of the edges in an embedding in the line is `λ₂` |
| (14) | [`budget_relaxation`](Ghosh2006/Extensions.lean#L26) | the relaxation of the problem with costs |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Ghosh2006/REPORT.md),
Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E1 | The supergradient inequality `λ₂(L + Y) ≤ λ₂(L) + Tr(Y vvᵀ)` does not hold "for any symmetric matrix `Y`" ([`supergradient_fails`](Ghosh2006/Heuristic/Supergradient.lean#L74)); it holds for the matrices that the paper uses |
| E2 | One edge can increase `λ₂` when `λ₂` is not isolated, if `λ₁ = λ₂` ([`not_isolated_fails`](Ghosh2006/Heuristic/Counterexamples.lean#L19)) |
| E3 | "Exactly `r` edges" is the least number, not the number for any choice of edges ([`multiplicity_edges_not_enough`](Ghosh2006/Heuristic/Counterexamples.lean#L72)) |
| E4 | On a graph that is not connected, the heuristic can choose an edge inside a component ([`greedy_connects_fails`](Ghosh2006/Heuristic/Counterexamples.lean#L103)) |
| E5, E6 | The interlacing need not be strict, and the eigenvalues other than `0` need not be roots of the secular equation ([`strict_interlacing_fails`](Ghosh2006/Heuristic/Counterexamples.lean#L139), [`secular_roots_fails`](Ghosh2006/Heuristic/Counterexamples.lean#L176)) |
| E7 | The proofs of the bounds (8) and (9) rest on E5 and E6; the bounds hold |

The full list is in [`REPORT.md`](docs/Ghosh2006/REPORT.md), Sections 3 to 5. Where the paper gives an argument, the
formal proof follows it, except where it repairs a step that fails (Section 7).

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the modules it uses from the
  libraries it requires beyond Mathlib, depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
  and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's argument cites. The
  differences are recorded with their reasons in
  [`route_differences.tsv`](docs/Ghosh2006/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the paper and
  the sources by AI reviewers other than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs and their Laplacian matrices, the spectral theorem, analytic functions, the matrix exponential |
| [lean4-fiedler1973](https://github.com/formal-network-science/lean4-fiedler1973) (`Fiedler1973`) | the results of Fiedler (1973) on the algebraic connectivity, and Courant's theorem |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-connectivity](https://github.com/formal-network-science/lean4-netsci-connectivity) (`NetSciConnectivity`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Ghosh2006/`](palomar/Ghosh2006): [`Challenge.lean`](palomar/Ghosh2006/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Ghosh2006/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Ghosh2006/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Ghosh2006/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Ghosh2006/`](Ghosh2006) | the paper's library: `Defs` (the definitions of the Challenge), `Spectrum` (eigenvalues in increasing order), `Introduction` (Section I), `Relaxation` (Section II), `Heuristic` (Section III), `Extensions` (Section V) |
| [`Ghosh2006/Basic/`](Ghosh2006/Basic) | general mathematics, in Mathlib's namespaces |
| [`Ghosh2006/External/`](Ghosh2006/External) | the cited results, one directory for each source |
| [`palomar/Ghosh2006/`](palomar/Ghosh2006) | the Palomar submission |
| [`docs/Ghosh2006/`](docs/Ghosh2006) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Mosk-Aoyama (2008) proved that the problem is NP-hard. Kolla and others (2010), and later works, gave algorithms with
  guarantees that solve the relaxation or a relative of it. No bound on how far the greedy heuristic can be from the
  optimal value of `λ₂` was found.
- Maas (1987), which the paper does not mention, introduced the choice of one edge by the Fiedler vector, with a lower
  bound that is at least (8). The library has a simpler one that is also at least (8), [`lower_bound_sharper`](Ghosh2006/Heuristic/Bounds.lean#L334).
- No other formalization of the paper was found. The full account, with sources, is in
  [`REPORT.md`](docs/Ghosh2006/REPORT.md), Section 10; what could come next is in its Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le,
  who maintains it. Details in [`CREDITS.md`](docs/Ghosh2006/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
