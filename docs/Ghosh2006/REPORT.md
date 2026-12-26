# Audit of the paper and the formalization

Paper: A. Ghosh, S. Boyd, *Growing Well-connected Graphs*, Proceedings of the 45th IEEE Conference on Decision
and Control (2006), 6605–6611, <https://doi.org/10.1109/cdc.2006.377282>. The audit was made against the
published version, a PDF of seven pages; no TeX source is available. The paper has no numbered theorem: its
claims are in its text and in the displays (1) to (14). They are named here after their place.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved. Those that do not hold as printed are proved in the
  closest correct form, and a theorem refutes the printed one (Section 3).
- Every result of other works that the claims cite is proved, in
  [`Ghosh2006/External/`](../../Ghosh2006/External) (Section 2). Nothing is assumed.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks that every declaration of the library depends only on
  [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice)
  and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- Where the paper gives an argument, the proof follows it, except for the departures of Section 7, which repair
  steps that fail.

Notation: `L` is the Laplacian matrix of a graph with `n` nodes and eigenvalues `0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n`; `v` is a
Fiedler vector, a unit eigenvector for `λ₂` orthogonal to the vector `1` of all ones; `a` is the edge vector of a
new edge between `i` and `j`; `d₁ ≤ d₂ ≤ … ≤ d_n` are the eigenvalues of `L + a aᵀ`; `δ = λ₃ - λ₂`.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Claims that are false as printed | the supergradient inequality "for any symmetric matrix `Y`" (E1); one edge "cannot increase `λ₂`" when `λ₂` is not isolated (E2); the heuristic "always" joins two components of a graph that is not connected (E4); the strict interlacing `λ_i < d_i < λ_{i+1}` (E5); the eigenvalues `d₂, …, d_n` "are" the roots of the secular equation (11) (E6) |
| Claim that needs a precise reading | "exactly `r` edges" is the least number of edges, and the number that the heuristic needs, but not any `r` edges are enough (E3) |
| Gap in a proof | the proofs of the bounds (8) and (9) rest on E5 and E6; both bounds hold (E7) |
| Imprecise reformulation | with costs, "choose `k` of the `y_l`" (E8) |
| Missing hypotheses | Section 4 |
| Hypotheses that are not needed | Section 5 |
| Use of cited results | the paper drops a condition of its sources for the interlacing and the secular equation (Section 2, E5, E6) |
| Misprints | E9 |

The main results stand: the convex relaxation and its semidefinite program, the derivative (7) behind the
heuristic, and the three bounds (8), (9) and (10) on `λ₂` after one more edge.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| `λ₂` is monotone in the edge set | §I | [Fie73], Corollary 3.2 | [`External.Fiedler1973.corollary3_2`](../../Ghosh2006/External/Fiedler1973/Connectivity.lean#L20) | the source's, from lean4-fiedler1973 |
| `λ₂ > 0` exactly for connected graphs | §I | [Fie73], introduction | [`External.Fiedler1973.algebraicConnectivity_eq_zero_iff`](../../Ghosh2006/External/Fiedler1973/Connectivity.lean#L27) | the source's, from lean4-fiedler1973 |
| `λ₂` is at most the edge density of every cut | §I | [FKP03], abstract | [`External.FallatKirklandPati2003.algebraicConnectivity_le_edgeDensity`](../../Ghosh2006/External/FallatKirklandPati2003/EdgeDensity.lean#L28) | that of Mohar (1992), Proposition 2.1: the quadratic form at the vector that is constant on the two sides |
| The distance to the uniform distribution decays at the rate `λ₂` | §I, the mixing rate | [SBXD], Section 1.1, without a proof | [`External.SunBoydXiaoDiaconis2006.totalVariation_le`](../../Ghosh2006/External/SunBoydXiaoDiaconis2006/MixingRate.lean#L86) | the formalization's: the Euclidean norm of `e^{-tL} z` decays like `e^{-λ₂t}` for `z` orthogonal to `1` |
| `λ₂(M)` is the minimum of `yᵀMy` over the unit vectors orthogonal to `1` | §II, §III.D | [HJ85], Section 4.2 | [`External.HornJohnson1985.second_smallest_isLeast`](../../Ghosh2006/External/HornJohnson1985/SecondEigenvalue.lean#L25) | the formalization's, from Courant's theorem in lean4-fiedler1973 |
| The pointwise infimum of concave functions is concave | §II | [BV04], Section 3.2.3 | [`External.BoydVandenberghe2004.concaveOn_of_isGLB`](../../Ghosh2006/External/BoydVandenberghe2004/PointwiseInfimum.lean#L20) | the source's |
| The optimal value of a convex program is a convex function of the bounds of its constraints | §II | [Lue69], Section 8.3, Proposition 1 | [`External.Luenberger1969.convexOn_primal`](../../Ghosh2006/External/Luenberger1969/PerturbationFunction.lean#L34) | the source's |
| Interlacing of the eigenvalues of `A` and `A + ρ z zᵀ` | §III, §III.B.2 | [BNS78], Theorem 1, which refers to other works for the proof | [`External.BunchNielsenSorensen1978.interlacing`](../../Ghosh2006/External/BunchNielsenSorensen1978/Interlacing.lean#L35), [`External.BunchNielsenSorensen1978.update_mulVec_ne`](../../Ghosh2006/External/BunchNielsenSorensen1978/Interlacing.lean#L70) | the formalization's, from Courant's theorem: the two matrices have the same form on the vectors orthogonal to `z` |
| The secular equation | §III.B.2 | [Gol73], Section 5 | [`External.Golub1973.det_diagonal_add`](../../Ghosh2006/External/Golub1973/SecularEquation.lean#L23), [`External.Golub1973.det_eq_zero_iff`](../../Ghosh2006/External/Golub1973/SecularEquation.lean#L51) | the source's: the diagonal matrix is a factor of the characteristic polynomial |

- The paper uses only the statements of these results.
- [FKP03] was read in its abstract only, and [HJ85] was not available; its statement is the one that the paper
  gives. The READMEs of the sources say so.
- The mixing rate is asserted in the paper without a citation. [SBXD], which the paper cites for related work,
  states the bound with `λ₂`. The definition of the mixing rate as the largest rate is the formalization's.
- Courant's theorem on the eigenvalues of a symmetric matrix, and the ordering of the eigenvalues, come from
  lean4-fiedler1973. They are used throughout.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| `L ⪰ 0`, `L 1 = 0`, and `L` is the sum of the matrices `a aᵀ` over the edges | §I | [`laplacian_spectrum`](../../Ghosh2006/Introduction/Laplacian.lean#L91), [`equation1`](../../Ghosh2006/Introduction/Laplacian.lean#L121), from Mathlib's `SimpleGraph.lapMatrix` |
| The multiplicity of the eigenvalue `0` is the number of components | §I | [`eigenMultiplicity_zero`](../../Ghosh2006/Introduction/Connectivity.lean#L39), from Mathlib |
| An isolated eigenvalue is an analytic function of the matrix | §III | [`analyticWithinAt_lam_two`](../../Ghosh2006/Heuristic/Derivative.lean#L102): a simple root of the characteristic polynomial, by the implicit function theorem |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| [Fie73] | §I | correct |
| [FKP03] | §I | correct, for sets `X` that are neither empty nor `V`: a proper subset can be empty (Section 4) |
| [HJ85], Section 4.2 | §II | correct: `L(x)` is positive semidefinite on the feasible set, so that `1` is an eigenvector for `λ₁` |
| [BV04], Section 3.2.3 | §II | correct |
| [Lue69] | §II | correct: the equality `1ᵀx = k` is two inequalities, with bounds linear in `k` |
| [BNS78], the multiplicity | §III | correct for the least number of edges (E3) |
| [BNS78] and [Gol73], (11) | §III.B.2 | applied without their condition that no entry of the vector is `0` (E6) |
| The interlacing | §III.B.2 | the strict inequalities are applied without the same condition (E5) |

The other citations give context: [Chu97], [PSL90] (partitioning), [Dem97], [KCH02] (computing eigenvectors),
[Vaz03] (rounding), and the related work [DM05], [Fie93], [FK98], [GHW05], [Guo06], [KM06].

## 3. Errors and gaps in the paper

### E1. The supergradient "for any symmetric matrix" (§III)

"If `v` is an eigenvector with unit norm corresponding to `λ₂`, then `vvᵀ` is a supergradient of `λ₂` at `L`,
i.e., for any symmetric matrix `Y`, `λ₂(L + Y) ≤ λ₂(L) + Tr(Y vvᵀ)`."

The second smallest eigenvalue is not a concave function of the symmetric matrix, and the inequality fails. On
the path of three nodes, whose eigenvalues are `0, 1, 3`, take `Y = 1 1ᵀ`: the eigenvalues of `L + Y` are
`1, 3, 3`, so the left-hand side is `3`, while the right-hand side is `1 + (1ᵀv)² = 1` ([`supergradient_fails`](../../Ghosh2006/Heuristic/Supergradient.lean#L74)).

The inequality holds in the cases that the paper uses:

- for `Y 1 = 0`, if the right-hand side is not negative ([`supergradient`](../../Ghosh2006/Heuristic/Supergradient.lean#L21)), in particular when `L + Y` is positive
  semidefinite, as for every new edge and every change of the weights that keeps them nonnegative;
- for every `Y`, if `λ₂(M)` is replaced by the expression of §II, `min {yᵀMy | ‖y‖ = 1, 1ᵀy = 0}`
  ([`supergradient_min`](../../Ghosh2006/Heuristic/Supergradient.lean#L31)).

The derivative (7) and the bound (10) are not affected. For a graph that is not connected, where `λ₂ = 0`, the
inequality also needs `v` orthogonal to `1` (Section 4).

### E2. One edge when `λ₂` is not isolated (§III)

"When `λ₂` is not isolated, adding a single edge cannot increase `λ₂`." The paper calls `λ₂` isolated if
`λ₁ < λ₂ < λ₃`. If `λ₁ = λ₂ < λ₃`, the graph has two components, and an edge between them increases `λ₂` from `0`
([`not_isolated_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L19): three nodes and one edge). If `λ₂ = λ₃`, the claim holds
([`algebraicConnectivity_addEdges_singleton`](../../Ghosh2006/Heuristic/Multiplicity.lean#L37)). The next sentence of the paper, on the multiplicity, has the
condition `λ₂ > 0`.

### E3. "Exactly `r` edges" (§III)

"If `λ₂ > 0` has multiplicity `r`, exactly `r` edges need to be added before `λ₂` increases from its current
value." This holds for the least number of edges: fewer than `r` edges leave `λ₂` unchanged, and some `r` edges
increase it, unless the graph is complete ([`least_edges_to_increase`](../../Ghosh2006/Heuristic/Multiplicity.lean#L174)). It also holds for the heuristic: if the
candidate edges, all added, increase `λ₂`, then `λ₂` increases with the edge number `r` that the heuristic adds
([`greedy_multiplicity`](../../Ghosh2006/Heuristic/Multiplicity.lean#L247)). It does not hold for any `r` edges. A star
with four leaves has `λ₂ = 1` with multiplicity `3`, and the three edges between three of the leaves leave
`λ₂ = 1` ([`multiplicity_edges_not_enough`](../../Ghosh2006/Heuristic/Counterexamples.lean#L72)). A set of new edges increases `λ₂` exactly when no Fiedler vector has
equal values at the ends of each of its edges ([`algebraicConnectivity_lt_addEdges_iff`](../../Ghosh2006/Heuristic/Multiplicity.lean#L208)).

### E4. The heuristic on a graph that is not connected (§III.B.1)

"Suppose a graph is disconnected. Then the local heuristic applied to this graph always chooses an edge that
connects two connected components." The argument of the paper finds a pair of nodes of different components with
`(v_i - v_j)² > 0`, but the heuristic chooses among the candidate edges, which need not include such a pair. Take
the nodes `0` and `1`, the path `2 - 3 - 4`, and the candidates `(0, 1)` and `(2, 4)`. The vector `(3, 3, -2, -2, -2)`,
divided by its norm, is a Fiedler vector with the value `0` of `(v_i - v_j)²` at both candidates, so the heuristic
can choose `(2, 4)`, inside a component, although `(0, 1)` joins two ([`greedy_connects_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L103)).

The claim holds if the graph is connected once all the candidate edges are added ([`greedy_connects`](../../Ghosh2006/Heuristic/Components.lean#L95)), which is
the case of interest, since otherwise `λ₂` stays `0`. Under the same condition, `λ₂` changes from `0` with the
edge number `r - 1` ([`greedy_components`](../../Ghosh2006/Heuristic/Components.lean#L179)).

### E5. The strict interlacing (§III.B.2)

"By eigenvalue interlacing, `λ_i < d_i < λ_{i+1}`, `i = 2, …, n - 1`." The paper assumes that the eigenvalues of `L`
are distinct. The strict inequalities hold if, moreover, no entry `u₂, …, u_n` of `u = Qᵀa` is `0`, which is the
condition of Theorem 1 of [BNS78], and can fail otherwise. The path of three nodes has the eigenvalues `0, 1, 3`,
and closing the triangle gives `0, 3, 3`: `d₂ = λ₃` ([`strict_interlacing_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L139)). In general
`λ_i ≤ d_i ≤ λ_{i+1}`, with strict inequalities under that condition ([`interlacing`](../../Ghosh2006/Heuristic/Secular.lean#L198)).

### E6. The roots of the secular equation (§III.B.2, equation (11))

"The remaining `n - 1` eigenvalues of `L + a aᵀ` are the `n - 1` roots of the secular equation." This has the same
missing condition. For the graph on the nodes `0, …, 4` with the edges `01, 02, 03, 04, 12, 13` and the new edge
`23`, the eigenvalues of `L` are `0, 1, 2, 4, 5`, those of `L + a aᵀ` are `0, 1, 4, 4, 5`, and `u₃` is the only entry of
`u` that is not `0`, so that (11) is `2 / (d - 2) = 1`, with the single root `4` ([`secular_roots_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L176)). What holds
in general is that a number that is not an eigenvalue of `L` is an eigenvalue of `L + a aᵀ` exactly when it is a root
of (11); with the condition, the roots are `d₂, …, d_n` ([`secular_equation`](../../Ghosh2006/Heuristic/Secular.lean#L218)).

### E7. The proofs of the bounds (8) and (9) (§III.B.2)

Both proofs take `d₂` strictly between `λ₂` and `λ₃`, as the root of (11) there, which E5 and E6 do not allow. The
bounds hold as printed ([`lower_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L266), [`upper_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L277)). The repair keeps the paper's argument:

- For `u₂ ≠ 0`, a number `d` between `λ₂` and `λ₃` satisfies `d ≤ d₂` if and only if the sum of (11) at `d` is at least
  `1` ([`one_le_secularSum_iff`](../../Ghosh2006/Heuristic/Secular.lean#L285)), also when `d₂ = λ₃`.
- For `u₂ = 0`, the lower bound is `λ₂ ≤ d₂`, and the upper bound is that of the supergradient.

### E8. The problem with costs (§V)

"Changing variables to `y_l = c_l x_l`, the problem is to choose `k` of the `y_l` to maximize …". In these variables
the constraints of (14) are `1ᵀy ≤ k` and `y_l ∈ {0, c_l}` ([`budget_substitution`](../../Ghosh2006/Extensions.lean#L43)): the number `k` bounds the total
cost, not the number of edges. The heuristic that follows, which adds edges while the total cost allows it, uses
the right constraint.

### E9. Misprints

- §I: "if `G₁ = (V, E₁)` and `G = (V, E₂)`": the second graph is `G₂`. "Mutiplicity".
- §II: "set the largest `y_l` to 1": the variable of (5) is `x_l`.
- §II: "the solution to (5) is a concave function of `k`": its optimal value is.
- Equation (10), first line: `λ₂(L) + vᵀ(L + a aᵀ)v` should be `λ₂(L) + vᵀ(a aᵀ)v`. The second line is right.
- §III.B.2: "`‖u‖ = 2`" should be `‖u‖² = 2`. The conclusion `∑_{i ≥ 3} u_i² ≤ 2` is right.
- §III.C: a node with a large positive or a large negative `v_i` is said to belong strongly in `N₁` or `N₂`. The
  order is reversed: `N₁` is the set of the nodes with `v_i < 0`.
- §III.D: "0 mean and unit variance" is made precise as `1ᵀx = 0`, `xᵀx = 1`; the variance is then `1/n`.
- §V: the objective of (14) has `L` in the place of `L_base`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| §I, the bound over the cuts | `X` is not empty; the paper asks for a proper subset | the denominator `\|X\| \|Xᶜ\|` is `0` | [`algebraicConnectivity_le_cut`](../../Ghosh2006/Introduction/Connectivity.lean#L47) |
| §III, the supergradient | `Y 1 = 0`, and `λ₂(L) + Tr(Y vvᵀ) ≥ 0` | E1; with `n = 2`, `L = 0` and `Y = -a aᵀ`, `v = (1, -1)/√2`, it says `0 ≤ -2` | [`supergradient`](../../Ghosh2006/Heuristic/Supergradient.lean#L21) |
| §III, the supergradient | `v` is orthogonal to `1` when `λ₂ = 0` | two nodes without an edge, `Y = a aᵀ`, `v = (1, 0)`: `2 ≤ 1` | [`IsFiedlerVector`](../../palomar/Ghosh2006/Challenge.lean#L79) |
| §III, one more edge | `λ₂ = λ₃` | E2 | [`algebraicConnectivity_addEdges_singleton`](../../Ghosh2006/Heuristic/Multiplicity.lean#L37) |
| §III, `r` edges | the graph is not complete | a complete graph has no edge to add | [`least_edges_to_increase`](../../Ghosh2006/Heuristic/Multiplicity.lean#L174) |
| §III.B.1 | the graph with all the candidate edges is connected | E4 | [`greedy_connects`](../../Ghosh2006/Heuristic/Components.lean#L95), [`greedy_components`](../../Ghosh2006/Heuristic/Components.lean#L179) |
| §III.B.2, strict interlacing and (11) | `u₂, …, u_n` are not `0`, a sufficient condition | E5, E6 | [`interlacing`](../../Ghosh2006/Heuristic/Secular.lean#L198), [`secular_equation`](../../Ghosh2006/Heuristic/Secular.lean#L218) |
| §III.C and §III.D | the pair is the farthest of all pairs, not only of the candidates | the path of six nodes `0, …, 5` with the single candidate `(0, 2)`: both nodes are on one side, and `(0, 5)` is the farthest pair | [`partition_sides`](../../Ghosh2006/Heuristic/Embedding.lean#L30) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| (8), (9) | that the eigenvalues other than `λ₂` are distinct; the paper says so for its bound | left out |
| (8), (9) | that the graph is connected: `λ₁ < λ₂` says so | left out of the library's [`lower_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L266) and [`upper_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L277), kept in the Challenge |
| (10) | that `λ₂` is isolated and the graph connected | left out of [`weak_upper_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L287) |
| §III.B.2, interlacing | that `L` is positive semidefinite with `L 1 = 0` | left out of the library's [`interlacing`](../../Ghosh2006/Heuristic/Secular.lean#L198), kept in the Challenge |
| §III, the supergradient | that `L` is positive semidefinite: symmetric with `L 1 = 0` is enough | left out of the library's [`supergradient`](../../Ghosh2006/Heuristic/Supergradient.lean#L21), kept in the Challenge |
| §V, the relaxation with costs | that the costs are positive | left out of [`budget_relaxation`](../../Ghosh2006/Extensions.lean#L26) |

## 6. How the formalization reads the paper

- *Graphs.* Mathlib's `SimpleGraph` on a finite type `V`, with the Laplacian matrix `SimpleGraph.lapMatrix` over the
  reals. Edges are unordered pairs, `Sym2 V`. The direction of an edge vector does not matter, since only `a aᵀ` is
  used.
- *Eigenvalues.* `λ_k(M)` is `lam`, the `k`th smallest eigenvalue, counted with multiplicity. Mathlib lists
  the eigenvalues in decreasing order.
- *Isolated.* `λ₁ < λ₂ < λ₃`, as in the paper. With two nodes there is no `λ₃`, and it means `λ₁ < λ₂`
  ([`Isolated`](../../palomar/Ghosh2006/Challenge.lean#L51)).
- *Fiedler vector.* A unit eigenvector for `λ₂` that is orthogonal to `1` ([`IsFiedlerVector`](../../palomar/Ghosh2006/Challenge.lean#L79)). If `λ₂ > 0`,
  every eigenvector for `λ₂` is orthogonal to `1`. If `λ₂ = 0`, the paper excludes the multiples of `1`, and the
  choices of the heuristic are the same for the two conventions ([`isGreedyChoice_iff_not_multiple`](../../Ghosh2006/Heuristic/Derivative.lean#L235)).
- *The heuristic.* A choice is any candidate with the largest `(v_i - v_j)²` for some Fiedler vector
  ([`IsGreedyChoice`](../../palomar/Ghosh2006/Challenge.lean#L118)), and a run is any sequence of such choices ([`GreedyRun`](../../palomar/Ghosh2006/Challenge.lean#L123)). The statements hold for every
  choice and every run, however ties are resolved.
- *Mixing rate.* The largest `r` such that the total variation distance from the uniform distribution at time `t` is
  at most `C e^{-rt}` for every initial distribution, with one constant `C` ([`mixing_rate`](../../Ghosh2006/Introduction/Mixing.lean#L42)). The chain is the
  solution of `p' = -L p` ([`distributionAt_spec`](../../Ghosh2006/Introduction/Mixing.lean#L19)).
- *Problems and optimal values.* The feasible sets are sets of vectors indexed by the candidate edges. "Solution"
  is a point where the maximum is attained; (5) has one for `0 ≤ k ≤ m_c` ([`relaxation`](../../Ghosh2006/Relaxation/Relaxation.lean#L56)). The number `k` of (5) is
  real, so that the optimal value can be concave in it.
- *The semidefinite program (6).* `⪯` is the order of the positive semidefinite cone. The equivalence behind (6) is
  that `s (I - 11ᵀ/n) ⪯ L(x)` if and only if `s ≤ λ₂(L(x))` ([`semidefinite_program`](../../Ghosh2006/Relaxation/Relaxation.lean#L138)).
- *Analytic.* `λ₂` is analytic at `L` within the set of the symmetric matrices, and the function of the weights `x`
  is analytic at `x`.
- *"The largest predicted increase"* (§III). The largest derivative at `0` of `t ↦ λ₂(L + t a aᵀ)`
  ([`isGreedyChoice_iff`](../../Ghosh2006/Heuristic/Derivative.lean#L211)).
- *Spectral partitioning* (§III.C). The remark that the heuristic joins nodes that belong most strongly to different
  sides is read as: a pair of nodes with the largest `(v_i - v_j)²` of all pairs has one node on each side.
- *Removing edges* (§V). Removing an edge lowers `λ₂` by at least `(v_i - v_j)²`, and this is the decrease to first
  order when `λ₂` is isolated ([`removal`](../../Ghosh2006/Extensions.lean#L103)).

Corrected forms: E1, E2, E4, E5 and E6 as described there, and the reading of E3.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| §III.B.1, the chosen edge joins two components | some pair of nodes has `(v_i - v_j)² > 0` | if every candidate edge had the value `0`, `v` would be constant on the graph with all the candidate edges, which is connected | the pair need not be a candidate | E4 |
| §III.B.2, the step "then `d ≤ d₂`" | stated without a reason, for `d₂` as the root of (11) in `(λ₂, λ₃)` | the sum of (11) is decreasing there, which gives the step if `d₂ < λ₃`; if `d₂ = λ₃`, the sum has no root there, and is greater than `1` by the intermediate value theorem | `d₂ = λ₃` can occur | E5, E7 |
| (9) | the relation `d₂ = λ₂ + u₂² / (1 + ∑_{i ≥ 3} u_i² / (λ_i - d₂))` | the corresponding inequality for every `d` between `λ₂` and `d₂` | at `d₂ = λ₃` the relation has no meaning | E5, E7 |
| (8) and (9), for `u₂ = 0` | not treated | (8) is `λ₂ ≤ d₂`; (9) is the inequality of the supergradient | then `d₂ = λ₂` is not a root of (11) | E6, E7 |

For the following claims the paper gives no argument, and the argument is the formalization's:

| Claim | Argument |
| --- | --- |
| §I, the mixing rate | the bound of [SBXD]; the distribution `(1 + v) / n` shows that no larger rate is possible |
| §II, the program (6) | `yᵀ(I - 11ᵀ/n)y` is the square of the norm of the part of `y` orthogonal to `1` |
| §II, solutions of (5) are not Boolean in general | three nodes without edges and `k = 1`: the weight `1/3` on each pair gives `λ₂ = 1`, one edge gives `0` |
| §III, the supergradient | Courant's theorem on the plane of `1` and `v` |
| §III, `λ₂` is analytic | the implicit function theorem at a simple root of the characteristic polynomial |
| §III, the least number of edges | interlacing, once for each edge; each of the `r` edges lowers the multiplicity by one, those of the heuristic too. The paper cites [BNS78] |
| (12) | elementary algebra |
| §V, costs and removal | the chain rule; the expression for `λ₂` of §II |

## 8. What each result depends on

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `eq:1` | [`equation1`](../../Ghosh2006/Introduction/Laplacian.lean#L121) | none |
| `intro:one` | [`laplacian_mulVec_one`](../../Ghosh2006/Introduction/Laplacian.lean#L87) | none |
| `intro:psd` | [`laplacian_spectrum`](../../Ghosh2006/Introduction/Laplacian.lean#L91) | none |
| `intro:monotone` | [`algebraicConnectivity_mono`](../../Ghosh2006/Introduction/Connectivity.lean#L23) | [Fie73], monotonicity |
| `intro:connected` | [`algebraicConnectivity_pos_iff`](../../Ghosh2006/Introduction/Connectivity.lean#L32) | [Fie73], connectedness |
| `intro:components` | [`eigenMultiplicity_zero`](../../Ghosh2006/Introduction/Connectivity.lean#L39) | none |
| `intro:cut` | [`algebraicConnectivity_le_cut`](../../Ghosh2006/Introduction/Connectivity.lean#L47) | [FKP03] |
| `intro:chain` | [`distributionAt_spec`](../../Ghosh2006/Introduction/Mixing.lean#L19) | none |
| `intro:mixing` | [`mixing_rate`](../../Ghosh2006/Introduction/Mixing.lean#L42) | [HJ85], [SBXD] |
| `eq:2:le` | [`exists_optimal_card_eq`](../../Ghosh2006/Introduction/Problem.lean#L18) | [Fie73], monotonicity |
| `eq:3` | [`boolean_form`](../../Ghosh2006/Introduction/Problem.lean#L86) | none |
| `I.A:search` | [`ncard_booleanFeasible`](../../Ghosh2006/Introduction/Problem.lean#L93) | none |
| `II:psd` | [`posSemidef_weightedLaplacian`](../../Ghosh2006/Relaxation/WeightedLaplacian.lean#L31) | none |
| `II:courant` | [`lam_two_weightedLaplacian_isLeast`](../../Ghosh2006/Relaxation/Concave.lean#L19) | [HJ85] |
| `II:concave` | [`concaveOn_lam_two`](../../Ghosh2006/Relaxation/Concave.lean#L27) | [HJ85], [BV04] |
| `eq:5` | [`relaxation`](../../Ghosh2006/Relaxation/Relaxation.lean#L56) | none |
| `eq:6` | [`semidefinite_program`](../../Ghosh2006/Relaxation/Relaxation.lean#L138) | [HJ85] |
| `II:boolean` | [`boolean_solution`](../../Ghosh2006/Relaxation/Relaxation.lean#L68) | none |
| `II:not-boolean` | [`exists_no_boolean_solution`](../../Ghosh2006/Relaxation/NotBoolean.lean#L64) | [HJ85] |
| `II:concave-k` | [`concaveOn_relaxedValue`](../../Ghosh2006/Relaxation/Relaxation.lean#L150) | [HJ85], [BV04], [Lue69] |
| `III:supergradient` | [`supergradient`](../../Ghosh2006/Heuristic/Supergradient.lean#L21) | none |
| `III:supergradient:min` | [`supergradient_min`](../../Ghosh2006/Heuristic/Supergradient.lean#L31) | none |
| `III:supergradient:fails` | [`supergradient_fails`](../../Ghosh2006/Heuristic/Supergradient.lean#L74) | [Fie73], connectedness |
| `III:unique` | [`fiedlerVector_unique`](../../Ghosh2006/Heuristic/Derivative.lean#L55) | none |
| `III:analytic` | [`analyticWithinAt_lam_two`](../../Ghosh2006/Heuristic/Derivative.lean#L102) | none |
| `III:dL` | [`weightedLaplacian_update`](../../Ghosh2006/Heuristic/Derivative.lean#L182) | none |
| `eq:7` | [`partial_derivative`](../../Ghosh2006/Heuristic/Derivative.lean#L195) | none |
| `III:greedy` | [`isGreedyChoice_iff`](../../Ghosh2006/Heuristic/Derivative.lean#L211) | none |
| `III:run` | [`exists_greedyRun`](../../Ghosh2006/Heuristic/Components.lean#L193) | none |
| `III:not-isolated` | [`algebraicConnectivity_addEdges_singleton`](../../Ghosh2006/Heuristic/Multiplicity.lean#L37) | [Fie73], monotonicity, [BNS78], interlacing |
| `III:not-isolated:fails` | [`not_isolated_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L19) | [HJ85] |
| `III:multiplicity` | [`least_edges_to_increase`](../../Ghosh2006/Heuristic/Multiplicity.lean#L174) | [HJ85], [Fie73], monotonicity, [Fie73], connectedness, [BNS78], interlacing |
| `III:multiplicity:greedy` | [`greedy_multiplicity`](../../Ghosh2006/Heuristic/Multiplicity.lean#L247) | [HJ85], [Fie73], monotonicity, [Fie73], connectedness |
| `III:multiplicity:any` | [`multiplicity_edges_not_enough`](../../Ghosh2006/Heuristic/Counterexamples.lean#L72) | [HJ85], [Fie73], monotonicity, [Fie73], connectedness |
| `III:multiplicity:iff` | [`algebraicConnectivity_lt_addEdges_iff`](../../Ghosh2006/Heuristic/Multiplicity.lean#L208) | [HJ85] |
| `III.B.1:kernel` | [`laplacian_mulVec_eq_zero_iff`](../../Ghosh2006/Heuristic/Components.lean#L19) | none |
| `III.B.1:basis` | [`componentVector_spec`](../../Ghosh2006/Heuristic/Components.lean#L33) | none |
| `III.B.1:edge` | [`greedy_connects`](../../Ghosh2006/Heuristic/Components.lean#L95) | [Fie73], connectedness |
| `III.B.1:edge:fails` | [`greedy_connects_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L103) | [Fie73], connectedness |
| `III.B.1:last` | [`greedy_components`](../../Ghosh2006/Heuristic/Components.lean#L179) | [Fie73], connectedness |
| `eq:8` | [`lower_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L266) | [Fie73], connectedness, [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `eq:9` | [`upper_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L277) | [Fie73], connectedness, [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `eq:10` | [`weak_upper_bound`](../../Ghosh2006/Heuristic/Bounds.lean#L287) | none |
| `III.B.2:interlacing` | [`interlacing`](../../Ghosh2006/Heuristic/Secular.lean#L198) | [BNS78], interlacing, [BNS78], strictness |
| `III.B.2:interlacing:fails` | [`strict_interlacing_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L139) | [Fie73], connectedness |
| `eq:11` | [`secular_equation`](../../Ghosh2006/Heuristic/Secular.lean#L218) | [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `eq:11:fails` | [`secular_roots_fails`](../../Ghosh2006/Heuristic/Counterexamples.lean#L176) | [Fie73], connectedness |
| `III.B.2:test` | [`one_le_secularSum_iff`](../../Ghosh2006/Heuristic/Secular.lean#L285) | [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `eq:12` | [`epsilon_spec`](../../Ghosh2006/Heuristic/Bounds.lean#L20) | none |
| `III.B.2:increasing` | [`bounds_strictMono`](../../Ghosh2006/Heuristic/Bounds.lean#L62) | none |
| `III.B.2:maximizes` | [`greedy_maximizes_bounds`](../../Ghosh2006/Heuristic/Bounds.lean#L298) | [Fie73], connectedness |
| `eq:8:sharper` | [`lower_bound_sharper`](../../Ghosh2006/Heuristic/Bounds.lean#L334) | [Fie73], monotonicity, [Fie73], connectedness, [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `eq:9:sharper` | [`lam_two_add_edgeMatrix_le_sum`](../../Ghosh2006/Heuristic/Bounds.lean#L184) | [BNS78], interlacing, [BNS78], strictness, [Gol73] |
| `III.C:sides` | [`partition_sides`](../../Ghosh2006/Heuristic/Embedding.lean#L30) | none |
| `eq:13:objective` | [`quad_laplacian`](../../Ghosh2006/Introduction/Laplacian.lean#L143) | none |
| `eq:13` | [`linear_embedding`](../../Ghosh2006/Heuristic/Embedding.lean#L48) | [HJ85] |
| `eq:13:trivial` | [`linear_embedding_trivial`](../../Ghosh2006/Heuristic/Embedding.lean#L63) | none |
| `eq:14` | [`budget_relaxation`](../../Ghosh2006/Extensions.lean#L26) | [HJ85] |
| `V:substitution` | [`budget_substitution`](../../Ghosh2006/Extensions.lean#L43) | none |
| `V:cost` | [`budget_partial_derivative`](../../Ghosh2006/Extensions.lean#L60) | none |
| `V:removal` | [`removal`](../../Ghosh2006/Extensions.lean#L103) | [HJ85] |

"none" means that the proof uses none of the cited results of Section 2. Courant's theorem and general lemmas on
eigenvalues and Laplacian matrices, from lean4-fiedler1973, are used throughout and are not listed. For (8) and (9),
Fiedler's theorem only shows that a graph with `λ₂ > 0` is connected. [`scripts/route_check.py`](../../scripts/route_check.py) compares the
results that each formal proof uses with those that the paper's argument cites ([`paper_routes.tsv`](paper_routes.tsv)). The
differences are in [`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

These are not mathematical claims with a precise statement:

- the examples of §IV and their figures, and the comparisons with the optimum and with random addition;
- §III.A: the cost `4/3 n³` of computing all the eigenvectors, and the accuracy and speed of the Lanczos algorithm and
  of multigrid methods;
- the sizes of the problems that solvers of semidefinite programs can treat, and the rounding heuristics of §II;
- that the first edges give the largest increase "to the extent to which the upper bound reflects the actual optimal
  value" (§II); the concavity behind it is [`concaveOn_relaxedValue`](../../Ghosh2006/Relaxation/Relaxation.lean#L150);
- that the problem is "a difficult combinatorial optimization" (abstract): the paper makes no claim on its complexity;
- the related work of §I.B, and the applications of the algebraic connectivity in §I.

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-26: arXiv, Crossref, the works that Semantic Scholar lists as
citing the paper, publishers' pages, GitHub, Mathlib's documentation and the Archive of Formal Proofs. The list of
OpenAlex, which is longer, could not be read. Works read only in part are marked. No erratum or later version of
the paper was found.

### Before the paper

- M. Fiedler, "Algebraic connectivity of graphs", Czechoslovak Mathematical Journal 23 (1973), 298–305,
  <https://doi.org/10.21136/CMJ.1973.101168>, introduced `λ₂` as a measure of connectivity, with its monotonicity in
  the edge set.
- C. Maas, "Transportation in graphs and the admittance spectrum", Discrete Applied Mathematics 16 (1987), 31–49,
  <https://doi.org/10.1016/0166-218X(87)90052-7>, asked which edge raises `λ₂` the most, and introduced the choice
  of the edge with the largest `|v_i - v_j|`. For one new edge `e`, with `t = (v_i - v_j)²`, the bounds are
  `min {λ₂ + ε t / (ε + 2 - t), λ₃ - ε} ≤ λ₂(G + e) ≤ min {λ₂ + t, λ₃}` for `ε > 0`. The upper bound contains (10),
  and with the best `ε` the lower bound is `λ₂ + S(δ)` of Section 11, which is at least (8). The paper does not
  mention this work. (Read in the abstract, and as three later works restate it: H. Wang and P. Van Mieghem (2008),
  D. Mosk-Aoyama (2008), both below, and S. Mackay and others (2021), <https://doi.org/10.1093/comnet/cnab005>.)
- J. R. Bunch, C. P. Nielsen and D. C. Sorensen (1978) and G. H. Golub (1973) are the sources of the interlacing and
  of the secular equation (Section 2).
- S. Fallat and S. Kirkland, "Extremizing algebraic connectivity subject to graph theoretic constraints", Electronic
  Journal of Linear Algebra 3 (1998), 48–74, <https://doi.org/10.13001/1081-3810.1014>, found the trees of a given
  order and diameter with the largest and the smallest `λ₂` (read in the abstract). The paper cites it.
- Y. Kim and M. Mesbahi, "On maximizing the second smallest eigenvalue of a state-dependent graph Laplacian", IEEE
  Transactions on Automatic Control 51 (2006), 116–120, <https://doi.org/10.1109/TAC.2005.861710>, and A. Das and
  M. Mesbahi (2005) maximized or constrained `λ₂` by semidefinite programs, for the positions of the nodes and for
  topologies of least power (read in summaries). The paper cites both.

The paper adds the choice of `k` edges among given candidates, its convex relaxation, the choice by the Fiedler
vector as a supergradient, repeated for `k` edges, and the closed forms (8) and (9).

### Concurrent work

- A. Ghosh and S. Boyd, "Upper bounds on algebraic connectivity via convex optimization", Linear Algebra and its
  Applications 418 (2006), 693–707, <https://doi.org/10.1016/j.laa.2006.03.006>, by the same authors, bounds `λ₂` over
  a family of graphs by the maximum over the convex hull of their Laplacian matrices (read in the abstract).
- J. Sun, S. Boyd, L. Xiao and P. Diaconis, SIAM Review 48 (2006), 681–699,
  <https://doi.org/10.1137/S0036144504443821>, choose weights on the edges that maximize `λ₂`, by a semidefinite
  program and its dual. The paper cites it.
- F. Göring, C. Helmberg and M. Wappler, "Embedded in the shadow of the separator", SIAM Journal on Optimization 19
  (2008), 472–501, <https://doi.org/10.1137/050639430>, study the dual of the same problem as an embedding (read in
  the abstract). The paper cites the preprint of 2005.

### Since the paper

On the problem:

- D. Mosk-Aoyama, "Maximum algebraic connectivity augmentation is NP-hard", Operations Research Letters 36 (2008),
  677–679, <https://doi.org/10.1016/j.orl.2008.09.001>, proved that the problem of the paper is NP-hard, also when
  every pair of nodes that are not adjacent is a candidate.
- A. Kolla, Y. Makarychev, A. Saberi and S.-H. Teng, "Subgraph sparsification and nearly optimal ultrasparsifiers",
  STOC 2010, 57–66, <https://doi.org/10.1145/1806689.1806699>, gave an algorithm with a guarantee. For an optimal value
  `OPT` and graphs of maximum degree `Δ`, it reaches a value of the order of `OPT²/Δ`, with at most `8k` weighted edges
  of total weight at most `k`. They also show that the relaxation can have a positive value when `OPT = 0`.
- B.-A. Manghiuc, P. Peng and H. Sun, "Augmenting the algebraic connectivity of graphs", ESA 2020,
  <https://doi.org/10.4230/LIPIcs.ESA.2020.70>, gave a faster algorithm with a guarantee of this kind.
- L. C. Lau and H. Zhou, "A spectral approach to network design", STOC 2020, <https://arxiv.org/abs/2003.07810>, round
  the relaxation, losing only a factor `1 - O(ε)`, when the budget is at least of the order of `n/ε²` edges, for a
  problem without a base graph.
- J. Lamperski, H. Yang and O. Prokopyev, "Simple randomized rounding for max-min eigenvalue augmentation", ICML 2025,
  <https://proceedings.mlr.press/v267/lamperski25a.html>, prove that randomized rounding reaches a quarter of the
  optimal value when the increase in the relaxation is large compared with `ln k`.
- P. Yalamanchili and A. Bhaskara, "Edge augmentation to improve algebraic connectivity", preprint of December 2026,
  <https://arxiv.org/abs/2612.09517>, claim a constant factor of the optimal value with `O(k)` new edges, when all
  pairs are candidates, and a family of connected graphs on which the relaxation exceeds the optimal value by a factor
  of the order of `n/k`.
- J. Perez Alvaro and J. Shen, "Asymptotically optimal edge placement for algebraic connectivity in cycle
  graphs", preprint of December 2026, <https://arxiv.org/abs/2612.13631>, claim the asymptotically best addition of a
  fixed number of edges to a cycle, and report that one run of the greedy heuristic stays far below it on a long cycle.
- Exact methods: N. Somisetty, H. Nagarajan and S. Darbha, "Optimal robust network design: formulations and algorithms
  for maximizing algebraic connectivity", IEEE Transactions on Control of Network Systems 12 (2025), 918–929,
  <https://doi.org/10.1109/TCNS.2024.3431408>, solve a mixed-integer semidefinite program by linear programs with
  cutting planes. D. Hendrych, M. Besançon and S. Pokutta, preprint of 2026, <https://arxiv.org/abs/2608.27024>, use
  branch and bound with first-order methods on a smoothed objective (both read in the abstract).

On the heuristic:

- H. Wang and P. Van Mieghem, "Algebraic connectivity optimization via link addition", BIONETICS 2008,
  <https://doi.org/10.4108/ICST.BIONETICS2008.4691>, compare it, for one edge and in experiments, with an edge between a
  node of least degree and a random node, and with a random edge.
- C. Justel, C. Rocha and E. Chaves, "Experiments with two heuristic algorithms for the maximum algebraic
  connectivity augmentation problem", Electronic Notes in Discrete Mathematics 55 (2016), 13–16,
  <https://doi.org/10.1016/j.endm.2016.10.004>, remark that the heuristic "does not guarantee an increase in the
  value of the algebraic connectivity" (the wording of their abstract for the workshop CTW 2016). This is so when
  `λ₂ > 0` is not isolated; E3 says after how many edges it does.
- Z. He, "Optimization of convergence rate via algebraic connectivity", preprint of 2019,
  <https://arxiv.org/abs/1912.06536>, proves a bound for the heuristic with respect to the function
  `vᵀ M v - θ vᵀ M² v` of the Laplacian matrix `M` of the added edges, an approximation of the increase of `λ₂`, under a
  condition on `θ` and `k` (Theorem 1). It is not a bound for `λ₂` itself.
- No bound on the ratio between the value of `λ₂` that the heuristic reaches and the optimal value was found.

On one more edge:

- I. C. F. Ipsen and B. Nadler, "Refined perturbation bounds for eigenvalues of Hermitian and non-Hermitian
  matrices", SIAM Journal on Matrix Analysis and Applications 31 (2009), 40–53, <https://doi.org/10.1137/070682745>,
  bound the smallest eigenvalue after a rank-one modification in terms of the gap to the next one (read in the
  abstract, and as a later paper restates the analogue for the largest eigenvalue). On the vectors orthogonal to `1`,
  a bound of this form is that of Maas with the best `ε`.
- Y. Kim, "Bisection algorithm of increasing algebraic connectivity by adding an edge", IEEE Transactions on Automatic
  Control 55 (2010), 170–174, <https://doi.org/10.1109/TAC.2009.2033763>, finds by bisection the edge whose addition
  or removal changes `λ₂` the most, at a cost that is close in practice to that of the greedy choice (read in the
  abstract).
- S. Kirkland, C. S. Oliveira and C. M. Justel, "On algebraic connectivity augmentation", Linear Algebra and its
  Applications 435 (2011), 2347–2356, <https://doi.org/10.1016/j.laa.2010.06.044>, add a graph `H` that is connected on
  its nodes: `λ₂` stays the same exactly when some Fiedler vector is constant on them. This is the case of
  [`algebraicConnectivity_lt_addEdges_iff`](../../Ghosh2006/Heuristic/Multiplicity.lean#L208) for such sets of edges.
- X. Song, C. Dalfó, M. À. Fiol and S. Zhang, "The algebraic connectivity and Laplacian spectral radius of token
  graphs", preprint of 2026, <https://arxiv.org/abs/2610.00500>, state that at least `r` edges are
  needed when `λ₂` has multiplicity `r` (Lemma 2.6), the first half of E3.

### Formalizations

- Mathlib has the Laplacian matrix of a graph, its semidefiniteness, and the dimension of its kernel.
- [lean4-fiedler1973](https://github.com/formal-network-science/lean4-fiedler1973), in Lean, has the paper of Fiedler,
  and is used here.
- The repository [ACMaxConjecture](https://github.com/MerLeanProver/ACMaxConjecture), in Lean, accompanies <https://arxiv.org/abs/2608.07360> on the largest `λ₂`
  among the graphs with `2(n - 2)` edges. It is independent of this work.
- For results used here, the Archive of Formal Proofs has the theorem of Courant and Fischer in Isabelle
  ([Two_Hermitian_Results](https://www.isa-afp.org/entries/Two_Hermitian_Results.html)), and
  [Flywheel](https://github.com/acomarce/Flywheel) has it in Lean, with inequalities of Weyl and Thompson (both by their
  descriptions). They were not used.
- No formalization of the paper, of its relaxation or of the secular equation was found.

## 11. What's next

### Open directions

- *A guarantee for the heuristic.* How small can the value of the greedy heuristic be compared with the optimal
  value, in terms of `n`, `k` or the relaxation, for a connected base graph or for a given rule for the ties?
  No answer for `λ₂` itself was found (Section 10). Without such a restriction the ratio is not bounded by a constant: from the
  graph without edges, with every pair a candidate and `k = n - 1`, every spanning tree is the result of a run, so
  that a run can end with the path, of value `2 (1 - cos (π / n))`, where the star has the value `1`. The bounds (8)
  and (9) compare the candidates for one step only through `(v_i - v_j)²`, and the lower bound is weak when
  `λ₃ - λ₂` is small.
- *The gap of the relaxation.* For which candidate sets and base graphs is the optimal value of (5) close to that of
  (3)? It can be positive when that of (3) is `0`, as for the graph without edges of [`exists_no_boolean_solution`](../../Ghosh2006/Relaxation/NotBoolean.lean#L64), and
  the preprint of Yalamanchili and Bhaskara claims a large gap for connected graphs too.
- *Sharp bounds for one edge.* With `t = (v_i - v_j)²`, `δ = λ₃ - λ₂` and `c = λ_n - λ₂`, the argument of the paper
  gives, without its last estimates,

  `λ₂ + S(δ) ≤ λ₂(L + a aᵀ) ≤ λ₂ + S(c)`, where `S(g) = (g + 2 - √((g + 2)² - 4 g t)) / 2`

  is the smaller root `ε` of `t / ε = 1 + (2 - t) / (g - ε)`. The lower bound is that of Maas with the best `ε`
  (Section 10). They are not proved in Lean. The lower bound is an equality when `a` is in the span of the
  eigenspaces of `λ₂` and `λ₃`, the upper one when it is in that of the eigenspaces of `λ₂` and `λ_n` and
  `S(c) ≤ δ`. Both hold for three nodes. For which graphs and new edges does this happen?
- *Which edges to add when `λ₂` is not isolated.* By [`algebraicConnectivity_lt_addEdges_iff`](../../Ghosh2006/Heuristic/Multiplicity.lean#L208), a set of new edges
  increases `λ₂` exactly when the projections of its edge vectors to the space of the eigenvectors for `λ₂`
  orthogonal to `1` span this space. So the smallest such sets are the bases of a linear matroid on the candidate
  edges, and the heuristic finds one when there is one ([`greedy_multiplicity`](../../Ghosh2006/Heuristic/Multiplicity.lean#L247)). Which of them increases `λ₂` the
  most is a further question.
- *Removing edges* (§V). [`removal`](../../Ghosh2006/Extensions.lean#L103) bounds the decrease of `λ₂` from below by `t = (v_i - v_j)²`. For an isolated `λ₂`,
  the secular equation of `L - a aᵀ` bounds it from above, by the argument of (8), by
  `(2 - δ + √((2 - δ)² + 4 t δ)) / 2` with `δ = λ₃ - λ₂`. It is not proved in Lean. With
  it, the choice of the smallest `(v_i - v_j)²` would minimize both bounds, as the paper says of (8) and (9).

### Simpler proofs

- *The lower bound (8).* The paper bounds `u₃² + … + u_n²` by `2`, and takes a root of the resulting quadratic
  equation. With the exact value `2 - t` and `ε = t δ / (δ + 2)`, the condition "sum at least `1`" is checked in one
  line, since `δ - ε ≥ δ (2 - t) / 2`, and the bound is simpler, and larger if `v_i ≠ v_j`:

  `λ₂(L + a aᵀ) ≥ λ₂ + (v_i - v_j)² / (1 + 2/δ)`.

  It is [`lower_bound_sharper`](../../Ghosh2006/Heuristic/Bounds.lean#L334) in the library, outside the proofs of the paper's claims.
- *The interlacing.* The proof used here needs only Courant's theorem and the space of the vectors orthogonal to `a`.

### The formalization

- [`Ghosh2006/Basic/`](../../Ghosh2006/Basic) holds lemmas that could go to Mathlib: a continuous solution of an analytic
  equation is analytic at a simple root (`Mathlib/Analysis/Analytic/`), and the exponential of a matrix applied to a
  vector (`Mathlib/Analysis/Matrix/`). They depend only on Mathlib.
- [`Ghosh2006/External/`](../../Ghosh2006/External) holds the secular equation and the interlacing for a rank-one
  modification of any symmetric matrix, which other work on eigenvalue updates can use.
- The hardness result of Mosk-Aoyama would complete the picture of the problem; it needs a reduction from the
  3-colorability of graphs, and the fact that the complete tripartite graph with parts of `n` nodes is the only
  graph with `3n` nodes and at most `3n²` edges with `λ₂ ≥ 2n`.
