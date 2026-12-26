module

public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # Ghosh and Boyd 2006: the statements of record

A. Ghosh, S. Boyd, *Growing Well-connected Graphs*, Proceedings of the 45th IEEE Conference on Decision and
Control (2006), 6605–6611, <https://doi.org/10.1109/cdc.2006.377282>.

The paper states its claims in its text, without numbered theorems. They are here, with `sorry` proofs, in
Mathlib's vocabulary. `L` is the Laplacian matrix of a graph on `n` nodes, with eigenvalues
`0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n`; `λ₂` is the algebraic connectivity; `v` is a Fiedler vector, a unit eigenvector for
`λ₂` orthogonal to the vector `1` of all ones; and `a` is the edge vector of an edge `(i, j)`, so that
`(aᵀv)² = (v_i - v_j)²`. The paper calls `v` a unit eigenvector for `λ₂`, which is orthogonal to `1` whenever
`λ₂ > 0`. For a graph that is not connected, `λ₂ = 0`, and the vector `1` and its multiples must be excluded, as in
Section III.B.1 of the paper; being orthogonal to `1` does so, and the supergradient of Section III needs it.

Some claims do not hold as printed. Each is here in the closest correct form, after a theorem that refutes the
printed one: the inequality of the supergradient "for any symmetric matrix `Y`", the claim that one edge cannot
increase `λ₂` when `λ₂` is not isolated, the claim that the greedy heuristic always joins two components of a
graph that is not connected, and, in the proof of the bounds (8) and (9), the strict interlacing of the
eigenvalues and the claim that the eigenvalues other than `0` are the roots of the secular equation (11). The
claim that "exactly `r` edges need to be added" holds for the least number of edges and for the edges that the
heuristic adds, not for any `r` edges. -/

-- BEGIN SHARED DEFINITIONS
@[expose] public section

namespace Ghosh2006

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `λ_k(M)`: the `k`th smallest eigenvalue of a real symmetric matrix `M` with `n` rows, for
`1 ≤ k ≤ n`, the eigenvalues counted with multiplicity: `λ₁ ≤ λ₂ ≤ … ≤ λ_n`. Mathlib lists them in
decreasing order, from the index `0`, so that `λ_k` has the index `n - k`. The value is `0` when `M` is
not symmetric or `k` is out of range. -/
noncomputable def lam (M : Matrix V V ℝ) (k : ℕ) : ℝ :=
  if h : M.IsHermitian ∧ 1 ≤ k ∧ k ≤ Fintype.card V then
    h.1.eigenvalues₀ ⟨Fintype.card V - k, Nat.sub_lt (h.2.1.trans h.2.2) h.2.1⟩
  else 0

/-- `λ₂(M)` is isolated: `λ₁ < λ₂ < λ₃`. With two rows there is no `λ₃`, and it means `λ₁ < λ₂`. -/
def Isolated (M : Matrix V V ℝ) : Prop :=
  lam M 1 < lam M 2 ∧ (3 ≤ Fintype.card V → lam M 2 < lam M 3)

/-- The edge vector `a` of an edge from `i` to `j`: `a_i = 1`, `a_j = -1`, and the other entries are
`0`. -/
def edgeVector (i j : V) : V → ℝ := Pi.single i 1 - Pi.single j 1

/-- The matrix `a aᵀ` of an edge with edge vector `a`. It is the same for the two directions of the
edge. -/
def edgeMatrix : Sym2 V → Matrix V V ℝ :=
  Sym2.lift ⟨fun i j => vecMulVec (edgeVector i j) (edgeVector i j), fun i j => by
    have h : edgeVector j i = -edgeVector i j := by simp [edgeVector]
    simp only [h, neg_vecMulVec, vecMulVec_neg, neg_neg]⟩

/-- `(v_i - v_j)²` for the edge `s(i, j)`. -/
def stretch (v : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => (v i - v j) ^ 2, fun i j => by ring⟩

open Classical in
/-- The Laplacian matrix `L` of a graph. -/
noncomputable def laplacian (G : SimpleGraph V) : Matrix V V ℝ := G.lapMatrix ℝ

/-- The algebraic connectivity `λ₂(L)` of a graph. -/
noncomputable def algebraicConnectivity (G : SimpleGraph V) : ℝ := lam (laplacian G) 2

/-- A Fiedler vector of a symmetric matrix `M` with `M 1 = 0`: a unit eigenvector for `λ₂(M)` that is
orthogonal to the vector `1` of all ones, which is an eigenvector for `λ₁(M) = 0` when `M` is positive
semidefinite. When `λ₂(M) ≠ 0` every eigenvector for `λ₂(M)` is orthogonal to `1`. -/
structure IsFiedlerVector (M : Matrix V V ℝ) (v : V → ℝ) : Prop where
  unit : v ⬝ᵥ v = 1
  orthogonal : v ⬝ᵥ 1 = 0
  eigenvector : M *ᵥ v = lam M 2 • v

/-- The graph with the edges of `E` added. -/
def addEdges (G : SimpleGraph V) (E : Finset (Sym2 V)) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet (E : Set (Sym2 V))

/-- `C` is a set of candidate edges for the base graph `G`: pairs of distinct nodes that are not
edges of `G`. -/
def IsCandidateSet (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  ∀ l ∈ C, ¬ l.IsDiag ∧ l ∉ G.edgeSet

/-- Equation (4): `L(x) = L_base + ∑_l x_l a_l a_lᵀ`. -/
noncomputable def weightedLaplacian (G : SimpleGraph V) (C : Finset (Sym2 V)) (x : C → ℝ) :
    Matrix V V ℝ :=
  laplacian G + ∑ l, x l • edgeMatrix (l : Sym2 V)

/-- The Boolean vector of a set `E` of candidate edges: `x_l = 1` if `l ∈ E`, and `x_l = 0`
otherwise. -/
def indicatorVector (C E : Finset (Sym2 V)) (l : C) : ℝ := if (l : Sym2 V) ∈ E then 1 else 0

/-- The feasible set of problem (3): `1ᵀx = k` and `x ∈ {0, 1}^{m_c}`. -/
def booleanFeasible (C : Finset (Sym2 V)) (k : ℝ) : Set (C → ℝ) :=
  {x | ∑ l, x l = k ∧ ∀ l, x l = 0 ∨ x l = 1}

/-- The feasible set of problem (5): `1ᵀx = k` and `0 ≤ x ≤ 1`. -/
def relaxedFeasible (C : Finset (Sym2 V)) (k : ℝ) : Set (C → ℝ) :=
  {x | ∑ l, x l = k ∧ ∀ l, 0 ≤ x l ∧ x l ≤ 1}

/-- The optimal value of problem (5). -/
noncomputable def relaxedValue (G : SimpleGraph V) (C : Finset (Sym2 V)) (k : ℝ) : ℝ :=
  sSup ((fun x => lam (weightedLaplacian G C x) 2) '' relaxedFeasible C k)

/-- One step of the greedy heuristic, for the current graph `G` and the remaining candidates `R`: the
edge `e ∈ R` has the largest `(v_i - v_j)²` for some Fiedler vector `v` of `G`. If `G` is not connected,
the paper takes for `v` a unit eigenvector for `0` that is not a multiple of `1`; the choices are the
same, since adding a multiple of `1` to `v` does not change the differences `v_i - v_j`. -/
def IsGreedyChoice (G : SimpleGraph V) (R : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  e ∈ R ∧ ∃ v, IsFiedlerVector (laplacian G) v ∧ ∀ e' ∈ R, stretch v e' ≤ stretch v e

/-- `E` is the set of the edges that a run of the greedy heuristic has added to the base graph `G`, from
the candidates `C`, after `|E|` steps. -/
inductive GreedyRun (G : SimpleGraph V) (C : Finset (Sym2 V)) : Finset (Sym2 V) → Prop
  | start : GreedyRun G C ∅
  | step {E : Finset (Sym2 V)} {e : Sym2 V} : GreedyRun G C E →
      IsGreedyChoice (addEdges G E) (C \ E) e → GreedyRun G C (insert e E)

/-- An eigenvalue decomposition `M = Q Λ Qᵀ` with `Λ = diag (λ₁, …, λ_n)`: `q i` is the column of the
orthogonal matrix `Q` with the number `i + 1`, a unit eigenvector for `λ_{i + 1}(M)`. -/
structure IsEigenbasis (M : Matrix V V ℝ) (q : Fin (Fintype.card V) → V → ℝ) : Prop where
  orthonormal : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0
  eigenvector : ∀ i, M *ᵥ q i = lam M (i + 1) • q i

/-- The left-hand side `∑_{i ≥ 2} u_i² / (d - λ_i)` of the secular equation (11), where `u = Qᵀa` for the
decomposition `M = Q Λ Qᵀ`. -/
noncomputable def secularSum (M : Matrix V V ℝ) (q : Fin (Fintype.card V) → V → ℝ) (a : V → ℝ)
    (d : ℝ) : ℝ :=
  ∑ m : Fin (Fintype.card V), if 0 < (m : ℕ) then (q m ⬝ᵥ a) ^ 2 / (d - lam M (m + 1)) else 0

/-- The multiplicity of the eigenvalue `μ` of `M`: the dimension of its eigenspace. -/
noncomputable def eigenMultiplicity (M : Matrix V V ℝ) (μ : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace (toLin' M) μ)

/-- The distribution at time `t` of the continuous-time Markov chain on the nodes of `G` with unit rates on
the edges, from the distribution `p` at time `0`: the solution `e^{-tL} p` of `p' = -L p`. -/
noncomputable def distributionAt (G : SimpleGraph V) (p : V → ℝ) (t : ℝ) : V → ℝ :=
  NormedSpace.exp (-(t • laplacian G)) *ᵥ p

/-- `p` is a probability distribution on the nodes. -/
def IsDistribution (p : V → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The total variation distance of a distribution `p` from the uniform distribution, the stationary
distribution of the chain. -/
noncomputable def distanceToUniform (p : V → ℝ) : ℝ := (∑ i, |p i - 1 / Fintype.card V|) / 2

/-- The feasible set of problem (14), with a cost `c_l` for each candidate edge: `cᵀx ≤ κ` and
`x ∈ {0, 1}^{m_c}`. -/
def budgetBoolean {C : Finset (Sym2 V)} (c : C → ℝ) (κ : ℝ) : Set (C → ℝ) :=
  {x | ∑ l, c l * x l ≤ κ ∧ ∀ l, x l = 0 ∨ x l = 1}

/-- The feasible set of the relaxation of problem (14): `cᵀx ≤ κ` and `0 ≤ x ≤ 1`. -/
def budgetRelaxed {C : Finset (Sym2 V)} (c : C → ℝ) (κ : ℝ) : Set (C → ℝ) :=
  {x | ∑ l, c l * x l ≤ κ ∧ ∀ l, 0 ≤ x l ∧ x l ≤ 1}

/-- The values `s` for which the constraints of the semidefinite program (6) hold for some `x` in the set
`F`: `s (I - 1 1ᵀ / n) ⪯ L(x)`. -/
def sdpFeasible (G : SimpleGraph V) {C : Finset (Sym2 V)} (F : Set (C → ℝ)) : Set ℝ :=
  {s | ∃ x ∈ F, (weightedLaplacian G C x -
    s • (1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec (1 : V → ℝ) 1)).PosSemidef}

end Ghosh2006

end
-- END SHARED DEFINITIONS

@[expose] public section

namespace Ghosh2006Challenge

open Ghosh2006 Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section I: the algebraic connectivity -/

/-- **Equation (1)** (`eq:1`): `L = A Aᵀ = ∑ₗ aₗ aₗᵀ`, where the columns of the incidence matrix `A` are the edge
vectors `aₗ`, for any choice of the two directions of each edge `l`. The diagonal entries of `L` are the degrees,
and the others are `-1` for an edge and `0` otherwise. -/
theorem equation1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ tail head : G.edgeSet → V, (∀ l, s(tail l, head l) = (l : Sym2 V)) →
      ∀ A : Matrix V G.edgeSet ℝ, (∀ i l, A i l = edgeVector (tail l) (head l) i) →
        laplacian G = A * Aᵀ) ∧
      laplacian G = ∑ l ∈ G.edgeFinset, edgeMatrix l ∧ (∀ i, laplacian G i i = G.degree i) ∧
      ∀ i j, i ≠ j → laplacian G i j = if G.Adj i j then -1 else 0 := by
  sorry

/-- **Section I** (`intro:psd`): `L ⪰ 0` and `L 1 = 0`, so that `0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n`. -/
theorem laplacian_spectrum [Nonempty V] (G : SimpleGraph V) :
    (laplacian G).PosSemidef ∧ laplacian G *ᵥ 1 = 0 ∧ lam (laplacian G) 1 = 0 ∧
      ∀ j k, 1 ≤ j → j ≤ k → k ≤ Fintype.card V → lam (laplacian G) j ≤ lam (laplacian G) k := by
  sorry

/-- **Section I** (`intro:monotone`): `λ₂` is monotone in the edge set. -/
theorem algebraicConnectivity_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ := by
  sorry

/-- **Section I** (`intro:connected`): `λ₂ > 0` if and only if the graph is connected. -/
theorem algebraicConnectivity_pos_iff [Nontrivial V] (G : SimpleGraph V) :
    0 < algebraicConnectivity G ↔ G.Connected := by
  sorry

/-- **Section I** (`intro:components`): the multiplicity of the eigenvalue `0` is the number of connected
components. -/
theorem eigenMultiplicity_zero (G : SimpleGraph V) :
    eigenMultiplicity (laplacian G) 0 = Nat.card G.ConnectedComponent := by
  sorry

/-- **Section I** (`intro:cut`): `λ₂ ≤ n |E_c| / (|X| |Xᶜ|)`, where `E_c` is the set of the edges between a set
`X` of nodes and its complement, both nonempty. -/
theorem algebraicConnectivity_le_cut (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V}
    (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) :
    algebraicConnectivity G ≤
      Fintype.card V * (G.interedges X Xᶜ).card / (X.card * Xᶜ.card : ℝ) := by
  sorry

/-- **Section I** (`intro:mixing`): the mixing rate of the continuous-time Markov chain with unit rates on the
edges is `λ₂`: it is the largest `r` such that the distance to the uniform distribution at time `t` is at most
`C e^{-rt}`, with one constant `C` for all initial distributions. For `r = λ₂` one can take `C = √n / 2`. -/
theorem mixing_rate [Nontrivial V] (G : SimpleGraph V) :
    IsGreatest {r : ℝ | ∃ C, ∀ p, IsDistribution p → ∀ t ≥ 0,
        distanceToUniform (distributionAt G p t) ≤ C * Real.exp (-(r * t))}
      (algebraicConnectivity G) ∧
    ∀ p, IsDistribution p → ∀ t ≥ 0, distanceToUniform (distributionAt G p t) ≤
      √(Fintype.card V) / 2 * Real.exp (-(algebraicConnectivity G * t)) := by
  sorry

/-- **Section I.A** (`eq:2:le`): if the constraint `|E| = k` of problem (2) is replaced by `|E| ≤ k`, there is
an optimal solution with `|E| = k`. -/
theorem exists_optimal_card_eq (G : SimpleGraph V) {C : Finset (Sym2 V)} {k : ℕ} (hk : k ≤ C.card) :
    ∃ E ⊆ C, E.card = k ∧ ∀ E' ⊆ C, E'.card ≤ k →
      algebraicConnectivity (addEdges G E') ≤ algebraicConnectivity (addEdges G E) := by
  sorry

/-- **Problem (3)** (`eq:3`): the sets of `k` candidate edges correspond to the feasible Boolean vectors, and
the Laplacian matrix of the graph with the edges of `E` added is `L_base + ∑ₗ xₗ aₗ aₗᵀ` for the vector `x` of
`E`. -/
theorem boolean_form {G : SimpleGraph V} {C : Finset (Sym2 V)} (hC : IsCandidateSet G C) (k : ℕ) :
    Set.BijOn (indicatorVector C) {E | E ⊆ C ∧ E.card = k} (booleanFeasible C k) ∧
      ∀ E ⊆ C, laplacian (addEdges G E) = weightedLaplacian G C (indicatorVector C E) := by
  sorry

/-! ### Section II: the convex relaxation -/

/-- **Section II** (`II:courant`): for `x ≥ 0`, `λ₂(L(x)) = min {yᵀL(x)y | ‖y‖ = 1, 1ᵀy = 0}`. -/
theorem lam_two_weightedLaplacian_isLeast [Nontrivial V] (G : SimpleGraph V) {C : Finset (Sym2 V)}
    {x : C → ℝ} (hx : ∀ l, 0 ≤ x l) :
    IsLeast ((fun y => y ⬝ᵥ weightedLaplacian G C x *ᵥ y) '' {y | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0})
      (lam (weightedLaplacian G C x) 2) := by
  sorry

/-- **Section II** (`II:concave`): `λ₂(L(x))` is a concave function of `x ≥ 0`, so that (5) is a convex
optimization problem. -/
theorem concaveOn_lam_two (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    ConcaveOn ℝ {x : C → ℝ | ∀ l, 0 ≤ x l} fun x => lam (weightedLaplacian G C x) 2 := by
  sorry

/-- **Problem (5)** (`eq:5`): the relaxation has a solution for `0 ≤ k ≤ m_c`, and its optimal value is an upper
bound on the optimal value of (2) and (3). -/
theorem relaxation {G : SimpleGraph V} {C : Finset (Sym2 V)} (hC : IsCandidateSet G C) :
    (∀ k ∈ Set.Icc (0 : ℝ) C.card, IsGreatest
      ((fun x => lam (weightedLaplacian G C x) 2) '' relaxedFeasible C k) (relaxedValue G C k)) ∧
    ∀ E ⊆ C, algebraicConnectivity (addEdges G E) ≤ relaxedValue G C E.card := by
  sorry

/-- **Problem (6)** (`eq:6`): for `x ≥ 0`, `s (I - 11ᵀ/n) ⪯ L(x)` if and only if `s ≤ λ₂(L(x))`, so that the
semidefinite program (6) has the optimal value of (5). -/
theorem semidefinite_program [Nontrivial V] (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    (∀ x : C → ℝ, (∀ l, 0 ≤ x l) → ∀ s, s ∈ sdpFeasible G {x} ↔ s ≤ lam (weightedLaplacian G C x) 2) ∧
    ∀ k ∈ Set.Icc (0 : ℝ) C.card,
      IsGreatest (sdpFeasible G (relaxedFeasible C k)) (relaxedValue G C k) := by
  sorry

/-- **Section II** (`II:boolean`): a solution of (5) that is Boolean is a solution of (3). -/
theorem boolean_solution (G : SimpleGraph V) {C : Finset (Sym2 V)} {k : ℝ} {x : C → ℝ}
    (hx : x ∈ relaxedFeasible C k)
    (hmax : IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (relaxedFeasible C k) x)
    (hbool : ∀ l, x l = 0 ∨ x l = 1) :
    x ∈ booleanFeasible C k ∧
      IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (booleanFeasible C k) x := by
  sorry

/-- **Section II** (`II:not-boolean`): in general the solutions of (5) are not Boolean. -/
theorem exists_no_boolean_solution :
    ∃ (G : SimpleGraph (Fin 3)) (C : Finset (Sym2 (Fin 3))), IsCandidateSet G C ∧ 1 ≤ C.card ∧
      ∀ x ∈ relaxedFeasible C 1,
        IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (relaxedFeasible C 1) x →
          x ∉ booleanFeasible C 1 := by
  sorry

/-- **Section II** (`II:concave-k`): the optimal value of (5) is a concave function of `k`. -/
theorem concaveOn_relaxedValue (G : SimpleGraph V) (C : Finset (Sym2 V)) :
    ConcaveOn ℝ (Set.Icc 0 (C.card : ℝ)) (relaxedValue G C) := by
  sorry

/-! ### Section III: the greedy perturbation heuristic -/

/-- **Section III** (`III:supergradient:fails`): the inequality `λ₂(L + Y) ≤ λ₂(L) + Tr(Y v vᵀ)` does not hold
for every symmetric matrix `Y`. -/
theorem supergradient_fails :
    ∃ (G : SimpleGraph (Fin 3)) (v : Fin 3 → ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ), G.Connected ∧
      IsFiedlerVector (laplacian G) v ∧ Y.IsHermitian ∧
      algebraicConnectivity G + trace (Y * vecMulVec v v) < lam (laplacian G + Y) 2 := by
  sorry

/-- **Section III** (`III:supergradient`): `v vᵀ` is a supergradient of `λ₂` at `L`:
`λ₂(L + Y) ≤ λ₂(L) + Tr(Y v vᵀ)` for every symmetric `Y` with `Y 1 = 0` for which the right-hand side is
nonnegative, in particular when `L + Y` is positive semidefinite. Here `L` is any positive semidefinite matrix
with `L 1 = 0`, such as `L(x)` for `x ≥ 0`. For `λ₂(L) = 0`, the inequality needs `v` orthogonal to `1`: for two
nodes without an edge, `Y = a aᵀ` and `v = (1, 0)`, it says `2 ≤ 1`. -/
theorem supergradient {L Y : Matrix V V ℝ} (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) {v : V → ℝ}
    (hv : IsFiedlerVector L v) (hY : Y.IsHermitian) (hY1 : Y *ᵥ 1 = 0)
    (h : 0 ≤ lam L 2 + trace (Y * vecMulVec v v)) :
    lam (L + Y) 2 ≤ lam L 2 + trace (Y * vecMulVec v v) := by
  sorry

/-- **Section III** (`III:supergradient:min`): with `min {yᵀMy | ‖y‖ = 1, 1ᵀy = 0}`, the expression of Section
II, in the place of `λ₂(M)`, the inequality of the supergradient holds for every matrix `Y`. -/
theorem supergradient_min {L Y : Matrix V V ℝ} {v : V → ℝ} (hv : IsFiedlerVector L v) {μ : ℝ}
    (hμ : IsLeast ((fun y => y ⬝ᵥ (L + Y) *ᵥ y) '' {y | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0}) μ) :
    μ ≤ lam L 2 + trace (Y * vecMulVec v v) := by
  sorry

/-- **Section III** (`III:unique`): if `λ₂` is isolated, the Fiedler vector is unique up to its sign. -/
theorem fiedlerVector_unique {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : Isolated L) {v w : V → ℝ}
    (hv : IsFiedlerVector L v) (hw : IsFiedlerVector L w) : w = v ∨ w = -v := by
  sorry

open scoped Matrix.Norms.Elementwise in
/-- **Section III** (`III:analytic`): if `λ₂(L)` is isolated, `λ₂` is an analytic function of the symmetric matrix
near `L`. -/
theorem analyticWithinAt_lam_two {L : Matrix V V ℝ} (hL : L.IsHermitian) (h : Isolated L) :
    AnalyticWithinAt ℝ (fun M : Matrix V V ℝ => lam M 2) {M | M.IsHermitian} L := by
  sorry

/-- **Section III, equation (7)** (`eq:7`): if `λ₂(L(x))` is isolated, it is an analytic function of the
weights near `x`, and its partial derivative with respect to `x_l` is `(v_i - v_j)²`, for the edge `l` between
`i` and `j`. -/
theorem partial_derivative (G : SimpleGraph V) {C : Finset (Sym2 V)} {x : C → ℝ} (hx : ∀ l, 0 ≤ x l)
    (h : Isolated (weightedLaplacian G C x)) :
    AnalyticAt ℝ (fun x => lam (weightedLaplacian G C x) 2) x ∧
      ∀ v, IsFiedlerVector (weightedLaplacian G C x) v → ∀ l,
        HasDerivAt (fun t => lam (weightedLaplacian G C (Function.update x l t)) 2)
          (stretch v l) (x l) := by
  sorry

/-- **Section III** (`III:greedy`): if `λ₂(L)` is isolated, step 2 of the heuristic adds the edge that gives
the largest increase of `λ₂` to first order. -/
theorem isGreedyChoice_iff {G : SimpleGraph V} (h : Isolated (laplacian G))
    (R : Finset (Sym2 V)) (e : Sym2 V) :
    IsGreedyChoice G R e ↔ e ∈ R ∧ ∀ e' ∈ R,
      deriv (fun t : ℝ => lam (laplacian G + t • edgeMatrix e') 2) 0 ≤
        deriv (fun t : ℝ => lam (laplacian G + t • edgeMatrix e) 2) 0 := by
  sorry

/-- **Section III** (`III:not-isolated:fails`): one more edge can increase `λ₂` when `λ₂` is not isolated,
because `λ₁ = λ₂`. -/
theorem not_isolated_fails :
    ∃ (G : SimpleGraph (Fin 3)) (e : Sym2 (Fin 3)), IsCandidateSet G {e} ∧ ¬ Isolated (laplacian G) ∧
      algebraicConnectivity G < algebraicConnectivity (addEdges G {e}) := by
  sorry

/-- **Section III** (`III:not-isolated`): one more edge cannot increase `λ₂` when `λ₂ = λ₃`. -/
theorem algebraicConnectivity_addEdges_singleton (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (h : lam (laplacian G) 2 = lam (laplacian G) 3) (e : Sym2 V) :
    algebraicConnectivity (addEdges G {e}) = algebraicConnectivity G := by
  sorry

/-- **Section III** (`III:multiplicity`): if `λ₂ > 0` has multiplicity `r`, then `r` is the least number of
edges whose addition increases `λ₂`: fewer edges leave it unchanged, and some `r` edges increase it, unless the
graph is complete and has no edge to add. -/
theorem least_edges_to_increase [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (∀ E : Finset (Sym2 V), E.card < eigenMultiplicity (laplacian G) (algebraicConnectivity G) →
      algebraicConnectivity (addEdges G E) = algebraicConnectivity G) ∧
    (G ≠ ⊤ → ∃ E, IsCandidateSet G E ∧
      E.card = eigenMultiplicity (laplacian G) (algebraicConnectivity G) ∧
      algebraicConnectivity G < algebraicConnectivity (addEdges G E)) := by
  sorry

/-- **Section III** (`III:multiplicity:greedy`): if `λ₂ > 0` has multiplicity `r`, and adding all the candidate edges
increases `λ₂`, then `λ₂` increases from its value with the edge number `r` that the heuristic adds. -/
theorem greedy_multiplicity [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {C E : Finset (Sym2 V)}
    (hC : IsCandidateSet G C) (hinc : algebraicConnectivity G < algebraicConnectivity (addEdges G C))
    (hE : GreedyRun G C E) : algebraicConnectivity G < algebraicConnectivity (addEdges G E) ↔
      eigenMultiplicity (laplacian G) (algebraicConnectivity G) ≤ E.card := by
  sorry

/-- **Section III** (`III:multiplicity:any`): if `λ₂ > 0` has multiplicity `r`, not every choice of `r` new
edges increases `λ₂`. -/
theorem multiplicity_edges_not_enough :
    ∃ (G : SimpleGraph (Fin 5)) (E : Finset (Sym2 (Fin 5))), G.Connected ∧ IsCandidateSet G E ∧
      E.card = eigenMultiplicity (laplacian G) (algebraicConnectivity G) ∧
      algebraicConnectivity (addEdges G E) = algebraicConnectivity G := by
  sorry

/-! ### Section III.B.1: graphs that are not connected -/

/-- **Section III.B.1** (`III.B.1:edge:fails`): on a graph that is not connected, the heuristic can choose an
edge inside a component, also when a candidate edge joins two components. -/
theorem greedy_connects_fails :
    ∃ (G : SimpleGraph (Fin 5)) (C : Finset (Sym2 (Fin 5))) (i j a b : Fin 5), IsCandidateSet G C ∧
      IsGreedyChoice G C s(i, j) ∧ G.Reachable i j ∧ s(a, b) ∈ C ∧ ¬ G.Reachable a b := by
  sorry

/-- **Section III.B.1** (`III.B.1:edge`): if the graph is not connected, and is connected with all the
candidate edges added, the edge that the heuristic chooses joins two components. -/
theorem greedy_connects {G : SimpleGraph V} {R : Finset (Sym2 V)} (hG : ¬ G.Connected)
    (hR : (addEdges G R).Connected) {i j : V} (h : IsGreedyChoice G R s(i, j)) :
    ¬ G.Reachable i j := by
  sorry

/-- **Section III.B.1** (`III.B.1:last`): if the base graph has `r` components, and is connected with all the
candidate edges added, then `λ₂` changes from `0` with the edge number `r - 1` that the heuristic adds. -/
theorem greedy_components [Nontrivial V] {G : SimpleGraph V} {C E : Finset (Sym2 V)}
    (hC : (addEdges G C).Connected) (hE : GreedyRun G C E) :
    0 < algebraicConnectivity (addEdges G E) ↔ Nat.card G.ConnectedComponent - 1 ≤ E.card := by
  sorry

/-- **Section III** (`III:run`): the heuristic can add any number `k ≤ m_c` of edges. -/
theorem exists_greedyRun [Nontrivial V] (G : SimpleGraph V) {C : Finset (Sym2 V)} {k : ℕ}
    (hk : k ≤ C.card) : ∃ E, GreedyRun G C E ∧ E ⊆ C ∧ E.card = k := by
  sorry

/-! ### Section III.B.2: bounds for one more edge -/

/-- **Equation (8)** (`eq:8`): the lower bound on `λ₂(L + a aᵀ)`, for a connected graph whose `λ₂` is
isolated and a new edge between `i` and `j`. -/
theorem lower_bound {G : SimpleGraph V} (hG : G.Connected) (h : Isolated (laplacian G)) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity G + (v i - v j) ^ 2 /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ≤
      algebraicConnectivity (addEdges G {s(i, j)}) := by
  sorry

/-- **Equation (9)** (`eq:9`): the upper bound on `λ₂(L + a aᵀ)`, under the same hypotheses. -/
theorem upper_bound {G : SimpleGraph V} (hG : G.Connected) (h : Isolated (laplacian G)) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity (addEdges G {s(i, j)}) ≤ algebraicConnectivity G + (v i - v j) ^ 2 /
      (1 + (2 - (v i - v j) ^ 2) / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) := by
  sorry

/-- **Equation (10)** (`eq:10`): the weaker upper bound `λ₂(L + a aᵀ) ≤ λ₂(L) + (v_i - v_j)²`. -/
theorem weak_upper_bound (G : SimpleGraph V) {v : V → ℝ} (hv : IsFiedlerVector (laplacian G) v)
    {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity (addEdges G {s(i, j)}) ≤ algebraicConnectivity G + (v i - v j) ^ 2 := by
  sorry

/-- **Section III.B.2** (`III.B.2:increasing`): the bounds (8) and (9) increase with `(v_i - v_j)²`, whose values are
in `[0, 2]`. Here `δ = λ₃ - λ₂` and `c = λ_n - λ₂`. -/
theorem bounds_strictMono {δ c s t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 2) :
    s / (6 / δ + 3 / 2) < t / (6 / δ + 3 / 2) ∧ s / (1 + (2 - s) / c) < t / (1 + (2 - t) / c) := by
  sorry

/-- **Section III.B.2** (`III.B.2:maximizes`): if `λ₂` is isolated, the edge `e` that the heuristic chooses maximizes
both the lower bound (8) and the upper bound (9) over the remaining candidate edges. -/
theorem greedy_maximizes_bounds {G : SimpleGraph V} (h : Isolated (laplacian G)) {R : Finset (Sym2 V)}
    (hR : IsCandidateSet G R) {e : Sym2 V} (he : IsGreedyChoice G R e) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {e' : Sym2 V} (he' : e' ∈ R) :
    algebraicConnectivity G + stretch v e' /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ≤
      algebraicConnectivity G + stretch v e /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ∧
    algebraicConnectivity G + stretch v e' /
        (1 + (2 - stretch v e') / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) ≤
      algebraicConnectivity G + stretch v e /
        (1 + (2 - stretch v e) / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) := by
  sorry

/-- **Section III.B.2** (`III.B.2:interlacing:fails`): the strict interlacing `λ_i < d_i < λ_{i+1}` can fail for
the eigenvalues `d_i` of `L + a aᵀ`, also when the eigenvalues of `L` are distinct. -/
theorem strict_interlacing_fails :
    ∃ (G : SimpleGraph (Fin 3)) (i j : Fin 3), G.Connected ∧ i ≠ j ∧ ¬ G.Adj i j ∧
      lam (laplacian G) 1 < lam (laplacian G) 2 ∧ lam (laplacian G) 2 < lam (laplacian G) 3 ∧
      ¬ lam (laplacian G + edgeMatrix s(i, j)) 2 < lam (laplacian G) 3 := by
  sorry

/-- **Section III.B.2** (`III.B.2:interlacing`): `λ_i ≤ d_i ≤ λ_{i+1}` for the eigenvalues `λ_i` of `L` and `d_i`
of `L + a aᵀ`, and both inequalities are strict, for `i ≥ 2`, if the eigenvalues of `L = Q Λ Qᵀ` are distinct
and the entries `u₂, …, u_n` of `u = Qᵀa` are not `0`. -/
theorem interlacing {L : Matrix V V ℝ} (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (i j : V) {m : ℕ}
    (hm : 1 ≤ m) (hmn : m < Fintype.card V) :
    (lam L m ≤ lam (L + edgeMatrix s(i, j)) m ∧ lam (L + edgeMatrix s(i, j)) m ≤ lam L (m + 1)) ∧
    ∀ q, IsEigenbasis L q → (∀ a, 1 ≤ a → a < Fintype.card V → lam L a < lam L (a + 1)) →
      (∀ a : Fin (Fintype.card V), 0 < (a : ℕ) → q a ⬝ᵥ edgeVector i j ≠ 0) → 2 ≤ m →
        lam L m < lam (L + edgeMatrix s(i, j)) m ∧
          lam (L + edgeMatrix s(i, j)) m < lam L (m + 1) := by
  sorry

/-- **Section III.B.2** (`eq:11:fails`): also when the eigenvalues of `L` are distinct, an eigenvalue of
`L + a aᵀ` other than `d₁ = 0` need not be a root of the secular equation (11): here `d₂ = λ₂`. -/
theorem secular_roots_fails :
    ∃ (G : SimpleGraph (Fin 5)) (q : Fin (Fintype.card (Fin 5)) → Fin 5 → ℝ) (i j : Fin 5),
      G.Connected ∧ i ≠ j ∧ ¬ G.Adj i j ∧
      (∀ a, 1 ≤ a → a < 5 → lam (laplacian G) a < lam (laplacian G) (a + 1)) ∧
      IsEigenbasis (laplacian G) q ∧
      lam (laplacian G + edgeMatrix s(i, j)) 2 = lam (laplacian G) 2 ∧
      secularSum (laplacian G) q (edgeVector i j) (lam (laplacian G + edgeMatrix s(i, j)) 2) ≠ 1 := by
  sorry

/-- **Equation (11)** (`eq:11`): a number that is not an eigenvalue of `L = Q Λ Qᵀ` is an eigenvalue of
`L + a aᵀ` exactly when it is a root of the secular equation `∑_{i ≥ 2} u_i² / (d - λ_i) = 1`, where `u = Qᵀa`. If the
eigenvalues of `L` are distinct and `u₂, …, u_n` are not `0`, the roots are the eigenvalues `d₂, …, d_n`. -/
theorem secular_equation {L : Matrix V V ℝ} (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0)
    (h12 : lam L 1 < lam L 2) {q : Fin (Fintype.card V) → V → ℝ} (hq : IsEigenbasis L q) (i j : V)
    (d : ℝ) :
    ((∀ a : Fin (Fintype.card V), d ≠ lam L (a + 1)) →
      ((∃ m, 1 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
        secularSum L q (edgeVector i j) d = 1)) ∧
    ((∀ a, 1 ≤ a → a < Fintype.card V → lam L a < lam L (a + 1)) →
      (∀ a : Fin (Fintype.card V), 0 < (a : ℕ) → q a ⬝ᵥ edgeVector i j ≠ 0) →
        ((∃ m, 2 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
          (∀ a : Fin (Fintype.card V), d ≠ lam L (a + 1)) ∧
            secularSum L q (edgeVector i j) d = 1)) := by
  sorry

/-! ### Sections III.D and V: the linear embedding, costs, and the removal of edges -/

/-- **Problem (13)** (`eq:13`): the least sum of the squares of the distances of adjacent nodes, for node
coordinates with `1ᵀx = 0` and `xᵀx = 1`, is `λ₂`, and it is attained at the Fiedler vectors. -/
theorem linear_embedding [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => ∑ e ∈ G.edgeFinset, stretch x e) '' {x : V → ℝ | x ⬝ᵥ 1 = 0 ∧ x ⬝ᵥ x = 1})
      (algebraicConnectivity G) ∧
    ∀ v, IsFiedlerVector (laplacian G) v →
      ∑ e ∈ G.edgeFinset, stretch v e = algebraicConnectivity G := by
  sorry

/-- **Problem (14)** (`eq:14`): with costs `c` and a budget `κ ≥ 0`, the convex relaxation is obtained as
before: its optimal value is an upper bound on the optimal value of (14), and it is the optimal value of a
semidefinite program. -/
theorem budget_relaxation [Nontrivial V] (G : SimpleGraph V) {C : Finset (Sym2 V)} {c : C → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ p, IsGreatest ((fun x => lam (weightedLaplacian G C x) 2) '' budgetRelaxed c κ) p ∧
      IsGreatest (sdpFeasible G (budgetRelaxed c κ)) p ∧
      ∀ x ∈ budgetBoolean c κ, lam (weightedLaplacian G C x) 2 ≤ p := by
  sorry

/-- **Section V** (`V:cost`): in the variables `y_l = c_l x_l`, the partial derivative of `λ₂` with respect to
`y_l` is `(v_i - v_j)² / c_l` if `λ₂` is isolated. -/
theorem budget_partial_derivative (G : SimpleGraph V) {C : Finset (Sym2 V)} {c y : C → ℝ}
    (hc : ∀ l, 0 < c l) (hy : ∀ l, 0 ≤ y l) (h : Isolated (weightedLaplacian G C (y / c)))
    {v : V → ℝ} (hv : IsFiedlerVector (weightedLaplacian G C (y / c)) v) (l : C) :
    HasDerivAt (fun t => lam (weightedLaplacian G C (Function.update y l t / c)) 2)
      (stretch v l / c l) (y l) := by
  sorry

/-- **Section V** (`V:removal`): removing an edge `e` of a graph lowers `λ₂` by at least `(v_i - v_j)²`, and
this is the decrease to first order if `λ₂` is isolated. -/
theorem removal (G : SimpleGraph V) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    algebraicConnectivity (G.deleteEdges {e}) ≤ algebraicConnectivity G - stretch v e ∧
      (Isolated (laplacian G) →
        HasDerivAt (fun t : ℝ => lam (laplacian G - t • edgeMatrix e) 2) (-stretch v e) 0) := by
  sorry

end Ghosh2006Challenge
