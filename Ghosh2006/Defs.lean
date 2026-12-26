module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Ghosh2006/Challenge.lean`. This module imports only Mathlib.

An edge between the nodes `i` and `j` is the unordered pair `s(i, j) : Sym2 V`. The candidate edges are
a finite set `C : Finset (Sym2 V)`, and a vector `x` with one entry for each of them is a function
`C → ℝ`. -/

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
