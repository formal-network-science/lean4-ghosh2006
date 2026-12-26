module

public import Ghosh2006.Heuristic.Derivative
public import Ghosh2006.Relaxation.Relaxation

/-! # Section V: costs of the edges, and the removal of edges -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Problem (14) -/

omit [Fintype V] [DecidableEq V] in
theorem budgetBoolean_subset {C : Finset (Sym2 V)} (c : C → ℝ) (κ : ℝ) :
    budgetBoolean c κ ⊆ budgetRelaxed c κ := fun x hx =>
  ⟨hx.1, fun l => by rcases hx.2 l with h | h <;> simp [h]⟩

/-- **Problem (14)** (`eq:14`): with costs `c` and a budget `κ ≥ 0`, the convex relaxation is obtained as
before: its optimal value is an upper bound on the optimal value of (14), and it is the optimal value of a
semidefinite program. -/
theorem budget_relaxation [Nontrivial V] (G : SimpleGraph V) {C : Finset (Sym2 V)} {c : C → ℝ}
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ p, IsGreatest ((fun x => lam (weightedLaplacian G C x) 2) '' budgetRelaxed c κ) p ∧
      IsGreatest (sdpFeasible G (budgetRelaxed c κ)) p ∧
      ∀ x ∈ budgetBoolean c κ, lam (weightedLaplacian G C x) 2 ≤ p := by
  have hcomp : IsCompact (budgetRelaxed c κ) :=
    (isCompact_box C).inter_left
      (isClosed_le (f := fun x : C → ℝ => ∑ l, c l * x l) (g := fun _ => κ) (by fun_prop) continuous_const)
  have hne : (budgetRelaxed c κ).Nonempty := ⟨0, by simpa using hκ, fun l => by simp⟩
  have h := (hcomp.image (continuous_lam_two G)).isGreatest_sSup (hne.image _)
  exact ⟨_, h, isGreatest_sdpFeasible G (fun x hx l => (hx.2 l).1) h,
    fun x hx => h.2 ⟨x, budgetBoolean_subset c κ hx, rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- **Section V** (`V:substitution`): in the variables `y_l = c_l x_l`, for costs `c > 0`, the feasible set of (14) is
given by `1ᵀy ≤ κ` and `y_l ∈ {0, c_l}`. The paper describes it as the choice of `k` of the `y_l`, but the constraint
bounds the total cost, not the number of edges. -/
theorem budget_substitution {C : Finset (Sym2 V)} {c : C → ℝ} (hc : ∀ l, 0 < c l) (κ : ℝ) :
    (fun x => c * x) '' budgetBoolean c κ = {y | ∑ l, y l ≤ κ ∧ ∀ l, y l = 0 ∨ y l = c l} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx.1, fun l => by rcases hx.2 l with h | h <;> simp [h]⟩
  · rintro ⟨h1, h2⟩
    have hy : c * (y / c) = y := funext fun l => mul_div_cancel₀ _ (hc l).ne'
    refine ⟨y / c, ⟨?_, fun l => ?_⟩, hy⟩
    · refine le_of_eq_of_le (sum_congr rfl fun l _ => ?_) h1
      exact congrFun hy l
    · rcases h2 l with h | h
      · simp [h]
      · simp [h, (hc l).ne']

/-- **Section V** (`V:cost`): in the variables `y_l = c_l x_l`, the partial derivative of `λ₂` with respect to
`y_l` is `(v_i - v_j)² / c_l` if `λ₂` is isolated. -/
theorem budget_partial_derivative (G : SimpleGraph V) {C : Finset (Sym2 V)} {c y : C → ℝ}
    (hc : ∀ l, 0 < c l) (hy : ∀ l, 0 ≤ y l) (h : Isolated (weightedLaplacian G C (y / c)))
    {v : V → ℝ} (hv : IsFiedlerVector (weightedLaplacian G C (y / c)) v) (l : C) :
    HasDerivAt (fun t => lam (weightedLaplacian G C (Function.update y l t / c)) 2)
      (stretch v l / c l) (y l) := by
  have h1 := (partial_derivative G (fun l => div_nonneg (hy l) (hc l).le) h).2 v hv l
  have h2 := HasDerivAt.comp (y l) (h₂ := fun t => lam (weightedLaplacian G C
    (Function.update (y / c) l t)) 2) (h := fun t => t / c l) h1 ((hasDerivAt_id (y l)).div_const (c l))
  have hupd (t : ℝ) : Function.update y l t / c = Function.update (y / c) l (t / c l) := by
    funext m
    rcases eq_or_ne m l with rfl | hm
    · simp
    · simp [Function.update_of_ne hm]
  simp only [hupd]
  exact h2.congr_deriv (by ring)

/-! ### Removing edges -/

/-- The Laplacian matrix without the edge `e`. -/
theorem laplacian_deleteEdges {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    laplacian (G.deleteEdges {e}) = laplacian G - edgeMatrix e := by
  have hC : IsCandidateSet (G.deleteEdges {e}) {e} := by
    intro l hl
    rw [mem_singleton.1 hl]
    exact ⟨G.not_isDiag_of_mem_edgeSet he, by simp [edgeSet_deleteEdges]⟩
  have hG : addEdges (G.deleteEdges {e}) {e} = G := by
    ext i j
    simp only [addEdges, sup_adj, deleteEdges_adj, fromEdgeSet_adj, coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h.1
      · rwa [← h] at he
    · intro h
      by_cases h1 : s(i, j) = e
      · exact Or.inr ⟨h1, h.ne⟩
      · exact Or.inl ⟨h, h1⟩
  have h := laplacian_addEdges hC
  rw [hG, sum_singleton] at h
  rw [h, add_sub_cancel_right]

/-- **Section V** (`V:removal`): removing an edge `e` of a graph lowers `λ₂` by at least `(v_i - v_j)²`, and
this is the decrease to first order if `λ₂` is isolated. So the heuristic for removing edges chooses the edge with
the smallest `(v_i - v_j)²`. -/
theorem removal (G : SimpleGraph V) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    algebraicConnectivity (G.deleteEdges {e}) ≤ algebraicConnectivity G - stretch v e ∧
      (Isolated (laplacian G) →
        HasDerivAt (fun t : ℝ => lam (laplacian G - t • edgeMatrix e) 2) (-stretch v e) 0) := by
  constructor
  · have h := lam_two_mul_le (posSemidef_laplacian (G.deleteEdges {e})) (laplacian_mulVec_one _)
      hv.orthogonal
    rw [hv.unit, mul_one] at h
    refine h.trans_eq ?_
    rw [laplacian_deleteEdges he, sub_mulVec, dotProduct_sub, hv.quad, quad_edgeMatrix, algebraicConnectivity]
  · intro hiso
    have h := hasDerivAt_lam_two (posSemidef_laplacian G) (laplacian_mulVec_one G) hiso hv
      (isHermitian_edgeMatrix e).neg (by rw [neg_mulVec, edgeMatrix_mulVec_one, neg_zero])
    rw [neg_mul, trace_neg, trace_edgeMatrix_mul] at h
    simpa only [smul_neg, ← sub_eq_add_neg] using h

end Ghosh2006
