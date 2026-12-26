module

public import Ghosh2006.Heuristic.Derivative

/-! # Sections III.C and III.D: spectral partitioning and linear embedding -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A Fiedler vector has a negative and a positive entry. -/
theorem exists_neg_pos {v : V → ℝ} (hv0 : v ≠ 0) (hv1 : v ⬝ᵥ 1 = 0) : (∃ a, v a < 0) ∧ ∃ b, 0 < v b := by
  have hsum : ∑ i, v i = 0 := by simpa [dotProduct] using hv1
  constructor
  · by_contra! h
    exact hv0 (funext fun i => (sum_eq_zero_iff_of_nonneg fun i _ => h i).1 hsum i (mem_univ i))
  · by_contra! h
    exact hv0 (funext fun i => (sum_eq_zero_iff_of_nonpos fun i _ => h i).1 hsum i (mem_univ i))

/-- **Section III.C** (`III.C:sides`): a pair of nodes with the largest `(v_i - v_j)²` of all pairs has one node in
each of the parts `N₁ = {i | v_i < 0}` and `N₂ = {i | v_i ≥ 0}` of spectral partitioning. This is the precise form of
the paper's remark that the heuristic joins nodes that belong most strongly to different parts. It holds for the
largest value over all pairs of nodes; the largest over the candidate edges can be at two nodes of one part. The same
is true of Section III.D, where the heuristic joins the nodes that are farthest from each other in the embedding. -/
theorem partition_sides {M : Matrix V V ℝ} {v : V → ℝ} (hv : IsFiedlerVector M v) {i j : V}
    (hmax : ∀ a b, stretch v s(a, b) ≤ stretch v s(i, j)) :
    (v i < 0 ∧ 0 ≤ v j) ∨ (v j < 0 ∧ 0 ≤ v i) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_neg_pos hv.ne_zero hv.orthogonal
  simp only [stretch_mk, sq_le_sq] at hmax
  rcases le_total (v i) (v j) with h | h
  · have h1 := hmax j a
    have h2 := hmax b i
    rw [abs_sub_comm (v i), abs_of_nonneg (sub_nonneg.2 h)] at h1 h2
    exact Or.inl ⟨by linarith [le_abs_self (v j - v a)], by linarith [le_abs_self (v b - v i)]⟩
  · have h1 := hmax i a
    have h2 := hmax b j
    rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 h2
    exact Or.inr ⟨by linarith [le_abs_self (v i - v a)], by linarith [le_abs_self (v b - v j)]⟩

/-- **Problem (13)** (`eq:13`): the least sum of the squares of the distances of adjacent nodes, for node
coordinates with `1ᵀx = 0` and `xᵀx = 1`, is `λ₂`, and it is attained at the Fiedler vectors: the sum is
`xᵀLx`. -/
theorem linear_embedding [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast ((fun x => ∑ e ∈ G.edgeFinset, stretch x e) '' {x : V → ℝ | x ⬝ᵥ 1 = 0 ∧ x ⬝ᵥ x = 1})
      (algebraicConnectivity G) ∧
    ∀ v, IsFiedlerVector (laplacian G) v →
      ∑ e ∈ G.edgeFinset, stretch v e = algebraicConnectivity G := by
  constructor
  · have h := lam_two_isLeast (posSemidef_laplacian G) (laplacian_mulVec_one G)
    simp only [quad_laplacian] at h
    rwa [show {x : V → ℝ | x ⬝ᵥ 1 = 0 ∧ x ⬝ᵥ x = 1} = {x | x ⬝ᵥ x = 1 ∧ x ⬝ᵥ 1 = 0} from
      Set.ext fun _ => and_comm]
  · intro v hv
    rw [← quad_laplacian, hv.quad, algebraicConnectivity]

/-- **Section III.D** (`eq:13:trivial`): without the constraint `xᵀx = 1`, problem (13) has the optimal value `0`,
at `x = 0`. -/
theorem linear_embedding_trivial (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, stretch (0 : V → ℝ) e = 0) ∧
      IsLeast ((fun x => ∑ e ∈ G.edgeFinset, stretch x e) '' {x : V → ℝ | x ⬝ᵥ 1 = 0}) 0 := by
  have h0 : ∑ e ∈ G.edgeFinset, stretch (0 : V → ℝ) e = 0 := by
    rw [← quad_laplacian, zero_dotProduct]
  refine ⟨h0, ⟨0, by simp, h0⟩, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact sum_nonneg fun e _ => stretch_nonneg x e

end Ghosh2006
