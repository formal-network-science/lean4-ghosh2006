module

public import Fiedler1973.Preliminaries
public import Ghosh2006.External.HornJohnson1985.SecondEigenvalue
public import Ghosh2006.Spectrum.Basic

/-! # The second smallest eigenvalue of a matrix with the eigenvector `1`

A positive semidefinite matrix `M` with `M 1 = 0` has the smallest eigenvalue `0`, and `λ₂(M)` is the minimum of
`yᵀMy` over the unit vectors `y` orthogonal to `1`. -/

@[expose] public section

open Matrix Finset Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

omit [DecidableEq V] in
theorem mulVec_dotProduct_comm (hM : M.IsHermitian) (x y : V → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ M *ᵥ y := by
  have hT : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hT]

omit [DecidableEq V] in
theorem quad_nonneg (hM : M.PosSemidef) (x : V → ℝ) : 0 ≤ x ⬝ᵥ M *ᵥ x := by
  simpa using hM.dotProduct_mulVec_nonneg x

/-- The smallest eigenvalue of a positive semidefinite matrix `M` with `M 1 = 0` is `0`. -/
theorem lam_one_eq_zero [Nonempty V] (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) : lam M 1 = 0 := by
  have hc : 1 ≤ Fintype.card V := Fintype.card_pos
  refine le_antisymm ?_ ?_
  · refine lam_le_of_subspace hM.isHermitian le_rfl (Submodule.span ℝ {(1 : V → ℝ)})
      (finrank_span_singleton one_ne_zero).ge fun x hx => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [mulVec_smul, h1]
  · refine le_lam_of_subspace hM.isHermitian le_rfl hc ⊤ (by simp) fun x _ => ?_
    simpa using quad_nonneg hM x

/-- `λ₂(M)` is the minimum of `yᵀMy` over the unit vectors `y` orthogonal to `1`, by the result that the paper
cites from Horn and Johnson. -/
theorem lam_two_isLeast [Nontrivial V] (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) :
    IsLeast ((fun y => y ⬝ᵥ M *ᵥ y) '' {y | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0}) (lam M 2) := by
  have hc : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [lam_eq hM.isHermitian one_le_two hc]
  refine External.HornJohnson1985.second_smallest_isLeast hM.isHermitian one_ne_zero ?_
  have h := lam_one_eq_zero hM h1
  rw [lam_eq hM.isHermitian le_rfl (by omega)] at h
  rw [h, h1, zero_smul]

theorem lam_two_nonneg (hM : M.PosSemidef) : 0 ≤ lam M 2 := by
  by_cases hc : 2 ≤ Fintype.card V
  · exact le_lam_of_subspace hM.isHermitian one_le_two hc ⊤ (by simp) fun x _ => by
      simpa using quad_nonneg hM x
  · rw [lam, dite_eq_right (by tauto)]

/-- `λ₂(M) yᵀy ≤ yᵀMy` for every vector `y` orthogonal to `1`. -/
theorem lam_two_mul_le (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) :
    lam M 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ M *ᵥ y := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    refine h0 (funext fun i => ?_)
    have : ∑ j, y j = y i := Fintype.sum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj
    simpa [dotProduct, this] using hy
  obtain ⟨s, hs, hs'⟩ := exists_unit_smul h0
  have h := (lam_two_isLeast hM h1).2 ⟨s • y, ⟨hs, by rw [smul_dotProduct, hy, smul_zero]⟩, rfl⟩
  simp only [quad_smul] at h
  have h3 := mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg' y)
  rwa [mul_right_comm, hs', one_mul] at h3

/-- `λ₂(M)` is the second smallest eigenvalue in the sense of the formalization of Fiedler (1973). -/
theorem lam_two_eq_secondSmallestEigenvalue [Nontrivial V] (hM : M.IsHermitian) :
    lam M 2 = Fiedler1973.secondSmallestEigenvalue hM :=
  lam_eq hM one_le_two Fintype.one_lt_card

/-- There is a Fiedler vector. -/
theorem exists_isFiedlerVector [Nontrivial V] (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) :
    ∃ v, IsFiedlerVector M v := by
  obtain ⟨v, ⟨hv, hv1⟩, h⟩ := Fiedler1973.exists_eigenvector_secondSmallestEigenvalue hM h1
  exact ⟨v, hv, hv1, by rw [h, lam_two_eq_secondSmallestEigenvalue hM.isHermitian]⟩

omit [DecidableEq V] in
/-- An eigenvector for an eigenvalue other than `0` is orthogonal to `1`. -/
theorem orthogonal_one_of_eigenvector (hM : M.IsHermitian) (h1 : M *ᵥ 1 = 0) {μ : ℝ} (hμ : μ ≠ 0)
    {v : V → ℝ} (hv : M *ᵥ v = μ • v) : v ⬝ᵥ 1 = 0 := by
  have h := mulVec_dotProduct_comm hM v 1
  rw [hv, h1, dotProduct_zero, smul_dotProduct, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hμ

/-- For `λ₂(M) ≠ 0`, a Fiedler vector is a unit eigenvector for `λ₂(M)`: it is orthogonal to `1`. -/
theorem isFiedlerVector_iff (hM : M.IsHermitian) (h1 : M *ᵥ 1 = 0) (h2 : lam M 2 ≠ 0) {v : V → ℝ} :
    IsFiedlerVector M v ↔ v ⬝ᵥ v = 1 ∧ M *ᵥ v = lam M 2 • v :=
  ⟨fun h => ⟨h.unit, h.eigenvector⟩,
    fun h => ⟨h.1, orthogonal_one_of_eigenvector hM h1 h2 h.2, h.2⟩⟩

theorem IsFiedlerVector.quad {v : V → ℝ} (hv : IsFiedlerVector M v) : v ⬝ᵥ M *ᵥ v = lam M 2 := by
  rw [hv.eigenvector, dotProduct_smul, hv.unit, smul_eq_mul, mul_one]

theorem IsFiedlerVector.ne_zero {v : V → ℝ} (hv : IsFiedlerVector M v) : v ≠ 0 := by
  rintro rfl
  simpa using hv.unit

/-- For a symmetric matrix `M` with `M 1 = 0`, `λ₂(M)` is at most the value of the form at a unit vector
orthogonal to `1`, if this value is not negative. -/
theorem lam_two_le_quad (hM : M.IsHermitian) (h1 : M *ᵥ 1 = 0) {v : V → ℝ} (hv : v ⬝ᵥ v = 1)
    (hv1 : v ⬝ᵥ 1 = 0) (h : 0 ≤ v ⬝ᵥ M *ᵥ v) : lam M 2 ≤ v ⬝ᵥ M *ᵥ v := by
  have h1v : (1 : V → ℝ) ⬝ᵥ v = 0 := by rw [dotProduct_comm, hv1]
  have hV : Nonempty V := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    simp [dotProduct] at hv
  have h11 : 0 < (1 : V → ℝ) ⬝ᵥ 1 := dotProduct_self_pos one_ne_zero
  have hli : LinearIndependent ℝ ![(1 : V → ℝ), v] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have ht : t = 0 := by simpa [hv, hv1] using congrArg (v ⬝ᵥ ·) h
    have hs : s = 0 := by simpa [h1v, h11.ne'] using congrArg ((1 : V → ℝ) ⬝ᵥ ·) h
    exact ⟨hs, ht⟩
  refine lam_le_of_subspace hM one_le_two (Submodule.span ℝ (Set.range ![(1 : V → ℝ), v]))
    (by simpa using (finrank_span_eq_card hli).ge) fun x hx => ?_
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at hx
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hx
  have h1Mv : (1 : V → ℝ) ⬝ᵥ M *ᵥ v = 0 := by rw [← mulVec_dotProduct_comm hM, h1, zero_dotProduct]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv, hv1, h1v,
    mulVec_add, mulVec_smul, h1, h1Mv, smul_zero, mul_zero, mul_one, add_zero, zero_add]
  have := mul_nonneg h (mul_nonneg (mul_self_nonneg α) h11.le)
  nlinarith

end Ghosh2006
