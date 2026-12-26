module

public import Fiedler1973.External.Courant.MinMax

/-! # The second smallest eigenvalue as a minimum

R. A. Horn, C. R. Johnson, *Matrix Analysis* (1985), Section 4.2: the second smallest eigenvalue of a
symmetric matrix is the minimum of its quadratic form over the unit vectors orthogonal to an eigenvector for
the smallest one. -/

@[expose] public section

open Matrix Finset Module

namespace External.HornJohnson1985

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- The vectors orthogonal to a nonzero vector form a subspace of dimension `n - 1`. -/
theorem finrank_orthogonal {u : n → ℝ} (hu : u ≠ 0) :
    finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ u)) + 1 = Fintype.card n := by
  have h := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ u)
  have h1 : LinearMap.range (dotProductBilin ℝ ℝ u) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 =>
      hu (dotProduct_self_eq_zero.1 (LinearMap.congr_fun h0 u)))
  rw [h1, finrank_top, finrank_self, finrank_fintype_fun_eq_card] at h
  omega

/-- **Horn and Johnson, Section 4.2** (`horn1985:4.2`). Let `A` be a symmetric matrix with `n ≥ 2` rows and
eigenvalues `λ₁ ≤ λ₂ ≤ … ≤ λ_n`, and `u` an eigenvector for `λ₁`. Then `λ₂` is the minimum of `xᵀAx` over the
unit vectors `x` orthogonal to `u`. Mathlib lists the eigenvalues in decreasing order from the index `0`, so
that `λ_k` has the index `n - k`. Proved from Courant's theorem: the vectors orthogonal to `u` form a subspace of
dimension `n - 1`, and for a unit vector `x` orthogonal to `u` the largest value of the form on the unit vectors
of the plane of `u` and `x` is `xᵀAx`. -/
theorem second_smallest_isLeast [Nontrivial n] (hA : A.IsHermitian) {u : n → ℝ} (hu : u ≠ 0)
    (hAu : A *ᵥ u =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ • u) :
    IsLeast ((fun x => x ⬝ᵥ A *ᵥ x) '' {x | x ⬝ᵥ x = 1 ∧ x ⬝ᵥ u = 0})
      (hA.eigenvalues₀ ⟨Fintype.card n - 2, Nat.sub_lt Fintype.card_pos two_pos⟩) := by
  have hcard : 1 < Fintype.card n := Fintype.one_lt_card
  set l₁ := hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have huu : 0 < u ⬝ᵥ u := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    fun h => hu (dotProduct_self_eq_zero.1 h.symm)
  have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hmem (x : n → ℝ) : x ∈ LinearMap.ker (dotProductBilin ℝ ℝ u) ↔ x ⬝ᵥ u = 0 := by
    rw [LinearMap.mem_ker, dotProductBilin_apply_apply, dotProduct_comm]
  -- the smallest eigenvalue is at most every value on the unit vectors
  have hsmall (x : n → ℝ) (hx : x ⬝ᵥ x = 1) : l₁ ≤ x ⬝ᵥ A *ᵥ x := by
    rw [hA.dotProduct_mulVec_eq_sum, ← mul_one l₁, ← hx, hA.dotProduct_self_eq_sum, mul_sum]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank]
    exact hA.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega))
  have hge (x : n → ℝ) (hx : x ⬝ᵥ x = 1) (hxu : x ⬝ᵥ u = 0) :
      hA.eigenvalues₀ ⟨Fintype.card n - 2, Nat.sub_lt Fintype.card_pos two_pos⟩ ≤ x ⬝ᵥ A *ᵥ x := by
    have hux : u ⬝ᵥ x = 0 := by rw [dotProduct_comm, hxu]
    have hli : LinearIndependent ℝ ![u, x] := by
      refine LinearIndependent.pair_iff.2 fun s t h => ?_
      have ht : t = 0 := by simpa [hx, hxu] using congrArg (x ⬝ᵥ ·) h
      have hs : s = 0 := by simpa [hux, huu.ne'] using congrArg (u ⬝ᵥ ·) h
      exact ⟨hs, ht⟩
    have hdim : finrank ℝ (Submodule.span ℝ (Set.range ![u, x])) = 2 := by
      simpa using finrank_span_eq_card hli
    obtain ⟨y, hyU, hy1, hy⟩ := hA.exists_eigenvalues₀_le
      ⟨Fintype.card n - 2, Nat.sub_lt Fintype.card_pos two_pos⟩ (Submodule.span ℝ (Set.range ![u, x]))
      (by rw [hdim]; simp only; omega)
    refine hy.trans ?_
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at hyU
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hyU
    have huAx : u ⬝ᵥ A *ᵥ x = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, hAu, smul_dotProduct, hux, smul_zero]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hxu, hux,
      mulVec_add, mulVec_smul, hAu, huAx, mul_zero, mul_one, add_zero, zero_add] at hy1 ⊢
    have h1 := hsmall x hx
    have h2 : 0 ≤ α * (α * (u ⬝ᵥ u)) := by
      rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg α) huu.le
    have h3 := mul_nonneg h2 (sub_nonneg.2 h1)
    have h4 := congrArg (· * (x ⬝ᵥ A *ᵥ x)) hy1
    simp only [one_mul] at h4
    linarith
  obtain ⟨x, hxU, hx1, hx⟩ := hA.exists_le_eigenvalues₀
    ⟨Fintype.card n - 2, Nat.sub_lt Fintype.card_pos two_pos⟩ (LinearMap.ker (dotProductBilin ℝ ℝ u))
    (by have := finrank_orthogonal hu; simp only; omega)
  have hxu := (hmem x).1 hxU
  exact ⟨⟨x, ⟨hx1, hxu⟩, le_antisymm hx (hge x hx1 hxu)⟩,
    by rintro _ ⟨y, ⟨hy1, hyu⟩, rfl⟩; exact hge y hy1 hyu⟩

end External.HornJohnson1985
