module

public import Fiedler1973.External.Courant.MinMax

/-! # The eigenvalues of a rank-one modification

J. R. Bunch, C. P. Nielsen, D. C. Sorensen, *Rank-one modification of the symmetric eigenproblem*, Numerische
Mathematik 31 (1978), 31–48. Mathlib lists the eigenvalues in decreasing order, `λ₀ ≥ λ₁ ≥ …`. -/

@[expose] public section

open Matrix Finset Module

namespace External.BunchNielsenSorensen1978

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ} {ρ : ℝ} {z : n → ℝ}

theorem quad_update (A : Matrix n n ℝ) (ρ : ℝ) (z x : n → ℝ) :
    x ⬝ᵥ (A + ρ • vecMulVec z z) *ᵥ x = x ⬝ᵥ A *ᵥ x + ρ * (z ⬝ᵥ x) ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul,
    dotProduct_smul, dotProduct_comm x z, smul_eq_mul, smul_eq_mul, sq]

omit [Fintype n] in
theorem isHermitian_update (hA : A.IsHermitian) (ρ : ℝ) (z : n → ℝ) :
    (A + ρ • vecMulVec z z).IsHermitian := by
  refine hA.add ?_
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- **Bunch, Nielsen and Sorensen (1978), Theorem 1, p. 32**, the interlacing (`bunch1978:1`): for `ρ ≥ 0`, the
eigenvalues `λ'` of `A + ρ z zᵀ` and `λ` of `A`, both in decreasing order, satisfy
`λ'₀ ≥ λ₀ ≥ λ'₁ ≥ λ₁ ≥ …`. The source states it for a diagonal matrix `A` and refers to Wilkinson and to
Thompson for the proof. Proved here for a symmetric matrix from Courant's theorem: `A` and `A + ρ z zᵀ` have the
same quadratic form on the vectors orthogonal to `z`. -/
theorem interlacing [DecidableEq n] (hA : A.IsHermitian) (hρ : 0 ≤ ρ) :
    (∀ i, hA.eigenvalues₀ i ≤ (isHermitian_update hA ρ z).eigenvalues₀ i) ∧
      ∀ i j : Fin (Fintype.card n), (i : ℕ) + 1 = j →
        (isHermitian_update hA ρ z).eigenvalues₀ j ≤ hA.eigenvalues₀ i := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨⟨U, hU, hm⟩, -⟩ := External.Courant.maximin hA i
    obtain ⟨x, hxU, hx1, hx⟩ := (isHermitian_update hA ρ z).exists_le_eigenvalues₀ i U hU.ge
    refine (hm.2 ⟨x, ⟨hxU, hx1⟩, rfl⟩).trans (le_trans ?_ hx)
    rw [quad_update]
    exact le_add_of_nonneg_right (mul_nonneg hρ (sq_nonneg _))
  · obtain ⟨⟨U, hU, hm⟩, -⟩ := External.Courant.maximin (isHermitian_update hA ρ z) j
    have hK : Fintype.card n ≤ finrank ℝ (LinearMap.ker (dotProductBilin ℝ ℝ z)) + 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ z)
      have h2 := Submodule.finrank_le (LinearMap.range (dotProductBilin ℝ ℝ z))
      rw [finrank_fintype_fun_eq_card] at h
      rw [finrank_self] at h2
      omega
    set K := LinearMap.ker (dotProductBilin ℝ ℝ z)
    have hUK : (i : ℕ) + 1 ≤ finrank ℝ (U ⊓ K : Submodule ℝ (n → ℝ)) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq U K
      have h2 := Submodule.finrank_le (U ⊔ K)
      rw [finrank_fintype_fun_eq_card] at h2
      omega
    obtain ⟨x, hxU, hx1, hx⟩ := hA.exists_le_eigenvalues₀ i (U ⊓ K) hUK
    have h := hm.2 ⟨x, ⟨hxU.1, hx1⟩, rfl⟩
    have hz : z ⬝ᵥ x = 0 := hxU.2
    simp only [quad_update, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    exact h.trans hx

/-- **Bunch, Nielsen and Sorensen (1978), Theorem 1, p. 32**, the strict inequalities (`bunch1978:1:strict`): an
eigenvalue `μ` of `A` that has an eigenvector, and none orthogonal to `z`, is not an eigenvalue of `A + ρ z zᵀ`,
for `ρ ≠ 0`. The source states the strict inequalities for a diagonal matrix `A` with distinct entries and a vector `z`
without an entry `0`. This is the fact about one eigenvalue from which they follow; the paper needs it for each
eigenvalue on its own, since the first entry of its vector `u` is `0`. -/
theorem update_mulVec_ne (hA : A.IsHermitian) (hρ : ρ ≠ 0) {μ : ℝ} {q : n → ℝ} (hq : q ≠ 0)
    (hAq : A *ᵥ q = μ • q) (h : ∀ w, w ≠ 0 → A *ᵥ w = μ • w → z ⬝ᵥ w ≠ 0) {w : n → ℝ} (hw : w ≠ 0) :
    (A + ρ • vecMulVec z z) *ᵥ w ≠ μ • w := by
  intro hCw
  have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have h1 : (A + ρ • vecMulVec z z) *ᵥ w = A *ᵥ w + (ρ * (z ⬝ᵥ w)) • z := by
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  rw [h1] at hCw
  have h2 := congrArg (q ⬝ᵥ ·) hCw
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, hAq, smul_dotProduct, smul_eq_mul, add_eq_left,
    dotProduct_comm q z] at h2
  have hzw : z ⬝ᵥ w = 0 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact (mul_eq_zero.1 h3).resolve_left hρ
    · exact absurd h3 (h q hq hAq)
  rw [hzw, mul_zero, zero_smul, add_zero] at hCw
  exact h w hw hCw hzw

end External.BunchNielsenSorensen1978
