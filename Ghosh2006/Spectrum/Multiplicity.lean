module

public import Ghosh2006.Spectrum.Explicit

/-! # The multiplicity of an eigenvalue

`eigenMultiplicity M μ`, the dimension of the eigenspace, is the number of the indices `k` with `λ_k = μ`. -/

@[expose] public section

open Matrix Finset Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

theorem mem_eigenspace_iff {μ : ℝ} {x : V → ℝ} :
    x ∈ Module.End.eigenspace (toLin' M) μ ↔ M *ᵥ x = μ • x := by
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]

/-- The dimension of the eigenspace of `μ` is the number of the `λ_k` that are equal to `μ`. -/
theorem eigenMultiplicity_eq_card (hM : M.IsHermitian) (μ : ℝ) :
    eigenMultiplicity M μ = #{i : Fin (Fintype.card V) | lam M (i + 1) = μ} := by
  obtain ⟨q, hq⟩ := exists_isEigenbasis hM
  set S : Finset (Fin (Fintype.card V)) := {i | lam M (i + 1) = μ} with hS
  have hSc (i : Fin (Fintype.card V)) (x : V → ℝ) (hx : M *ᵥ x = μ • x) (hi : i ∉ S) : q i ⬝ᵥ x = 0 := by
    have h := hq.dotProduct_mulVec_basis hM i x
    rw [hx, dotProduct_smul, smul_eq_mul] at h
    by_contra h2
    exact hi (by simpa [hS] using (mul_right_cancel₀ h2 h).symm)
  apply le_antisymm
  · let T : Module.End.eigenspace (toLin' M) μ →ₗ[ℝ] S → ℝ :=
      (LinearMap.pi fun j : S => dotProductBilin ℝ ℝ (q j)) ∘ₗ Submodule.subtype _
    have hT : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine Subtype.ext (hq.ext_dotProduct fun i => ?_)
      rw [ZeroMemClass.coe_zero, dotProduct_zero]
      by_cases hi : i ∈ S
      · exact congrFun hx ⟨i, hi⟩
      · exact hSc i x (mem_eigenspace_iff.1 x.2) hi
    rw [eigenMultiplicity]
    simpa using LinearMap.finrank_le_finrank_of_injective hT
  · have h1 := le_finrank_orthogonal q Sᶜ
    have h2 : LinearMap.ker (LinearMap.pi fun j : (Sᶜ : Finset _) => dotProductBilin ℝ ℝ (q j)) ≤
        Module.End.eigenspace (toLin' M) μ := by
      intro x hx
      rw [mem_eigenspace_iff]
      refine hq.ext_dotProduct fun i => ?_
      rw [hq.dotProduct_mulVec_basis hM, dotProduct_smul, smul_eq_mul]
      by_cases hi : i ∈ S
      · rw [show lam M (i + 1) = μ by simpa [hS] using hi]
      · have h3 : q i ⬝ᵥ x = 0 := congrFun (LinearMap.mem_ker.1 hx) ⟨i, mem_compl.2 hi⟩
        rw [h3, mul_zero, mul_zero]
    have h3 := Submodule.finrank_mono h2
    rw [card_compl, Fintype.card_fin] at h1
    have h4 : #S ≤ Fintype.card V := by simpa using card_le_univ S
    rw [eigenMultiplicity]
    omega

/-- The multiplicity from an explicit list of the eigenvalues. -/
theorem explicit_multiplicity {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {μ : Fin n → ℝ}
    (h : ∀ i : Fin n, lam M (i + 1) = μ i) (x : ℝ) : eigenMultiplicity M x = #{i | μ i = x} := by
  rw [eigenMultiplicity_eq_card hM]
  refine card_equiv (finCongr (Fintype.card_fin n)) fun i => ?_
  simp only [mem_filter, mem_univ, true_and]
  rw [← h]
  rfl

/-- If `μ ≠ 0` is an eigenvalue of multiplicity `r` of a matrix `M` with `M 1 = 0`, then `λ_k ≤ μ` for
`k ≤ r + 1`, for `μ ≥ 0`: the eigenvectors for `μ` and `1` span a subspace of dimension `r + 1`. -/
theorem lam_succ_eigenMultiplicity_le (hM : M.IsHermitian) (h1 : M *ᵥ 1 = 0) [Nonempty V] {μ : ℝ}
    (hμ : 0 < μ) : eigenMultiplicity M μ + 1 ≤ Fintype.card V ∧
      lam M (eigenMultiplicity M μ + 1) ≤ μ := by
  set W := Module.End.eigenspace (toLin' M) μ with hW
  set T := Submodule.span ℝ {(1 : V → ℝ)} with hT
  have hone : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
  have hdisj : W ⊓ T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxT⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxT
    have h := mem_eigenspace_iff.1 hxW
    rw [mulVec_smul, h1, smul_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hμ.ne'
  have hdim : finrank ℝ (W ⊔ T : Submodule ℝ (V → ℝ)) = eigenMultiplicity M μ + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W T
    rw [hdisj, finrank_bot, add_zero, hT, finrank_span_singleton one_ne_zero] at h
    exact h
  refine ⟨hdim ▸ (by simpa using Submodule.finrank_le (W ⊔ T)),
    lam_le_of_subspace hM (by omega) (W ⊔ T) hdim.ge fun x hx => ?_⟩
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hw' := mem_eigenspace_iff.1 hw
  have hw1 : w ⬝ᵥ 1 = 0 := orthogonal_one_of_eigenvector hM h1 hμ.ne' hw'
  have e1 : (w + c • (1 : V → ℝ)) ⬝ᵥ M *ᵥ (w + c • 1) = μ * (w ⬝ᵥ w) := by
    rw [mulVec_add, mulVec_smul, h1, smul_zero, add_zero, hw', dotProduct_smul, add_dotProduct,
      smul_dotProduct, dotProduct_comm 1 w, hw1, smul_zero, add_zero, smul_eq_mul]
  have e2 : (w + c • (1 : V → ℝ)) ⬝ᵥ (w + c • 1) = w ⬝ᵥ w + c ^ 2 * Fintype.card V := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_comm 1 w, hw1,
      hone, smul_eq_mul]
    ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hμ.le

end Ghosh2006
