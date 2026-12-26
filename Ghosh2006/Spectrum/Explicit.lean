module

public import Ghosh2006.Introduction.Connectivity

/-! # Explicit eigenvalue decompositions

If a symmetric matrix has orthogonal eigenvectors `w₁, …, w_n` for `μ₁ ≤ … ≤ μ_n`, then `λ_k = μ_k`. The
examples of this development use it, for graphs given by the list of their edges. -/

@[expose] public section

open Matrix Finset Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

theorem quad_of_orthonormal (hM : M.IsHermitian) {q : Fin (Fintype.card V) → V → ℝ}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) {μ : Fin (Fintype.card V) → ℝ}
    (hMq : ∀ i, M *ᵥ q i = μ i • q i) (x : V → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i, μ i * (q i ⬝ᵥ x) ^ 2 := by
  rw [expansion_of_orthonormal hq]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_dotProduct_comm hM, hMq, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq V] in
theorem le_finrank_orthogonal (q : Fin (Fintype.card V) → V → ℝ) (S : Finset (Fin (Fintype.card V))) :
    Fintype.card V ≤ finrank ℝ (LinearMap.ker (LinearMap.pi fun j : S => dotProductBilin ℝ ℝ (q j))) +
      S.card := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi fun j : S => dotProductBilin ℝ ℝ (q j))
  have h2 := Submodule.finrank_le (LinearMap.range (LinearMap.pi fun j : S => dotProductBilin ℝ ℝ (q j)))
  simp only [finrank_fintype_fun_eq_card, Fintype.card_coe] at h h2
  omega

/-- The eigenvalues of `M` from an orthonormal basis of eigenvectors. -/
theorem lam_eq_of_orthonormal (hM : M.IsHermitian) {q : Fin (Fintype.card V) → V → ℝ}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) {μ : Fin (Fintype.card V) → ℝ}
    (hMq : ∀ i, M *ᵥ q i = μ i • q i) (hμ : Monotone μ) (i : Fin (Fintype.card V)) :
    lam M (i + 1) = μ i := by
  have hself (x : V → ℝ) : x ⬝ᵥ x = ∑ j, (q j ⬝ᵥ x) ^ 2 := by
    rw [expansion_of_orthonormal hq]; exact sum_congr rfl fun j _ => (sq _).symm
  have hker (S : Finset (Fin (Fintype.card V))) (x : V → ℝ)
      (hx : x ∈ LinearMap.ker (LinearMap.pi fun j : S => dotProductBilin ℝ ℝ (q j))) :
      ∀ j ∈ S, q j ⬝ᵥ x = 0 := fun j hj => congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩
  apply le_antisymm
  · refine lam_le_of_subspace hM (by omega)
      (LinearMap.ker (LinearMap.pi fun j : (Ioi i : Finset _) => dotProductBilin ℝ ℝ (q j))) ?_
      fun x hx => ?_
    · have := le_finrank_orthogonal q (Ioi i)
      rw [Fin.card_Ioi] at this
      omega
    · rw [quad_of_orthonormal hM hq hMq, hself, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases le_or_gt j i with h | h
      · exact mul_le_mul_of_nonneg_right (hμ h) (sq_nonneg _)
      · simp [hker _ x hx j (mem_Ioi.2 h)]
  · refine le_lam_of_subspace hM (by omega) (by omega)
      (LinearMap.ker (LinearMap.pi fun j : (Iio i : Finset _) => dotProductBilin ℝ ℝ (q j))) ?_
      fun x hx => ?_
    · have := le_finrank_orthogonal q (Iio i)
      rw [Fin.card_Iio] at this
      omega
    · rw [quad_of_orthonormal hM hq hMq, hself, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rcases le_or_gt i j with h | h
      · exact mul_le_mul_of_nonneg_right (hμ h) (sq_nonneg _)
      · simp [hker _ x hx j (mem_Iio.2 h)]

/-- The eigenvalues of a matrix on `Fin n`, and an eigenvalue decomposition of it, from an orthogonal basis of
eigenvectors. -/
theorem explicit_spectrum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (w : Fin n → Fin n → ℝ) (μ : Fin n → ℝ) (hw0 : ∀ i, 0 < w i ⬝ᵥ w i)
    (hw : ∀ i j, i ≠ j → w i ⬝ᵥ w j = 0) (hMw : ∀ i, M *ᵥ w i = μ i • w i) (hμ : Monotone μ) :
    (∀ i : Fin n, lam M (i + 1) = μ i) ∧ ∃ q, IsEigenbasis M q ∧
      ∀ (i : Fin (Fintype.card (Fin n))) (x : Fin n → ℝ), (q i ⬝ᵥ x) ^ 2 =
        (w (i.cast (Fintype.card_fin n)) ⬝ᵥ x) ^ 2 /
          (w (i.cast (Fintype.card_fin n)) ⬝ᵥ w (i.cast (Fintype.card_fin n))) := by
  let c := Fin.cast (Fintype.card_fin n)
  let q : Fin (Fintype.card (Fin n)) → Fin n → ℝ := fun i => (√(w (c i) ⬝ᵥ w (c i)))⁻¹ • w (c i)
  have hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0 := by
    intro i j
    simp only [q, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hw0 _).le, inv_mul_cancel₀ (hw0 _).ne']
    · rw [hw _ _ (fun h' => h (Fin.cast_injective _ h'))]
      simp
  have hMq : ∀ i, M *ᵥ q i = μ (c i) • q i := by
    intro i
    simp only [q, mulVec_smul, hMw, smul_comm (μ (c i))]
  have hlam := lam_eq_of_orthonormal hM hq hMq (hμ.comp (Fin.cast_strictMono _).monotone)
  refine ⟨fun i => hlam (i.cast (Fintype.card_fin n).symm), q, ⟨hq, fun i => ?_⟩, fun i x => ?_⟩
  · rw [hlam i]; exact hMq i
  · simp only [q, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt (hw0 _).le]
    rw [div_eq_inv_mul]

/-- The sum of the secular equation (11) from the orthogonal basis of `explicit_spectrum`. -/
theorem explicit_secularSum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → Fin n → ℝ} {μ : Fin n → ℝ}
    {q : Fin (Fintype.card (Fin n)) → Fin n → ℝ} (hlam : ∀ i : Fin n, lam M (i + 1) = μ i)
    (hq : ∀ (i : Fin (Fintype.card (Fin n))) (x : Fin n → ℝ), (q i ⬝ᵥ x) ^ 2 =
      (w (i.cast (Fintype.card_fin n)) ⬝ᵥ x) ^ 2 /
        (w (i.cast (Fintype.card_fin n)) ⬝ᵥ w (i.cast (Fintype.card_fin n)))) (a : Fin n → ℝ) (d : ℝ) :
    secularSum M q a d =
      ∑ m : Fin n, if 0 < (m : ℕ) then (w m ⬝ᵥ a) ^ 2 / (w m ⬝ᵥ w m) / (d - μ m) else 0 := by
  rw [secularSum, ← (finCongr (Fintype.card_fin n)).symm.sum_comp]
  refine sum_congr rfl fun m _ => ?_
  rw [hq, ← hlam m]
  rfl

theorem laplacian_bot : laplacian (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [(equation1 (⊥ : SimpleGraph V)).2.1]
  exact sum_eq_zero fun l hl => absurd hl (by simp)

/-- The Laplacian matrix of the graph with the edges of `E`. -/
theorem laplacian_bot_addEdges {E : Finset (Sym2 V)} (hE : ∀ l ∈ E, ¬ l.IsDiag) :
    laplacian (addEdges ⊥ E) = ∑ l ∈ E, edgeMatrix l := by
  rw [laplacian_addEdges fun l hl => ⟨hE l hl, by simp⟩, laplacian_bot, zero_add]

end Ghosh2006
