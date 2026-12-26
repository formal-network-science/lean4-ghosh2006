module

public import Fiedler1973.External.Courant.MinMax
public import Ghosh2006.Defs

/-! # The eigenvalues `λ₁ ≤ … ≤ λ_n` of a symmetric matrix

Courant's theorem for `Ghosh2006.lam`, in the form of a test on subspaces: `λ_k ≤ c` if `xᵀMx ≤ c xᵀx` on
a subspace of dimension `k`, and `λ_k ≥ c` if `xᵀMx ≥ c xᵀx` on one of dimension `n - k + 1`. The existence of
an eigenvalue decomposition, the expansion of vectors in it, and the continuity of `λ_k`. -/

@[expose] public section

open Matrix Finset Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {M A B : Matrix V V ℝ} {k : ℕ} {c : ℝ}

theorem lam_eq (hM : M.IsHermitian) (h1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    lam M k = hM.eigenvalues₀ ⟨Fintype.card V - k, by omega⟩ :=
  dite_eq_left (c := M.IsHermitian ∧ 1 ≤ k ∧ k ≤ Fintype.card V) ⟨hM, h1, hk⟩

/-- The numbers `λ₁ ≤ … ≤ λ_n` are in increasing order. -/
theorem lam_mono (hM : M.IsHermitian) {j : ℕ} (h1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ Fintype.card V) :
    lam M j ≤ lam M k := by
  rw [lam_eq hM h1 (hjk.trans hk), lam_eq hM (h1.trans hjk) hk]
  exact hM.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))

omit [DecidableEq V] in
theorem dotProduct_self_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h => hx (dotProduct_self_eq_zero.1 h.symm)

omit [DecidableEq V] in
theorem dotProduct_self_nonneg' (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq V] in
/-- A nonzero vector is a multiple of a unit vector. -/
theorem exists_unit_smul {x : V → ℝ} (hx : x ≠ 0) :
    ∃ s : ℝ, (s • x) ⬝ᵥ (s • x) = 1 ∧ s ^ 2 * (x ⬝ᵥ x) = 1 := by
  have h := dotProduct_self_pos hx
  have hs : (√(x ⬝ᵥ x))⁻¹ ^ 2 * (x ⬝ᵥ x) = 1 := by
    rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  refine ⟨(√(x ⬝ᵥ x))⁻¹, ?_, hs⟩
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← sq, hs]

omit [DecidableEq V] in
theorem quad_smul (M : Matrix V V ℝ) (s : ℝ) (x : V → ℝ) :
    (s • x) ⬝ᵥ M *ᵥ (s • x) = s ^ 2 * (x ⬝ᵥ M *ᵥ x) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, sq]

/-- Courant's theorem as an upper bound: `λ_k ≤ c` if `xᵀMx ≤ c xᵀx` on a subspace of dimension at least
`k`. -/
theorem lam_le_of_subspace (hM : M.IsHermitian) (h1 : 1 ≤ k) (U : Submodule ℝ (V → ℝ))
    (hU : k ≤ finrank ℝ U) (h : ∀ x ∈ U, x ⬝ᵥ M *ᵥ x ≤ c * (x ⬝ᵥ x)) : lam M k ≤ c := by
  have hk : k ≤ Fintype.card V := hU.trans (by simpa using Submodule.finrank_le U)
  rw [lam_eq hM h1 hk]
  obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_eigenvalues₀_le ⟨Fintype.card V - k, by omega⟩ U
    (by simp only; omega)
  simpa [hx1] using hx.trans (h x hxU)

/-- Courant's theorem as a lower bound: `c ≤ λ_k` if `c xᵀx ≤ xᵀMx` on a subspace of dimension at least
`n - k + 1`. -/
theorem le_lam_of_subspace (hM : M.IsHermitian) (h1 : 1 ≤ k) (hk : k ≤ Fintype.card V)
    (U : Submodule ℝ (V → ℝ)) (hU : Fintype.card V + 1 ≤ finrank ℝ U + k)
    (h : ∀ x ∈ U, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x) : c ≤ lam M k := by
  rw [lam_eq hM h1 hk]
  obtain ⟨x, hxU, hx1, hx⟩ := hM.exists_le_eigenvalues₀ ⟨Fintype.card V - k, by omega⟩ U
    (by simp only; omega)
  simpa [hx1] using (h x hxU).trans hx

/-- Courant's theorem: `xᵀMx ≤ λ_k xᵀx` on some subspace of dimension `k`. -/
theorem exists_subspace_le_lam (hM : M.IsHermitian) (h1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ U : Submodule ℝ (V → ℝ), finrank ℝ U = k ∧
      ∀ x ∈ U, x ⬝ᵥ M *ᵥ x ≤ lam M k * (x ⬝ᵥ x) := by
  obtain ⟨⟨U, hU, hm⟩, -⟩ := External.Courant.minimax hM ⟨Fintype.card V - k, by omega⟩
  refine ⟨U, by rw [hU]; simp only; omega, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨s, hs, hs'⟩ := exists_unit_smul h0
  have h := hm.2 ⟨s • x, ⟨U.smul_mem s hx, hs⟩, rfl⟩
  simp only [quad_smul] at h
  rw [← lam_eq hM h1 hk] at h
  have h3 := mul_le_mul_of_nonneg_right h (dotProduct_self_pos h0).le
  rwa [mul_right_comm, hs', one_mul] at h3

/-- Courant's theorem: `λ_k xᵀx ≤ xᵀMx` on some subspace of dimension `n - k + 1`. -/
theorem exists_subspace_lam_le (hM : M.IsHermitian) (h1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ U : Submodule ℝ (V → ℝ), finrank ℝ U + k = Fintype.card V + 1 ∧
      ∀ x ∈ U, lam M k * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  obtain ⟨⟨U, hU, hm⟩, -⟩ := External.Courant.maximin hM ⟨Fintype.card V - k, by omega⟩
  refine ⟨U, by rw [hU]; simp only; omega, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨s, hs, hs'⟩ := exists_unit_smul h0
  have h := hm.2 ⟨s • x, ⟨U.smul_mem s hx, hs⟩, rfl⟩
  simp only [quad_smul] at h
  rw [← lam_eq hM h1 hk] at h
  have h3 := mul_le_mul_of_nonneg_right h (dotProduct_self_pos h0).le
  rwa [mul_right_comm, hs', one_mul] at h3

/-- If `xᵀAx ≤ xᵀBx + δ xᵀx` for every `x`, then `λ_k(A) ≤ λ_k(B) + δ`. -/
theorem lam_le_lam_add (hA : A.IsHermitian) (hB : B.IsHermitian) (h1 : 1 ≤ k)
    (hk : k ≤ Fintype.card V) {δ : ℝ} (h : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x + δ * (x ⬝ᵥ x)) :
    lam A k ≤ lam B k + δ := by
  obtain ⟨U, hU, hB'⟩ := exists_subspace_le_lam hB h1 hk
  refine lam_le_of_subspace hA h1 U hU.ge fun x hx => (h x).trans ?_
  rw [add_mul]
  exact add_le_add_left (hB' x hx) _

/-- `λ_k` increases with the matrix. -/
theorem lam_le_lam (hA : A.IsHermitian) (hB : B.IsHermitian) (h1 : 1 ≤ k)
    (hk : k ≤ Fintype.card V) (h : ∀ x, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x) : lam A k ≤ lam B k := by
  simpa using lam_le_lam_add hA hB h1 hk (δ := 0) (by simpa using h)

omit [DecidableEq V] in
theorem abs_quad_le (E : Matrix V V ℝ) (x : V → ℝ) :
    |x ⬝ᵥ E *ᵥ x| ≤ (∑ i, ∑ j, |E i j|) * (x ⬝ᵥ x) := by
  have key (i j : V) : |x i * (E i j * x j)| ≤ |E i j| * (x ⬝ᵥ x) := by
    have h (l : V) : x l ^ 2 ≤ x ⬝ᵥ x := by
      rw [sq]; exact single_le_sum (f := fun l => x l * x l) (fun _ _ => mul_self_nonneg _) (mem_univ l)
    have h2 : |x i| * |x j| ≤ x ⬝ᵥ x := by
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), h i, h j]
    calc |x i * (E i j * x j)| = |E i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h : x ⬝ᵥ E *ᵥ x = ∑ i, ∑ j, x i * (E i j * x j) := by simp only [dotProduct, mulVec, mul_sum]
  rw [h, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_)
  rw [sum_mul]
  exact sum_le_sum fun j _ => key i j

/-- `|λ_k(A) - λ_k(B)|` is at most the sum of the absolute values of the entries of `A - B`. -/
theorem abs_lam_sub_lam_le (hA : A.IsHermitian) (hB : B.IsHermitian) (h1 : 1 ≤ k)
    (hk : k ≤ Fintype.card V) : |lam A k - lam B k| ≤ ∑ i, ∑ j, |A i j - B i j| := by
  have h (x : V → ℝ) := abs_le.1 (abs_quad_le (A - B) x)
  simp only [sub_mulVec, dotProduct_sub, Matrix.sub_apply] at h
  rw [abs_le]
  constructor
  · have := lam_le_lam_add hB hA h1 hk (δ := ∑ i, ∑ j, |A i j - B i j|)
      fun x => by have := (h x).1; linarith
    linarith
  · have := lam_le_lam_add hA hB h1 hk (δ := ∑ i, ∑ j, |A i j - B i j|)
      fun x => by have := (h x).2; linarith
    linarith

/-- `λ_k` is a continuous function of a symmetric matrix. -/
theorem continuousWithinAt_lam (hA : A.IsHermitian) (h1 : 1 ≤ k) (hk : k ≤ Fintype.card V) :
    ContinuousWithinAt (fun M => lam M k) {M : Matrix V V ℝ | M.IsHermitian} A := by
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hcont : Continuous fun M : Matrix V V ℝ => ∑ i, ∑ j, |M i j - A i j| := by fun_prop
  have h0 := (hcont.tendsto A).mono_left (nhdsWithin_le_nhds (s := {M : Matrix V V ℝ | M.IsHermitian}))
  simp only [sub_self, abs_zero, sum_const_zero] at h0
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with M hM
  rw [Real.dist_eq]
  exact abs_lam_sub_lam_le hM hA h1 hk

/-! ### Eigenvalue decompositions -/

/-- The expansion of vectors in an orthonormal basis. -/
theorem expansion_of_orthonormal {q : Fin (Fintype.card V) → V → ℝ}
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ i, (q i ⬝ᵥ x) * (q i ⬝ᵥ y) := by
  let Q : Matrix (Fin (Fintype.card V)) V ℝ := Matrix.of q
  have h1 : Q * Qᵀ = 1 := by
    ext i j
    exact (hq i j).trans (Matrix.one_apply ..).symm
  have h2 : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFin V).symm).1 h1
  calc x ⬝ᵥ y = x ⬝ᵥ (Qᵀ * Q) *ᵥ y := by rw [h2, one_mulVec]
    _ = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    _ = _ := rfl

/-- The eigenvalues of Mathlib, listed as `λ₁, …, λ_n`. -/
theorem exists_equiv_eigenvalues (hM : M.IsHermitian) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, hM.eigenvalues (e i) = lam M (i + 1) := by
  refine ⟨Fin.revPerm.trans hM.rank.symm, fun i => ?_⟩
  rw [lam_eq hM (by omega) (by omega), Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank]
  congr 1
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.revPerm_apply]
  ext
  simp [Fin.val_rev]

/-- A symmetric matrix has an eigenvalue decomposition. -/
theorem exists_isEigenbasis (hM : M.IsHermitian) : ∃ q, IsEigenbasis M q := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues hM
  have hdot (a b : V) : (hM.eigenvectorBasis a : V → ℝ) ⬝ᵥ hM.eigenvectorBasis b =
      if a = b then 1 else 0 := by
    change hM.eigenCoord a _ = _
    rw [Matrix.IsHermitian.eigenCoord_eq_repr, WithLp.toLp_ofLp, OrthonormalBasis.repr_self]
    simp
  refine ⟨fun i => hM.eigenvectorBasis (e i), fun i j => ?_, fun i => ?_⟩
  · rw [hdot]; simp
  · rw [← he]
    exact hM.mulVec_eigenvectorBasis (e i)

/-- The characteristic polynomial: `det (t I - M) = ∏ᵢ (t - λᵢ)`. -/
theorem det_smul_one_sub (hM : M.IsHermitian) (t : ℝ) :
    (t • (1 : Matrix V V ℝ) - M).det = ∏ i : Fin (Fintype.card V), (t - lam M (i + 1)) := by
  obtain ⟨e, he⟩ := exists_equiv_eigenvalues hM
  have h := congrArg (Polynomial.eval t) hM.charpoly_eq
  rw [Matrix.eval_charpoly, Polynomial.eval_prod] at h
  rw [show t • (1 : Matrix V V ℝ) = Matrix.scalar V t by ext i j; simp [Matrix.one_apply, diagonal_apply],
    h, ← e.prod_comp]
  exact prod_congr rfl fun i _ => by simp [he]

namespace IsEigenbasis

variable {q : Fin (Fintype.card V) → V → ℝ} (hq : IsEigenbasis M q)
include hq

theorem expansion (x y : V → ℝ) : x ⬝ᵥ y = ∑ i, (q i ⬝ᵥ x) * (q i ⬝ᵥ y) :=
  expansion_of_orthonormal hq.orthonormal x y

theorem dotProduct_mulVec_basis (hM : M.IsHermitian) (i : Fin (Fintype.card V)) (x : V → ℝ) :
    q i ⬝ᵥ M *ᵥ x = lam M (i + 1) * (q i ⬝ᵥ x) := by
  have hT : Mᵀ = M := by simpa [conjTranspose_eq_transpose_of_trivial] using hM.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, hq.eigenvector, smul_dotProduct, smul_eq_mul]

theorem quad (hM : M.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ M *ᵥ x = ∑ i : Fin (Fintype.card V), lam M (i + 1) * (q i ⬝ᵥ x) ^ 2 := by
  rw [hq.expansion]
  exact sum_congr rfl fun i _ => by rw [hq.dotProduct_mulVec_basis hM]; ring

theorem ext_dotProduct {x y : V → ℝ} (h : ∀ i, q i ⬝ᵥ x = q i ⬝ᵥ y) : x = y := by
  have h0 : (x - y) ⬝ᵥ (x - y) = 0 := by
    rw [hq.expansion]
    exact sum_eq_zero fun i _ => by simp [dotProduct_sub, h i]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0)

/-- An eigenvalue of `M` is one of `λ₁, …, λ_n`. -/
theorem exists_lam_eq (hM : M.IsHermitian) {μ : ℝ} {x : V → ℝ} (hx : x ≠ 0) (h : M *ᵥ x = μ • x) :
    ∃ i : Fin (Fintype.card V), lam M (i + 1) = μ ∧ q i ⬝ᵥ x ≠ 0 := by
  by_contra! hcon
  refine hx (hq.ext_dotProduct fun i => ?_)
  rw [dotProduct_zero]
  have h1 := hq.dotProduct_mulVec_basis hM i x
  rw [h, dotProduct_smul, smul_eq_mul] at h1
  by_contra h2
  exact h2 (hcon i (mul_right_cancel₀ h2 h1).symm)

end IsEigenbasis

end Ghosh2006
