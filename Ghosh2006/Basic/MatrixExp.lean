module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # The exponential of a matrix applied to a vector -/

@[expose] public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- The exponential series applied to a vector. -/
theorem hasSum_exp_mulVec (A : Matrix n n ℝ) (v : n → ℝ) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • A ^ k) *ᵥ v) (NormedSpace.exp A *ᵥ v) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  exact h.map (⟨⟨fun B : Matrix n n ℝ => B *ᵥ v, zero_mulVec v⟩, fun B C => add_mulVec B C v⟩ :
    Matrix n n ℝ →+ n → ℝ) (Continuous.matrix_mulVec continuous_id continuous_const)

/-- `e^A v = e^μ v` for an eigenvector `v` of `A` for `μ`. -/
theorem exp_mulVec_of_eigenvector {A : Matrix n n ℝ} {v : n → ℝ} {μ : ℝ} (h : A *ᵥ v = μ • v) :
    NormedSpace.exp A *ᵥ v = Real.exp μ • v := by
  have hpow (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h1 := hasSum_exp_mulVec A v
  simp only [smul_mulVec, hpow, smul_smul] at h1
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ * μ ^ k)) (Real.exp μ) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) μ
  exact h1.unique (h2.smul_const v)

open scoped Matrix.Norms.Operator in
/-- `t ↦ e^{tA} v` solves `y' = A y`. -/
theorem hasDerivAt_exp_smul_mulVec (A : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ v) (A *ᵥ NormedSpace.exp (t • A) *ᵥ v) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  let T : Matrix n n ℝ →ₗ[ℝ] n → ℝ := (mulVecBilin ℝ ℝ).flip v
  have h2 := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h
  rw [mulVec_mulVec]
  exact h2

open scoped Matrix.Norms.Operator in
/-- The exponential of a matrix whose entries off the diagonal are nonnegative has nonnegative entries. -/
theorem exp_apply_nonneg {A : Matrix n n ℝ} (h : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : n) :
    0 ≤ NormedSpace.exp A i j := by
  -- `A + c I` has nonnegative entries for a large `c`
  set c : ℝ := ∑ i, |A i i| with hc
  have hA : ∀ i j, 0 ≤ (A + c • (1 : Matrix n n ℝ)) i j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · have h1 : |A i i| ≤ c := Finset.single_le_sum (f := fun i => |A i i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_abs_le (A i i)]
    · simpa [Matrix.one_apply, hij] using h i j hij
  have hpow (k : ℕ) : ∀ i j, 0 ≤ ((A + c • (1 : Matrix n n ℝ)) ^ k) i j := by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  have hexp : 0 ≤ NormedSpace.exp (A + c • (1 : Matrix n n ℝ)) i j := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (A + c • (1 : Matrix n n ℝ))
    have h2 := (Pi.hasSum.1 (Pi.hasSum.1 h1 i)) j
    refine h2.nonneg fun k => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hpow k i j)
  have hsplit : A = (A + c • (1 : Matrix n n ℝ)) + (-c) • 1 := by rw [neg_smul, add_neg_cancel_right]
  have hcomm : Commute (A + c • (1 : Matrix n n ℝ)) ((-c) • 1) := (Commute.one_right _).smul_right _
  have hscal : NormedSpace.exp ((-c) • (1 : Matrix n n ℝ)) = Real.exp (-c) • 1 := by
    ext a b
    have h1 := congrFun (exp_mulVec_of_eigenvector (A := (-c) • (1 : Matrix n n ℝ)) (v := Pi.single b 1)
      (μ := -c) (by rw [smul_mulVec, one_mulVec])) a
    rw [mulVec_single_one] at h1
    rw [show NormedSpace.exp ((-c) • (1 : Matrix n n ℝ)) a b =
      (NormedSpace.exp ((-c) • (1 : Matrix n n ℝ))).col b a from rfl, h1]
    simp [Matrix.one_apply, Pi.single_apply]
  rw [hsplit, exp_add_of_commute _ _ hcomm, hscal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le hexp

end Matrix
