module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The secular equation

G. H. Golub, *Some modified matrix eigenvalue problems*, SIAM Review 15 (1973), 318–334, Section 5. -/

@[expose] public section

open Matrix Finset

namespace External.Golub1973

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Golub (1973), Section 5, p. 327** (`golub1973:5`): the characteristic polynomial of a rank-one modification
of a diagonal matrix, `det (D + σ u uᵀ - x I) = ∏ᵢ (dᵢ - x) (1 + σ ∑ᵢ uᵢ² / (dᵢ - x))`, for `x` other than the
`dᵢ`. Proved by the argument of the paper: `D - x I` is a factor of the matrix. -/
theorem det_diagonal_add (d u : n → ℝ) (σ : ℝ) {x : ℝ} (hx : ∀ i, d i ≠ x) :
    (diagonal d + σ • vecMulVec u u - x • (1 : Matrix n n ℝ)).det =
      (∏ i, (d i - x)) * (1 + σ * ∑ i, u i ^ 2 / (d i - x)) := by
  have hne (i : n) : d i - x ≠ 0 := sub_ne_zero.2 (hx i)
  have hM : diagonal d + σ • vecMulVec u u - x • (1 : Matrix n n ℝ) =
      diagonal (fun i => d i - x) + replicateCol Unit (σ • u) * replicateRow Unit u := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [vecMulVec_apply, Matrix.mul_apply]; ring
    · simp [vecMulVec_apply, Matrix.mul_apply, h]
  have hdet : IsUnit (diagonal fun i => d i - x).det := by
    rw [det_diagonal]
    exact (prod_ne_zero_iff.2 fun i _ => hne i).isUnit
  have hinv : (diagonal fun i => d i - x)⁻¹ = diagonal fun i => (d i - x)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => inv_mul_cancel₀ (hne i))
  rw [hM, det_add_replicateCol_mul_replicateRow hdet, det_diagonal, det_unique, hinv]
  congr 1
  rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, replicateRow_apply, replicateCol_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- **Golub (1973), Section 5** (`golub1973:secular`): a number `x` other than the `dᵢ` is an eigenvalue of
`D + σ u uᵀ` if and only if it is a root of the secular equation `1 + σ ∑ᵢ uᵢ² / (dᵢ - x) = 0`. The source assumes
`uᵢ ≠ 0`, under which no `dᵢ` is an eigenvalue; for `x` other than the `dᵢ` the equivalence holds without it. -/
theorem det_eq_zero_iff (d u : n → ℝ) (σ : ℝ) {x : ℝ} (hx : ∀ i, d i ≠ x) :
    (diagonal d + σ • vecMulVec u u - x • (1 : Matrix n n ℝ)).det = 0 ↔
      1 + σ * ∑ i, u i ^ 2 / (d i - x) = 0 := by
  rw [det_diagonal_add d u σ hx, mul_eq_zero, or_iff_right]
  exact prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hx i)

end External.Golub1973
