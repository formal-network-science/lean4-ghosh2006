module

public import Ghosh2006.Introduction.Laplacian

/-! # Equation (4): the matrix `L(x)` -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {C : Finset (Sym2 V)}

theorem isHermitian_weightedLaplacian (x : C → ℝ) : (weightedLaplacian G C x).IsHermitian := by
  refine (isHermitian_laplacian G).add ?_
  simp only [Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul, star_trivial]
  exact sum_congr rfl fun l _ => by rw [(isHermitian_edgeMatrix (l : Sym2 V)).eq]

/-- `1` is an eigenvector of `L(x)` for the eigenvalue `0` (Section II). -/
theorem weightedLaplacian_mulVec_one (x : C → ℝ) : weightedLaplacian G C x *ᵥ 1 = 0 := by
  simp [weightedLaplacian, add_mulVec, sum_mulVec, smul_mulVec, laplacian_mulVec_one,
    edgeMatrix_mulVec_one]

theorem quad_weightedLaplacian (x : C → ℝ) (y : V → ℝ) :
    y ⬝ᵥ weightedLaplacian G C x *ᵥ y = y ⬝ᵥ laplacian G *ᵥ y + ∑ l, x l * stretch y l := by
  simp [weightedLaplacian, add_mulVec, sum_mulVec, smul_mulVec, dotProduct_add, dotProduct_sum,
    dotProduct_smul, quad_edgeMatrix]

/-- **Section II** (`II:psd`): `L(x) ⪰ 0` for `x ≥ 0`. -/
theorem posSemidef_weightedLaplacian {x : C → ℝ} (hx : ∀ l, 0 ≤ x l) :
    (weightedLaplacian G C x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightedLaplacian G x) fun y => ?_
  rw [star_trivial, quad_weightedLaplacian]
  exact add_nonneg (quad_nonneg (posSemidef_laplacian G) y)
    (sum_nonneg fun l _ => mul_nonneg (hx l) (stretch_nonneg y l))

theorem continuous_weightedLaplacian : Continuous (weightedLaplacian G C) := by
  unfold weightedLaplacian
  fun_prop

theorem continuous_lam_two : Continuous fun x : C → ℝ => lam (weightedLaplacian G C x) 2 := by
  by_cases h : 2 ≤ Fintype.card V
  · rw [continuous_iff_continuousAt]
    intro x
    exact ((continuousWithinAt_lam (isHermitian_weightedLaplacian G x) one_le_two h).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(continuous_weightedLaplacian G).tendsto x,
        Filter.Eventually.of_forall (isHermitian_weightedLaplacian G)⟩))
  · simp only [lam, h, and_false, dite_false]
    exact continuous_const

end Ghosh2006
