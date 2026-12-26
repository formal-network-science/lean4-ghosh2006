module

public import Ghosh2006.Basic.MatrixExp
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The mixing rate of a symmetric Markov process

J. Sun, S. Boyd, L. Xiao, P. Diaconis, *The fastest mixing Markov process on a graph and a connection to a maximum
variance unfolding problem*, SIAM Review 48 (2006), 681–699, Section 1.1. -/

@[expose] public section

open Matrix Finset

namespace External.SunBoydXiaoDiaconis2006

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Matrix n n ℝ}

theorem exp_neg_smul_mulVec_one (hL1 : L *ᵥ 1 = 0) (t : ℝ) : NormedSpace.exp (-(t • L)) *ᵥ 1 = 1 := by
  have h : -(t • L) *ᵥ (1 : n → ℝ) = (0 : ℝ) • 1 := by
    rw [neg_mulVec, smul_mulVec, hL1, smul_zero, neg_zero, zero_smul]
  rw [exp_mulVec_of_eigenvector h, Real.exp_zero, one_smul]

/-- `e^{-tL} z` solves the heat equation `z' = -L z`. -/
theorem hasDerivAt_heat (L : Matrix n n ℝ) (z : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • L)) *ᵥ z)
      (-(L *ᵥ NormedSpace.exp (-(t • L)) *ᵥ z)) t := by
  have h := hasDerivAt_exp_smul_mulVec (-L) z t
  simp only [smul_neg, neg_mulVec] at h
  exact h

/-- The heat equation keeps `1ᵀz`. -/
theorem heat_dotProduct_one (hL : L.IsHermitian) (hL1 : L *ᵥ 1 = 0) (z : n → ℝ) (t : ℝ) :
    (NormedSpace.exp (-(t • L)) *ᵥ z) ⬝ᵥ 1 = z ⬝ᵥ 1 := by
  have hT : (NormedSpace.exp (-(t • L)))ᵀ = NormedSpace.exp (-(t • L)) := by
    rw [← exp_transpose, transpose_neg, transpose_smul]
    congr 3
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT, exp_neg_smul_mulVec_one hL1,
    dotProduct_comm]

/-- If `μ zᵀz ≤ zᵀLz` for the vectors `z` orthogonal to `1`, then `‖e^{-tL} z‖ ≤ e^{-μt} ‖z‖` for these vectors: the
derivative of `e^{2μt} ‖e^{-tL} z‖²` is not positive. -/
theorem heat_sq_le (hL : L.IsHermitian) (hL1 : L *ᵥ 1 = 0) {μ : ℝ}
    (hμ : ∀ z : n → ℝ, z ⬝ᵥ 1 = 0 → μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ L *ᵥ z) {z : n → ℝ} (hz : z ⬝ᵥ 1 = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    (NormedSpace.exp (-(t • L)) *ᵥ z) ⬝ᵥ (NormedSpace.exp (-(t • L)) *ᵥ z) ≤
      Real.exp (-(μ * t)) ^ 2 * (z ⬝ᵥ z) := by
  let y : ℝ → n → ℝ := fun s => NormedSpace.exp (-(s • L)) *ᵥ z
  let f : ℝ → ℝ := fun s => Real.exp (2 * μ * s) * (y s ⬝ᵥ y s)
  have hy (s : ℝ) : HasDerivAt y (-(L *ᵥ y s)) s := hasDerivAt_heat L z s
  have hyy (s : ℝ) : HasDerivAt (fun s => y s ⬝ᵥ y s) (-2 * (y s ⬝ᵥ L *ᵥ y s)) s := by
    have h := HasDerivAt.fun_sum (u := univ) fun i _ => ((hasDerivAt_pi.1 (hy s) i).mul
      (hasDerivAt_pi.1 (hy s) i))
    refine h.congr_deriv ?_
    simp only [dotProduct, mul_sum, Pi.neg_apply]
    exact sum_congr rfl fun i _ => by ring
  have hf (s : ℝ) : HasDerivAt f (Real.exp (2 * μ * s) * (2 * μ * (y s ⬝ᵥ y s) -
      2 * (y s ⬝ᵥ L *ᵥ y s))) s := by
    have h1 : HasDerivAt (fun s => Real.exp (2 * μ * s)) (Real.exp (2 * μ * s) * (2 * μ)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * μ)).exp
    refine (h1.mul (hyy s)).congr_deriv ?_
    ring
  have hanti : Antitone f := antitone_of_deriv_nonpos (fun s => (hf s).differentiableAt) fun s => by
    rw [(hf s).deriv]
    have h1 := hμ (y s) ((heat_dotProduct_one hL hL1 z s).trans hz)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h := hanti ht
  have hy0 : y 0 = z := by
    simp only [y, zero_smul, neg_zero, NormedSpace.exp_zero, one_mulVec]
  simp only [f, hy0, mul_zero, Real.exp_zero, one_mul] at h
  have he : Real.exp (-(μ * t)) ^ 2 * Real.exp (2 * μ * t) = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
    ring
  calc y t ⬝ᵥ y t = Real.exp (-(μ * t)) ^ 2 * (Real.exp (2 * μ * t) * (y t ⬝ᵥ y t)) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- **Sun, Boyd, Xiao and Diaconis (2006), Section 1.1** (`sun2006:1.1`): for the Markov process
`π' = -Lπ` on `n` states with a symmetric positive semidefinite matrix `L` with `L 1 = 0`, the total variation
distance of `π(t) = e^{-tL} π(0)` from the uniform distribution is at most `(1/2) √n e^{-λ₂t}`. Here `λ₂` is given
by its property that `λ₂ zᵀz ≤ zᵀLz` for `z` orthogonal to `1`. The source gives no proof. Proved from the decay of
the Euclidean norm (`heat_sq_le`) and the inequality of Cauchy and Schwarz. -/
theorem totalVariation_le [Nonempty n] (hL : L.IsHermitian) (hL1 : L *ᵥ 1 = 0) {μ : ℝ}
    (hμ : ∀ z : n → ℝ, z ⬝ᵥ 1 = 0 → μ * (z ⬝ᵥ z) ≤ z ⬝ᵥ L *ᵥ z) {p : n → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, |(NormedSpace.exp (-(t • L)) *ᵥ p) i - 1 / Fintype.card n|) / 2 ≤
      √(Fintype.card n) / 2 * Real.exp (-(μ * t)) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hone : (1 : n → ℝ) ⬝ᵥ 1 = Fintype.card n := by simp [dotProduct]
  have hp1' : p ⬝ᵥ 1 = 1 := by simpa [dotProduct] using hp1
  set z : n → ℝ := p - (1 / (Fintype.card n : ℝ)) • 1 with hz
  have hz1 : z ⬝ᵥ 1 = 0 := by
    rw [hz, sub_dotProduct, smul_dotProduct, hone, hp1', smul_eq_mul, one_div_mul_cancel hn.ne', sub_self]
  have hzz : z ⬝ᵥ z ≤ 1 := by
    have h1 : z ⬝ᵥ z = p ⬝ᵥ p - 1 / Fintype.card n := by
      have h2 : z ⬝ᵥ z = z ⬝ᵥ p := by
        conv_lhs => rw [hz, dotProduct_sub, dotProduct_smul, ← hz, hz1, smul_zero, sub_zero]
      rw [h2, hz, sub_dotProduct, smul_dotProduct, dotProduct_comm 1 p, hp1', smul_eq_mul, mul_one]
    have h3 : p ⬝ᵥ p ≤ 1 := by
      rw [← hp1]
      refine sum_le_sum fun i _ => ?_
      have : p i ≤ 1 := hp1 ▸ single_le_sum (fun i _ => hp0 i) (mem_univ i)
      nlinarith [hp0 i]
    have h4 : 0 < 1 / (Fintype.card n : ℝ) := by positivity
    linarith
  have hdiff : (fun i => (NormedSpace.exp (-(t • L)) *ᵥ p) i - 1 / Fintype.card n) =
      NormedSpace.exp (-(t • L)) *ᵥ z := by
    rw [hz, mulVec_sub, mulVec_smul, exp_neg_smul_mulVec_one hL1]
    funext i
    simp
  set y := NormedSpace.exp (-(t • L)) *ᵥ z
  have hsum : ∑ i, |(NormedSpace.exp (-(t • L)) *ᵥ p) i - 1 / Fintype.card n| = ∑ i, |y i| :=
    sum_congr rfl fun i _ => by rw [← congrFun hdiff i]
  have hcs : (∑ i, |y i|) ^ 2 ≤ Fintype.card n * (y ⬝ᵥ y) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset n)) (f := fun i => |y i|)
    simpa only [sq_abs, card_univ, dotProduct, ← sq] using h
  have hle : ∑ i, |y i| ≤ √(Fintype.card n) * Real.exp (-(μ * t)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn.le]
    refine hcs.trans (mul_le_mul_of_nonneg_left ((heat_sq_le hL hL1 hμ hz1 ht).trans ?_) hn.le)
    exact mul_le_of_le_one_right (sq_nonneg _) hzz
  rw [hsum]
  linarith

end External.SunBoydXiaoDiaconis2006
