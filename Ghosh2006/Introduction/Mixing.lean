module

public import Ghosh2006.External.SunBoydXiaoDiaconis2006.MixingRate
public import Ghosh2006.Introduction.Connectivity

/-! # Section I: the mixing rate of the Markov chain on the graph -/

@[expose] public section

open Matrix Finset

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Section I** (`intro:chain`): the Markov chain with unit rates on the edges. For a distribution `p` at time
`0`, `distributionAt G p t` is a distribution for `t ≥ 0`, equal to `p` at time `0`, and solves the forward equation
`p' = -L p`. -/
theorem distributionAt_spec (G : SimpleGraph V) {p : V → ℝ} (hp : IsDistribution p) :
    distributionAt G p 0 = p ∧
    (∀ t, HasDerivAt (distributionAt G p) (-(laplacian G *ᵥ distributionAt G p t)) t) ∧
    ∀ t ≥ 0, IsDistribution (distributionAt G p t) := by
  classical
  refine ⟨?_, External.SunBoydXiaoDiaconis2006.hasDerivAt_heat _ p, fun t ht => ⟨fun i => ?_, ?_⟩⟩
  · rw [distributionAt, zero_smul, neg_zero, NormedSpace.exp_zero, one_mulVec]
  · refine sum_nonneg fun j _ => mul_nonneg (Matrix.exp_apply_nonneg (fun a b hab => ?_) i j) (hp.1 j)
    rw [Matrix.neg_apply, Matrix.smul_apply, (equation1 G).2.2.2 a b hab, smul_eq_mul]
    split_ifs
    · linarith
    · simp
  · have h := External.SunBoydXiaoDiaconis2006.heat_dotProduct_one (isHermitian_laplacian G)
      (laplacian_mulVec_one G) p t
    simp only [dotProduct, Pi.one_apply, mul_one, hp.2] at h
    exact h

/-- **Section I** (`intro:mixing`): the mixing rate of the continuous-time Markov chain with unit rates on the
edges is `λ₂`: it is the largest `r` such that the distance to the uniform distribution at time `t` is at most
`C e^{-rt}`, with one constant `C` for all initial distributions. For `r = λ₂` one can take `C = √n / 2`. The paper
asserts it without a citation. The bound is that of Sun, Boyd, Xiao and Diaconis (2006), Section 1.1; the definition of
the rate as the largest one is the formalization's. The rate is not larger than `λ₂`, since
for a Fiedler vector `v` the distribution `(1 + v) / n` has at time `t` the distance `e^{-λ₂t}` times that at time `0`. -/
theorem mixing_rate [Nontrivial V] (G : SimpleGraph V) :
    IsGreatest {r : ℝ | ∃ C, ∀ p, IsDistribution p → ∀ t ≥ 0,
        distanceToUniform (distributionAt G p t) ≤ C * Real.exp (-(r * t))}
      (algebraicConnectivity G) ∧
    ∀ p, IsDistribution p → ∀ t ≥ 0, distanceToUniform (distributionAt G p t) ≤
      √(Fintype.card V) / 2 * Real.exp (-(algebraicConnectivity G * t)) := by
  have hbound : ∀ p, IsDistribution p → ∀ t ≥ 0, distanceToUniform (distributionAt G p t) ≤
      √(Fintype.card V) / 2 * Real.exp (-(algebraicConnectivity G * t)) := fun p hp t ht =>
    External.SunBoydXiaoDiaconis2006.totalVariation_le (isHermitian_laplacian G) (laplacian_mulVec_one G)
      (fun z hz => lam_two_mul_le (posSemidef_laplacian G) (laplacian_mulVec_one G) hz) hp.1 hp.2 ht
  refine ⟨⟨⟨_, hbound⟩, fun r ⟨K, hK⟩ => ?_⟩, hbound⟩
  obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian G) (laplacian_mulVec_one G)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hv1 (i : V) : |v i| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← hv.unit, sq]
    exact single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (mem_univ i)
  set n : ℝ := (Fintype.card V : ℝ) with hn'
  let p : V → ℝ := n⁻¹ • (1 + v)
  have hsum : ∑ i, v i = 0 := by simpa [dotProduct] using hv.orthogonal
  have hp : IsDistribution p := by
    refine ⟨fun i => mul_nonneg (by positivity) ?_, ?_⟩
    · have := (abs_le.1 (hv1 i)).1
      simp only [Pi.add_apply, Pi.one_apply]
      linarith
    · simp only [p, Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, ← mul_sum, sum_add_distrib, hsum]
      simp [hn']
  have hpt (t : ℝ) : distributionAt G p t = n⁻¹ • (1 + Real.exp (-(algebraicConnectivity G * t)) • v) := by
    have h1 : -(t • laplacian G) *ᵥ v = (-(algebraicConnectivity G * t)) • v := by
      rw [neg_mulVec, smul_mulVec, hv.eigenvector, smul_smul, neg_smul, algebraicConnectivity, mul_comm]
    rw [distributionAt, mulVec_smul, mulVec_add, Matrix.exp_mulVec_of_eigenvector h1,
      External.SunBoydXiaoDiaconis2006.exp_neg_smul_mulVec_one (laplacian_mulVec_one G)]
  set S : ℝ := ∑ i, |v i|
  have hS : 0 < S := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => abs_nonneg _) fun h => hv.ne_zero (funext fun i => ?_)
    exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h.symm i (mem_univ i))
  have hdist (t : ℝ) : distanceToUniform (distributionAt G p t) =
      S / (2 * n) * Real.exp (-(algebraicConnectivity G * t)) := by
    have h (i : V) : |distributionAt G p t i - 1 / Fintype.card V| =
        n⁻¹ * Real.exp (-(algebraicConnectivity G * t)) * |v i| := by
      rw [hpt]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_add, mul_one]
      rw [one_div, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (inv_pos.2 hn), mul_assoc]
    rw [distanceToUniform, sum_congr rfl fun i _ => h i, ← mul_sum]
    field_simp
    rfl
  -- a larger rate `r` contradicts the bound at a large time
  by_contra! hr
  set c := S / (2 * n)
  have hc : 0 < c := by positivity
  have hd : 0 < r - algebraicConnectivity G := sub_pos.2 hr
  have hKc : c ≤ K := by
    have := hK p hp 0 le_rfl
    rw [hdist] at this
    simpa using this
  have ht : 0 ≤ K / (c * (r - algebraicConnectivity G)) :=
    div_nonneg (hc.le.trans hKc) (by positivity)
  have h1 := hK p hp _ ht
  rw [hdist] at h1
  set t := K / (c * (r - algebraicConnectivity G)) with ht'
  have h2 : c * Real.exp ((r - algebraicConnectivity G) * t) ≤ K := by
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r * t)).le
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
    rwa [show (r - algebraicConnectivity G) * t = -(algebraicConnectivity G * t) + r * t by ring]
  have h3 := Real.add_one_le_exp ((r - algebraicConnectivity G) * t)
  have h4 : c * ((r - algebraicConnectivity G) * t) = K := by rw [ht']; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

end Ghosh2006
