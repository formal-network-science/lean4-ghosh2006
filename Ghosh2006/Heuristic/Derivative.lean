module

public import Ghosh2006.Basic.Analysis.Analytic.SimpleRoot
public import Ghosh2006.Heuristic.Supergradient
public import Ghosh2006.Relaxation.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Normed

/-! # Section III: the derivative of an isolated `λ₂` -/

@[expose] public section

open Matrix Finset Filter Topology

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {L M Y : Matrix V V ℝ} {v : V → ℝ}

/-! ### Isolated eigenvalues -/

theorem Isolated.lam_ne (h : Isolated M) (hM : M.IsHermitian) {i : Fin (Fintype.card V)}
    (hi : (i : ℕ) ≠ 1) : lam M (i + 1) ≠ lam M 2 := by
  rcases Nat.lt_or_gt_of_ne hi with h1 | h1
  · rw [Nat.lt_one_iff.1 h1]
    exact h.1.ne
  · exact ((h.2 (by omega)).trans_le (lam_mono hM (by omega) (by omega) (by omega))).ne'

/-- The matrix has at least two rows. -/
theorem Isolated.nontrivial (h : Isolated M) (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  have h2 := h.1
  rw [lam_two_of_subsingleton] at h2
  cases isEmpty_or_nonempty V
  · simp [lam] at h2
  · rw [lam_one_eq_zero hM h1] at h2
    exact lt_irrefl _ h2

/-- An isolated `λ₂` is positive. -/
theorem Isolated.lam_two_pos (h : Isolated M) (hM : M.PosSemidef) (h1 : M *ᵥ 1 = 0) : 0 < lam M 2 := by
  have := h.nontrivial hM h1
  exact (lam_one_eq_zero hM h1).symm.trans_lt h.1

omit [DecidableEq V] in
theorem nontrivial_of_unit_orthogonal (hv : v ⬝ᵥ v = 1) (hv1 : v ⬝ᵥ 1 = 0) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  cases isEmpty_or_nonempty V
  · simp [dotProduct] at hv
  · obtain ⟨a⟩ := ‹Nonempty V›
    have : Unique V := ⟨⟨a⟩, fun b => Subsingleton.elim b a⟩
    simp only [dotProduct, Fintype.sum_unique, Pi.one_apply, mul_one] at hv hv1
    simp [hv1] at hv

/-- **Section III** (`III:unique`): if `λ₂` is isolated, the Fiedler vector is unique up to its sign. -/
theorem fiedlerVector_unique (hL : L.IsHermitian) (h : Isolated L) {v w : V → ℝ}
    (hv : IsFiedlerVector L v) (hw : IsFiedlerVector L w) : w = v ∨ w = -v := by
  obtain ⟨q, hq⟩ := exists_isEigenbasis hL
  have := nontrivial_of_unit_orthogonal hv.unit hv.orthogonal
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  have h0 {u : V → ℝ} (hu : IsFiedlerVector L u) (i : Fin (Fintype.card V)) (hi : i ≠ ⟨1, hn⟩) :
      q i ⬝ᵥ u = 0 := by
    have h1 := hq.dotProduct_mulVec_basis hL i u
    rw [hu.eigenvector, dotProduct_smul, smul_eq_mul] at h1
    by_contra h2
    exact h.lam_ne hL (fun h3 => hi (Fin.ext h3)) (mul_right_cancel₀ h2 h1).symm
  have h1 {u : V → ℝ} (hu : IsFiedlerVector L u) : (q ⟨1, hn⟩ ⬝ᵥ u) ^ 2 = 1 := by
    have := hu.unit
    rw [hq.expansion, sum_eq_single ⟨1, hn⟩ (fun i _ hi => by simp [h0 hu i hi]) (by simp)] at this
    rw [sq, this]
  have hsq : (q ⟨1, hn⟩ ⬝ᵥ w) ^ 2 = (q ⟨1, hn⟩ ⬝ᵥ v) ^ 2 := (h1 hw).trans (h1 hv).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h2 | h2
  · refine Or.inl (hq.ext_dotProduct fun i => ?_)
    by_cases hi : i = ⟨1, hn⟩
    · rw [hi, h2]
    · rw [h0 hw i hi, h0 hv i hi]
  · refine Or.inr (hq.ext_dotProduct fun i => ?_)
    rw [dotProduct_neg]
    by_cases hi : i = ⟨1, hn⟩
    · rw [hi, h2]
    · rw [h0 hw i hi, h0 hv i hi, neg_zero]

/-! ### Analyticity -/

section Analytic

open scoped Matrix.Norms.Elementwise

theorem analyticAt_det (z : Matrix V V ℝ × ℝ) :
    AnalyticAt ℝ (fun z : Matrix V V ℝ × ℝ => (z.2 • (1 : Matrix V V ℝ) - z.1).det) z := by
  have hentry (a b : V) : AnalyticAt ℝ (fun z : Matrix V V ℝ × ℝ => z.1 a b) z :=
    ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Matrix V V ℝ) ℝ)).analyticAt z
  simp only [Matrix.det_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact (analyticAt_snd.mul analyticAt_const).sub (hentry _ _)

/-- **Section III** (`III:analytic`): if `λ₂(L)` is isolated, `λ₂` is an analytic function of the symmetric matrix
near `L`: it is a simple root of the characteristic polynomial, whose coefficients are polynomials in the
entries. -/
theorem analyticWithinAt_lam_two (hL : L.IsHermitian) (h : Isolated L) :
    AnalyticWithinAt ℝ (fun M : Matrix V V ℝ => lam M 2) {M | M.IsHermitian} L := by
  by_cases hn : 1 < Fintype.card V
  · set i₀ : Fin (Fintype.card V) := ⟨1, hn⟩
    let R : ℝ → ℝ := fun t => ∏ i ∈ univ.erase i₀, (t - lam L (i + 1))
    have hR0 : R (lam L 2) ≠ 0 := prod_ne_zero_iff.2 fun i hi =>
      sub_ne_zero.2 (h.lam_ne hL fun h1 => (mem_erase.1 hi).1 (Fin.ext h1)).symm
    have hR : DifferentiableAt ℝ R (lam L 2) := by fun_prop
    refine AnalyticAt.analyticWithinAt_of_isRoot (d := R (lam L 2)) (analyticAt_det _) ?_ hR0
      (fun M hM => ?_) hL (continuousWithinAt_lam hL one_le_two hn)
    · have h1 := ((hasDerivAt_id (lam L 2)).sub_const (lam L 2)).mul hR.hasDerivAt
      simp only [id, sub_self, zero_mul, one_mul, add_zero] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [det_smul_one_sub hL]
      exact (mul_prod_erase univ (fun i : Fin (Fintype.card V) => t - lam L (i + 1)) (mem_univ i₀)).symm
    · simp only
      rw [det_smul_one_sub hM]
      exact prod_eq_zero (mem_univ i₀) (sub_self _)
  · have : (fun M : Matrix V V ℝ => lam M 2) = fun _ => 0 := by
      funext M
      rw [lam, dite_eq_right (by omega)]
    rw [this]
    exact analyticWithinAt_const

/-- An isolated `λ₂` is an analytic function of the parameters of a symmetric matrix that depends on them
analytically. -/
theorem analyticAt_lam_two_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix V V ℝ} {x : E} (hA : AnalyticAt ℝ A x) (hH : ∀ y, (A y).IsHermitian)
    (h : Isolated (A x)) : AnalyticAt ℝ (fun y => lam (A y) 2) x := by
  rw [← analyticWithinAt_univ]
  exact (analyticWithinAt_lam_two (hH x) h).comp (analyticWithinAt_univ.2 hA) fun y _ => hH y

theorem analyticAt_weightedLaplacian (G : SimpleGraph V) {C : Finset (Sym2 V)} (x : C → ℝ) :
    AnalyticAt ℝ (weightedLaplacian G C) x := by
  let T : (C → ℝ) →ₗ[ℝ] Matrix V V ℝ :=
    ∑ l, (LinearMap.proj l : (C → ℝ) →ₗ[ℝ] ℝ).smulRight (edgeMatrix (l : Sym2 V))
  have hT : weightedLaplacian G C = fun x => laplacian G + T.toContinuousLinearMap x := by
    funext y
    simp [weightedLaplacian, T]
  rw [hT]
  exact analyticAt_const.add (T.toContinuousLinearMap.analyticAt x)

theorem differentiableAt_lam_two_line (hL : L.IsHermitian) (h : Isolated L) (hY : Y.IsHermitian) :
    DifferentiableAt ℝ (fun t : ℝ => lam (L + t • Y) 2) 0 := by
  refine (analyticAt_lam_two_comp (A := fun t : ℝ => L + t • Y) ?_ (fun t => ?_)
    (by simpa using h)).differentiableAt
  · exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  · refine hL.add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hY.eq]

end Analytic

/-! ### The derivative -/

/-- The derivative of an isolated `λ₂` in the direction `Y` is `Tr(Y v vᵀ)`: `v vᵀ` is its gradient. The argument
of the paper: `λ₂` is differentiable, and `v vᵀ` is a supergradient. -/
theorem hasDerivAt_lam_two (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hv : IsFiedlerVector L v) (hY : Y.IsHermitian) (hY1 : Y *ᵥ 1 = 0) :
    HasDerivAt (fun t : ℝ => lam (L + t • Y) 2) (trace (Y * vecMulVec v v)) 0 := by
  set s := trace (Y * vecMulVec v v) with hs
  have hd := (differentiableAt_lam_two_line hL.isHermitian h hY).hasDerivAt
  have hg := hd.sub ((hasDerivAt_id (0 : ℝ)).mul_const s)
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < lam L 2 + t * s := by
    have hc : Continuous fun t : ℝ => lam L 2 + t * s := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using h.lam_two_pos hL hL1)
  have hmax : IsLocalMax ((fun t : ℝ => lam (L + t • Y) 2) - fun t => id t * s) 0 := by
    filter_upwards [hpos] with t ht
    have htr : trace (t • Y * vecMulVec v v) = t * s := by
      rw [smul_mul, trace_smul, smul_eq_mul, hs]
    have := supergradient hL.isHermitian hL1 hv (Y := t • Y)
      (by rw [Matrix.IsHermitian, conjTranspose_smul, star_trivial, hY.eq])
      (by rw [smul_mulVec, hY1, smul_zero]) (by rw [htr]; exact ht.le)
    rw [htr] at this
    simp only [Pi.sub_apply, id, zero_smul, add_zero, zero_mul, sub_zero]
    linarith
  have h0 := hmax.hasDerivAt_eq_zero hg
  rw [one_mul, sub_eq_zero] at h0
  rwa [h0] at hd

/-- **Section III** (`III:dL`): `∂L(x)/∂x_l = a_l a_lᵀ`, as the matrix `L(x)` for a new value of one weight. -/
theorem weightedLaplacian_update (G : SimpleGraph V) {C : Finset (Sym2 V)} (x : C → ℝ) (l : C) (t : ℝ) :
    weightedLaplacian G C (Function.update x l t) =
      weightedLaplacian G C x + (t - x l) • edgeMatrix (l : Sym2 V) := by
  simp only [weightedLaplacian, add_assoc]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase univ (fun l => x l • _) (mem_univ l),
    Function.update_self, sum_congr rfl fun a ha => by rw [Function.update_of_ne (ne_of_mem_erase ha)]]
  rw [sub_smul]
  abel

/-- **Section III, equation (7)** (`eq:7`): if `λ₂(L(x))` is isolated, it is an analytic function of the
weights near `x`, and its partial derivative with respect to `x_l` is `(v_i - v_j)²`, for the edge `l` between
`i` and `j`. -/
theorem partial_derivative (G : SimpleGraph V) {C : Finset (Sym2 V)} {x : C → ℝ} (hx : ∀ l, 0 ≤ x l)
    (h : Isolated (weightedLaplacian G C x)) :
    AnalyticAt ℝ (fun x => lam (weightedLaplacian G C x) 2) x ∧
      ∀ v, IsFiedlerVector (weightedLaplacian G C x) v → ∀ l,
        HasDerivAt (fun t => lam (weightedLaplacian G C (Function.update x l t)) 2)
          (stretch v l) (x l) := by
  refine ⟨analyticAt_lam_two_comp (analyticAt_weightedLaplacian G x) (isHermitian_weightedLaplacian G) h,
    fun v hv l => ?_⟩
  have h1 := hasDerivAt_lam_two (posSemidef_weightedLaplacian G hx) (weightedLaplacian_mulVec_one G x) h hv
    (isHermitian_edgeMatrix (l : Sym2 V)) (edgeMatrix_mulVec_one _)
  rw [trace_edgeMatrix_mul] at h1
  have h2 := HasDerivAt.comp_sub_const (x l) (x l) (by rwa [sub_self])
  simpa only [weightedLaplacian_update] using h2

/-- **Section III** (`III:greedy`): if `λ₂(L)` is isolated, step 2 of the heuristic adds the edge that gives
the largest increase of `λ₂` to first order. -/
theorem isGreedyChoice_iff {G : SimpleGraph V} (h : Isolated (laplacian G))
    (R : Finset (Sym2 V)) (e : Sym2 V) :
    IsGreedyChoice G R e ↔ e ∈ R ∧ ∀ e' ∈ R,
      deriv (fun t : ℝ => lam (laplacian G + t • edgeMatrix e') 2) 0 ≤
        deriv (fun t : ℝ => lam (laplacian G + t • edgeMatrix e) 2) 0 := by
  -- equation (7) at `x = 0`, for the single candidate edge `e`
  have hd {v : V → ℝ} (hv : IsFiedlerVector (laplacian G) v) (e : Sym2 V) :
      deriv (fun t : ℝ => lam (laplacian G + t • edgeMatrix e) 2) 0 = stretch v e := by
    have h0 : weightedLaplacian G {e} 0 = laplacian G := by simp [weightedLaplacian]
    have h1 := (partial_derivative G (C := {e}) (x := 0) (fun _ => le_rfl) (by rwa [h0])).2 v (by rwa [h0])
      ⟨e, mem_singleton_self e⟩
    simp only [weightedLaplacian_update, h0, Pi.zero_apply, sub_zero] at h1
    exact h1.deriv
  refine and_congr_right fun _ => ⟨fun ⟨v, hv, hmax⟩ e' he' => ?_, fun hmax => ?_⟩
  · rw [hd hv, hd hv]; exact hmax e' he'
  · have := h.nontrivial (posSemidef_laplacian G) (laplacian_mulVec_one G)
    obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian G) (laplacian_mulVec_one G)
    refine ⟨v, hv, fun e' he' => ?_⟩
    have := hmax e' he'
    rwa [hd hv, hd hv] at this

/-- The choice of the heuristic for the paper's convention on `v`: a unit eigenvector for `λ₂` that is not a multiple
of `1`. For `λ₂ = 0` such a vector becomes, up to a factor, a Fiedler vector when its mean is subtracted, which does
not change the differences `v_i - v_j`. -/
theorem isGreedyChoice_iff_not_multiple {G : SimpleGraph V} {R : Finset (Sym2 V)} {e : Sym2 V} :
    IsGreedyChoice G R e ↔ e ∈ R ∧ ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧
      laplacian G *ᵥ v = lam (laplacian G) 2 • v ∧ (∀ c : ℝ, v ≠ c • 1) ∧
      ∀ e' ∈ R, stretch v e' ≤ stretch v e := by
  refine and_congr_right fun _ => ⟨fun ⟨v, hv, h⟩ => ⟨v, hv.unit, hv.eigenvector, ?_, h⟩, ?_⟩
  · rintro c rfl
    have h1 := hv.unit
    have h2 := hv.orthogonal
    rw [smul_dotProduct] at h2
    rw [smul_dotProduct, dotProduct_smul, smul_comm, h2, smul_zero] at h1
    exact zero_ne_one h1
  · rintro ⟨v, hu, hev, hne, h⟩
    by_cases h0 : lam (laplacian G) 2 = 0
    · have : Nonempty V := by
        by_contra hV
        rw [not_nonempty_iff] at hV
        simp [dotProduct] at hu
      have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
      set m : ℝ := (v ⬝ᵥ 1) / Fintype.card V with hm
      set w : V → ℝ := v - m • 1 with hw
      have hw0 : w ≠ 0 := fun h1 => hne m (sub_eq_zero.1 h1)
      have hw1 : w ⬝ᵥ 1 = 0 := by
        have h11 : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
        rw [hw, sub_dotProduct, smul_dotProduct, h11, hm, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
      obtain ⟨s, hs, hs'⟩ := exists_unit_smul hw0
      have hst (f : Sym2 V) : stretch (s • w) f = s ^ 2 * stretch v f := by
        induction f with | _ i j =>
        simp only [stretch_mk, hw, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]; ring
      refine ⟨s • w, ⟨hs, by rw [smul_dotProduct, hw1, smul_zero], ?_⟩, fun e' he' => ?_⟩
      · rw [h0, zero_smul, mulVec_smul, hw, mulVec_sub, hev, h0, mulVec_smul, laplacian_mulVec_one]; simp
      · rw [hst, hst]; exact mul_le_mul_of_nonneg_left (h e' he') (sq_nonneg _)
    · exact ⟨v, (isFiedlerVector_iff (isHermitian_laplacian G) (laplacian_mulVec_one G) h0).2 ⟨hu, hev⟩, h⟩

end Ghosh2006
