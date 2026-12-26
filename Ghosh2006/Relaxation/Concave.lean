module

public import Ghosh2006.External.BoydVandenberghe2004.PointwiseInfimum
public import Ghosh2006.Introduction.Connectivity
public import Ghosh2006.Relaxation.WeightedLaplacian

/-! # Section II: `λ₂(L(x))` is a concave function of `x` -/

@[expose] public section

open Matrix Finset

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {C : Finset (Sym2 V)}

/-- **Section II** (`II:courant`): for `x ≥ 0`, `λ₂(L(x)) = min {yᵀL(x)y | ‖y‖ = 1, 1ᵀy = 0}`. The paper cites
Horn and Johnson (1985), Section 4.2. -/
theorem lam_two_weightedLaplacian_isLeast [Nontrivial V] {x : C → ℝ} (hx : ∀ l, 0 ≤ x l) :
    IsLeast ((fun y => y ⬝ᵥ weightedLaplacian G C x *ᵥ y) '' {y | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0})
      (lam (weightedLaplacian G C x) 2) :=
  lam_two_isLeast (posSemidef_weightedLaplacian G hx) (weightedLaplacian_mulVec_one G x)

/-- **Section II** (`II:concave`): `λ₂(L(x))` is a concave function of `x ≥ 0`, so that (5) is a convex
optimization problem: it is the pointwise infimum of a family of affine functions of `x`. The paper cites Boyd
and Vandenberghe (2004), Section 3.2.3. -/
theorem concaveOn_lam_two (C : Finset (Sym2 V)) :
    ConcaveOn ℝ {x : C → ℝ | ∀ l, 0 ≤ x l} fun x => lam (weightedLaplacian G C x) 2 := by
  have hs : Convex ℝ {x : C → ℝ | ∀ l, 0 ≤ x l} := fun x hx y hy a b ha hb _ l =>
    add_nonneg (mul_nonneg ha (hx l)) (mul_nonneg hb (hy l))
  cases subsingleton_or_nontrivial V
  · simpa [lam_two_of_subsingleton] using concaveOn_const (0 : ℝ) hs
  refine External.BoydVandenberghe2004.concaveOn_of_isGLB
    (g := fun (y : {y : V → ℝ | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0}) x =>
      (y : V → ℝ) ⬝ᵥ weightedLaplacian G C x *ᵥ (y : V → ℝ)) hs (fun y => ⟨hs, ?_⟩) fun x hx => ?_
  · intro x _ z _ a b _ _ hab
    simp only [quad_weightedLaplacian, smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, sum_add_distrib,
      mul_add, mul_sum]
    refine le_of_eq ?_
    rw [add_add_add_comm, ← add_mul, hab, one_mul]
    simp only [mul_assoc]
  · have h := (lam_two_weightedLaplacian_isLeast G hx).isGLB
    rwa [Set.image_eq_range] at h

end Ghosh2006
