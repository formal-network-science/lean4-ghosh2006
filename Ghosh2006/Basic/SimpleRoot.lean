module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Simple roots of an analytic equation

A continuous solution `g` of an analytic equation `F (x, g x) = 0` is analytic at a point where `g x` is a simple
root, that is, where the derivative of `F` in the last variable is not `0`. -/

@[expose] public section

open Filter Topology ContDiff

/-- If `F` is analytic at `(x₀, g x₀)`, its derivative in the last variable there is `d ≠ 0`, and `g` satisfies
`F (x, g x) = 0` on `S` and is continuous within `S` at `x₀`, then `g` is analytic within `S` at `x₀`. -/
theorem AnalyticAt.analyticWithinAt_of_isRoot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E × ℝ → ℝ} {g : E → ℝ} {S : Set E} {x₀ : E} {d : ℝ}
    (hF : AnalyticAt ℝ F (x₀, g x₀)) (hd : HasDerivAt (fun t => F (x₀, t)) d (g x₀)) (hd0 : d ≠ 0)
    (hroot : ∀ x ∈ S, F (x, g x) = 0) (hx₀ : x₀ ∈ S) (hg : ContinuousWithinAt g S x₀) :
    AnalyticWithinAt ℝ g S x₀ := by
  have hC : ContDiffAt ℝ ω F (x₀, g x₀) := hF.contDiffAt
  have hinv : (fderiv ℝ F (x₀, g x₀) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd0), ?_⟩
    ext
    have h1 : HasDerivAt (fun t : ℝ => (x₀, t)) ((0 : E), (1 : ℝ)) (g x₀) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt (g x₀) h1
    simpa using hd.unique h2
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hψ := (hC.contDiffAt_implicitFunction hω hinv).analyticAt.analyticWithinAt (s := S)
  refine hψ.congr_of_eventuallyEq ?_ ?_
  · have ht : Tendsto (fun x => (x, g x)) (𝓝[S] x₀) (𝓝 (x₀, g x₀)) :=
      (continuousWithinAt_id.prodMk hg).tendsto
    filter_upwards [ht.eventually (hC.eventually_apply_eq_iff_implicitFunction hω hinv),
      self_mem_nhdsWithin] with x hx hxS
    exact (hx.1 (by rw [hroot x hxS, hroot x₀ hx₀])).symm
  · exact (hC.implicitFunction_apply_self hω hinv).symm
