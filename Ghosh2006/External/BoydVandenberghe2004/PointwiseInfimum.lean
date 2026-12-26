module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

/-! # The pointwise infimum of concave functions

S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.2.3. -/

@[expose] public section

namespace External.BoydVandenberghe2004

variable {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {s : Set E} {f : E → ℝ}

/-- **Boyd and Vandenberghe (2004), Section 3.2.3, p. 81** (`boyd2004:3.2.3`): the pointwise infimum of a set of
concave functions is a concave function. The infimum `f x` is given by its defining property, and `x` ranges over
a convex set. Proved by the argument of the book: the hypograph of the infimum is the intersection of the
hypographs of the functions. -/
theorem concaveOn_of_isGLB {g : ι → E → ℝ} (hs : Convex ℝ s) (hg : ∀ i, ConcaveOn ℝ s (g i))
    (hf : ∀ x ∈ s, IsGLB (Set.range fun i => g i x) (f x)) : ConcaveOn ℝ s f := by
  have h : {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ f p.1} =
      {p : E × ℝ | p.1 ∈ s} ∩ ⋂ i, {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g i p.1} := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun hx => ?_
    rw [le_isGLB_iff (hf x hx), mem_lowerBounds, Set.forall_mem_range]
    exact forall_congr' fun i => (and_iff_right hx).symm
  have hs' := hs.prod (convex_univ (𝕜 := ℝ) (E := ℝ))
  rw [Set.prod_univ] at hs'
  rw [concaveOn_iff_convex_hypograph, h]
  exact hs'.inter (convex_iInter fun i => (hg i).convex_hypograph)

end External.BoydVandenberghe2004
