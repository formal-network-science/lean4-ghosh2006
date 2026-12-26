module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! # The primal function of a convex program

D. G. Luenberger, *Optimization by Vector Space Methods*, Wiley, 1969, Section 8.3. -/

@[expose] public section

namespace External.Luenberger1969

variable {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z] [PartialOrder Z]
  [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] {Ω : Set X} {f : X → ℝ} {G : X → Z}

/-- The set `Γ` of the right-hand sides `z` for which the constraints `x ∈ Ω`, `G x ≤ z` can be satisfied. -/
def feasible (Ω : Set X) (G : X → Z) : Set Z := {z | ∃ x ∈ Ω, G x ≤ z}

/-- The set `Γ` is convex. -/
theorem convex_feasible (hG : ConvexOn ℝ Ω G) : Convex ℝ (feasible Ω G) := by
  rintro z₁ ⟨x₁, h₁, hz₁⟩ z₂ ⟨x₂, h₂, hz₂⟩ a b ha hb hab
  exact ⟨a • x₁ + b • x₂, hG.1 h₁ h₂ ha hb hab, (hG.2 h₁ h₂ ha hb hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left hz₁ ha) (smul_le_smul_of_nonneg_left hz₂ hb))⟩

/-- **Luenberger (1969), Section 8.3, Proposition 1, p. 216** (`luenberger1969:8.3.1`): for a convex function `f`
and a convex mapping `G` on `Ω`, the primal function `ω(z) = inf {f x | x ∈ Ω, G x ≤ z}` is convex on `Γ`. The
infimum is given by its defining property, which excludes the value `-∞`. Proved by the argument of the book:
a convex combination of points that are feasible for `z₁` and for `z₂` is feasible for the convex combination of
`z₁` and `z₂`. -/
theorem convexOn_primal {ω : Z → ℝ} (hf : ConvexOn ℝ Ω f) (hG : ConvexOn ℝ Ω G)
    (hω : ∀ z ∈ feasible Ω G, IsGLB (f '' {x | x ∈ Ω ∧ G x ≤ z}) (ω z)) :
    ConvexOn ℝ (feasible Ω G) ω := by
  refine ⟨convex_feasible hG, fun z₁ h₁ z₂ h₂ a b ha hb hab => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨x₁, ⟨hx₁, hG₁⟩, rfl⟩, hlt₁⟩ :=
    (hω z₁ h₁).exists_between (lt_add_of_pos_right (ω z₁) hε)
  obtain ⟨_, ⟨x₂, ⟨hx₂, hG₂⟩, rfl⟩, hlt₂⟩ :=
    (hω z₂ h₂).exists_between (lt_add_of_pos_right (ω z₂) hε)
  have hfeas : G (a • x₁ + b • x₂) ≤ a • z₁ + b • z₂ := (hG.2 hx₁ hx₂ ha hb hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left hG₁ ha) (smul_le_smul_of_nonneg_left hG₂ hb))
  have hle := (hω _ (convex_feasible hG h₁ h₂ ha hb hab)).1
    ⟨_, ⟨hG.1 hx₁ hx₂ ha hb hab, hfeas⟩, rfl⟩
  have hc := hf.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have e₁ := mul_le_mul_of_nonneg_left hlt₁.2.le ha
  have e₂ := mul_le_mul_of_nonneg_left hlt₂.2.le hb
  have e₃ : a * (ω z₁ + ε) + b * (ω z₂ + ε) = a * ω z₁ + b * ω z₂ + ε := by
    rw [mul_add, mul_add]; linear_combination ε * hab
  linarith

end External.Luenberger1969
