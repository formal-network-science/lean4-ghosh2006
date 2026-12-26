module

public import Fiedler1973.External.Courant.MinMax

/-! # The second smallest eigenvalue as a minimum

R. A. Horn, C. R. Johnson, *Matrix Analysis* (1985), Section 4.2: the second smallest eigenvalue of a
symmetric matrix is the minimum of its quadratic form over the unit vectors orthogonal to an eigenvector for
the smallest one. -/

@[expose] public section

open Matrix Finset Module

namespace External.HornJohnson1985

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- **Horn and Johnson, Section 4.2** (`horn1985:4.2`). Let `A` be a symmetric matrix with `n ≥ 2` rows and
eigenvalues `λ₁ ≤ λ₂ ≤ … ≤ λ_n`, and `u` an eigenvector for `λ₁`. Then `λ₂` is the minimum of `xᵀAx` over the
unit vectors `x` orthogonal to `u`. Mathlib lists the eigenvalues in decreasing order from the index `0`, so
that `λ_k` has the index `n - k`. Proved in lean4-fiedler1973 (`External.Courant.isLeast_second_smallest`) from
Courant's theorem, for the subspace of the vectors orthogonal to `u`, of dimension `n - 1`, and for the plane of
`u` and `x`. -/
theorem second_smallest_isLeast [Nontrivial n] (hA : A.IsHermitian) {u : n → ℝ} (hu : u ≠ 0)
    (hAu : A *ᵥ u =
      hA.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ • u) :
    IsLeast ((fun x => x ⬝ᵥ A *ᵥ x) '' {x | x ⬝ᵥ x = 1 ∧ x ⬝ᵥ u = 0})
      (hA.eigenvalues₀ ⟨Fintype.card n - 2, Nat.sub_lt Fintype.card_pos two_pos⟩) :=
  External.Courant.isLeast_second_smallest hA hu hAu fun i => by
    rw [Matrix.IsHermitian.eigenvalues_eq_eigenvalues₀_rank]
    exact hA.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega))

end External.HornJohnson1985
