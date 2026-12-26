module

public import Ghosh2006.Spectrum.Explicit

/-! # Section III: the supergradient `v vᵀ` of `λ₂` -/

@[expose] public section

open Matrix Finset

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {L Y : Matrix V V ℝ} {v : V → ℝ}

/-- **Section III** (`III:supergradient`): `v vᵀ` is a supergradient of `λ₂` at `L`:
`λ₂(L + Y) ≤ λ₂(L) + Tr(Y v vᵀ)` for every symmetric `Y` with `Y 1 = 0` for which the right-hand side is
nonnegative, in particular when `L + Y` is positive semidefinite. The paper gives no argument. Proved from
Courant's theorem on the plane of `1` and `v`; when `L + Y` is positive semidefinite, this is the expression for `λ₂`
of Section II, at the vector `v`. For `λ₂(L) = 0`, the paper's `v` can be any unit eigenvector, but the inequality needs
`v` orthogonal to `1`: for two nodes without an edge, `Y = a aᵀ` and `v = (1, 0)`, it says `2 ≤ 1`. -/
theorem supergradient (hL : L.IsHermitian) (hL1 : L *ᵥ 1 = 0) (hv : IsFiedlerVector L v)
    (hY : Y.IsHermitian) (hY1 : Y *ᵥ 1 = 0) (h : 0 ≤ lam L 2 + trace (Y * vecMulVec v v)) :
    lam (L + Y) 2 ≤ lam L 2 + trace (Y * vecMulVec v v) := by
  have hq : v ⬝ᵥ (L + Y) *ᵥ v = lam L 2 + trace (Y * vecMulVec v v) := by
    rw [add_mulVec, dotProduct_add, hv.quad, trace_mul_vecMulVec]
  rw [← hq] at h ⊢
  exact lam_two_le_quad (hL.add hY) (by rw [add_mulVec, hL1, hY1, add_zero]) hv.unit hv.orthogonal h

/-- **Section III** (`III:supergradient:min`): with `min {yᵀMy | ‖y‖ = 1, 1ᵀy = 0}`, the expression of Section
II, in the place of `λ₂(M)`, the inequality of the supergradient holds for every matrix `Y`. -/
theorem supergradient_min (hv : IsFiedlerVector L v) {μ : ℝ}
    (hμ : IsLeast ((fun y => y ⬝ᵥ (L + Y) *ᵥ y) '' {y | y ⬝ᵥ y = 1 ∧ y ⬝ᵥ 1 = 0}) μ) :
    μ ≤ lam L 2 + trace (Y * vecMulVec v v) := by
  have h := hμ.2 ⟨v, ⟨hv.unit, hv.orthogonal⟩, rfl⟩
  simpa only [add_mulVec, dotProduct_add, hv.quad, trace_mul_vecMulVec] using h

/-! ### The path of three nodes -/

/-- The path `0 - 1 - 2`. -/
def path3 : SimpleGraph (Fin 3) := addEdges ⊥ {s(0, 1), s(1, 2)}

theorem laplacian_path3 : laplacian path3 = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
  rw [path3, laplacian_bot_addEdges (by decide), sum_insert (by decide), sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [edgeMatrix_mk, vecMulVec_apply, edgeVector]

/-- The eigenvalues of the path are `0, 1, 3`, with the eigenvectors `(1, 1, 1)`, `(1, 0, -1)` and
`(1, -2, 1)`. -/
theorem spectrum_path3 : (∀ i : Fin 3, lam (laplacian path3) (i + 1) = ![0, 1, 3] i) ∧
    ∃ q, IsEigenbasis (laplacian path3) q ∧
      ∀ (i : Fin (Fintype.card (Fin 3))) (x : Fin 3 → ℝ), (q i ⬝ᵥ x) ^ 2 =
        ((![![1, 1, 1], ![1, 0, -1], ![1, -2, 1]] : Fin 3 → Fin 3 → ℝ) (i.cast (Fintype.card_fin 3)) ⬝ᵥ x) ^ 2 /
          ((![![1, 1, 1], ![1, 0, -1], ![1, -2, 1]] : Fin 3 → Fin 3 → ℝ) (i.cast (Fintype.card_fin 3)) ⬝ᵥ
            (![![1, 1, 1], ![1, 0, -1], ![1, -2, 1]] : Fin 3 → Fin 3 → ℝ) (i.cast (Fintype.card_fin 3))) := by
  refine explicit_spectrum (isHermitian_laplacian _) _ _ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_three]
  · intro i
    rw [laplacian_path3]
    ext j
    fin_cases i <;> fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three]
  · rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num

theorem lam_path3 : lam (laplacian path3) 1 = 0 ∧ lam (laplacian path3) 2 = 1 ∧
    lam (laplacian path3) 3 = 3 :=
  ⟨spectrum_path3.1 0, spectrum_path3.1 1, spectrum_path3.1 2⟩

theorem connected_path3 : path3.Connected :=
  (algebraicConnectivity_pos_iff _).1 (by rw [algebraicConnectivity, lam_path3.2.1]; exact one_pos)

/-- **Section III** (`III:supergradient:fails`): the inequality `λ₂(L + Y) ≤ λ₂(L) + Tr(Y v vᵀ)` does not hold
for every symmetric matrix `Y`: on the path of three nodes, with `Y = 1 1ᵀ`, it says `3 ≤ 1`. -/
theorem supergradient_fails :
    ∃ (G : SimpleGraph (Fin 3)) (v : Fin 3 → ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ), G.Connected ∧
      IsFiedlerVector (laplacian G) v ∧ Y.IsHermitian ∧
      algebraicConnectivity G + trace (Y * vecMulVec v v) < lam (laplacian G + Y) 2 := by
  obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian path3) (laplacian_mulVec_one path3)
  have hY : (vecMulVec (1 : Fin 3 → ℝ) 1).IsHermitian := by ext i j; simp [vecMulVec_apply]
  refine ⟨path3, v, vecMulVec 1 1, connected_path3, hv, hY, ?_⟩
  have h2 : lam (laplacian path3 + vecMulVec 1 1) 2 = 3 := by
    refine (explicit_spectrum ((isHermitian_laplacian _).add hY)
      ![![1, 0, -1], ![1, 1, 1], ![1, -2, 1]] ![1, 3, 3] ?_ ?_ ?_ ?_).1 1
    · intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three]
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_three]
    · intro i
      rw [laplacian_path3]
      ext j
      fin_cases i <;> fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, vecMulVec_apply]
    · rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num
  have h0 : trace (vecMulVec (1 : Fin 3 → ℝ) 1 * vecMulVec v v) = 0 := by
    rw [trace_mul_vecMulVec, vecMulVec_mulVec, dotProduct_comm 1 v, hv.orthogonal]
    simp
  rw [h2, h0, algebraicConnectivity, lam_path3.2.1]
  norm_num

end Ghosh2006
