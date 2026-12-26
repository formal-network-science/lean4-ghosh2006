module

public import Ghosh2006.Heuristic.Components

/-! # Claims of Section III that do not hold as printed

Each theorem refutes a claim of the paper on a small graph, given by its edges. -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

/-! ### `λ₂` not isolated -/

/-- **Section III** (`III:not-isolated:fails`): one more edge can increase `λ₂` when `λ₂` is not isolated,
because `λ₁ = λ₂`: three nodes with one edge, to which a second edge is added. -/
theorem not_isolated_fails :
    ∃ (G : SimpleGraph (Fin 3)) (e : Sym2 (Fin 3)), IsCandidateSet G {e} ∧ ¬ Isolated (laplacian G) ∧
      algebraicConnectivity G < algebraicConnectivity (addEdges G {e}) := by
  let G : SimpleGraph (Fin 3) := addEdges ⊥ {s(0, 1)}
  have hdiag : ∀ l ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))), ¬ l.IsDiag := by decide
  have h0 : lam (laplacian G) 2 = 0 := by
    refine le_antisymm ?_ (lam_two_nonneg (posSemidef_laplacian G))
    have h := lam_two_mul_le (posSemidef_laplacian G) (laplacian_mulVec_one G) (y := ![1, 1, -2])
      (by norm_num [dotProduct, Fin.sum_univ_three])
    rw [laplacian_bot_addEdges hdiag, sum_singleton, quad_edgeMatrix, stretch_mk] at h
    norm_num [dotProduct, Fin.sum_univ_three] at h
    rw [laplacian_bot_addEdges hdiag, sum_singleton]
    linarith
  have hG : addEdges G {s(1, 2)} = path3 := by rw [addEdges_addEdges, path3]; rfl
  refine ⟨G, s(1, 2), ?_, fun h => ?_, ?_⟩
  · intro l hl
    rw [mem_singleton.1 hl]
    exact ⟨by decide, by simp [G, addEdges]⟩
  · have := h.1
    rw [h0, lam_one_eq_zero (posSemidef_laplacian G) (laplacian_mulVec_one G)] at this
    exact lt_irrefl _ this
  · rw [hG, algebraicConnectivity, algebraicConnectivity, h0, lam_path3.2.1]
    exact one_pos

/-! ### `r` edges for the multiplicity `r` -/

/-- The star with the centre `0` and the leaves `1, 2, 3, 4`. -/
def star5 : SimpleGraph (Fin 5) := addEdges ⊥ {s(0, 1), s(0, 2), s(0, 3), s(0, 4)}

theorem laplacian_star5 : laplacian star5 =
    !![4, -1, -1, -1, -1; -1, 1, 0, 0, 0; -1, 0, 1, 0, 0; -1, 0, 0, 1, 0; -1, 0, 0, 0, 1] := by
  rw [star5, laplacian_bot_addEdges (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [edgeMatrix_mk, vecMulVec_apply, edgeVector]

theorem lam_star5 (i : Fin 5) : lam (laplacian star5) (i + 1) = ![0, 1, 1, 1, 5] i := by
  refine (explicit_spectrum (isHermitian_laplacian _)
    ![![1, 1, 1, 1, 1], ![0, 1, -1, 0, 0], ![0, 1, 1, -2, 0], ![0, 1, 1, 1, -3], ![4, -1, -1, -1, -1]]
    ![0, 1, 1, 1, 5] ?_ ?_ ?_ ?_).1 i
  · intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_five]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_five]
  · intro i
    rw [laplacian_star5]
    ext j
    fin_cases i <;> fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_five]
  · rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num

/-- **Section III** (`III:multiplicity:any`): if `λ₂ > 0` has multiplicity `r`, not every choice of `r` new
edges increases `λ₂`: a star with four leaves has `λ₂ = 1` with multiplicity `3`, and the three edges between
three of its leaves leave `λ₂ = 1`. -/
theorem multiplicity_edges_not_enough :
    ∃ (G : SimpleGraph (Fin 5)) (E : Finset (Sym2 (Fin 5))), G.Connected ∧ IsCandidateSet G E ∧
      E.card = eigenMultiplicity (laplacian G) (algebraicConnectivity G) ∧
      algebraicConnectivity (addEdges G E) = algebraicConnectivity G := by
  have h2 : lam (laplacian star5) 2 = 1 := lam_star5 1
  have hC : IsCandidateSet star5 {s(1, 2), s(1, 3), s(2, 3)} := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> exact ⟨by decide, by simp [star5, addEdges]⟩
  refine ⟨star5, {s(1, 2), s(1, 3), s(2, 3)}, ?_, hC, ?_, ?_⟩
  · rw [← algebraicConnectivity_pos_iff, algebraicConnectivity, h2]; exact one_pos
  · rw [algebraicConnectivity, h2, explicit_multiplicity (isHermitian_laplacian _) lam_star5, card_filter,
      Fin.sum_univ_five]
    norm_num
  · refine le_antisymm ?_ (algebraicConnectivity_mono (le_addEdges _ _))
    rw [algebraicConnectivity, algebraicConnectivity, h2]
    have h := lam_two_mul_le (posSemidef_laplacian (addEdges star5 {s(1, 2), s(1, 3), s(2, 3)}))
      (laplacian_mulVec_one _) (y := ![0, 1, 1, 1, -3]) (by norm_num [dotProduct, Fin.sum_univ_five])
    generalize lam (laplacian (addEdges star5 {s(1, 2), s(1, 3), s(2, 3)})) 2 = x at h ⊢
    rw [laplacian_addEdges hC, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum] at h
    simp only [quad_edgeMatrix] at h
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, laplacian_star5] at h
    norm_num [mulVec, dotProduct, Fin.sum_univ_five, stretch_mk] at h
    linarith

/-! ### An edge inside a component -/

/-- **Section III.B.1** (`III.B.1:edge:fails`): on a graph that is not connected, the heuristic can choose an
edge inside a component, also when a candidate edge joins two components: the nodes `0` and `1`, the path
`2 - 3 - 4`, and the candidates `(0, 1)` and `(2, 4)`. The vector `(3, 3, -2, -2, -2)` is constant on the
components, and has the same value at `0` and `1`. -/
theorem greedy_connects_fails :
    ∃ (G : SimpleGraph (Fin 5)) (C : Finset (Sym2 (Fin 5))) (i j a b : Fin 5), IsCandidateSet G C ∧
      IsGreedyChoice G C s(i, j) ∧ G.Reachable i j ∧ s(a, b) ∈ C ∧ ¬ G.Reachable a b := by
  let G : SimpleGraph (Fin 5) := addEdges ⊥ {s(2, 3), s(3, 4)}
  have hL (w : Fin 5 → ℝ) (h23 : w 2 = w 3) (h34 : w 3 = w 4) : laplacian G *ᵥ w = 0 := by
    rw [laplacian_bot_addEdges (by decide), sum_insert (by decide), sum_singleton, add_mulVec,
      edgeMatrix_mulVec, edgeMatrix_mulVec, h23, h34, sub_self, zero_smul, zero_smul, add_zero]
  have hnot : ¬ G.Reachable 0 1 := fun h => by
    have := (laplacian_mulVec_eq_zero_iff G ![1, 0, 0, 0, 0]).1 (hL _ rfl rfl) 0 1 h
    norm_num at this
  have h0 : lam (laplacian G) 2 = 0 := by
    refine le_antisymm (not_lt.1 fun h => hnot ?_) (lam_two_nonneg (posSemidef_laplacian G))
    exact ((algebraicConnectivity_pos_iff G).1 h).preconnected 0 1
  obtain ⟨c, hc, -⟩ := exists_unit_smul (x := (![3, 3, -2, -2, -2] : Fin 5 → ℝ)) fun h => by
    simpa using congrFun h 0
  have hv : IsFiedlerVector (laplacian G) (c • ![3, 3, -2, -2, -2]) := by
    refine ⟨hc, ?_, ?_⟩
    · rw [smul_dotProduct]
      norm_num [dotProduct, Fin.sum_univ_five]
    · rw [h0, zero_smul, mulVec_smul, hL _ rfl rfl, smul_zero]
  have h23 : G.Adj 2 3 := by simp [G, addEdges]
  have h34 : G.Adj 3 4 := by simp [G, addEdges]
  refine ⟨G, {s(0, 1), s(2, 4)}, 2, 4, 0, 1, ?_, ⟨by decide, _, hv, ?_⟩, h23.reachable.trans h34.reachable,
    by decide, hnot⟩
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> exact ⟨by decide, by simp [G, addEdges]⟩
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [stretch_mk]

/-! ### Interlacing and the secular equation -/

/-- **Section III.B.2** (`III.B.2:interlacing:fails`): the strict interlacing `λ_i < d_i < λ_{i+1}` can fail for
the eigenvalues `d_i` of `L + a aᵀ`, also when the eigenvalues of `L` are distinct: the path of three nodes has
the eigenvalues `0, 1, 3`, and the triangle `0, 3, 3`. -/
theorem strict_interlacing_fails :
    ∃ (G : SimpleGraph (Fin 3)) (i j : Fin 3), G.Connected ∧ i ≠ j ∧ ¬ G.Adj i j ∧
      lam (laplacian G) 1 < lam (laplacian G) 2 ∧ lam (laplacian G) 2 < lam (laplacian G) 3 ∧
      ¬ lam (laplacian G + edgeMatrix s(i, j)) 2 < lam (laplacian G) 3 := by
  have h2 : lam (laplacian path3 + edgeMatrix s(0, 2)) 2 = 3 := by
    refine (explicit_spectrum ((isHermitian_laplacian _).add (isHermitian_edgeMatrix _))
      ![![1, 1, 1], ![1, 0, -1], ![1, -2, 1]] ![0, 3, 3] ?_ ?_ ?_ ?_).1 1
    · intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three]
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_three]
    · intro i
      rw [laplacian_path3]
      ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_three, edgeMatrix_mk, vecMulVec_apply, edgeVector]
    · rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num
  refine ⟨path3, 0, 2, connected_path3, by decide, by simp [path3, addEdges], ?_, ?_, ?_⟩
  · rw [lam_path3.1, lam_path3.2.1]; norm_num
  · rw [lam_path3.2.1, lam_path3.2.2]; norm_num
  · rw [h2, lam_path3.2.2]; exact lt_irrefl _

/-- The graph with the edges `01, 02, 03, 04, 12, 13`. -/
def graph5 : SimpleGraph (Fin 5) :=
  addEdges ⊥ {s(0, 1), s(0, 2), s(0, 3), s(0, 4), s(1, 2), s(1, 3)}

theorem laplacian_graph5 : laplacian graph5 =
    !![4, -1, -1, -1, -1; -1, 3, -1, -1, 0; -1, -1, 2, 0, 0; -1, -1, 0, 2, 0; -1, 0, 0, 0, 1] := by
  rw [graph5, laplacian_bot_addEdges (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [edgeMatrix_mk, vecMulVec_apply, edgeVector]

/-- **Section III.B.2** (`eq:11:fails`): also when the eigenvalues of `L` are distinct, an eigenvalue of
`L + a aᵀ` other than `d₁ = 0` need not be a root of the secular equation (11): here `d₂ = λ₂`. The eigenvalues of
`L` are `0, 1, 2, 4, 5`, those of `L + a aᵀ` are `0, 1, 4, 4, 5`, and the only `u_i ≠ 0` is that of `λ₃ = 2`, so that
(11) is the equation `2 / (d - 2) = 1`. -/
theorem secular_roots_fails :
    ∃ (G : SimpleGraph (Fin 5)) (q : Fin (Fintype.card (Fin 5)) → Fin 5 → ℝ) (i j : Fin 5),
      G.Connected ∧ i ≠ j ∧ ¬ G.Adj i j ∧
      (∀ a, 1 ≤ a → a < 5 → lam (laplacian G) a < lam (laplacian G) (a + 1)) ∧
      IsEigenbasis (laplacian G) q ∧
      lam (laplacian G + edgeMatrix s(i, j)) 2 = lam (laplacian G) 2 ∧
      secularSum (laplacian G) q (edgeVector i j) (lam (laplacian G + edgeMatrix s(i, j)) 2) ≠ 1 := by
  obtain ⟨hlam, q, hq, hsq⟩ := explicit_spectrum (isHermitian_laplacian graph5)
    ![![1, 1, 1, 1, 1], ![0, 1, 1, 1, -3], ![0, 0, 1, -1, 0], ![0, 2, -1, -1, 0], ![4, -1, -1, -1, -1]]
    ![0, 1, 2, 4, 5]
    (by intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_five])
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_five])
    (by
      intro i
      rw [laplacian_graph5]
      ext j
      fin_cases i <;> fin_cases j <;> norm_num [mulVec, dotProduct, Fin.sum_univ_five])
    (by rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num)
  have h1 : lam (laplacian graph5) 1 = 0 := hlam 0
  have h2 : lam (laplacian graph5) 2 = 1 := hlam 1
  have h3 : lam (laplacian graph5) 3 = 2 := hlam 2
  have h4 : lam (laplacian graph5) 4 = 4 := hlam 3
  have h5 : lam (laplacian graph5) 5 = 5 := hlam 4
  have hd : lam (laplacian graph5 + edgeMatrix s(2, 3)) 2 = 1 := by
    refine (explicit_spectrum ((isHermitian_laplacian _).add (isHermitian_edgeMatrix _))
      ![![1, 1, 1, 1, 1], ![0, 1, 1, 1, -3], ![0, 0, 1, -1, 0], ![0, 2, -1, -1, 0], ![4, -1, -1, -1, -1]]
      ![0, 1, 4, 4, 5] ?_ ?_ ?_ ?_).1 1
    · intro i; fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_five]
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl h | norm_num [dotProduct, Fin.sum_univ_five]
    · intro i
      rw [laplacian_graph5]
      ext j
      fin_cases i <;> fin_cases j <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_five, edgeMatrix_mk, vecMulVec_apply, edgeVector]
    · rw [Fin.monotone_iff_le_succ]; intro i; fin_cases i <;> norm_num
  refine ⟨graph5, q, 2, 3, ?_, by decide, by simp [graph5, addEdges], ?_, hq, by rw [hd, h2], ?_⟩
  · rw [← algebraicConnectivity_pos_iff, algebraicConnectivity, h2]; exact one_pos
  · intro a ha ha5
    interval_cases a
    · rw [h1, h2]; norm_num
    · rw [h2, h3]; norm_num
    · rw [h3, h4]; norm_num
    · rw [h4, h5]; norm_num
  · rw [hd]
    have hsum : secularSum (laplacian graph5) q (edgeVector 2 3) 1 = -2 := by
      rw [explicit_secularSum hlam hsq, Fin.sum_univ_five]
      norm_num [dotProduct, Fin.sum_univ_five, edgeVector]
    rw [hsum]
    norm_num

end Ghosh2006
