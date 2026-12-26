module

public import Fiedler1973.Properties.Complement
public import Ghosh2006.Heuristic.Bounds
public import Ghosh2006.Relaxation.Relaxation
public import Ghosh2006.Spectrum.Multiplicity

/-! # Section III: when `λ₂` is not isolated -/

@[expose] public section

open Matrix Finset SimpleGraph Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}

/-- Interlacing for several new edges: `λ_m(L + ∑_{l ∈ E} a_l a_lᵀ) ≤ λ_{m + |E|}(L)`. -/
theorem lam_add_sum_edgeMatrix_le (hL : L.IsHermitian) (E : Finset (Sym2 V)) {m : ℕ} (hm : 1 ≤ m)
    (hmn : m + E.card ≤ Fintype.card V) :
    lam (L + ∑ l ∈ E, edgeMatrix l) m ≤ lam L (m + E.card) := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp
  | insert e E he ih =>
    rw [card_insert_of_notMem he] at hmn ⊢
    have hH : (L + ∑ l ∈ E, edgeMatrix l).IsHermitian := by
      refine hL.add ?_
      rw [Matrix.IsHermitian, conjTranspose_sum]
      exact sum_congr rfl fun l _ => (isHermitian_edgeMatrix l).eq
    rw [sum_insert he, add_comm (edgeMatrix e), ← add_assoc]
    induction e using Sym2.ind with | _ i j
    rw [edgeMatrix_mk]
    refine (lam_add_vecMulVec_le hH _ hm (by omega)).trans ((ih (m := m + 1) (by omega) (by omega)).trans ?_)
    rw [add_right_comm, add_assoc]

/-- **Section III** (`III:not-isolated`): one more edge cannot increase `λ₂` when `λ₂ = λ₃`. -/
theorem algebraicConnectivity_addEdges_singleton (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (h : lam (laplacian G) 2 = lam (laplacian G) 3) (e : Sym2 V) :
    algebraicConnectivity (addEdges G {e}) = algebraicConnectivity G := by
  refine le_antisymm ?_ (algebraicConnectivity_mono (le_addEdges G _))
  obtain ⟨E, hE, hC, hadd⟩ := exists_isCandidateSet_addEdges G {e}
  have hcard : E.card ≤ 1 := by simpa using card_le_card hE
  rw [← hadd, algebraicConnectivity, laplacian_addEdges hC]
  refine (lam_add_sum_edgeMatrix_le (isHermitian_laplacian G) E one_le_two (by omega)).trans ?_
  rw [algebraicConnectivity, h]
  exact lam_mono (isHermitian_laplacian G) (by omega) (by omega) hn

/-- One more edge lowers the multiplicity of an eigenvalue `μ` by one if some eigenvector for `μ` has different
values at its ends: the eigenvectors that remain are those orthogonal to `a`. -/
theorem eigenMultiplicity_add_edgeMatrix (hL : L.IsHermitian) {μ : ℝ} {i j : V} {w : V → ℝ}
    (hw : L *ᵥ w = μ • w) (hij : w i ≠ w j) :
    eigenMultiplicity (L + edgeMatrix s(i, j)) μ + 1 = eigenMultiplicity L μ := by
  set W := Module.End.eigenspace (toLin' L) μ with hW
  set K := LinearMap.ker (dotProductBilin ℝ ℝ (edgeVector i j)) with hK
  have hmemK (x : V → ℝ) : x ∈ K ↔ edgeVector i j ⬝ᵥ x = 0 := LinearMap.mem_ker
  have heq : Module.End.eigenspace (toLin' (L + edgeMatrix s(i, j))) μ = W ⊓ K := by
    ext x
    rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff, hmemK, add_mulVec, edgeMatrix_mulVec,
      edgeVector_dotProduct]
    constructor
    · intro h
      have h1 := congrArg (w ⬝ᵥ ·) h
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      rw [← mulVec_dotProduct_comm hL, hw, smul_dotProduct, smul_eq_mul, add_eq_left,
        dotProduct_comm w, edgeVector_dotProduct] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hij)
      rw [h2, zero_smul, add_zero] at h
      exact ⟨h, h2⟩
    · rintro ⟨h1, h2⟩
      rw [h2, zero_smul, add_zero, h1]
  have hlt : W ⊓ K < W := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h1 : w ∈ W ⊓ K := by rw [h]; exact mem_eigenspace_iff.2 hw
    have h2 := (hmemK w).1 h1.2
    rw [edgeVector_dotProduct] at h2
    exact hij (sub_eq_zero.1 h2)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : finrank ℝ W ≤ finrank ℝ (W ⊓ K : Submodule ℝ (V → ℝ)) + 1 := by
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq W K
    have h4 := Submodule.finrank_le (W ⊔ K)
    have h5 : _ + finrank ℝ K = _ :=
      LinearMap.finrank_range_add_finrank_ker (dotProductBilin ℝ ℝ (edgeVector i j))
    have h6 := Submodule.finrank_le (LinearMap.range (dotProductBilin ℝ ℝ (edgeVector i j)))
    rw [finrank_self] at h6
    omega
  rw [eigenMultiplicity, eigenMultiplicity, heq, ← hW]
  omega

/-- `yᵀL(G)y + yᵀL(Gᶜ)y = n yᵀy` for the complement `Gᶜ` of `G` and `y` orthogonal to `1`. -/
theorem quad_add_quad_compl (G : SimpleGraph V) {y : V → ℝ} (hy : y ⬝ᵥ 1 = 0) :
    y ⬝ᵥ laplacian G *ᵥ y + y ⬝ᵥ laplacian Gᶜ *ᵥ y = Fintype.card V * (y ⬝ᵥ y) := by
  classical
  have h1 : (Matrix.of 1 : Matrix V V ℝ) *ᵥ y = 0 := by
    funext i
    simpa [mulVec, dotProduct] using hy
  rw [← dotProduct_add, ← add_mulVec, laplacian_eq, laplacian_eq, Fiedler1973.lapMatrix_add_lapMatrix_compl,
    sub_mulVec, h1, sub_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- `λ₂ < n` unless the graph is complete. -/
theorem algebraicConnectivity_lt_card {G : SimpleGraph V} (hG : G ≠ ⊤) :
    algebraicConnectivity G < Fintype.card V := by
  classical
  obtain ⟨i, j, hij, hadj⟩ : ∃ i j, i ≠ j ∧ ¬ G.Adj i j := by
    by_contra! h
    exact hG (by ext i j; exact ⟨fun h1 => h1.ne, fun h1 => h i j h1⟩)
  have hy := edgeVector_one i j
  have h1 := quad_add_quad_compl G hy
  have h2 := lam_two_mul_le (posSemidef_laplacian G) (laplacian_mulVec_one G) hy
  have h3 : (0 : ℝ) < edgeVector i j ⬝ᵥ laplacian Gᶜ *ᵥ edgeVector i j := by
    rw [quad_laplacian]
    refine sum_pos' (fun e _ => stretch_nonneg _ e) ⟨s(i, j), ?_, ?_⟩
    · simp [hij, hadj]
    · rw [stretch_mk]
      have h4 : edgeVector i j i - edgeVector i j j = 2 := by
        rw [← edgeVector_dotProduct, edgeVector_self hij]
      rw [h4]; norm_num
  rw [edgeVector_self hij] at h1 h2
  rw [algebraicConnectivity]
  linarith

/-- An eigenvector for an eigenvalue `μ < n`, `μ ≠ 0`, has different values at some two nodes that are not
adjacent. -/
theorem exists_not_adj_ne (G : SimpleGraph V) {μ : ℝ} (hμ : μ ≠ 0) (hμn : μ < Fintype.card V) {w : V → ℝ}
    (hw0 : w ≠ 0) (hw : laplacian G *ᵥ w = μ • w) : ∃ i j, i ≠ j ∧ ¬ G.Adj i j ∧ w i ≠ w j := by
  classical
  by_contra! h
  have h1 := quad_add_quad_compl G
    (orthogonal_one_of_eigenvector (isHermitian_laplacian G) (laplacian_mulVec_one G) hμ hw)
  have h2 : w ⬝ᵥ laplacian Gᶜ *ᵥ w = 0 := by
    rw [quad_laplacian]
    refine sum_eq_zero fun e he => ?_
    induction e using Sym2.ind with | _ i j
    rw [mem_edgeFinset, mem_edgeSet, compl_adj] at he
    rw [stretch_mk, h i j he.1 he.2, sub_self, sq, mul_zero]
  rw [hw, dotProduct_smul, h2, add_zero, smul_eq_mul] at h1
  exact hμn.ne (mul_right_cancel₀ (dotProduct_self_pos hw0).ne' h1)

/-- If `μ < n`, `μ ≠ 0`, is an eigenvalue of multiplicity `r` of the Laplacian matrix of `G`, some `r` new edges
give a graph for which `μ` is not an eigenvalue. -/
theorem exists_edges_eigenMultiplicity_eq_zero {μ : ℝ} (hμ : μ ≠ 0) (hμn : μ < Fintype.card V) (r : ℕ) :
    ∀ G : SimpleGraph V, eigenMultiplicity (laplacian G) μ = r →
      ∃ E, IsCandidateSet G E ∧ E.card = r ∧ eigenMultiplicity (laplacian (addEdges G E)) μ = 0 := by
  induction r with
  | zero =>
    intro G hG
    exact ⟨∅, by simp [IsCandidateSet], rfl, by simpa [addEdges] using hG⟩
  | succ r ih =>
    intro G hG
    have hne : Module.End.eigenspace (toLin' (laplacian G)) μ ≠ ⊥ := by
      intro h
      rw [eigenMultiplicity, h, finrank_bot] at hG
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [mem_eigenspace_iff] at hw
    obtain ⟨i, j, hij, hadj, hwij⟩ := exists_not_adj_ne G hμ hμn hw0 hw
    have h1 := eigenMultiplicity_add_edgeMatrix (isHermitian_laplacian G) hw hwij
    rw [← laplacian_addEdges_singleton hij hadj] at h1
    obtain ⟨E, hE, hcard, h0⟩ := ih (addEdges G {s(i, j)}) (by omega)
    have hnot : s(i, j) ∉ E := fun h => (hE _ h).2 (by
      rw [addEdges, edgeSet_sup, edgeSet_fromEdgeSet]
      exact Or.inr ⟨by simp, by simpa using hij⟩)
    refine ⟨insert s(i, j) E, ?_, by rw [card_insert_of_notMem hnot, hcard], by
      rwa [insert_eq, ← addEdges_addEdges]⟩
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · exact ⟨by simpa using hij, by simpa using hadj⟩
    · exact ⟨(hE l hl).1, fun h => (hE l hl).2 (edgeSet_mono (le_addEdges G _) h)⟩

/-- **Section III** (`III:multiplicity`): if `λ₂ > 0` has multiplicity `r`, then `r` is the least number of
edges whose addition increases `λ₂`: fewer edges leave it unchanged, and some `r` edges increase it, unless the
graph is complete and has no edge to add. By interlacing, `λ₂` stays the same with fewer than `r` edges. For the
converse, each of the `r` edges lowers the multiplicity of the eigenvalue by one. The paper cites Bunch, Nielsen
and Sorensen (1978). -/
theorem least_edges_to_increase [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (∀ E : Finset (Sym2 V), E.card < eigenMultiplicity (laplacian G) (algebraicConnectivity G) →
      algebraicConnectivity (addEdges G E) = algebraicConnectivity G) ∧
    (G ≠ ⊤ → ∃ E, IsCandidateSet G E ∧
      E.card = eigenMultiplicity (laplacian G) (algebraicConnectivity G) ∧
      algebraicConnectivity G < algebraicConnectivity (addEdges G E)) := by
  have hpos := (algebraicConnectivity_pos_iff G).2 hG
  constructor
  · intro E hE
    refine le_antisymm ?_ (algebraicConnectivity_mono (le_addEdges G _))
    obtain ⟨E', hE', hC, hadd⟩ := exists_isCandidateSet_addEdges G E
    have hcard := card_le_card hE'
    obtain ⟨h1, h2⟩ := lam_succ_eigenMultiplicity_le (isHermitian_laplacian G) (laplacian_mulVec_one G) hpos
    rw [← hadd]
    refine le_trans ?_ h2
    rw [algebraicConnectivity, laplacian_addEdges hC]
    exact (lam_add_sum_edgeMatrix_le (isHermitian_laplacian G) E' one_le_two (by omega)).trans
      (lam_mono (isHermitian_laplacian G) (by omega) (by omega) h1)
  · intro htop
    obtain ⟨E, hE, hcard, h0⟩ := exists_edges_eigenMultiplicity_eq_zero hpos.ne'
      (algebraicConnectivity_lt_card htop) _ G rfl
    refine ⟨E, hE, hcard, (algebraicConnectivity_mono (le_addEdges G E)).lt_of_ne fun h => ?_⟩
    obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian (addEdges G E))
      (laplacian_mulVec_one _)
    rw [eigenMultiplicity, Submodule.finrank_eq_zero] at h0
    have h1 : v ∈ Module.End.eigenspace (toLin' (laplacian (addEdges G E))) (algebraicConnectivity G) := by
      rw [mem_eigenspace_iff, hv.eigenvector, h, algebraicConnectivity]
    rw [h0, Submodule.mem_bot] at h1
    exact hv.ne_zero h1

/-- Which sets of new edges increase `λ₂` (`III:multiplicity:iff`): those for which no Fiedler vector has the same
value at the ends of every edge. It is not in the paper, whose count of edges is explained by it: the condition of each
edge on the Fiedler vectors is a linear equation, and `r - 1` equations have a common solution on an eigenspace of
dimension `r`. -/
theorem algebraicConnectivity_lt_addEdges_iff [Nontrivial V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : IsCandidateSet G E) : algebraicConnectivity G < algebraicConnectivity (addEdges G E) ↔
      ∀ v, IsFiedlerVector (laplacian G) v → ∃ e ∈ E, stretch v e ≠ 0 := by
  have hquad (y : V → ℝ) : y ⬝ᵥ laplacian (addEdges G E) *ᵥ y =
      y ⬝ᵥ laplacian G *ᵥ y + ∑ e ∈ E, stretch y e := by
    rw [laplacian_addEdges hE, add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
    simp only [quad_edgeMatrix]
  constructor
  · intro h v hv
    by_contra! h0
    have h1 := lam_two_mul_le (posSemidef_laplacian (addEdges G E)) (laplacian_mulVec_one _) hv.orthogonal
    rw [hv.unit, mul_one, hquad, sum_eq_zero h0, add_zero, hv.quad] at h1
    exact h.not_ge h1
  · intro h
    by_contra! hle
    obtain ⟨w, hw⟩ := exists_isFiedlerVector (posSemidef_laplacian (addEdges G E)) (laplacian_mulVec_one _)
    have h1 := hquad w
    rw [hw.quad] at h1
    have h2 := lam_two_mul_le (posSemidef_laplacian G) (laplacian_mulVec_one G) hw.orthogonal
    rw [hw.unit, mul_one] at h2
    have h3 : 0 ≤ ∑ e ∈ E, stretch w e := sum_nonneg fun e _ => stretch_nonneg w e
    simp only [algebraicConnectivity] at hle
    have hquadw : w ⬝ᵥ laplacian G *ᵥ w = lam (laplacian G) 2 := by linarith
    -- `w` minimizes the form of `L` on the unit vectors orthogonal to `1`, so it is an eigenvector of `L`
    have hN := (posSemidef_sub_smul_centering_iff (posSemidef_laplacian G) (laplacian_mulVec_one G) _).2 le_rfl
    have hNw : (laplacian G - lam (laplacian G) 2 • (1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec (1 : V → ℝ) 1)) *ᵥ w =
        laplacian G *ᵥ w - lam (laplacian G) 2 • w := by
      rw [sub_mulVec, smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm 1 w,
        hw.orthogonal, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]
    have h4 := (hN.dotProduct_mulVec_zero_iff (x := w)).1 (by
      rw [star_trivial, hNw, dotProduct_sub, hquadw, dotProduct_smul, hw.unit, smul_eq_mul, mul_one, sub_self])
    rw [hNw, sub_eq_zero] at h4
    obtain ⟨e, he, hne⟩ := h w ⟨hw.unit, hw.orthogonal, h4⟩
    exact hne ((sum_eq_zero_iff_of_nonneg fun e _ => stretch_nonneg w e).1 (by linarith) e he)

/-- **Section III** (`III:multiplicity:greedy`): if `λ₂ > 0` has multiplicity `r`, and adding all the candidate edges
increases `λ₂`, then `λ₂` increases from its value with the edge number `r` that the heuristic adds. As long as `λ₂`
has not changed, some candidate edge has `(v_i - v_j)² > 0`, and each edge of the heuristic lowers the multiplicity by
one. -/
theorem greedy_multiplicity [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) {C E : Finset (Sym2 V)}
    (hC : IsCandidateSet G C) (hinc : algebraicConnectivity G < algebraicConnectivity (addEdges G C))
    (hE : GreedyRun G C E) : algebraicConnectivity G < algebraicConnectivity (addEdges G E) ↔
      eigenMultiplicity (laplacian G) (algebraicConnectivity G) ≤ E.card := by
  set μ := algebraicConnectivity G with hμ
  have hpos : 0 < μ := (algebraicConnectivity_pos_iff G).2 hG
  -- a number between `0` and `λ₂` is not an eigenvalue
  have hzero (H : SimpleGraph V) (h : μ < algebraicConnectivity H) : eigenMultiplicity (laplacian H) μ = 0 := by
    rw [eigenMultiplicity, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro w hw
    rw [mem_eigenspace_iff] at hw
    by_contra h0
    have h1 := lam_two_mul_le (posSemidef_laplacian H) (laplacian_mulVec_one H)
      (orthogonal_one_of_eigenvector (isHermitian_laplacian H) (laplacian_mulVec_one H) hpos.ne' hw)
    rw [hw, dotProduct_smul, smul_eq_mul] at h1
    exact h.not_ge (le_of_mul_le_mul_right h1 (dotProduct_self_pos h0))
  have key : E ⊆ C ∧ (μ < algebraicConnectivity (addEdges G E) ∧ eigenMultiplicity (laplacian G) μ ≤ E.card ∨
      algebraicConnectivity (addEdges G E) = μ ∧
        eigenMultiplicity (laplacian (addEdges G E)) μ + E.card = eigenMultiplicity (laplacian G) μ) := by
    induction hE with
    | start => exact ⟨empty_subset _, Or.inr (by simp [addEdges, hμ])⟩
    | @step E e _ he ih =>
      obtain ⟨hEC, ih⟩ := ih
      have heR := mem_sdiff.1 he.1
      have hmono : algebraicConnectivity (addEdges G E) ≤ algebraicConnectivity (addEdges G (insert e E)) :=
        algebraicConnectivity_mono (addEdges_mono G (subset_insert e E))
      refine ⟨insert_subset heR.1 hEC, ?_⟩
      rw [card_insert_of_notMem heR.2]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.trans_le hmono, by omega⟩
      obtain ⟨-, v, hv, hmax⟩ := he
      have hvL : laplacian (addEdges G E) *ᵥ v = μ • v := by
        rw [hv.eigenvector, ← algebraicConnectivity, h1]
      have hE' := isCandidateSet_mono hC hEC
      have hne : stretch v e ≠ 0 := by
        intro h0
        -- otherwise the form of `L` with all the candidate edges is `μ` at `v`
        have h3 := lam_two_mul_le (posSemidef_laplacian (addEdges G C)) (laplacian_mulVec_one _) hv.orthogonal
        have h4 : v ⬝ᵥ laplacian (addEdges G C) *ᵥ v = μ := by
          have h5 := congrArg (v ⬝ᵥ ·) hvL
          simp only [laplacian_addEdges hE', add_mulVec, dotProduct_add, dotProduct_smul, hv.unit, smul_eq_mul,
            mul_one] at h5
          rw [laplacian_addEdges hC, ← sum_sdiff hEC, add_mulVec, dotProduct_add, add_mulVec, dotProduct_add,
            sum_mulVec, dotProduct_sum, sum_eq_zero fun l hl => ?_, zero_add, h5]
          rw [quad_edgeMatrix]
          exact le_antisymm ((hmax l hl).trans_eq h0) (stretch_nonneg v l)
        rw [hv.unit, mul_one, h4] at h3
        exact hinc.not_ge h3
      have h5 : eigenMultiplicity (laplacian (addEdges G (insert e E))) μ + 1 =
          eigenMultiplicity (laplacian (addEdges G E)) μ := by
        rw [laplacian_addEdges (isCandidateSet_mono hC (insert_subset heR.1 hEC)), sum_insert heR.2,
          add_comm (edgeMatrix e), ← add_assoc, ← laplacian_addEdges hE']
        induction e with | _ i j
        refine eigenMultiplicity_add_edgeMatrix (isHermitian_laplacian _) hvL fun h6 => hne ?_
        rw [stretch_mk, h6, sub_self, sq, mul_zero]
      rcases hmono.eq_or_lt with h6 | h6
      · exact Or.inr ⟨h6.symm.trans h1, by omega⟩
      · rw [h1] at h6
        have := hzero _ h6
        exact Or.inl ⟨h6, by omega⟩
  rcases key.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · refine ⟨fun h => absurd h1 h.ne', fun h => ?_⟩
    obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian (addEdges G E)) (laplacian_mulVec_one _)
    have h3 : eigenMultiplicity (laplacian (addEdges G E)) μ = 0 := by omega
    rw [eigenMultiplicity, Submodule.finrank_eq_zero] at h3
    have h4 : v ∈ Module.End.eigenspace (toLin' (laplacian (addEdges G E))) μ := by
      rw [mem_eigenspace_iff, hv.eigenvector, ← algebraicConnectivity, h1]
    rw [h3, Submodule.mem_bot] at h4
    exact absurd h4 hv.ne_zero

end Ghosh2006
