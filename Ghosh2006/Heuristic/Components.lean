module

public import Ghosh2006.Heuristic.Multiplicity

/-! # Section III.B.1: the heuristic on a graph that is not connected -/

@[expose] public section

open Matrix Finset SimpleGraph Module

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The eigenvectors for the eigenvalue `0` -/

/-- **Section III.B.1** (`III.B.1:kernel`): the eigenvectors for the eigenvalue `0` are the vectors that are
constant on the connected components. -/
theorem laplacian_mulVec_eq_zero_iff (G : SimpleGraph V) (v : V → ℝ) :
    laplacian G *ᵥ v = 0 ↔ ∀ i j, G.Reachable i j → v i = v j := by
  classical
  rw [laplacian_eq, lapMatrix_mulVec_eq_zero_iff_forall_reachable]

open Classical in
/-- The vector `v^q` of the paper for a connected component `c` with `n_c` nodes: `1 / √n_c` on the component and
`0` elsewhere. -/
noncomputable def componentVector (G : SimpleGraph V) (c : G.ConnectedComponent) (i : V) : ℝ :=
  if G.connectedComponentMk i = c then 1 / √(Nat.card c.supp) else 0

open Classical in
/-- **Section III.B.1** (`III.B.1:basis`): the vectors `v^1, …, v^r` are orthonormal eigenvectors for the eigenvalue
`0`, and every eigenvector for `0` is a linear combination of them, since the multiplicity of `0` is their number. -/
theorem componentVector_spec (G : SimpleGraph V) :
    (∀ c, laplacian G *ᵥ componentVector G c = 0) ∧
    (∀ c d, componentVector G c ⬝ᵥ componentVector G d = if c = d then 1 else 0) ∧
    ∀ v, laplacian G *ᵥ v = 0 →
      ∃ w : G.ConnectedComponent → ℝ, ∀ i, v i = ∑ᶠ c, w c * componentVector G c i := by
  classical
  have hcard (c : G.ConnectedComponent) : (0 : ℝ) < Nat.card c.supp := by
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    exact_mod_cast Nat.card_pos
  have hker (c : G.ConnectedComponent) : laplacian G *ᵥ componentVector G c = 0 := by
    rw [laplacian_mulVec_eq_zero_iff]
    intro i j hij
    rw [componentVector, componentVector, ConnectedComponent.sound hij]
  have horth (c d : G.ConnectedComponent) :
      componentVector G c ⬝ᵥ componentVector G d = if c = d then 1 else 0 := by
    simp only [dotProduct, componentVector]
    split_ifs with h
    · subst h
      have h1 (i : V) : (if G.connectedComponentMk i = c then 1 / √(Nat.card c.supp : ℝ) else 0) *
          (if G.connectedComponentMk i = c then 1 / √(Nat.card c.supp : ℝ) else 0) =
          if i ∈ c.supp then 1 / (Nat.card c.supp : ℝ) else 0 := by
        simp only [ConnectedComponent.mem_supp_iff]
        split_ifs
        · rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (hcard c).le]
        · simp
      simp only [h1]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      have h2 : #{i | i ∈ c.supp} = Nat.card c.supp := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h2, mul_one_div, div_self (hcard c).ne']
    · refine sum_eq_zero fun i _ => ?_
      by_cases h1 : G.connectedComponentMk i = c
      · rw [ite_eq_right (fun h2 => h (h1.symm.trans h2)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  refine ⟨hker, horth, fun v hv => ?_⟩
  -- `r` orthonormal vectors in the eigenspace of `0`, whose dimension is `r`
  have hli : LinearIndependent ℝ (componentVector G) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have h := congrArg (· ⬝ᵥ componentVector G c) hg
    simpa [sum_dotProduct, smul_dotProduct, horth] using h
  have hspan : Submodule.span ℝ (Set.range (componentVector G)) =
      Module.End.eigenspace (toLin' (laplacian G)) 0 := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨c, rfl⟩
      exact mem_eigenspace_iff.2 (by rw [hker, zero_smul])
    · rw [finrank_span_eq_card hli, ← Nat.card_eq_fintype_card, ← eigenMultiplicity_zero, eigenMultiplicity]
  have hmem : v ∈ Submodule.span ℝ (Set.range (componentVector G)) := by
    rw [hspan, mem_eigenspace_iff, hv, zero_smul]
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  exact ⟨w, fun i => by rw [finsum_eq_sum_of_fintype, Finset.sum_apply]; rfl⟩

/-! ### The edge that the heuristic chooses -/

/-- **Section III.B.1** (`III.B.1:edge`): if the graph is not connected, and is connected with all the
candidate edges added, the edge that the heuristic chooses joins two components. The argument of the paper: a
Fiedler vector is a linear combination of the vectors `v^q`, so it has the same value at two nodes of one component,
and it is not a multiple of `1`.

Departure from the paper: the paper concludes from some pair of nodes with different values, but the heuristic chooses
among the candidate edges. If the values were the same at the ends of every candidate edge, the vector would be constant
on the connected graph with all the candidate edges, that is, a multiple of `1`. -/
theorem greedy_connects {G : SimpleGraph V} {R : Finset (Sym2 V)} (hG : ¬ G.Connected)
    (hR : (addEdges G R).Connected) {i j : V} (h : IsGreedyChoice G R s(i, j)) :
    ¬ G.Reachable i j := by
  obtain ⟨-, v, hv, hmax⟩ := h
  have := nontrivial_of_unit_orthogonal hv.unit hv.orthogonal
  intro hij
  have h0 : algebraicConnectivity G = 0 :=
    le_antisymm (not_lt.1 fun h => hG ((algebraicConnectivity_pos_iff G).1 h)) (algebraicConnectivity_nonneg G)
  have hLv : laplacian G *ᵥ v = 0 := by
    have := hv.eigenvector
    rwa [← algebraicConnectivity, h0, zero_smul] at this
  have hvij : v i = v j := by
    obtain ⟨w, hw⟩ := (componentVector_spec G).2.2 v hLv
    rw [hw, hw]
    refine finsum_congr fun c => ?_
    rw [componentVector, componentVector, ConnectedComponent.sound hij]
  have hR0 (e : Sym2 V) (he : e ∈ R) : stretch v e = 0 := by
    have := hmax e he
    rw [stretch_mk, hvij, sub_self, sq, mul_zero] at this
    exact le_antisymm this (stretch_nonneg v e)
  have hLR : laplacian (addEdges G R) *ᵥ v = 0 := by
    rw [← (posSemidef_laplacian _).dotProduct_mulVec_zero_iff, star_trivial]
    obtain ⟨E, hE, hC, hadd⟩ := exists_isCandidateSet_addEdges G R
    rw [← hadd, laplacian_addEdges hC, add_mulVec, hLv, zero_add, sum_mulVec, dotProduct_sum]
    exact sum_eq_zero fun e he => by rw [quad_edgeMatrix, hR0 e (hE he)]
  have hall := (laplacian_mulVec_eq_zero_iff _ v).1 hLR
  obtain ⟨k⟩ := hR.nonempty
  have hv1 : v = v k • 1 := by
    funext l
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact hall l k (hR.preconnected l k)
  have hunit := hv.unit
  have horth := hv.orthogonal
  rw [hv1, smul_dotProduct, dotProduct_smul] at hunit
  rw [hv1, smul_dotProduct] at horth
  rw [horth] at hunit
  simp at hunit

/-- An edge between two components lowers the number of components by one. -/
theorem card_connectedComponent_addEdges_singleton {G : SimpleGraph V} {i j : V} (h : ¬ G.Reachable i j) :
    Nat.card (addEdges G {s(i, j)}).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  classical
  have hij : i ≠ j := fun h1 => h (h1 ▸ Reachable.refl i)
  have hw := (componentVector_spec G).1 (G.connectedComponentMk i)
  have hne : componentVector G (G.connectedComponentMk i) i ≠
      componentVector G (G.connectedComponentMk i) j := by
    have : Nonempty (G.connectedComponentMk i).supp := (G.connectedComponentMk i).nonempty_supp.to_subtype
    have h1 : (0 : ℝ) < Nat.card (G.connectedComponentMk i).supp := by exact_mod_cast Nat.card_pos
    rw [componentVector, componentVector, ite_eq_left rfl,
      ite_eq_right fun h2 => h (ConnectedComponent.exact h2).symm]
    exact (div_pos one_pos (Real.sqrt_pos.2 h1)).ne'
  rw [← eigenMultiplicity_zero, ← eigenMultiplicity_zero,
    laplacian_addEdges_singleton hij fun h1 => h h1.reachable]
  exact eigenMultiplicity_add_edgeMatrix (isHermitian_laplacian G) (by rw [hw, zero_smul]) hne

/-- The edges of a run of the heuristic are candidates, and as long as the graph is not connected each of them
lowers the number of components by one. -/
theorem greedyRun_spec {G : SimpleGraph V} {C E : Finset (Sym2 V)}
    (hC : (addEdges G C).Connected) (hE : GreedyRun G C E) :
    E ⊆ C ∧ (Nat.card (addEdges G E).ConnectedComponent + E.card = Nat.card G.ConnectedComponent ∨
      (addEdges G E).Connected ∧ Nat.card G.ConnectedComponent ≤ E.card + 1) := by
  induction hE with
  | start => exact ⟨empty_subset _, Or.inl (by simp [addEdges])⟩
  | @step E e _ he ih =>
    obtain ⟨hEC, ih⟩ := ih
    have heR := mem_sdiff.1 he.1
    refine ⟨insert_subset heR.1 hEC, ?_⟩
    rw [card_insert_of_notMem heR.2, ← addEdges_insert]
    by_cases hconn : (addEdges G E).Connected
    · refine Or.inr ⟨hconn.mono (le_addEdges _ _), ?_⟩
      rcases ih with h | h
      · rw [card_connectedComponent_eq_one_iff.2 hconn] at h
        omega
      · omega
    · have h := ih.resolve_right fun h => hconn h.1
      induction e using Sym2.ind with | _ i j
      have hR : (addEdges (addEdges G E) (C \ E)).Connected := by
        rwa [addEdges_addEdges, union_sdiff_of_subset hEC]
      have h1 := card_connectedComponent_addEdges_singleton (greedy_connects hconn hR he)
      exact Or.inl (by omega)

/-- **Section III.B.1** (`III.B.1:last`): if the base graph has `r` components, and is connected with all the
candidate edges added, then `λ₂` changes from `0` with the edge number `r - 1` that the heuristic adds, since each
edge joins two components. -/
theorem greedy_components [Nontrivial V] {G : SimpleGraph V} {C E : Finset (Sym2 V)}
    (hC : (addEdges G C).Connected) (hE : GreedyRun G C E) :
    0 < algebraicConnectivity (addEdges G E) ↔ Nat.card G.ConnectedComponent - 1 ≤ E.card := by
  rw [algebraicConnectivity_pos_iff]
  rcases (greedyRun_spec hC hE).2 with h | ⟨h1, h2⟩
  · rw [← card_connectedComponent_eq_one_iff]
    have : 0 < Nat.card (addEdges G E).ConnectedComponent := by
      have : Nonempty (addEdges G E).ConnectedComponent :=
        ⟨(addEdges G E).connectedComponentMk (Classical.arbitrary V)⟩
      exact Nat.card_pos
    omega
  · exact ⟨fun _ => by omega, fun _ => h1⟩

/-- **Section III** (`III:run`): the heuristic can add any number `k ≤ m_c` of edges. -/
theorem exists_greedyRun [Nontrivial V] (G : SimpleGraph V) {C : Finset (Sym2 V)} {k : ℕ}
    (hk : k ≤ C.card) : ∃ E, GreedyRun G C E ∧ E ⊆ C ∧ E.card = k := by
  induction k with
  | zero => exact ⟨∅, .start, empty_subset _, rfl⟩
  | succ k ih =>
    obtain ⟨E, hE, hEC, hcard⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := exists_isFiedlerVector (posSemidef_laplacian (addEdges G E)) (laplacian_mulVec_one _)
    have hne : (C \ E).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hEC]; omega
    obtain ⟨e, he, hmax⟩ := exists_max_image (C \ E) (stretch v) hne
    have heR := mem_sdiff.1 he
    exact ⟨insert e E, .step hE ⟨he, v, hv, hmax⟩, insert_subset heR.1 hEC,
      by rw [card_insert_of_notMem heR.2, hcard]⟩

end Ghosh2006
