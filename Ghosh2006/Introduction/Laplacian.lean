module

public import Fiedler1973.Properties.Monotone
public import Ghosh2006.Spectrum.Second

/-! # Section I: the Laplacian matrix

The Laplacian matrix `L = A Aᵀ = ∑ₗ aₗ aₗᵀ`, its entries and its quadratic form, and the matrix of a graph with
more edges. -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Edge vectors and their matrices -/

omit [Fintype V] in
theorem edgeMatrix_mk (i j : V) :
    edgeMatrix s(i, j) = vecMulVec (edgeVector i j) (edgeVector i j) := rfl

omit [Fintype V] [DecidableEq V] in
theorem stretch_mk (v : V → ℝ) (i j : V) : stretch v s(i, j) = (v i - v j) ^ 2 := rfl

omit [Fintype V] [DecidableEq V] in
theorem stretch_nonneg (v : V → ℝ) (e : Sym2 V) : 0 ≤ stretch v e := by
  induction e with | _ i j => exact sq_nonneg _

theorem edgeVector_dotProduct (i j : V) (x : V → ℝ) : edgeVector i j ⬝ᵥ x = x i - x j := by
  simp [edgeVector, sub_dotProduct]

/-- `‖a‖² = 2` for the edge vector `a` of an edge between distinct nodes. -/
theorem edgeVector_self {i j : V} (h : i ≠ j) : edgeVector i j ⬝ᵥ edgeVector i j = 2 := by
  rw [edgeVector_dotProduct]
  simp [edgeVector, h, h.symm]
  norm_num

theorem edgeVector_one (i j : V) : edgeVector i j ⬝ᵥ 1 = 0 := by simp [edgeVector_dotProduct]

theorem edgeMatrix_mulVec (i j : V) (x : V → ℝ) :
    edgeMatrix s(i, j) *ᵥ x = (x i - x j) • edgeVector i j := by
  rw [edgeMatrix_mk, vecMulVec_mulVec, edgeVector_dotProduct]
  ext; simp [mul_comm]

/-- `xᵀ(a aᵀ)x = (x_i - x_j)²`. -/
theorem quad_edgeMatrix (e : Sym2 V) (x : V → ℝ) : x ⬝ᵥ edgeMatrix e *ᵥ x = stretch x e := by
  induction e with | _ i j =>
  rw [edgeMatrix_mulVec, dotProduct_smul, dotProduct_comm, edgeVector_dotProduct, stretch_mk, smul_eq_mul, sq]

omit [Fintype V] in
theorem isHermitian_edgeMatrix (e : Sym2 V) : (edgeMatrix e).IsHermitian := by
  induction e with | _ i j =>
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, edgeMatrix_mk, transpose_vecMulVec]

theorem posSemidef_edgeMatrix (e : Sym2 V) : (edgeMatrix e).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (isHermitian_edgeMatrix e) fun x => by
    simpa [quad_edgeMatrix] using stretch_nonneg x e

theorem edgeMatrix_mulVec_one (e : Sym2 V) : edgeMatrix e *ᵥ 1 = 0 := by
  induction e with | _ i j => simp [edgeMatrix_mulVec]

omit [DecidableEq V] in
/-- `Tr(Y v vᵀ) = vᵀYv`. -/
theorem trace_mul_vecMulVec (Y : Matrix V V ℝ) (v : V → ℝ) :
    trace (Y * vecMulVec v v) = v ⬝ᵥ Y *ᵥ v := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem trace_edgeMatrix_mul (e : Sym2 V) (v : V → ℝ) :
    trace (edgeMatrix e * vecMulVec v v) = stretch v e := by
  rw [trace_mul_vecMulVec, quad_edgeMatrix]

/-! ### The Laplacian matrix -/

theorem laplacian_eq (G : SimpleGraph V) [DecidableRel G.Adj] : laplacian G = G.lapMatrix ℝ := by
  rw [laplacian]; congr!

theorem posSemidef_laplacian (G : SimpleGraph V) : (laplacian G).PosSemidef := by
  classical exact posSemidef_lapMatrix ℝ G

theorem isHermitian_laplacian (G : SimpleGraph V) : (laplacian G).IsHermitian :=
  (posSemidef_laplacian G).isHermitian

/-- **Section I** (`intro:one`): `L 1 = 0`. -/
theorem laplacian_mulVec_one (G : SimpleGraph V) : laplacian G *ᵥ 1 = 0 := by
  classical exact G.lapMatrix_mulVec_one_eq_zero ℝ

/-- **Section I** (`intro:psd`): `L ⪰ 0`, `L 1 = 0`, and `0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n`. -/
theorem laplacian_spectrum [Nonempty V] (G : SimpleGraph V) :
    (laplacian G).PosSemidef ∧ laplacian G *ᵥ 1 = 0 ∧ lam (laplacian G) 1 = 0 ∧
      ∀ j k, 1 ≤ j → j ≤ k → k ≤ Fintype.card V → lam (laplacian G) j ≤ lam (laplacian G) k :=
  ⟨posSemidef_laplacian G, laplacian_mulVec_one G,
    lam_one_eq_zero (posSemidef_laplacian G) (laplacian_mulVec_one G),
    fun _ _ h1 h h2 => lam_mono (isHermitian_laplacian G) h1 h h2⟩

/-- **Equation (1)**, first equality : `L = A Aᵀ` for the incidence matrix `A`, whose column
for the edge `l` from `tail l` to `head l` is the edge vector of `l`, whichever way the edges are directed. -/
theorem laplacian_eq_incidence (G : SimpleGraph V) [DecidableRel G.Adj] (tail head : G.edgeSet → V)
    (h : ∀ l : G.edgeSet, s(tail l, head l) = (l : Sym2 V)) :
    laplacian G = (Matrix.of fun i l => edgeVector (tail l) (head l) i) *
      (Matrix.of fun i l => edgeVector (tail l) (head l) i)ᵀ := by
  rw [laplacian_eq, Fiedler1973.lapMatrix_eq_mul_transpose G tail head h]
  have hU : Fiedler1973.orientedIncidence tail head =
      Matrix.of fun i l => edgeVector (tail l) (head l) i := by
    ext i l
    have hne : tail l ≠ head l := by
      have := G.not_isDiag_of_mem_edgeSet l.2
      rwa [← h l, Sym2.mk_isDiag_iff] at this
    rcases eq_or_ne i (tail l) with rfl | h1
    · simp [Fiedler1973.orientedIncidence, edgeVector, hne]
    · rcases eq_or_ne i (head l) with rfl | h2
      · simp [Fiedler1973.orientedIncidence, edgeVector, h1]
      · simp [Fiedler1973.orientedIncidence, edgeVector, h1, h2]
  rw [hU]

/-- **Equation (1)** (`eq:1`): `L = A Aᵀ = ∑ₗ aₗ aₗᵀ`, where the columns of the incidence matrix `A` are the edge
vectors `aₗ`, for any choice of the two directions of each edge `l`. The diagonal entries of `L` are the degrees,
and the others are `-1` for an edge and `0` otherwise. -/
theorem equation1 (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ tail head : G.edgeSet → V, (∀ l, s(tail l, head l) = (l : Sym2 V)) →
      ∀ A : Matrix V G.edgeSet ℝ, (∀ i l, A i l = edgeVector (tail l) (head l) i) →
        laplacian G = A * Aᵀ) ∧
      laplacian G = ∑ l ∈ G.edgeFinset, edgeMatrix l ∧ (∀ i, laplacian G i i = G.degree i) ∧
      ∀ i j, i ≠ j → laplacian G i j = if G.Adj i j then -1 else 0 := by
  refine ⟨fun tail head h A hA => ?_, ?_⟩
  · rw [show A = Matrix.of fun i l => edgeVector (tail l) (head l) i from Matrix.ext hA]
    exact laplacian_eq_incidence G tail head h
  refine ⟨?_, fun i => ?_, fun i j h => ?_⟩
  · have h (l : G.edgeSet) : s((Quot.out l.1).1, (Quot.out l.1).2) = (l : Sym2 V) := Quot.out_eq l.1
    rw [laplacian_eq_incidence G _ _ h, ← Finset.sum_coe_sort]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e => by simp) _ _ fun l => ?_
    simp only [Equiv.subtypeEquivRight_apply_coe]
    conv_rhs => rw [← h l, edgeMatrix_mk]
    rfl
  · rw [laplacian_eq]; exact (Fiedler1973.lapMatrix_entries G).2 i
  · rw [laplacian_eq]; exact (Fiedler1973.lapMatrix_entries G).1 i j h

/-- **Problem (13)**, the objective (`eq:13:objective`): `xᵀLx` is the sum of `(x_i - x_j)²` over the edges. -/
theorem quad_laplacian (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ laplacian G *ᵥ x = ∑ l ∈ G.edgeFinset, stretch x l := by
  rw [(equation1 G).2.1, sum_mulVec, dotProduct_sum]
  exact sum_congr rfl fun l _ => quad_edgeMatrix l x

/-! ### Adding edges -/

omit [Fintype V] [DecidableEq V] in
theorem isCandidateSet_mono {G : SimpleGraph V} {C E : Finset (Sym2 V)} (hC : IsCandidateSet G C)
    (h : E ⊆ C) : IsCandidateSet G E := fun l hl => hC l (h hl)

/-- The Laplacian matrix of the graph with the edges of `E` added. -/
theorem laplacian_addEdges {G : SimpleGraph V} {E : Finset (Sym2 V)} (hE : IsCandidateSet G E) :
    laplacian (addEdges G E) = laplacian G + ∑ l ∈ E, edgeMatrix l := by
  classical
  have hdisj : Disjoint G.edgeFinset E := by
    rw [Finset.disjoint_left]
    exact fun l h1 h2 => (hE l h2).2 (mem_edgeFinset.1 h1)
  have hedge : (addEdges G E).edgeFinset = G.edgeFinset ∪ E := by
    ext l
    rw [mem_union, mem_edgeFinset, mem_edgeFinset]
    change l ∈ (G ⊔ fromEdgeSet (E : Set (Sym2 V))).edgeSet ↔ _
    rw [edgeSet_sup, edgeSet_fromEdgeSet]
    exact or_congr_right ⟨fun h => h.1, fun h => ⟨h, (hE l h).1⟩⟩
  rw [(equation1 (addEdges G E)).2.1, (equation1 G).2.1, hedge, sum_union hdisj]

theorem laplacian_addEdges_singleton {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    laplacian (addEdges G {s(i, j)}) = laplacian G + edgeMatrix s(i, j) := by
  rw [laplacian_addEdges fun l hl => ?_, sum_singleton]
  rw [mem_singleton.1 hl]
  exact ⟨by simpa using hij, by simpa using hadj⟩

omit [Fintype V] in
/-- The pairs of `E` that are new edges for `G` give the same graph as `E`. -/
theorem exists_isCandidateSet_addEdges (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    ∃ E' ⊆ E, IsCandidateSet G E' ∧ addEdges G E' = addEdges G E := by
  classical
  refine ⟨E.filter fun l => ¬ l.IsDiag ∧ l ∉ G.edgeSet, filter_subset _ _,
    fun l hl => (mem_filter.1 hl).2, ?_⟩
  ext i j
  simp only [addEdges, sup_adj, fromEdgeSet_adj, coe_filter, Set.mem_ofPred_eq, mem_edgeSet,
    Sym2.mk_isDiag_iff]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem le_addEdges (G : SimpleGraph V) (E : Finset (Sym2 V)) : G ≤ addEdges G E := le_sup_left

omit [Fintype V] [DecidableEq V] in
theorem addEdges_mono (G : SimpleGraph V) {E E' : Finset (Sym2 V)} (h : E ⊆ E') :
    addEdges G E ≤ addEdges G E' :=
  sup_le_sup_left (fromEdgeSet_mono (by exact_mod_cast h)) _

omit [Fintype V] in
theorem addEdges_addEdges (G : SimpleGraph V) (E E' : Finset (Sym2 V)) :
    addEdges (addEdges G E) E' = addEdges G (E ∪ E') := by
  rw [addEdges, addEdges, addEdges, sup_assoc, coe_union, ← fromEdgeSet_union]

omit [Fintype V] in
theorem addEdges_insert (G : SimpleGraph V) (E : Finset (Sym2 V)) (e : Sym2 V) :
    addEdges (addEdges G E) {e} = addEdges G (insert e E) := by
  ext i j
  simp only [addEdges, sup_adj, fromEdgeSet_adj, coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- `λ₂` of a graph is that of the formalization of Fiedler (1973). -/
theorem algebraicConnectivity_eq_fiedler [Nontrivial V] (G : SimpleGraph V) :
    algebraicConnectivity G = Fiedler1973.algebraicConnectivity G := by
  classical
  rw [Fiedler1973.algebraicConnectivity_eq, algebraicConnectivity,
    lam_two_eq_secondSmallestEigenvalue (isHermitian_laplacian G)]
  congr!

theorem algebraicConnectivity_nonneg (G : SimpleGraph V) : 0 ≤ algebraicConnectivity G :=
  lam_two_nonneg (posSemidef_laplacian G)

end Ghosh2006
