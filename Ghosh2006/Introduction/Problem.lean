module

public import Ghosh2006.Introduction.Connectivity

/-! # Section I.A: the problem of adding edges -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Section I.A** (`eq:2:le`): if the constraint `|E| = k` of problem (2) is replaced by `|E| ≤ k`, there is
an optimal solution with `|E| = k`: `λ₂` is monotone in the edge set, so more edges can be added to an optimal
solution. -/
theorem exists_optimal_card_eq (G : SimpleGraph V) {C : Finset (Sym2 V)} {k : ℕ} (hk : k ≤ C.card) :
    ∃ E ⊆ C, E.card = k ∧ ∀ E' ⊆ C, E'.card ≤ k →
      algebraicConnectivity (addEdges G E') ≤ algebraicConnectivity (addEdges G E) := by
  obtain ⟨E₀, h₀, hmax⟩ := exists_max_image ({E ∈ C.powerset | E.card ≤ k})
    (fun E => algebraicConnectivity (addEdges G E)) ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at h₀ hmax
  obtain ⟨E, hE₀, hEC, hcard⟩ := exists_subsuperset_card_eq h₀.1 h₀.2 hk
  exact ⟨E, hEC, hcard, fun E' hE' hk' =>
    (hmax E' ⟨hE', hk'⟩).trans (algebraicConnectivity_mono (addEdges_mono G hE₀))⟩

omit [Fintype V] in
theorem indicatorVector_injOn (C : Finset (Sym2 V)) : Set.InjOn (indicatorVector C) {E | E ⊆ C} := by
  intro E hE E' hE' h
  ext l
  have key (hl : l ∈ C) : l ∈ E ↔ l ∈ E' := by
    have := congrFun h ⟨l, hl⟩
    simp only [indicatorVector] at this
    by_cases h1 : l ∈ E <;> by_cases h2 : l ∈ E' <;> simp_all
  exact ⟨fun hl => (key (hE hl)).1 hl, fun hl => (key (hE' hl)).2 hl⟩

omit [Fintype V] in
theorem sum_indicatorVector_smul {α : Type*} [AddCommMonoid α] [Module ℝ α] {C E : Finset (Sym2 V)}
    (h : E ⊆ C) (f : Sym2 V → α) : ∑ l : C, indicatorVector C E l • f l = ∑ l ∈ E, f l := by
  simp only [indicatorVector]
  rw [sum_coe_sort C (fun l => (if l ∈ E then (1 : ℝ) else 0) • f l)]
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_mem, inter_eq_right.2 h]

omit [Fintype V] in
theorem sum_indicatorVector {C E : Finset (Sym2 V)} (h : E ⊆ C) :
    ∑ l, indicatorVector C E l = E.card := by
  simpa using sum_indicatorVector_smul h (fun _ => (1 : ℝ))

omit [Fintype V] in
theorem indicatorVector_mem (C E : Finset (Sym2 V)) (l : C) :
    indicatorVector C E l = 0 ∨ indicatorVector C E l = 1 := by
  by_cases h : (l : Sym2 V) ∈ E <;> simp [indicatorVector, h]

/-- The Laplacian matrix of the graph with the candidate edges of `E` added is `L(x)` for the Boolean vector
`x` of `E`. -/
theorem laplacian_addEdges_eq {G : SimpleGraph V} {C E : Finset (Sym2 V)} (hC : IsCandidateSet G C)
    (h : E ⊆ C) : laplacian (addEdges G E) = weightedLaplacian G C (indicatorVector C E) := by
  rw [laplacian_addEdges (isCandidateSet_mono hC h), weightedLaplacian, sum_indicatorVector_smul h]

omit [Fintype V] in
/-- The sets of `k` candidate edges correspond to the feasible Boolean vectors. -/
theorem bijOn_indicatorVector (C : Finset (Sym2 V)) (k : ℕ) :
    Set.BijOn (indicatorVector C) {E | E ⊆ C ∧ E.card = k} (booleanFeasible C k) := by
  refine ⟨fun E hE => ⟨?_, indicatorVector_mem C E⟩,
    (indicatorVector_injOn C).mono fun E hE => hE.1, fun x hx => ?_⟩
  · rw [sum_indicatorVector hE.1, hE.2]
  · let E : Finset (Sym2 V) := ({l : C | x l = 1} : Finset C).map (Function.Embedding.subtype _)
    have hEC : E ⊆ C := fun l hl => by
      simp only [E, mem_map, Function.Embedding.subtype_apply] at hl
      obtain ⟨a, -, rfl⟩ := hl
      exact a.2
    have hx' : indicatorVector C E = x := by
      funext l
      have : (l : Sym2 V) ∈ E ↔ x l = 1 := by simp [E]
      rcases hx.2 l with h | h <;> simp [indicatorVector, this, h]
    refine ⟨E, ⟨hEC, ?_⟩, hx'⟩
    have := sum_indicatorVector hEC
    rw [hx', hx.1] at this
    exact_mod_cast this.symm

/-- **Problem (3)** (`eq:3`): the sets of `k` candidate edges correspond to the feasible Boolean vectors, and
the Laplacian matrix of the graph with the edges of `E` added is `L_base + ∑ₗ xₗ aₗ aₗᵀ` for the vector `x` of
`E`. -/
theorem boolean_form {G : SimpleGraph V} {C : Finset (Sym2 V)} (hC : IsCandidateSet G C) (k : ℕ) :
    Set.BijOn (indicatorVector C) {E | E ⊆ C ∧ E.card = k} (booleanFeasible C k) ∧
      ∀ E ⊆ C, laplacian (addEdges G E) = weightedLaplacian G C (indicatorVector C E) :=
  ⟨bijOn_indicatorVector C k, fun _ hE => laplacian_addEdges_eq hC hE⟩

omit [Fintype V] in
/-- **Section I.A** (`I.A:search`): problem (3) has `C(m_c, k)` feasible points. -/
theorem ncard_booleanFeasible (C : Finset (Sym2 V)) (k : ℕ) :
    (booleanFeasible C k).ncard = C.card.choose k := by
  rw [← (bijOn_indicatorVector C k).image_eq, (bijOn_indicatorVector C k).injOn.ncard_image,
    ← card_powersetCard, ← Set.ncard_coe_finset]
  congr 1
  ext E
  simp [mem_powersetCard]

end Ghosh2006
