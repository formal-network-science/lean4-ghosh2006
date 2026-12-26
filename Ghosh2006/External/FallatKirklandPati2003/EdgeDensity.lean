module

public import Fiedler1973.Preliminaries
public import Mathlib.Combinatorics.SimpleGraph.Density

/-! # The minimum edge density

S. Fallat, S. Kirkland, S. Pati, *On graphs with algebraic connectivity equal to minimum edge density*, Linear
Algebra and its Applications 373 (2003), 31–50. -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace External.FallatKirklandPati2003

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge density `ρ(X) = |V| |E_X| / (|X| |V ∖ X|)` of a set `X` of vertices, where `E_X` is the set of the
edges between `X` and `V ∖ X`. -/
noncomputable def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℝ :=
  Fintype.card V * (G.interedges X Xᶜ).card / (X.card * Xᶜ.card)

/-- **Fallat, Kirkland and Pati (2003)** (`fallat2003:density`): the algebraic connectivity is at most the edge
density `ρ(X)` of every nonempty set `X ≠ V` of vertices, and so at most the least of them. Proved by the
argument of B. Mohar, *Laplace eigenvalues of graphs: a survey*, Discrete Mathematics 109 (1992), Proposition
2.1: the vector with the entries `1 / |X|` on `X` and `-1 / |V ∖ X|` off `X`. -/
theorem algebraicConnectivity_le_edgeDensity [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Finset V} (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) :
    Fiedler1973.algebraicConnectivity G ≤ edgeDensity G X := by
  have ha : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hb : (0 : ℝ) < Xᶜ.card := by exact_mod_cast hX'.card_pos
  have hn : (Fintype.card V : ℝ) = X.card + Xᶜ.card := by exact_mod_cast (card_add_card_compl X).symm
  set a : ℝ := (X.card : ℝ)⁻¹
  set b : ℝ := (Xᶜ.card : ℝ)⁻¹
  let y : V → ℝ := fun i => if i ∈ X then a else -b
  have hsplit (f : V → ℝ) : ∑ i, f i = ∑ i ∈ X, f i + ∑ i ∈ Xᶜ, f i := (sum_add_sum_compl X f).symm
  have hyX : ∀ i ∈ X, y i = a := fun i hi => ite_eq_left hi
  have hyc : ∀ i ∈ Xᶜ, y i = -b := fun i hi => ite_eq_right (mem_compl.1 hi)
  have hy1 : y ⬝ᵥ 1 = 0 := by
    simp only [dotProduct, Pi.one_apply, mul_one]
    rw [hsplit, sum_congr rfl hyX, sum_congr (s₁ := Xᶜ) rfl hyc]
    simp only [sum_const, nsmul_eq_mul, a, b]
    field_simp
    ring
  have hyy : y ⬝ᵥ y = a + b := by
    simp only [dotProduct]
    rw [hsplit, sum_congr rfl (g := fun _ => a * a) (fun i hi => by rw [hyX i hi]),
      sum_congr (s₁ := Xᶜ) rfl (g := fun _ => b * b) (fun i hi => by rw [hyc i hi, neg_mul_neg])]
    simp only [sum_const, nsmul_eq_mul, a, b]
    field_simp
  have hcard : (∑ i, ∑ j, if i ∈ X ∧ j ∉ X ∧ G.Adj i j then (1 : ℝ) else 0) =
      (G.interedges X Xᶜ).card := by
    rw [← Finset.sum_product', ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext ⟨i, j⟩
    simp [SimpleGraph.interedges, Rel.mem_interedges_iff]
  have hquad : y ⬝ᵥ G.lapMatrix ℝ *ᵥ y = (G.interedges X Xᶜ).card * (a + b) ^ 2 := by
    have h (i j : V) : (if G.Adj i j then (y i - y j) ^ 2 else 0) =
        (if i ∈ X ∧ j ∉ X ∧ G.Adj i j then (1 : ℝ) else 0) * (a + b) ^ 2 +
        (if j ∈ X ∧ i ∉ X ∧ G.Adj j i then (1 : ℝ) else 0) * (a + b) ^ 2 := by
      have hji : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
      by_cases hij : G.Adj i j <;> by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;>
        simp [hji, hij, hi, hj, y]
      ring
    rw [Fiedler1973.dotProduct_lapMatrix_mulVec]
    simp only [h, sum_add_distrib, ← sum_mul]
    rw [hcard, sum_comm, hcard]
    ring
  have hab : 0 < a + b := by positivity
  have hle := Fiedler1973.algebraicConnectivity_mul_le G hy1
  rw [hyy, hquad, sq, ← mul_assoc] at hle
  refine (le_of_mul_le_mul_right hle hab).trans_eq ?_
  rw [edgeDensity, hn]
  simp only [a, b]
  field_simp
  ring

end External.FallatKirklandPati2003
