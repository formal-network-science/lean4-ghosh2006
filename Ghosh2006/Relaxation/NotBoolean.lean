module

public import Ghosh2006.Relaxation.Relaxation
public import Ghosh2006.Spectrum.Explicit

/-! # Section II: a relaxation whose solutions are not Boolean

Three nodes without edges, all three pairs as candidates, and `k = 1`. One edge leaves the graph not connected,
with `λ₂ = 0`, while the weight `1/3` on each pair gives `λ₂ = 1`. -/

@[expose] public section

open Matrix Finset

namespace Ghosh2006

/-- The three pairs of three nodes. -/
def trianglePairs : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2), s(1, 2)}

theorem sum_trianglePairs (f : Sym2 (Fin 3) → ℝ) :
    ∑ l ∈ trianglePairs, f l = f s(0, 1) + f s(0, 2) + f s(1, 2) := by
  rw [trianglePairs, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

/-- With the weight `1/3` on each pair, `λ₂ ≥ 1`. -/
theorem one_le_lam_two_third :
    1 ≤ lam (weightedLaplacian (⊥ : SimpleGraph (Fin 3)) trianglePairs fun _ => 1 / 3) 2 := by
  obtain ⟨⟨y, ⟨hy, hy1⟩, h⟩, -⟩ := lam_two_weightedLaplacian_isLeast (⊥ : SimpleGraph (Fin 3))
    (C := trianglePairs) (x := fun _ => 1 / 3) fun _ => by norm_num
  rw [← h]
  simp only [quad_weightedLaplacian, laplacian_bot, zero_mulVec, dotProduct_zero, zero_add, ← mul_sum]
  rw [sum_coe_sort trianglePairs (stretch y), sum_trianglePairs]
  simp only [stretch_mk]
  simp only [dotProduct, Fin.sum_univ_three, Pi.one_apply, mul_one] at hy hy1
  nlinarith [congrArg (· ^ 2) hy1]

/-- With one edge on three nodes, `λ₂ ≤ 0`. -/
theorem lam_two_boolean_nonpos {x : trianglePairs → ℝ} (hx : x ∈ booleanFeasible trianglePairs 1) :
    lam (weightedLaplacian (⊥ : SimpleGraph (Fin 3)) trianglePairs x) 2 ≤ 0 := by
  obtain ⟨E, ⟨hE, hcard⟩, rfl⟩ :=
    (bijOn_indicatorVector trianglePairs 1).surjOn (by exact_mod_cast hx)
  obtain ⟨e, rfl⟩ := card_eq_one.1 hcard
  have hx0 : ∀ l : trianglePairs, 0 ≤ indicatorVector trianglePairs {e} l := fun l => by
    rcases indicatorVector_mem trianglePairs {e} l with h | h <;> simp [h]
  have key (y : Fin 3 → ℝ) (hy1 : y ⬝ᵥ 1 = 0) (hy : 0 < y ⬝ᵥ y) (he : stretch y e = 0) :
      lam (weightedLaplacian (⊥ : SimpleGraph (Fin 3)) trianglePairs
        (indicatorVector trianglePairs {e})) 2 ≤ 0 := by
    have h := lam_two_mul_le (posSemidef_weightedLaplacian ⊥ hx0) (weightedLaplacian_mulVec_one ⊥ _) hy1
    rw [quad_weightedLaplacian, laplacian_bot, zero_mulVec, dotProduct_zero, zero_add] at h
    have h2 := sum_indicatorVector_smul hE (stretch y)
    simp only [smul_eq_mul, sum_singleton] at h2
    rw [h2, he] at h
    exact nonpos_of_mul_nonpos_left h hy
  have he : e ∈ trianglePairs := hE (mem_singleton_self e)
  simp only [trianglePairs, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact key ![1, 1, -2] (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three]) (by simp [stretch_mk])
  · exact key ![1, -2, 1] (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three]) (by simp [stretch_mk])
  · exact key ![-2, 1, 1] (by norm_num [dotProduct, Fin.sum_univ_three])
      (by norm_num [dotProduct, Fin.sum_univ_three]) (by simp [stretch_mk])

/-- **Section II** (`II:not-boolean`): in general the solutions of (5) are not Boolean. -/
theorem exists_no_boolean_solution :
    ∃ (G : SimpleGraph (Fin 3)) (C : Finset (Sym2 (Fin 3))), IsCandidateSet G C ∧ 1 ≤ C.card ∧
      ∀ x ∈ relaxedFeasible C 1,
        IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (relaxedFeasible C 1) x →
          x ∉ booleanFeasible C 1 := by
  refine ⟨⊥, trianglePairs, fun l hl => ⟨?_, by simp⟩, by decide, fun x _ hmax hx => ?_⟩
  · revert l; decide
  · have hthird : (fun _ => 1 / 3 : trianglePairs → ℝ) ∈ relaxedFeasible trianglePairs 1 := by
      refine ⟨?_, fun _ => by norm_num⟩
      have : trianglePairs.card = 3 := by decide
      simp [this]
    have h1 := (one_le_lam_two_third.trans (hmax hthird)).trans (lam_two_boolean_nonpos hx)
    norm_num at h1

end Ghosh2006
