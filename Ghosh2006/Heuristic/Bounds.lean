module

public import Ghosh2006.Heuristic.Secular

/-! # Section III.B.2: the bounds (8), (9) and (10) on `λ₂(L + a aᵀ)` -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

/-! ### The number `ε` of the paper -/

/-- The number `ε = u₂² / (2 (1/δ + 1/4 + √(1/4 + 4/δ²)))` of the paper, for `t = u₂²`. -/
noncomputable def epsilon (δ t : ℝ) : ℝ := t / (2 * (1 / δ + 1 / 4 + √(1 / 4 + 4 / δ ^ 2)))

/-- **Equation (12)** (`eq:12`): `ε` satisfies `u₂² / ε ≥ 1 + 2 / (δ - ε)`, and `0 < ε < δ`, for
`0 < u₂² ≤ 2`. -/
theorem epsilon_spec {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (ht2 : t ≤ 2) :
    0 < epsilon δ t ∧ epsilon δ t < δ ∧ 1 + 2 / (δ - epsilon δ t) ≤ t / epsilon δ t := by
  set s := √(1 / 4 + 4 / δ ^ 2) with hs
  set x := 1 / δ with hx
  have hx0 : 0 < x := by positivity
  have hs2 : s ^ 2 = 1 / 4 + 4 * x ^ 2 := by
    rw [hs, Real.sq_sqrt (by positivity), hx]; ring
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set K := x + 1 / 4 + s with hK
  have hK0 : 0 < K := by positivity
  have hε : epsilon δ t = t / (2 * K) := rfl
  have hδx : δ * x = 1 := by rw [hx]; field_simp
  have hε1 : epsilon δ t ≤ 1 / K := by
    rw [hε, div_le_div_iff₀ (by positivity) hK0]; nlinarith
  have hKδ : 1 / K < δ := by
    rw [div_lt_iff₀ hK0, hK]; nlinarith [mul_pos hδ (by positivity : (0 : ℝ) < 1 / 4 + s)]
  refine ⟨by rw [hε]; positivity, hε1.trans_lt hKδ, ?_⟩
  have h1 : t / epsilon δ t = 2 * K := by rw [hε]; field_simp
  have h2 : 2 / (δ - epsilon δ t) ≤ 2 / (δ - 1 / K) :=
    div_le_div_of_nonneg_left zero_le_two (sub_pos.2 hKδ) (by linarith)
  refine (add_le_add_right h2 1).trans ?_
  rw [h1, ← le_sub_iff_add_le', div_le_iff₀ (sub_pos.2 hKδ)]
  -- `(2K - 1)(δ - 1/K) ≥ 2`, multiplied by `x K > 0`
  have h3 : (2 * K - 1) * (δ - 1 / K) = (2 * K - 1) * (K - x) / (x * K) := by
    rw [hx]; field_simp
  rw [h3, le_div_iff₀ (by positivity), hK]
  nlinarith [hs2, mul_nonneg hx0.le hs0]

/-- `√(1/4 + 4/δ²) ≤ 1/2 + 2/δ`, so that `ε` is at least the increase of the bound (8). -/
theorem le_epsilon {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) : t / (6 / δ + 3 / 2) ≤ epsilon δ t := by
  have h : √(1 / 4 + 4 / δ ^ 2) ≤ 1 / 2 + 2 / δ := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 / 2 + 2 / δ) ^ 2 = 1 / 4 + 4 / δ ^ 2 + 2 / δ := by ring
    rw [this]
    have : 0 < 2 / δ := by positivity
    linarith
  refine div_le_div_of_nonneg_left ht (by positivity) ?_
  have : 6 / δ = 2 * (1 / δ) + 2 * (2 / δ) := by ring
  linarith

/-- **Section III.B.2** (`III.B.2:increasing`): the bounds (8) and (9) increase with `(v_i - v_j)²`, whose values are
in `[0, 2]`. Here `δ = λ₃ - λ₂` and `c = λ_n - λ₂`. -/
theorem bounds_strictMono {δ c s t : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 2) :
    s / (6 / δ + 3 / 2) < t / (6 / δ + 3 / 2) ∧ s / (1 + (2 - s) / c) < t / (1 + (2 - t) / c) := by
  constructor
  · gcongr
  · have h1 : 0 < 1 + (2 - t) / c := by
      have : 0 ≤ (2 - t) / c := div_nonneg (by linarith) hc.le
      linarith
    have h2 : (2 - t) / c ≤ (2 - s) / c := by gcongr
    calc s / (1 + (2 - s) / c) ≤ s / (1 + (2 - t) / c) := by gcongr
      _ < t / (1 + (2 - t) / c) := by gcongr

/-! ### The bounds for a positive semidefinite matrix -/

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ} {v : V → ℝ}
  {q : Fin (Fintype.card V) → V → ℝ}

/-- `u₂² = (v_i - v_j)²`. -/
theorem IsEigenbasis.second_sq (hq : IsEigenbasis L q) (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0)
    (h : Isolated L) (hv : IsFiedlerVector L v) (i j : V) {m : Fin (Fintype.card V)} (hm : (m : ℕ) = 1) :
    (q m ⬝ᵥ edgeVector i j) ^ 2 = (v i - v j) ^ 2 := by
  have h1 := hq.eigenvector m
  rw [hm, one_add_one_eq_two] at h1
  have hqm : IsFiedlerVector L (q m) := (isFiedlerVector_iff hL.isHermitian hL1
    (h.lam_two_pos hL hL1).ne').2 ⟨by simp [hq.orthonormal], h1⟩
  rw [dotProduct_comm, edgeVector_dotProduct]
  rcases fiedlerVector_unique hL.isHermitian h hv hqm with h2 | h2
  · rw [h2]
  · rw [h2, Pi.neg_apply, Pi.neg_apply]; ring

/-- The sum of the secular equation with its term for `λ₂` apart, for a Fiedler vector `v`. -/
theorem secularSum_split (hq : IsEigenbasis L q) (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hv : IsFiedlerVector L v) (i j : V) (d : ℝ) :
    secularSum L q (edgeVector i j) d = (v i - v j) ^ 2 / (d - lam L 2) -
      ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then
        (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - d) else 0 := by
  have := nontrivial_of_unit_orthogonal hv.unit hv.orthogonal
  rw [secularSum_eq_sub L q _ d Fintype.one_lt_card, hq.second_sq hL hL1 h hv i j rfl]

/-- `u₂² + … + u_n² = 2`, with the terms for `λ₃, …, λ_n` on their own. -/
theorem sum_sq_tail (hq : IsEigenbasis L q) (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hv : IsFiedlerVector L v) {i j : V} (hij : i ≠ j) :
    ∑ m : Fin (Fintype.card V), (if 2 ≤ (m : ℕ) then (q m ⬝ᵥ edgeVector i j) ^ 2 else 0) =
      2 - (v i - v j) ^ 2 := by
  have := nontrivial_of_unit_orthogonal hv.unit hv.orthogonal
  have hn : 1 < Fintype.card V := Fintype.one_lt_card
  have h1 : (v i - v j) ^ 2 = ∑ m : Fin (Fintype.card V),
      if m = ⟨1, hn⟩ then (v i - v j) ^ 2 else 0 := by simp
  rw [← hq.sum_sq_edgeVector hij, h1, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rcases Nat.lt_trichotomy (m : ℕ) 1 with h2 | h2 | h2
  · have h3 : m ≠ ⟨1, hn⟩ := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    rw [ite_eq_right (by omega), ite_eq_right h3, hq.first_dotProduct_edgeVector hL hL1 h.1 i j (by omega)]
    simp
  · have h3 : m = ⟨1, hn⟩ := Fin.ext h2
    rw [ite_eq_right (by omega), ite_eq_left h3, hq.second_sq hL hL1 h hv i j h2, sub_self]
  · have h3 : m ≠ ⟨1, hn⟩ := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    rw [ite_eq_left (by omega), ite_eq_right h3, sub_zero]

theorem sq_sub_le_two (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hv : IsFiedlerVector L v) {i j : V} (hij : i ≠ j) : (v i - v j) ^ 2 ≤ 2 := by
  obtain ⟨q, hq⟩ := exists_isEigenbasis hL.isHermitian
  have h1 := sum_sq_tail hq hL hL1 h hv hij
  have h2 : 0 ≤ ∑ m : Fin (Fintype.card V),
      (if 2 ≤ (m : ℕ) then (q m ⬝ᵥ edgeVector i j) ^ 2 else 0) :=
    sum_nonneg fun m _ => by split_ifs <;> positivity
  linarith

/-- The step from the secular equation to a lower bound: `λ₂ + ε ≤ λ₂(L + a aᵀ)` if `0 < ε < δ = λ₃ - λ₂` and
`u₂² / ε ≥ 1 + (u₃² + … + u_n²) / (δ - ε)`, where `u₃² + … + u_n² = 2 - u₂²`. The sum of the secular equation at
`d = λ₂ + ε` is then at least `1`. -/
theorem lam_two_add_le (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hn : 3 ≤ Fintype.card V) (hv : IsFiedlerVector L v) {i j : V} (hij : i ≠ j) {ε : ℝ} (hε0 : 0 < ε)
    (hεδ : ε < lam L 3 - lam L 2)
    (hε : 1 + (2 - (v i - v j) ^ 2) / (lam L 3 - lam L 2 - ε) ≤ (v i - v j) ^ 2 / ε) :
    lam L 2 + ε ≤ lam (L + edgeMatrix s(i, j)) 2 := by
  obtain ⟨q, hq⟩ := exists_isEigenbasis hL.isHermitian
  have h0 : 0 < (v i - v j) ^ 2 := by
    refine (sq_nonneg _).lt_of_ne fun h1 => ?_
    rw [← h1, zero_div] at hε
    have : 0 < (2 - (0 : ℝ)) / (lam L 3 - lam L 2 - ε) := div_pos (by norm_num) (by linarith)
    linarith
  have hu : q ⟨1, by omega⟩ ⬝ᵥ edgeVector i j ≠ 0 := fun h1 => by
    rw [← hq.second_sq hL hL1 h hv i j (m := ⟨1, by omega⟩) rfl, h1] at h0
    simp at h0
  refine (one_le_secularSum_iff hL hL1 h hq i j hn hu (by linarith) (by linarith)).1 ?_
  rw [secularSum_split hq hL hL1 h hv, add_sub_cancel_left]
  have h2 : ∑ m : Fin (Fintype.card V), (if 2 ≤ (m : ℕ) then
      (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - (lam L 2 + ε)) else 0) ≤
      (2 - (v i - v j) ^ 2) / (lam L 3 - lam L 2 - ε) := by
    rw [← sum_sq_tail hq hL hL1 h hv hij, sum_div]
    refine sum_le_sum fun m _ => ?_
    split_ifs with hm
    · have := lam_mono hL.isHermitian (j := 3) (k := m + 1) (by omega) (by omega) (by omega)
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    · simp
  linarith

/-- **Equation (8)** for a positive semidefinite matrix `L` with `L 1 = 0` and at least three rows, with the number
`ε` of the paper (`eq:8:epsilon`): `λ₂(L + a aᵀ) ≥ λ₂ + ε`. By (12), and since `u₃² + … + u_n² ≤ 2`, the sum of the
secular equation at `λ₂ + ε` is at least `1`, so `λ₂ + ε ≤ d₂`. The case `u₂ = 0`, where `ε = 0`, is `λ₂ ≤ d₂`. -/
theorem lam_two_add_epsilon_le (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hn : 3 ≤ Fintype.card V) (hv : IsFiedlerVector L v) {i j : V} (hij : i ≠ j) :
    lam L 2 + epsilon (lam L 3 - lam L 2) ((v i - v j) ^ 2) ≤ lam (L + edgeMatrix s(i, j)) 2 := by
  rcases (sq_nonneg (v i - v j)).eq_or_lt with h0 | h0
  · rw [← h0, epsilon, zero_div, add_zero]
    exact (interlacing hL.isHermitian i j one_le_two hn).1.1
  have hδ : 0 < lam L 3 - lam L 2 := sub_pos.2 (h.2 hn)
  obtain ⟨hε0, hεδ, hε⟩ := epsilon_spec hδ h0 (sq_sub_le_two hL hL1 h hv hij)
  refine lam_two_add_le hL hL1 h hn hv hij hε0 hεδ (le_trans ?_ hε)
  have : 0 < lam L 3 - lam L 2 - epsilon (lam L 3 - lam L 2) ((v i - v j) ^ 2) := sub_pos.2 hεδ
  gcongr
  linarith

/-- The upper bound of the paper from the secular equation (`eq:9:sharper`), before the last estimate, for a
positive semidefinite matrix `L` with `L 1 = 0`:
`λ₂(L + a aᵀ) ≤ λ₂ + u₂² / (1 + ∑_{i ≥ 3} uᵢ² / (λᵢ - λ₂))`. For `d` between `λ₂` and `d₂` the sum of the secular
equation is at least `1`, that is, `d ≤ λ₂ + u₂² / (1 + ∑_{i ≥ 3} uᵢ² / (λᵢ - d))`, whose right-hand side is
decreasing in `d`.

Departure from the paper: the paper uses this relation at `d = d₂`, where it is an equality, for `d₂` strictly between
`λ₂` and `λ₃`. Since `d₂ = λ₃` can occur, it is used here for every `d < d₂`. For `u₂ = 0`, when `d₂ = λ₂`, the bound
is that of the supergradient. -/
theorem lam_two_add_edgeMatrix_le_sum (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hn3 : 3 ≤ Fintype.card V) (hq : IsEigenbasis L q) (hv : IsFiedlerVector L v) (i j : V) :
    lam (L + edgeMatrix s(i, j)) 2 ≤ lam L 2 + (v i - v j) ^ 2 /
      (1 + ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then
        (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - lam L 2) else 0) := by
  have hn : 1 < Fintype.card V := by omega
  set S := ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then
        (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - lam L 2) else 0
  have hgt (m : Fin (Fintype.card V)) (hm : 2 ≤ (m : ℕ)) : lam L 3 ≤ lam L (m + 1) :=
    lam_mono hL.isHermitian (by omega) (by omega) (by omega)
  have hS : 0 ≤ S := sum_nonneg fun m _ => by
    split_ifs with hm
    · exact div_nonneg (sq_nonneg _) (sub_nonneg.2 ((h.2 hn3).le.trans (hgt m hm)))
    · exact le_rfl
  by_cases hu : q ⟨1, hn⟩ ⬝ᵥ edgeVector i j = 0
  · have h0 : stretch v s(i, j) = 0 := by
      rw [stretch_mk, ← hq.second_sq hL hL1 h hv i j (m := ⟨1, hn⟩) rfl, hu, sq, zero_mul]
    have h1 := supergradient hL.isHermitian hL1 hv (isHermitian_edgeMatrix s(i, j)) (edgeMatrix_mulVec_one _)
      (by rw [trace_edgeMatrix_mul, h0, add_zero]; exact lam_two_nonneg hL)
    rw [trace_edgeMatrix_mul, h0, add_zero] at h1
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
  rcases le_or_gt d (lam L 2) with hd2 | hd2
  · exact hd2.trans (le_add_of_nonneg_right (by positivity))
  have hd3 : d < lam L 3 := hd.trans_le (interlacing hL.isHermitian i j one_le_two hn3).1.2
  have h1 := (one_le_secularSum_iff hL hL1 h hq i j hn3 hu hd2 hd3).2 hd.le
  rw [secularSum_split hq hL hL1 h hv] at h1
  have h2 : S ≤ ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then
        (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - d) else 0 := by
    refine sum_le_sum fun m _ => ?_
    split_ifs with hm
    · have h3 := hgt m hm
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    · exact le_rfl
  have h3 : 1 + S ≤ (v i - v j) ^ 2 / (d - lam L 2) := by linarith
  rw [le_div_iff₀ (sub_pos.2 hd2)] at h3
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  linarith

/-- **Equation (9)** for a positive semidefinite matrix `L` with `L 1 = 0`. -/
theorem lam_two_add_edgeMatrix_le (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hn : 3 ≤ Fintype.card V) (hv : IsFiedlerVector L v) {i j : V} (hij : i ≠ j) :
    lam (L + edgeMatrix s(i, j)) 2 ≤ lam L 2 + (v i - v j) ^ 2 /
      (1 + (2 - (v i - v j) ^ 2) / (lam L (Fintype.card V) - lam L 2)) := by
  obtain ⟨q, hq⟩ := exists_isEigenbasis hL.isHermitian
  refine (lam_two_add_edgeMatrix_le_sum hL hL1 h hn hq hv i j).trans (add_le_add_right ?_ _)
  have h23 := h.2 hn
  have h3n := lam_mono hL.isHermitian (j := 3) (k := Fintype.card V) (by omega) hn le_rfl
  have ht := sq_sub_le_two hL hL1 h hv hij
  have hpos : 0 ≤ (2 - (v i - v j) ^ 2) / (lam L (Fintype.card V) - lam L 2) :=
    div_nonneg (by linarith) (by linarith)
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (add_le_add_right ?_ _)
  rw [← sum_sq_tail hq hL hL1 h hv hij, sum_div]
  refine sum_le_sum fun m _ => ?_
  split_ifs with hm
  · have h1 := lam_mono hL.isHermitian (j := 3) (k := m + 1) (by omega) (by omega) (by omega)
    have h2 := lam_mono hL.isHermitian (j := m + 1) (k := Fintype.card V) (by omega) (by omega) le_rfl
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  · simp

/-! ### The bounds for graphs -/

omit [DecidableEq V] in
/-- A connected graph with two nodes that are not adjacent has at least three nodes. -/
theorem three_le_card {G : SimpleGraph V} (hG : G.Connected) {i j : V} (hij : i ≠ j)
    (hadj : ¬ G.Adj i j) : 3 ≤ Fintype.card V := by
  classical
  have : Nontrivial V := ⟨i, j, hij⟩
  obtain ⟨k, hk⟩ := hG.preconnected.exists_adj_of_nontrivial i
  have hkj : k ≠ j := fun h => hadj (h ▸ hk)
  have : ({i, j, k} : Finset V).card = 3 := card_eq_three.2 ⟨i, j, k, hij, hk.ne, hkj.symm, rfl⟩
  rw [← this]
  exact card_le_univ _

theorem Isolated.connected {G : SimpleGraph V} (h : Isolated (laplacian G)) : G.Connected := by
  have := h.nontrivial (posSemidef_laplacian G) (laplacian_mulVec_one G)
  exact (algebraicConnectivity_pos_iff G).1
    (h.lam_two_pos (posSemidef_laplacian G) (laplacian_mulVec_one G))

/-- **Equation (8)** (`eq:8`): the lower bound on `λ₂(L + a aᵀ)`, for a connected graph whose `λ₂` is
isolated and a new edge between `i` and `j`. The paper gives the proof for distinct eigenvalues, and adds that the
bound holds when eigenvalues other than `λ₂` are repeated; the proof here covers both. -/
theorem lower_bound {G : SimpleGraph V} (h : Isolated (laplacian G)) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity G + (v i - v j) ^ 2 /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ≤
      algebraicConnectivity (addEdges G {s(i, j)}) := by
  have hn := three_le_card h.connected hij hadj
  rw [algebraicConnectivity, algebraicConnectivity, laplacian_addEdges_singleton hij hadj]
  exact (add_le_add_right (le_epsilon (sub_pos.2 (h.2 hn)) (sq_nonneg _)) _).trans
    (lam_two_add_epsilon_le (posSemidef_laplacian G) (laplacian_mulVec_one G) h hn hv hij)

/-- **Equation (9)** (`eq:9`): the upper bound on `λ₂(L + a aᵀ)`, under the same hypotheses. -/
theorem upper_bound {G : SimpleGraph V} (h : Isolated (laplacian G)) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity (addEdges G {s(i, j)}) ≤ algebraicConnectivity G + (v i - v j) ^ 2 /
      (1 + (2 - (v i - v j) ^ 2) / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) := by
  rw [algebraicConnectivity, algebraicConnectivity, laplacian_addEdges_singleton hij hadj]
  exact lam_two_add_edgeMatrix_le (posSemidef_laplacian G) (laplacian_mulVec_one G) h
    (three_le_card h.connected hij hadj) hv hij

/-- **Equation (10)** (`eq:10`): the weaker upper bound `λ₂(L + a aᵀ) ≤ λ₂(L) + (v_i - v_j)²`, since `v vᵀ` is a
supergradient of `λ₂` at `L`. The paper prints `vᵀ(L + a aᵀ)v` in place of `vᵀ(a aᵀ)v` in the first line. -/
theorem weak_upper_bound (G : SimpleGraph V) {v : V → ℝ} (hv : IsFiedlerVector (laplacian G) v)
    {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity (addEdges G {s(i, j)}) ≤ algebraicConnectivity G + (v i - v j) ^ 2 := by
  have h := supergradient (isHermitian_laplacian G) (laplacian_mulVec_one G) hv
    (isHermitian_edgeMatrix s(i, j)) (edgeMatrix_mulVec_one _) (by
      rw [trace_edgeMatrix_mul]
      exact add_nonneg (lam_two_nonneg (posSemidef_laplacian G)) (stretch_nonneg v _))
  rwa [trace_edgeMatrix_mul, stretch_mk, ← laplacian_addEdges_singleton hij hadj] at h

/-- **Section III.B.2** (`III.B.2:maximizes`): if `λ₂` is isolated, the edge `e` that the heuristic chooses maximizes
both the lower bound (8) and the upper bound (9) over the remaining candidate edges. -/
theorem greedy_maximizes_bounds {G : SimpleGraph V} (h : Isolated (laplacian G)) {R : Finset (Sym2 V)}
    (hR : IsCandidateSet G R) {e : Sym2 V} (he : IsGreedyChoice G R e) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {e' : Sym2 V} (he' : e' ∈ R) :
    algebraicConnectivity G + stretch v e' /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ≤
      algebraicConnectivity G + stretch v e /
        (6 / (lam (laplacian G) 3 - lam (laplacian G) 2) + 3 / 2) ∧
    algebraicConnectivity G + stretch v e' /
        (1 + (2 - stretch v e') / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) ≤
      algebraicConnectivity G + stretch v e /
        (1 + (2 - stretch v e) / (lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2)) := by
  obtain ⟨heR, w, hw, hmax⟩ := he
  have hwv (l : Sym2 V) : stretch w l = stretch v l := by
    induction l with | _ i j =>
    rcases fiedlerVector_unique (isHermitian_laplacian G) h hv hw with rfl | rfl
    · rfl
    · simp only [stretch_mk, Pi.neg_apply]; ring
  have hle := hmax e' he'
  rw [hwv, hwv] at hle
  rcases hle.eq_or_lt with h1 | h1
  · rw [h1]; exact ⟨le_rfl, le_rfl⟩
  induction e with | _ i j =>
  have hij : i ≠ j := by simpa using (hR _ heR).1
  have hn := three_le_card h.connected hij (by simpa using (hR _ heR).2)
  have hδ : 0 < lam (laplacian G) 3 - lam (laplacian G) 2 := sub_pos.2 (h.2 hn)
  have h3 := lam_mono (isHermitian_laplacian G) (j := 3) (k := Fintype.card V) (by omega) hn le_rfl
  have h2 := bounds_strictMono hδ (c := lam (laplacian G) (Fintype.card V) - lam (laplacian G) 2) (by linarith)
    (stretch_nonneg v e') h1
    (sq_sub_le_two (posSemidef_laplacian G) (laplacian_mulVec_one G) h hv hij)
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-! ### A simpler and larger lower bound -/

/-- A lower bound that is larger than (8), from the same secular equation (`eq:8:sharper`):
`λ₂(L + a aᵀ) ≥ λ₂ + (v_i - v_j)² / (1 + 2 / (λ₃ - λ₂))`. It is not in the paper: where the paper bounds
`u₃² + … + u_n²` by `2`, this uses its value `2 - u₂²`, with `ε = u₂² δ / (δ + 2)`. -/
theorem lower_bound_sharper {G : SimpleGraph V} (h : Isolated (laplacian G)) {v : V → ℝ}
    (hv : IsFiedlerVector (laplacian G) v) {i j : V} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    algebraicConnectivity G + (v i - v j) ^ 2 /
        (1 + 2 / (lam (laplacian G) 3 - lam (laplacian G) 2)) ≤
      algebraicConnectivity (addEdges G {s(i, j)}) := by
  have hn := three_le_card h.connected hij hadj
  rcases (sq_nonneg (v i - v j)).eq_or_lt with h0 | h0
  · rw [← h0, zero_div, add_zero]
    exact algebraicConnectivity_mono (le_addEdges G _)
  have hδ : 0 < lam (laplacian G) 3 - lam (laplacian G) 2 := sub_pos.2 (h.2 hn)
  have ht := sq_sub_le_two (posSemidef_laplacian G) (laplacian_mulVec_one G) h hv hij
  rw [algebraicConnectivity, algebraicConnectivity, laplacian_addEdges_singleton hij hadj]
  set δ := lam (laplacian G) 3 - lam (laplacian G) 2
  set t := (v i - v j) ^ 2
  have hε : t / (1 + 2 / δ) = t * δ / (δ + 2) := by field_simp
  have h1 : δ - t * δ / (δ + 2) = δ * (δ + 2 - t) / (δ + 2) := by field_simp
  have h2 : 0 < δ + 2 - t := by linarith
  have h3 : t * δ / (δ + 2) < δ := by rw [← sub_pos, h1]; positivity
  rw [hε]
  refine lam_two_add_le (posSemidef_laplacian G) (laplacian_mulVec_one G) h hn hv hij (by positivity) h3 ?_
  have h4 : t / (t * δ / (δ + 2)) = 1 + 2 / δ := by field_simp
  rw [h4, h1, add_le_add_iff_left, div_le_div_iff₀ (by positivity) hδ, mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hδ hδ, mul_pos h0 (mul_pos hδ hδ)]

end Ghosh2006
