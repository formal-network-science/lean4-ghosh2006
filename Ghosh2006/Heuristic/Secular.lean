module

public import Ghosh2006.External.BunchNielsenSorensen1978.Interlacing
public import Ghosh2006.External.Golub1973.SecularEquation
public import Ghosh2006.Heuristic.Derivative
public import Mathlib.Topology.Order.IntermediateValue

/-! # Section III.B.2: interlacing, and the secular equation (11)

`L = Q Λ Qᵀ` is the eigenvalue decomposition of a positive semidefinite matrix with `L 1 = 0`, `a` an edge vector,
and `u = Qᵀa`. -/

@[expose] public section

open Matrix Finset

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] {L : Matrix V V ℝ}
  {q : Fin (Fintype.card V) → V → ℝ}

/-! ### Interlacing -/

omit [Fintype V] [DecidableEq V] in
theorem isHermitian_add_vecMulVec (hL : L.IsHermitian) (a : V → ℝ) : (L + vecMulVec a a).IsHermitian := by
  simpa using External.BunchNielsenSorensen1978.isHermitian_update hL 1 a

theorem lam_le_lam_add_vecMulVec (hL : L.IsHermitian) (a : V → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ Fintype.card V) : lam L m ≤ lam (L + vecMulVec a a) m := by
  have hC := External.BunchNielsenSorensen1978.isHermitian_update hL 1 a
  have h := (External.BunchNielsenSorensen1978.interlacing (z := a) hL zero_le_one).1
    ⟨Fintype.card V - m, by omega⟩
  rwa [← lam_eq hL hm hmn, ← lam_eq hC hm hmn, one_smul] at h

theorem lam_add_vecMulVec_le (hL : L.IsHermitian) (a : V → ℝ) {m : ℕ} (hm : 1 ≤ m)
    (hmn : m < Fintype.card V) : lam (L + vecMulVec a a) m ≤ lam L (m + 1) := by
  have hC := External.BunchNielsenSorensen1978.isHermitian_update hL 1 a
  have h := (External.BunchNielsenSorensen1978.interlacing (z := a) hL zero_le_one).2
    ⟨Fintype.card V - (m + 1), by omega⟩ ⟨Fintype.card V - m, by omega⟩ (by simp only; omega)
  rwa [← lam_eq hL (by omega) (by omega), ← lam_eq hC hm hmn.le, one_smul] at h

theorem posSemidef_add_edgeMatrix (hL : L.PosSemidef) (e : Sym2 V) : (L + edgeMatrix e).PosSemidef :=
  hL.add (posSemidef_edgeMatrix e)

theorem add_edgeMatrix_mulVec_one (hL1 : L *ᵥ 1 = 0) (e : Sym2 V) : (L + edgeMatrix e) *ᵥ 1 = 0 := by
  rw [add_mulVec, hL1, edgeMatrix_mulVec_one, add_zero]

/-! ### The vector `u = Qᵀa` -/

/-- `u₁ = 0`: the first eigenvector is a multiple of `1`. -/
theorem IsEigenbasis.first_dotProduct_edgeVector (hq : IsEigenbasis L q) (hL : L.PosSemidef)
    (hL1 : L *ᵥ 1 = 0) (h12 : lam L 1 < lam L 2) (i j : V) {m : Fin (Fintype.card V)}
    (hm : (m : ℕ) = 0) : q m ⬝ᵥ edgeVector i j = 0 := by
  have : Nonempty V := ⟨i⟩
  have h1 (k : Fin (Fintype.card V)) (hk : k ≠ m) : q k ⬝ᵥ (1 : V → ℝ) = 0 := by
    have h := hq.dotProduct_mulVec_basis hL.isHermitian k 1
    rw [hL1, dotProduct_zero] at h
    have hk0 : (k : ℕ) ≠ 0 := fun h0 => hk (Fin.ext (h0.trans hm.symm))
    have h2 := lam_mono hL.isHermitian (j := 2) (k := k + 1) (by omega) (by omega) (by omega)
    rw [lam_one_eq_zero hL hL1] at h12
    exact (mul_eq_zero.1 h.symm).resolve_left (h12.trans_le h2).ne'
  have hsum (x : V → ℝ) : x ⬝ᵥ 1 = (q m ⬝ᵥ x) * (q m ⬝ᵥ 1) := by
    rw [hq.expansion]
    exact sum_eq_single m (fun k _ hk => by rw [h1 k hk, mul_zero]) (by simp)
  have h3 := hsum (edgeVector i j)
  rw [edgeVector_one] at h3
  refine (mul_eq_zero.1 h3.symm).resolve_right fun h4 => ?_
  have h5 := hsum 1
  rw [h4, mul_zero] at h5
  simp [dotProduct] at h5

/-- `‖u‖² = 2`: the sum of the squares of `u₂, …, u_n`, where the paper prints `‖u‖ = 2`. -/
theorem IsEigenbasis.sum_sq_edgeVector (hq : IsEigenbasis L q) {i j : V} (hij : i ≠ j) :
    ∑ m, (q m ⬝ᵥ edgeVector i j) ^ 2 = 2 := by
  rw [← edgeVector_self hij, hq.expansion]
  exact sum_congr rfl fun m _ => sq _

/-- The sum of the secular equation over all `i`, since `u₁ = 0`. -/
theorem secularSum_eq (hq : IsEigenbasis L q) (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0)
    (h12 : lam L 1 < lam L 2) (i j : V) (d : ℝ) :
    secularSum L q (edgeVector i j) d =
      ∑ m : Fin (Fintype.card V), (q m ⬝ᵥ edgeVector i j) ^ 2 / (d - lam L (m + 1)) := by
  refine sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rfl
  · rw [hq.first_dotProduct_edgeVector hL hL1 h12 i j (by omega)]
    simp

/-! ### The characteristic polynomial of `L + a aᵀ` -/

/-- The characteristic polynomial of `L + a aᵀ` at `d` is that of `L` times `1 - ∑ᵢ uᵢ² / (d - λᵢ)`. The paper
cites Golub (1973) and Bunch, Nielsen and Sorensen (1978). -/
theorem prod_sub_lam_add_vecMulVec (hq : IsEigenbasis L q) (hL : L.IsHermitian) (a : V → ℝ) {d : ℝ}
    (hd : ∀ m : Fin (Fintype.card V), d ≠ lam L (m + 1)) :
    ∏ m : Fin (Fintype.card V), (d - lam (L + vecMulVec a a) (m + 1)) =
      (∏ m : Fin (Fintype.card V), (d - lam L (m + 1))) *
        (1 - ∑ m : Fin (Fintype.card V), (q m ⬝ᵥ a) ^ 2 / (d - lam L (m + 1))) := by
  let Q : Matrix (Fin (Fintype.card V)) V ℝ := Matrix.of q
  have h1 : Q * Qᵀ = 1 := by
    ext i j
    exact (hq.orthonormal i j).trans (Matrix.one_apply ..).symm
  have h2 : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFin V).symm).1 h1
  have hconj : Q * (L + vecMulVec a a - d • 1) * Qᵀ =
      diagonal (fun m : Fin (Fintype.card V) => lam L (m + 1)) +
        (1 : ℝ) • vecMulVec (fun m => q m ⬝ᵥ a) (fun m => q m ⬝ᵥ a) - d • 1 := by
    ext i j
    have h3 : (Q * (L + vecMulVec a a - d • 1) * Qᵀ :
        Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ) i j =
          q i ⬝ᵥ (L + vecMulVec a a - d • (1 : Matrix V V ℝ)) *ᵥ q j := by
      rw [Matrix.mul_assoc]
      rfl
    rw [h3, sub_mulVec, add_mulVec, hq.eigenvector, vecMulVec_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, op_smul_eq_smul, dotProduct_smul,
      hq.orthonormal, dotProduct_comm a (q j)]
    rcases eq_or_ne i j with rfl | hij
    · simp [vecMulVec_apply]
    · simp [vecMulVec_apply, hij, mul_comm]
  have h3 := External.Golub1973.det_diagonal_add (fun m : Fin (Fintype.card V) => lam L (m + 1))
    (fun m => q m ⬝ᵥ a) 1 fun m => (hd m).symm
  rw [← hconj, det_conj_of_mul_eq_one h1 h2] at h3
  rw [← det_smul_one_sub (isHermitian_add_vecMulVec hL a), ← neg_sub, det_neg, h3]
  have h4 : ∏ m : Fin (Fintype.card V), (lam L (m + 1) - d) =
      (-1) ^ Fintype.card V * ∏ m : Fin (Fintype.card V), (d - lam L (m + 1)) := by
    have h (m : Fin (Fintype.card V)) : lam L (m + 1) - d = -1 * (d - lam L (m + 1)) := by ring
    simp only [h, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h5 : ∑ m : Fin (Fintype.card V), (q m ⬝ᵥ a) ^ 2 / (lam L (m + 1) - d) =
      -∑ m : Fin (Fintype.card V), (q m ⬝ᵥ a) ^ 2 / (d - lam L (m + 1)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun m _ => by rw [← neg_sub d, div_neg]
  rw [h4, h5, one_mul, ← sub_eq_add_neg, ← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-- The same for an edge, with the sum of the secular equation (11). -/
theorem prod_sub_lam_add_edgeMatrix (hq : IsEigenbasis L q) (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0)
    (h12 : lam L 1 < lam L 2) (i j : V) {d : ℝ} (hd : ∀ m : Fin (Fintype.card V), d ≠ lam L (m + 1)) :
    ∏ m : Fin (Fintype.card V), (d - lam (L + edgeMatrix s(i, j)) (m + 1)) =
      (∏ m : Fin (Fintype.card V), (d - lam L (m + 1))) * (1 - secularSum L q (edgeVector i j) d) := by
  rw [edgeMatrix_mk, prod_sub_lam_add_vecMulVec hq hL.isHermitian _ hd, secularSum_eq hq hL hL1 h12]

/-- If `λ_{a + 1}` is a simple eigenvalue of `L`, and the entry `a` of `u` is not `0`, then `λ_{a + 1}` is not an
eigenvalue of `L + a aᵀ`. -/
theorem lam_add_edgeMatrix_ne (hL : L.IsHermitian) (hq : IsEigenbasis L q) (i j : V)
    {a : Fin (Fintype.card V)} (hsimple : ∀ k, k ≠ a → lam L (k + 1) ≠ lam L (a + 1))
    (hu : q a ⬝ᵥ edgeVector i j ≠ 0) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ Fintype.card V) :
    lam (L + edgeMatrix s(i, j)) m ≠ lam L (a + 1) := by
  have hC : (L + edgeMatrix s(i, j)).IsHermitian := hL.add (isHermitian_edgeMatrix _)
  intro h
  obtain ⟨p, hp⟩ := exists_isEigenbasis hC
  have hp1 := hp.eigenvector ⟨m - 1, by omega⟩
  have hq0 (r : Fin (Fintype.card V) → V → ℝ) (hr : ∀ i j, r i ⬝ᵥ r j = if i = j then 1 else 0)
      (k : Fin (Fintype.card V)) : r k ≠ 0 := fun h0 => by simpa [h0] using hr k k
  simp only [show m - 1 + 1 = m by omega] at hp1
  rw [h] at hp1
  have key := External.BunchNielsenSorensen1978.update_mulVec_ne (ρ := 1) (z := edgeVector i j)
    hL one_ne_zero (hq0 q hq.orthonormal a) (hq.eigenvector a) (fun w hw hLw => ?_)
    (hq0 p hp.orthonormal ⟨m - 1, by omega⟩)
  · rw [one_smul, ← edgeMatrix_mk] at key
    exact key hp1
  · -- an eigenvector `w` for the simple eigenvalue `λ_{a + 1}` is a multiple of `q a`
    have hw0 (k : Fin (Fintype.card V)) (hk : k ≠ a) : q k ⬝ᵥ w = 0 := by
      have h1 := hq.dotProduct_mulVec_basis hL k w
      rw [hLw, dotProduct_smul, smul_eq_mul] at h1
      by_contra h2
      exact hsimple k hk (mul_right_cancel₀ h2 h1).symm
    have hww : w ⬝ᵥ w = (q a ⬝ᵥ w) * (q a ⬝ᵥ w) := (hq.expansion w w).trans
      (sum_eq_single a (fun k _ hk => by rw [hw0 k hk, mul_zero]) (by simp))
    have hzw : edgeVector i j ⬝ᵥ w = (q a ⬝ᵥ edgeVector i j) * (q a ⬝ᵥ w) := by
      rw [hq.expansion]
      exact sum_eq_single a (fun k _ hk => by rw [hw0 k hk, mul_zero]) (by simp)
    rw [hzw]
    refine mul_ne_zero hu fun h5 => hw ?_
    rw [h5, mul_zero] at hww
    exact dotProduct_self_eq_zero.1 hww

/-- If the eigenvalues of `L` are distinct and `u₂, …, u_n` are not `0`, then none of the eigenvalues
`d₂, …, d_n` of `L + a aᵀ` is an eigenvalue of `L`. -/
theorem lam_add_edgeMatrix_ne_of_distinct (hL : L.IsHermitian) (hq : IsEigenbasis L q) (i j : V)
    (hdist : ∀ a, 1 ≤ a → a < Fintype.card V → lam L a < lam L (a + 1))
    (hu : ∀ a : Fin (Fintype.card V), 0 < (a : ℕ) → q a ⬝ᵥ edgeVector i j ≠ 0) {m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ Fintype.card V) (a : Fin (Fintype.card V)) :
    lam (L + edgeMatrix s(i, j)) m ≠ lam L (a + 1) := by
  have hmono (b c : ℕ) (hb : 1 ≤ b) (hbc : b < c) (hc : c ≤ Fintype.card V) : lam L b < lam L c := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hbc
    exact (lam_mono hL hb (by omega) (by omega)).trans_lt (hdist (b + c) (by omega) (by omega))
  rcases Nat.eq_zero_or_pos (a : ℕ) with ha | ha
  · have h1 : lam L m ≤ lam (L + edgeMatrix s(i, j)) m := by
      rw [edgeMatrix_mk]; exact lam_le_lam_add_vecMulVec hL _ (by omega) hmn
    rw [ha]
    exact ((hmono 1 m le_rfl (by omega) hmn).trans_le h1).ne'
  · refine lam_add_edgeMatrix_ne hL hq i j (fun k hk => ?_) (hu a ha) (by omega) hmn
    rcases Nat.lt_or_gt_of_ne (fun h => hk (Fin.ext h)) with h | h
    · exact (hmono (k + 1) (a + 1) (by omega) (by omega) (by omega)).ne
    · exact (hmono (a + 1) (k + 1) (by omega) (by omega) (by omega)).ne'

/-- **Section III.B.2** (`III.B.2:interlacing`): `λ_i ≤ d_i ≤ λ_{i+1}` for the eigenvalues `λ_i` of `L` and `d_i`
of `L + a aᵀ`, and both inequalities are strict, for `i ≥ 2`, if the eigenvalues of `L = Q Λ Qᵀ` are distinct
and the entries `u₂, …, u_n` of `u = Qᵀa` are not `0`. -/
theorem interlacing (hL : L.IsHermitian) (i j : V) {m : ℕ}
    (hm : 1 ≤ m) (hmn : m < Fintype.card V) :
    (lam L m ≤ lam (L + edgeMatrix s(i, j)) m ∧ lam (L + edgeMatrix s(i, j)) m ≤ lam L (m + 1)) ∧
    ∀ q, IsEigenbasis L q → (∀ a, 1 ≤ a → a < Fintype.card V → lam L a < lam L (a + 1)) →
      (∀ a : Fin (Fintype.card V), 0 < (a : ℕ) → q a ⬝ᵥ edgeVector i j ≠ 0) → 2 ≤ m →
        lam L m < lam (L + edgeMatrix s(i, j)) m ∧
          lam (L + edgeMatrix s(i, j)) m < lam L (m + 1) := by
  have h : lam L m ≤ lam (L + edgeMatrix s(i, j)) m ∧ lam (L + edgeMatrix s(i, j)) m ≤ lam L (m + 1) := by
    rw [edgeMatrix_mk]
    exact ⟨lam_le_lam_add_vecMulVec hL _ hm hmn.le, lam_add_vecMulVec_le hL _ hm hmn⟩
  refine ⟨h, fun q hq hdist hu h2 => ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩⟩
  · have := lam_add_edgeMatrix_ne_of_distinct hL hq i j hdist hu h2 hmn.le ⟨m - 1, by omega⟩
    simp only [show m - 1 + 1 = m by omega] at this
    exact this.symm
  · exact lam_add_edgeMatrix_ne_of_distinct hL hq i j hdist hu h2 hmn.le ⟨m, hmn⟩

/-- **Equation (11)** (`eq:11`): a number that is not an eigenvalue of `L = Q Λ Qᵀ` is an eigenvalue of
`L + a aᵀ` exactly when it is a root of the secular equation `∑_{i ≥ 2} u_i² / (d - λ_i) = 1`, where `u = Qᵀa`. If the
eigenvalues of `L` are distinct and `u₂, …, u_n` are not `0`, the roots are the eigenvalues `d₂, …, d_n`. The paper
leaves out this condition, which its sources have: Golub (1973), p. 327 (`uᵢ ≠ 0`), and Bunch, Nielsen and Sorensen (1978), p. 33. -/
theorem secular_equation (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0)
    (h12 : lam L 1 < lam L 2) (hq : IsEigenbasis L q) (i j : V)
    (d : ℝ) :
    ((∀ a : Fin (Fintype.card V), d ≠ lam L (a + 1)) →
      ((∃ m, 1 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
        secularSum L q (edgeVector i j) d = 1)) ∧
    ((∀ a, 1 ≤ a → a < Fintype.card V → lam L a < lam L (a + 1)) →
      (∀ a : Fin (Fintype.card V), 0 < (a : ℕ) → q a ⬝ᵥ edgeVector i j ≠ 0) →
        ((∃ m, 2 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
          (∀ a : Fin (Fintype.card V), d ≠ lam L (a + 1)) ∧
            secularSum L q (edgeVector i j) d = 1)) := by
  have : Nonempty V := ⟨i⟩
  have key (hd : ∀ a : Fin (Fintype.card V), d ≠ lam L (a + 1)) :
      (∃ m, 1 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
        secularSum L q (edgeVector i j) d = 1 := by
    have h := prod_sub_lam_add_edgeMatrix hq hL hL1 h12 i j hd
    have h0 : ∏ m : Fin (Fintype.card V), (d - lam L (m + 1)) ≠ 0 :=
      prod_ne_zero_iff.2 fun m _ => sub_ne_zero.2 (hd m)
    have h1 : (∃ m, 1 ≤ m ∧ m ≤ Fintype.card V ∧ d = lam (L + edgeMatrix s(i, j)) m) ↔
        ∏ m : Fin (Fintype.card V), (d - lam (L + edgeMatrix s(i, j)) (m + 1)) = 0 := by
      rw [prod_eq_zero_iff]
      constructor
      · rintro ⟨m, hm, hmn, rfl⟩
        exact ⟨⟨m - 1, by omega⟩, mem_univ _, by simp only [show m - 1 + 1 = m by omega, sub_self]⟩
      · rintro ⟨m, -, hm⟩
        exact ⟨m + 1, by omega, by omega, sub_eq_zero.1 hm⟩
    rw [h1, h, mul_eq_zero, or_iff_right h0, sub_eq_zero, eq_comm]
  refine ⟨key, fun hdist hu => ⟨?_, fun ⟨hd, h⟩ => ?_⟩⟩
  · rintro ⟨m, hm, hmn, rfl⟩
    have hd := lam_add_edgeMatrix_ne_of_distinct hL.isHermitian hq i j hdist hu hm hmn
    exact ⟨hd, (key hd).1 ⟨m, by omega, hmn, rfl⟩⟩
  · obtain ⟨m, hm, hmn, hdm⟩ := (key hd).2 h
    refine ⟨m, ?_, hmn, hdm⟩
    by_contra h2
    obtain rfl : m = 1 := by omega
    rw [lam_one_eq_zero (posSemidef_add_edgeMatrix hL _) (add_edgeMatrix_mulVec_one hL1 _),
      ← lam_one_eq_zero hL hL1] at hdm
    exact hd ⟨0, Fintype.card_pos⟩ hdm

/-! ### The secular equation between `λ₂` and `λ₃` -/

/-- The sum of the secular equation with its term for `λ₂` apart. The other terms are those for `λ₃, …, λ_n`. -/
theorem secularSum_eq_sub (L : Matrix V V ℝ) (q : Fin (Fintype.card V) → V → ℝ) (a : V → ℝ) (d : ℝ)
    (hn : 1 < Fintype.card V) :
    secularSum L q a d = (q ⟨1, hn⟩ ⬝ᵥ a) ^ 2 / (d - lam L 2) -
      ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then (q m ⬝ᵥ a) ^ 2 / (lam L (m + 1) - d) else 0 := by
  have h1 : (q ⟨1, hn⟩ ⬝ᵥ a) ^ 2 / (d - lam L 2) = ∑ m : Fin (Fintype.card V),
      if m = ⟨1, hn⟩ then (q ⟨1, hn⟩ ⬝ᵥ a) ^ 2 / (d - lam L 2) else 0 := by simp
  rw [secularSum, h1, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rcases Nat.lt_trichotomy (m : ℕ) 1 with h2 | h2 | h2
  · have h3 : m ≠ ⟨1, hn⟩ := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    simp [h3, show ¬ 0 < (m : ℕ) by omega, show ¬ 2 ≤ (m : ℕ) by omega]
  · have h3 : m = ⟨1, hn⟩ := Fin.ext h2
    subst h3
    simp
  · have h3 : m ≠ ⟨1, hn⟩ := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    rw [ite_eq_left (by omega), ite_eq_right h3, ite_eq_left (by omega), zero_sub, ← neg_sub (lam L (m + 1)), div_neg]

/-- The step of the proof of the bounds that locates `d₂ = λ₂(L + a aᵀ)` (`III.B.2:test`): for `d` between `λ₂` and
`λ₃`, and `u₂ ≠ 0`, the sum of the secular equation (11) at `d` is at least `1` if and only if `d ≤ d₂`. By interlacing
`λ₂ ≤ d₂`, and since `d₁ = 0` and `d_m ≥ d₂` for `m ≥ 3`, the first point between `λ₂` and `λ₃` where the sum is `1`, if
there is one, is `d₂`. The sum is decreasing there.

Departure from the paper: the paper takes `d₂` strictly between `λ₂` and `λ₃`, where it is the root of (11). With
`d₂ = λ₃`, which can occur, the sum has no root between `λ₂` and `λ₃`; it is then greater than `1` there, by the
intermediate value theorem. -/
theorem one_le_secularSum_iff (hL : L.PosSemidef) (hL1 : L *ᵥ 1 = 0) (h : Isolated L)
    (hq : IsEigenbasis L q) (i j : V) (hn3 : 3 ≤ Fintype.card V)
    (hu : q ⟨1, by omega⟩ ⬝ᵥ edgeVector i j ≠ 0) {d : ℝ} (hd2 : lam L 2 < d) (hd3 : d < lam L 3) :
    1 ≤ secularSum L q (edgeVector i j) d ↔ d ≤ lam (L + edgeMatrix s(i, j)) 2 := by
  have : Nonempty V := ⟨i⟩
  have hn : 1 < Fintype.card V := by omega
  have hge (m : Fin (Fintype.card V)) (hm : 2 ≤ (m : ℕ)) : lam L 3 ≤ lam L (m + 1) :=
    lam_mono hL.isHermitian (by omega) (by omega) (by omega)
  have hle (m : Fin (Fintype.card V)) (hm : (m : ℕ) < 2) : lam L (m + 1) ≤ lam L 2 :=
    lam_mono hL.isHermitian (by omega) (by omega) (by omega)
  -- between `λ₂` and `λ₃`, the roots of (11) are the eigenvalues of `L + a aᵀ`
  have hroot {x : ℝ} (hx2 : lam L 2 < x) (hx3 : x < lam L 3) :
      (∃ m, 1 ≤ m ∧ m ≤ Fintype.card V ∧ x = lam (L + edgeMatrix s(i, j)) m) ↔
        secularSum L q (edgeVector i j) x = 1 := by
    refine (secular_equation hL hL1 h.1 hq i j x).1 fun m => ?_
    rcases Nat.lt_or_ge (m : ℕ) 2 with h2 | h2
    · exact ((hle m h2).trans_lt hx2).ne'
    · exact (hx3.trans_le (hge m h2)).ne
  set u := q ⟨1, hn⟩ ⬝ᵥ edgeVector i j
  have hu2 : 0 < u ^ 2 := by positivity
  let T : ℝ → ℝ := fun x => ∑ m : Fin (Fintype.card V), if 2 ≤ (m : ℕ) then
    (q m ⬝ᵥ edgeVector i j) ^ 2 / (lam L (m + 1) - x) else 0
  have hS (x : ℝ) : secularSum L q (edgeVector i j) x = u ^ 2 / (x - lam L 2) - T x :=
    secularSum_eq_sub L q _ x hn
  constructor
  · intro h1
    by_contra! hlt
    have h2 : lam L 2 < lam (L + edgeMatrix s(i, j)) 2 := by
      refine lt_of_le_of_ne ?_ (Ne.symm ?_)
      · exact (interlacing hL.isHermitian i j one_le_two hn3).1.1
      · refine lam_add_edgeMatrix_ne hL.isHermitian hq i j (a := ⟨1, hn⟩) (fun k hk => ?_) hu one_le_two hn
        rcases Nat.lt_or_ge (k : ℕ) 2 with h3 | h3
        · have hk0 : (k : ℕ) = 0 := by
            have : (k : ℕ) ≠ 1 := fun h => hk (Fin.ext h)
            omega
          simp only [hk0, zero_add]
          exact h.1.ne
        · exact ((h.2 hn3).trans_le (hge k h3)).ne'
    have h3 := (hroot h2 (hlt.trans hd3)).1 ⟨2, one_le_two, hn, rfl⟩
    set d₂ := lam (L + edgeMatrix s(i, j)) 2
    rw [hS] at h1 h3
    have h4 : u ^ 2 / (d - lam L 2) < u ^ 2 / (d₂ - lam L 2) :=
      div_lt_div_of_pos_left hu2 (sub_pos.2 h2) (by linarith)
    have h5 : T d₂ ≤ T d := by
      refine sum_le_sum fun m _ => ?_
      split_ifs with hm
      · have h6 := hge m hm
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      · exact le_rfl
    linarith
  · intro hdle
    by_contra! hlt
    -- `(x - λ₂) (S(x) - 1)`, for the sum `S` of (11), extends to `x = λ₂` with the value `u₂² > 0`
    let g : ℝ → ℝ := fun x => u ^ 2 - (x - lam L 2) * (1 + T x)
    have hgS {x : ℝ} (hx : lam L 2 < x) :
        g x = (x - lam L 2) * (secularSum L q (edgeVector i j) x - 1) := by
      have : x - lam L 2 ≠ 0 := (sub_pos.2 hx).ne'
      rw [hS]
      simp only [g]
      field_simp
      ring
    have hT : ContinuousOn T (Set.Icc (lam L 2) d) := by
      refine continuousOn_finsetSum _ fun m _ => ?_
      split_ifs with hm
      · refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_
        exact (sub_pos.2 ((hx.2.trans_lt hd3).trans_le (hge m hm))).ne'
      · exact continuousOn_const
    have hg : ContinuousOn g (Set.Icc (lam L 2) d) :=
      continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.add hT))
    have hg2 : g (lam L 2) = u ^ 2 := by simp [g]
    have hgd : g d < 0 := by
      rw [hgS hd2]; exact mul_neg_of_pos_of_neg (sub_pos.2 hd2) (sub_neg.2 hlt)
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' hd2.le hg ⟨hgd, by rwa [hg2]⟩
    rw [hgS hx.1, mul_eq_zero, or_iff_right (sub_pos.2 hx.1).ne', sub_eq_zero] at hgx
    obtain ⟨m, hm, hmn, hxm⟩ := (hroot hx.1 (hx.2.trans hd3)).2 hgx
    rcases Nat.lt_trichotomy m 2 with h2 | h2 | h2
    · obtain rfl : m = 1 := by omega
      rw [lam_one_eq_zero (posSemidef_add_edgeMatrix hL _) (add_edgeMatrix_mulVec_one hL1 _),
        ← lam_one_eq_zero hL hL1] at hxm
      linarith [hx.1, h.1]
    · rw [h2] at hxm
      linarith [hx.2]
    · have h3 := lam_mono (posSemidef_add_edgeMatrix hL s(i, j)).isHermitian (j := 2) (k := m)
        one_le_two h2.le hmn
      linarith [hx.2]

end Ghosh2006
