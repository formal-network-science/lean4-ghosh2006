module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Ghosh2006.External.Luenberger1969.PerturbationFunction
public import Ghosh2006.Introduction.Problem
public import Ghosh2006.Relaxation.Concave

/-! # Section II: the convex relaxation (5) and the semidefinite program (6) -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {C : Finset (Sym2 V)}

/-! ### Problem (5) -/

omit [Fintype V] [DecidableEq V] in
theorem isCompact_box (C : Finset (Sym2 V)) : IsCompact {x : C → ℝ | ∀ l, 0 ≤ x l ∧ x l ≤ 1} := by
  have h : {x : C → ℝ | ∀ l, 0 ≤ x l ∧ x l ≤ 1} = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]
  rw [h]
  exact isCompact_Icc

omit [Fintype V] [DecidableEq V] in
theorem isCompact_relaxedFeasible (C : Finset (Sym2 V)) (k : ℝ) : IsCompact (relaxedFeasible C k) :=
  (isCompact_box C).inter_left (isClosed_eq (by fun_prop) continuous_const)

omit [Fintype V] [DecidableEq V] in
theorem relaxedFeasible_nonempty (C : Finset (Sym2 V)) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) C.card) :
    (relaxedFeasible C k).Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have hk0 : k = 0 := le_antisymm (by simpa using hk.2) hk.1
    exact ⟨0, by simp [hk0], fun l => by simp⟩
  · have hc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    refine ⟨fun _ => k / C.card, ?_, fun _ => ⟨div_nonneg hk.1 hc.le, (div_le_one hc).2 hk.2⟩⟩
    simp [mul_div_cancel₀ _ hc.ne']

/-- Problem (5) has a solution, for `0 ≤ k ≤ m_c`. -/
theorem isGreatest_relaxedValue (C : Finset (Sym2 V)) {k : ℝ} (hk : k ∈ Set.Icc (0 : ℝ) C.card) :
    IsGreatest ((fun x => lam (weightedLaplacian G C x) 2) '' relaxedFeasible C k)
      (relaxedValue G C k) :=
  ((isCompact_relaxedFeasible C k).image (continuous_lam_two G)).isGreatest_sSup
    ((relaxedFeasible_nonempty C hk).image _)

omit [Fintype V] [DecidableEq V] in
theorem booleanFeasible_subset (C : Finset (Sym2 V)) (k : ℝ) :
    booleanFeasible C k ⊆ relaxedFeasible C k := fun x hx =>
  ⟨hx.1, fun l => by rcases hx.2 l with h | h <;> simp [h]⟩

/-- **Problem (5)** (`eq:5`): the relaxation has a solution for `0 ≤ k ≤ m_c`, and its optimal value is an upper
bound on the optimal value of (2) and (3), since the feasible set of (5) contains that of (3). -/
theorem relaxation {G : SimpleGraph V} {C : Finset (Sym2 V)} (hC : IsCandidateSet G C) :
    (∀ k ∈ Set.Icc (0 : ℝ) C.card, IsGreatest
      ((fun x => lam (weightedLaplacian G C x) 2) '' relaxedFeasible C k) (relaxedValue G C k)) ∧
    ∀ E ⊆ C, algebraicConnectivity (addEdges G E) ≤ relaxedValue G C E.card := by
  refine ⟨fun k hk => isGreatest_relaxedValue G C hk, fun E hE => ?_⟩
  obtain ⟨hbij, hL⟩ := boolean_form hC E.card
  refine (isGreatest_relaxedValue G C ⟨by positivity, by exact_mod_cast card_le_card hE⟩).2
    ⟨indicatorVector C E, booleanFeasible_subset C _ (hbij.mapsTo ⟨hE, rfl⟩), ?_⟩
  simp only [algebraicConnectivity]
  rw [hL E hE]

/-- **Section II** (`II:boolean`): a solution of (5) that is Boolean is a solution of (3). -/
theorem boolean_solution {k : ℝ} {x : C → ℝ} (hx : x ∈ relaxedFeasible C k)
    (hmax : IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (relaxedFeasible C k) x)
    (hbool : ∀ l, x l = 0 ∨ x l = 1) :
    x ∈ booleanFeasible C k ∧
      IsMaxOn (fun x => lam (weightedLaplacian G C x) 2) (booleanFeasible C k) x :=
  ⟨⟨hx.1, hbool⟩, hmax.of_subset (booleanFeasible_subset C k)⟩

/-! ### Problem (6) -/

/-- `yᵀ(I - 11ᵀ/n)y = zᵀz` for the part `z = y - (1ᵀy / n) 1` of `y` that is orthogonal to `1`. -/
theorem quad_centering [Nonempty V] (y : V → ℝ) :
    y ⬝ᵥ (1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec (1 : V → ℝ) 1) *ᵥ y =
      (y - ((y ⬝ᵥ 1) / Fintype.card V) • 1) ⬝ᵥ (y - ((y ⬝ᵥ 1) / Fintype.card V) • 1) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  have h1 : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
  simp only [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, dotProduct_comm 1 y, op_smul_eq_smul]
  field_simp
  ring

/-- The equivalence behind (6): `s (I - 11ᵀ/n) ⪯ M` if and only if `s ≤ λ₂(M)`, for `M ⪰ 0` with `M 1 = 0`. -/
theorem posSemidef_sub_smul_centering_iff [Nontrivial V] {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (h1 : M *ᵥ 1 = 0) (s : ℝ) :
    (M - s • (1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec (1 : V → ℝ) 1)).PosSemidef ↔ s ≤ lam M 2 := by
  have hquad (y : V → ℝ) := quad_centering y
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_isFiedlerVector hM h1
    have h2 := quad_nonneg h v
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hquad, hv.orthogonal, zero_div,
      zero_smul, sub_zero, hv.unit, hv.quad, smul_eq_mul, mul_one] at h2
    linarith
  · intro h
    have hH : (M - s • (1 - (Fintype.card V : ℝ)⁻¹ • vecMulVec (1 : V → ℝ) 1)).IsHermitian := by
      refine hM.isHermitian.sub ?_
      ext i j
      simp [Matrix.one_apply, eq_comm]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun y => ?_
    rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hquad, smul_eq_mul]
    set c := (y ⬝ᵥ 1) / Fintype.card V with hc
    set z := y - c • (1 : V → ℝ) with hz
    have hz1 : z ⬝ᵥ 1 = 0 := by
      have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
      have h1 : (1 : V → ℝ) ⬝ᵥ 1 = Fintype.card V := by simp [dotProduct]
      rw [hz, sub_dotProduct, smul_dotProduct, h1, hc, smul_eq_mul, div_mul_cancel₀ _ hn, sub_self]
    have hy : y ⬝ᵥ M *ᵥ y = z ⬝ᵥ M *ᵥ z := by
      have hMz : M *ᵥ z = M *ᵥ y := by rw [hz, mulVec_sub, mulVec_smul, h1, smul_zero, sub_zero]
      rw [hMz, hz, sub_dotProduct, smul_dotProduct, ← mulVec_dotProduct_comm hM.isHermitian 1 y, h1,
        zero_dotProduct, smul_zero, sub_zero]
    rw [hy, sub_nonneg]
    exact (mul_le_mul_of_nonneg_right h (dotProduct_self_nonneg' z)).trans (lam_two_mul_le hM h1 hz1)

theorem mem_sdpFeasible_singleton [Nontrivial V] {x : C → ℝ} (hx : ∀ l, 0 ≤ x l) (s : ℝ) :
    s ∈ sdpFeasible G {x} ↔ s ≤ lam (weightedLaplacian G C x) 2 := by
  simp only [sdpFeasible, Set.mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq]
  exact posSemidef_sub_smul_centering_iff (posSemidef_weightedLaplacian G hx)
    (weightedLaplacian_mulVec_one G x) s

/-- A semidefinite program of the form (6) has the optimal value of the maximization of `λ₂(L(x))`. -/
theorem isGreatest_sdpFeasible [Nontrivial V] {F : Set (C → ℝ)} (hF : ∀ x ∈ F, ∀ l, 0 ≤ x l) {p : ℝ}
    (h : IsGreatest ((fun x => lam (weightedLaplacian G C x) 2) '' F) p) :
    IsGreatest (sdpFeasible G F) p := by
  have key (x : C → ℝ) (hx : x ∈ F) (s : ℝ) := posSemidef_sub_smul_centering_iff
    (posSemidef_weightedLaplacian G (hF x hx)) (weightedLaplacian_mulVec_one G x) s
  obtain ⟨⟨x, hx, hxp⟩, hmax⟩ := h
  exact ⟨⟨x, hx, (key x hx p).2 hxp.ge⟩, fun s ⟨y, hy, hs⟩ =>
    ((key y hy s).1 hs).trans (hmax ⟨y, hy, rfl⟩)⟩

/-- **Problem (6)** (`eq:6`): for `x ≥ 0`, `s (I - 11ᵀ/n) ⪯ L(x)` if and only if `s ≤ λ₂(L(x))`, so that the
semidefinite program (6) has the optimal value of (5). -/
theorem semidefinite_program [Nontrivial V] (C : Finset (Sym2 V)) :
    (∀ x : C → ℝ, (∀ l, 0 ≤ x l) → ∀ s, s ∈ sdpFeasible G {x} ↔ s ≤ lam (weightedLaplacian G C x) 2) ∧
    ∀ k ∈ Set.Icc (0 : ℝ) C.card,
      IsGreatest (sdpFeasible G (relaxedFeasible C k)) (relaxedValue G C k) :=
  ⟨fun _ hx => mem_sdpFeasible_singleton G hx, fun _ hk =>
    isGreatest_sdpFeasible G (fun _ hx l => (hx.2 l).1) (isGreatest_relaxedValue G C hk)⟩

/-! ### The dependence on `k` -/

/-- **Section II** (`II:concave-k`): the optimal value of (5) is a concave function of `k`. The paper cites
Luenberger (1969): `k` is the right-hand side of a constraint of a convex problem. The equality `1ᵀx = k` is
written as the two inequalities `1ᵀx ≤ k` and `-1ᵀx ≤ -k`. -/
theorem concaveOn_relaxedValue (C : Finset (Sym2 V)) :
    ConcaveOn ℝ (Set.Icc 0 (C.card : ℝ)) (relaxedValue G C) := by
  set Ω : Set (C → ℝ) := {x | ∀ l, 0 ≤ x l ∧ x l ≤ 1}
  let f : (C → ℝ) → ℝ := fun x => -lam (weightedLaplacian G C x) 2
  let Q : (C → ℝ) →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (∑ l, LinearMap.proj l) (-∑ l, LinearMap.proj l)
  let φ : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prod LinearMap.id (-LinearMap.id)
  have hΩ : Convex ℝ Ω := fun x hx y hy a b ha hb hab l => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx l, hy l, mul_nonneg ha (hx l).1, mul_nonneg hb (hy l).1],
      by nlinarith [mul_le_mul_of_nonneg_left (hx l).2 ha, mul_le_mul_of_nonneg_left (hy l).2 hb]⟩
  have hf : ConvexOn ℝ Ω f := ((concaveOn_lam_two G C).subset (fun x hx l => (hx l).1) hΩ).neg
  have hfeas (k : ℝ) : {x | x ∈ Ω ∧ Q x ≤ φ k} = relaxedFeasible C k := by
    ext x
    have hQ : Q x ≤ φ k ↔ ∑ l, x l = k := by
      simp only [Q, φ, LinearMap.prod_apply, Function.prod, Prod.mk_le_mk, LinearMap.sum_apply,
        LinearMap.proj_apply, LinearMap.neg_apply, LinearMap.id_apply, neg_le_neg_iff]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    simp only [Set.mem_ofPred_eq, hQ, relaxedFeasible, Ω, and_comm]
  have hω : ∀ z ∈ External.Luenberger1969.feasible Ω Q,
      IsGLB (f '' {x | x ∈ Ω ∧ Q x ≤ z}) (sInf (f '' {x | x ∈ Ω ∧ Q x ≤ z})) := by
    rintro z ⟨x, hx, hz⟩
    refine isGLB_csInf ⟨f x, x, ⟨hx, hz⟩, rfl⟩ (BddBelow.mono (Set.image_mono fun x hx => hx.1) ?_)
    exact ((isCompact_box C).image (continuous_lam_two G).neg).bddBelow
  have h := (External.Luenberger1969.convexOn_primal hf (Q.convexOn hΩ) hω).comp_linearMap φ
  have hval : ∀ k ∈ Set.Icc 0 (C.card : ℝ),
      relaxedValue G C k = -sInf (f '' {x | x ∈ Ω ∧ Q x ≤ φ k}) := by
    intro k hk
    have hg := isGreatest_relaxedValue G C hk
    have hl : IsLeast (f '' {x | x ∈ Ω ∧ Q x ≤ φ k}) (-relaxedValue G C k) := by
      rw [hfeas]
      obtain ⟨⟨x, hx, hxv⟩, hmax⟩ := hg
      refine ⟨⟨x, hx, congrArg Neg.neg hxv⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact neg_le_neg (hmax ⟨y, hy, rfl⟩)
    rw [hl.csInf_eq, neg_neg]
  refine (h.neg.subset (fun k hk => ?_) (convex_Icc _ _)).congr fun k hk => ?_
  · obtain ⟨x, hx⟩ := relaxedFeasible_nonempty C hk
    rw [← hfeas] at hx
    exact ⟨x, hx⟩
  · exact (hval k hk).symm

end Ghosh2006
