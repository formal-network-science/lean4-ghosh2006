module

public import Ghosh2006.External.FallatKirklandPati2003.EdgeDensity
public import Ghosh2006.External.Fiedler1973.Connectivity
public import Ghosh2006.Introduction.Laplacian

/-! # Section I: the algebraic connectivity -/

@[expose] public section

open Matrix Finset SimpleGraph

namespace Ghosh2006

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With one node, or none, there is no second eigenvalue, and `lam M 2` is `0`. -/
theorem lam_two_of_subsingleton [Subsingleton V] (M : Matrix V V ℝ) : lam M 2 = 0 := by
  have := Fintype.card_le_one_iff_subsingleton.2 ‹Subsingleton V›
  rw [lam, dite_eq_right (by omega)]

/-- **Section I** (`intro:monotone`): `λ₂` is monotone in the edge set. The paper cites Fiedler (1973). -/
theorem algebraicConnectivity_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    algebraicConnectivity G₁ ≤ algebraicConnectivity G₂ := by
  cases subsingleton_or_nontrivial V
  · simp [algebraicConnectivity, lam_two_of_subsingleton]
  · rw [algebraicConnectivity_eq_fiedler, algebraicConnectivity_eq_fiedler]
    exact External.Fiedler1973.corollary3_2 h

/-- **Section I** (`intro:connected`): `λ₂ > 0` if and only if the graph is connected. The paper cites Fiedler
(1973). -/
theorem algebraicConnectivity_pos_iff [Nontrivial V] (G : SimpleGraph V) :
    0 < algebraicConnectivity G ↔ G.Connected := by
  rw [(algebraicConnectivity_nonneg G).lt_iff_ne', ne_eq, algebraicConnectivity_eq_fiedler,
    External.Fiedler1973.algebraicConnectivity_eq_zero_iff, not_not]

/-- **Section I** (`intro:components`): the multiplicity of the eigenvalue `0` is the number of connected
components. -/
theorem eigenMultiplicity_zero (G : SimpleGraph V) :
    eigenMultiplicity (laplacian G) 0 = Nat.card G.ConnectedComponent := by
  classical
  rw [eigenMultiplicity, Module.End.eigenspace_zero, laplacian_eq, Nat.card_eq_fintype_card,
    card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]

/-- **Section I** (`intro:cut`): `λ₂ ≤ n |E_c| / (|X| |Xᶜ|)`, where `E_c` is the set of the edges between a set
`X` of nodes and its complement, both nonempty. The paper cites Fallat, Kirkland and Pati (2003). -/
theorem algebraicConnectivity_le_cut (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V}
    (hX : X.Nonempty) (hX' : Xᶜ.Nonempty) :
    algebraicConnectivity G ≤
      Fintype.card V * (G.interedges X Xᶜ).card / (X.card * Xᶜ.card : ℝ) := by
  have : Nontrivial V := by
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hX'
    exact ⟨a, b, fun h => mem_compl.1 hb (h ▸ ha)⟩
  rw [algebraicConnectivity_eq_fiedler]
  exact External.FallatKirklandPati2003.algebraicConnectivity_le_edgeDensity G hX hX'

end Ghosh2006
