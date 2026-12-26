module

public import Fiedler1973.Introduction.Connected
public import Fiedler1973.Properties.Monotone

/-! # Fiedler (1973)

M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (98) (1973), 298–305: the
two results that the paper cites, from the formalization lean4-fiedler1973. -/

@[expose] public section

namespace External.Fiedler1973

variable {V : Type*} [Finite V] [Nontrivial V]

omit [Nontrivial V] in
/-- **Fiedler (1973), Corollary 3.2** (`fiedler1973:3.2`): `a(G₁) ≤ a(G₂)` if the graphs `G₁ ⊆ G₂` have the same
set of vertices. Proved in lean4-fiedler1973 (`Fiedler1973.corollary3_2`) by Fiedler's argument. -/
theorem corollary3_2 {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    _root_.Fiedler1973.algebraicConnectivity G₁ ≤ _root_.Fiedler1973.algebraicConnectivity G₂ :=
  _root_.Fiedler1973.corollary3_2 h

/-- **Fiedler (1973), Section 1** (`fiedler1973:intro:zero`): `a(G) = 0` if and only if `G` is not connected.
Proved in lean4-fiedler1973 (`Fiedler1973.algebraicConnectivity_eq_zero_iff`) by Fiedler's argument, from the
theorem of Perron and Frobenius. -/
theorem algebraicConnectivity_eq_zero_iff (G : SimpleGraph V) :
    _root_.Fiedler1973.algebraicConnectivity G = 0 ↔ ¬ G.Connected :=
  _root_.Fiedler1973.algebraicConnectivity_eq_zero_iff G

end External.Fiedler1973
