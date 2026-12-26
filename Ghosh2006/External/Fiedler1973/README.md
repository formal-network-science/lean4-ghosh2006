# Fiedler 1973

M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal 23 (98) (1973), 298–305,
<https://doi.org/10.21136/CMJ.1973.101168>. The paper's reference [Fie73].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.Fiedler1973.corollary3_2`](Connectivity.lean#L20) | Corollary 3.2 | `a(G₁) ≤ a(G₂)` for graphs `G₁ ⊆ G₂` on the same vertices | the source's |
| [`External.Fiedler1973.algebraicConnectivity_eq_zero_iff`](Connectivity.lean#L27) | Section 1 | `a(G) = 0` if and only if `G` is not connected | the source's, from the theorem of Perron and Frobenius |

- Both are proved in [lean4-fiedler1973](https://github.com/formal-network-science/lean4-fiedler1973), the formalization
  of Fiedler's paper, which this repository requires.
- The paper uses the statements only, in Section I. Its algebraic connectivity is the second smallest eigenvalue in a
  list of eigenvalues; [`algebraicConnectivity_eq_fiedler`](../../Introduction/Laplacian.lean#L209) identifies it with that of lean4-fiedler1973.
