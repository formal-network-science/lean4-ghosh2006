# Horn, Johnson 1985

R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985, Section 4.2,
<https://doi.org/10.1017/CBO9780511810817>. The paper's reference [HJ85].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.HornJohnson1985.second_smallest_isLeast`](SecondEigenvalue.lean#L25) | Section 4.2 | the second smallest eigenvalue of a symmetric matrix `A` is the minimum of `xᵀAx` over the unit vectors orthogonal to an eigenvector for the smallest one | the formalization's, by [`External.Courant.isLeast_second_smallest`](https://github.com/formal-network-science/lean4-fiedler1973/blob/588f3cf5f8d8168eb8dc5108223ac4d3b7721ef2/Fiedler1973/External/Courant/MinMax.lean#L42) of lean4-fiedler1973, from Courant's theorem: the vectors orthogonal to `u` form a subspace of dimension `n - 1`, and the plane of `u` and `x` bounds the second smallest eigenvalue by `xᵀAx` |

- The book was not available. The statement is the one that the paper gives, and it agrees with B. Mohar, *The
  Laplacian spectrum of graphs* (1991), equation (6.1).
- The paper uses the statement only, for `L(x)` and the eigenvector `1` (Section II), and for problem (13).
