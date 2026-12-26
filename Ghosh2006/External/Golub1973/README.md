# Golub 1973

G. H. Golub, *Some modified matrix eigenvalue problems*, SIAM Review 15 (1973), 318–334, Section 5,
<https://doi.org/10.1137/1015032>. The paper's reference [Gol73].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.Golub1973.det_diagonal_add`](SecularEquation.lean#L23) | Section 5, p. 327 | `det(D + σuuᵀ - xI) = ∏ᵢ (dᵢ - x) · (1 + σ ∑ᵢ uᵢ² / (dᵢ - x))` for a diagonal matrix `D` and `x` other than the `dᵢ` | the source's: `D - xI` is a factor of the matrix |
| [`External.Golub1973.det_eq_zero_iff`](SecularEquation.lean#L51) | Section 5 | such an `x` is an eigenvalue of `D + σuuᵀ` if and only if `1 + σ ∑ᵢ uᵢ² / (dᵢ - x) = 0` | from the first |

The paper uses the statement only: the secular equation (11), for `Λ + uuᵀ = Qᵀ(L + aaᵀ)Q`.
