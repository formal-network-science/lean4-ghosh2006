# Bunch, Nielsen, Sorensen 1978

J. R. Bunch, C. P. Nielsen, D. C. Sorensen, *Rank-one modification of the symmetric eigenproblem*, Numerische Mathematik
31 (1978), 31–48, <https://doi.org/10.1007/BF01396012>. The paper's reference [BNS78].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.BunchNielsenSorensen1978.interlacing`](Interlacing.lean#L35) | Theorem 1, p. 32 | for `ρ ≥ 0`, the eigenvalues `λ'` of `A + ρzzᵀ` and `λ` of `A`, in decreasing order, satisfy `λ'₀ ≥ λ₀ ≥ λ'₁ ≥ λ₁ ≥ …` | the formalization's, from Courant's theorem (lean4-fiedler1973): the two matrices have the same form on the vectors orthogonal to `z` |
| [`External.BunchNielsenSorensen1978.update_mulVec_ne`](Interlacing.lean#L70) | Theorem 1, p. 32, the strict inequalities | an eigenvalue of `A` with no eigenvector orthogonal to `z` is not an eigenvalue of `A + ρzzᵀ` | the formalization's: for eigenvectors `q` of `A` and `w` of `A + ρzzᵀ` for the same eigenvalue, `ρ (zᵀw)(zᵀq) = 0` |

- The source states the theorem for a diagonal matrix `A` and refers to Wilkinson and to Thompson for its proof.
- The paper uses the statements only: the interlacing of Section III.B.2, and the multiplicity in Section III.
