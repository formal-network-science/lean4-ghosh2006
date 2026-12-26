# Sun, Boyd, Xiao, Diaconis 2006

J. Sun, S. Boyd, L. Xiao, P. Diaconis, *The fastest mixing Markov process on a graph and a connection to a maximum
variance unfolding problem*, SIAM Review 48 (2006), no. 4, 681–699, <https://doi.org/10.1137/S0036144504443821>. The
paper's reference [SBXD], cited for related work.

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.SunBoydXiaoDiaconis2006.totalVariation_le`](MixingRate.lean#L86) | Section 1.1 | for the process `π' = -Lπ` with a symmetric matrix `L` with `L 1 = 0`, the total variation distance of `π(t)` from the uniform distribution is at most `(1/2) √n e^{-λ₂t}` | the formalization's: `‖e^{-tL} z‖ ≤ e^{-λ₂t} ‖z‖` for `z` orthogonal to `1` ([`External.SunBoydXiaoDiaconis2006.heat_sq_le`](MixingRate.lean#L45)), and the inequality of Cauchy and Schwarz |

- The source states the bound without a proof.
- The paper says, without a citation, that the mixing rate of the chain with unit rates is `λ₂`. The bound is that
  of this source, and the definition of the mixing rate as the largest one is the formalization's. That no larger rate is
  possible is proved in [`mixing_rate`](../../Introduction/Mixing.lean#L42).
