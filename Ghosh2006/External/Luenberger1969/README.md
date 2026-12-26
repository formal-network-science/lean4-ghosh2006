# Luenberger 1969

D. G. Luenberger, *Optimization by Vector Space Methods*, Wiley, 1969, Section 8.3. The paper's reference [Lue69].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.Luenberger1969.convexOn_primal`](PerturbationFunction.lean#L34) | Section 8.3, Proposition 1, p. 216 | for a convex function `f` and a convex mapping `G` on `Ω`, the function `ω(z) = inf {f(x) \| x ∈ Ω, G(x) ≤ z}` is convex on the set of the `z` for which the constraints can be satisfied | the source's: a convex combination of feasible points is feasible for the convex combination of the right-hand sides |

- The infimum is given by its defining property, which excludes the value `-∞`.
- The paper uses the statement only: the optimal value of (5) is a concave function of `k`.
