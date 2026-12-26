# Boyd, Vandenberghe 2004

S. Boyd, L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 3.2.3,
<https://doi.org/10.1017/CBO9780511804441>. The paper's reference [BV04].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.BoydVandenberghe2004.concaveOn_of_isGLB`](PointwiseInfimum.lean#L20) | Section 3.2.3, p. 81 | the pointwise infimum of a set of concave functions is concave | the source's: its hypograph is the intersection of the hypographs |

The paper uses the statement only: `λ₂(L(x))` is the infimum of the linear functions `x ↦ yᵀL(x)y`.
