# Fallat, Kirkland, Pati 2003

S. Fallat, S. Kirkland, S. Pati, *On graphs with algebraic connectivity equal to minimum edge density*, Linear Algebra
and its Applications 373 (2003), 31–50, <https://doi.org/10.1016/S0024-3795(02)00538-4>. The paper's reference [FKP03].

| Lean | Source | Statement | Argument |
| --- | --- | --- | --- |
| [`External.FallatKirklandPati2003.algebraicConnectivity_le_edgeDensity`](EdgeDensity.lean#L28) | abstract | `a(G) ≤ n \|E_X\| / (\|X\| \|V ∖ X\|)` for a set `X` of vertices, neither empty nor `V`, where `E_X` is the set of the edges between `X` and its complement | that of B. Mohar, *Laplace eigenvalues of graphs: a survey*, Discrete Mathematics 109 (1992), Proposition 2.1: the vector with the entries `1 / \|X\|` on `X` and `-1 / \|V ∖ X\|` off `X` |

- Only the abstract of the source was read. It studies the graphs for which the bound, over the least edge density, is
  an equality.
- The paper uses the statement only, for the cuts of Section I.
