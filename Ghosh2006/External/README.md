# The results the paper cites

One directory per source, `Ghosh2006/External/<Source>/`, with modules `Ghosh2006.External.<Source>.…`, declarations in
the namespace `External.<Source>`, and a README that gives the source, the statement, the argument that proves it, and
how the paper uses it. Each result is stated in its source's terms and proved. These modules import Mathlib,
[`Ghosh2006/Basic/`](../Basic) and the libraries this repository requires, never the paper's library.

| Directory | Result | Where the paper uses it |
| --- | --- | --- |
| [`Ghosh2006/External/Fiedler1973/`](Fiedler1973) | the algebraic connectivity is monotone in the edge set, and is positive exactly for connected graphs | Section I |
| [`Ghosh2006/External/FallatKirklandPati2003/`](FallatKirklandPati2003) | the algebraic connectivity is at most the edge density of every cut | Section I |
| [`Ghosh2006/External/SunBoydXiaoDiaconis2006/`](SunBoydXiaoDiaconis2006) | the bound of the total variation distance of a symmetric Markov process | Section I, the mixing rate |
| [`Ghosh2006/External/HornJohnson1985/`](HornJohnson1985) | the second smallest eigenvalue as a minimum | Section II, Section III.D |
| [`Ghosh2006/External/BoydVandenberghe2004/`](BoydVandenberghe2004) | the pointwise infimum of concave functions is concave | Section II |
| [`Ghosh2006/External/Luenberger1969/`](Luenberger1969) | the primal function of a convex program is convex | Section II |
| [`Ghosh2006/External/BunchNielsenSorensen1978/`](BunchNielsenSorensen1978) | the interlacing of the eigenvalues of a rank-one modification | Section III, Section III.B.2 |
| [`Ghosh2006/External/Golub1973/`](Golub1973) | the secular equation | Section III.B.2 |

A source that another repository of the collection already formalizes (lean4-netsci, a hub's library, or the repository
of a paper) is not formalized again: its statement here is proved from that repository's theorem (lean4-netsci,
docs/CONVENTIONS.md, Sections 4 and 6).
