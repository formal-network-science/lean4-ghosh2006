# General mathematics

Lemmas that say nothing about graphs, filed by field as Mathlib files them and named as Mathlib would name them, so that
they can be contributed to Mathlib. They import only Mathlib.

| Module | Contents |
| --- | --- |
| [`Ghosh2006/Basic/Analysis/Analytic/SimpleRoot.lean`](Analysis/Analytic/SimpleRoot.lean) | a continuous solution of an analytic equation is analytic where it is a simple root ([`AnalyticAt.analyticWithinAt_of_isRoot`](Analysis/Analytic/SimpleRoot.lean#L19)), within any set |
| [`Ghosh2006/Basic/Analysis/Matrix/Exponential.lean`](Analysis/Matrix/Exponential.lean) | the exponential of a matrix applied to a vector: on an eigenvector ([`Matrix.exp_mulVec_of_eigenvector`](Analysis/Matrix/Exponential.lean#L32)), its derivative ([`Matrix.hasDerivAt_exp_smul_mulVec`](Analysis/Matrix/Exponential.lean#L47)), and the sign of its entries ([`Matrix.exp_apply_nonneg`](Analysis/Matrix/Exponential.lean#L57)) |

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a second repository of
the collection needs moves up the tree, to the lowest hub above both (lean4-netsci, docs/CONVENTIONS.md, Section 4).
