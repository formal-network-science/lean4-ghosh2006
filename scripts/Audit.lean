module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Ghosh2006/` and the
-- Solution, never the Challenge, and every module of the libraries that the project requires beyond
-- Mathlib. The first part is the output of
--   { find Ghosh2006 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import all CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import all CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import all CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
import all CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
import all CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
import all CslibFrontier.Foundations.Data.List.ConsecutivePairs
import all CslibFrontier.Init
import all CslibFrontier.Tactic.FailureNote
import all CslibFrontier.Tactic.FinsetCard
import all Fiedler1973.Basic.Analysis.DiscreteWirtinger
import all Fiedler1973.Basic.Analysis.Matrix.CourantFischer
import all Fiedler1973.Basic.Analysis.Matrix.EigenvaluesOneSub
import all Fiedler1973.Connectivity.Basic
import all Fiedler1973.Connectivity.Edge
import all Fiedler1973.Connectivity.LowerBound
import all Fiedler1973.Connectivity.Vertex
import all Fiedler1973.Defs
import all Fiedler1973.Examples.Connectivity
import all Fiedler1973.Examples.PathCycle
import all Fiedler1973.Examples.Table
import all Fiedler1973.External.Courant.MinMax
import all Fiedler1973.External.Fiedler1972.Bounds
import all Fiedler1973.External.MacDuffee1933.KroneckerSum
import all Fiedler1973.External.PerronFrobenius.Simple
import all Fiedler1973.External.Whitney1932.DisjointPaths
import all Fiedler1973.Introduction.Connected
import all Fiedler1973.Introduction.Matrix
import all Fiedler1973.Preliminaries
import all Fiedler1973.Properties.Complement
import all Fiedler1973.Properties.Complete
import all Fiedler1973.Properties.Consequences
import all Fiedler1973.Properties.Monotone
import all Fiedler1973.Properties.Product
import all Fiedler1973.Properties.Removal
import all Fiedler1973.Properties.Valency
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all NetSciConnectivity
import all NetSciSpectral
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all Ghosh2006.Basic.Analysis.Analytic.SimpleRoot
import all Ghosh2006.Basic.Analysis.Matrix.Exponential
import all Ghosh2006.Defs
import all Ghosh2006.Extensions
import all Ghosh2006.External.BoydVandenberghe2004.PointwiseInfimum
import all Ghosh2006.External.BunchNielsenSorensen1978.Interlacing
import all Ghosh2006.External.FallatKirklandPati2003.EdgeDensity
import all Ghosh2006.External.Fiedler1973.Connectivity
import all Ghosh2006.External.Golub1973.SecularEquation
import all Ghosh2006.External.HornJohnson1985.SecondEigenvalue
import all Ghosh2006.External.Luenberger1969.PerturbationFunction
import all Ghosh2006.External.SunBoydXiaoDiaconis2006.MixingRate
import all Ghosh2006.Heuristic.Bounds
import all Ghosh2006.Heuristic.Components
import all Ghosh2006.Heuristic.Counterexamples
import all Ghosh2006.Heuristic.Derivative
import all Ghosh2006.Heuristic.Embedding
import all Ghosh2006.Heuristic.Multiplicity
import all Ghosh2006.Heuristic.Secular
import all Ghosh2006.Heuristic.Supergradient
import all Ghosh2006.Introduction.Connectivity
import all Ghosh2006.Introduction.Laplacian
import all Ghosh2006.Introduction.Mixing
import all Ghosh2006.Introduction.Problem
import all Ghosh2006.Relaxation.Concave
import all Ghosh2006.Relaxation.NotBoolean
import all Ghosh2006.Relaxation.Relaxation
import all Ghosh2006.Relaxation.WeightedLaplacian
import all Ghosh2006.Solution
import all Ghosh2006.Spectrum.Basic
import all Ghosh2006.Spectrum.Explicit
import all Ghosh2006.Spectrum.Multiplicity
import all Ghosh2006.Spectrum.Second

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every result to `.lake/route_deps.tsv`: the other
results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("horn1985:4.2", ``External.HornJohnson1985.second_smallest_isLeast),
   ("fiedler1973:3.2", ``External.Fiedler1973.corollary3_2),
   ("fiedler1973:intro:zero", ``External.Fiedler1973.algebraicConnectivity_eq_zero_iff),
   ("fallat2003:density", ``External.FallatKirklandPati2003.algebraicConnectivity_le_edgeDensity),
   ("sun2006:1.1", ``External.SunBoydXiaoDiaconis2006.totalVariation_le),
   ("boyd2004:3.2.3", ``External.BoydVandenberghe2004.concaveOn_of_isGLB),
   ("luenberger1969:8.3.1", ``External.Luenberger1969.convexOn_primal),
   ("bunch1978:1", ``External.BunchNielsenSorensen1978.interlacing),
   ("bunch1978:1:strict", ``External.BunchNielsenSorensen1978.update_mulVec_ne),
   ("golub1973:5", ``External.Golub1973.det_diagonal_add),
   ("golub1973:secular", ``External.Golub1973.det_eq_zero_iff)]

/-- The results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("eq:1", ``Ghosh2006.equation1),
   ("intro:one", ``Ghosh2006.laplacian_mulVec_one),
   ("intro:psd", ``Ghosh2006.laplacian_spectrum),
   ("intro:monotone", ``Ghosh2006.algebraicConnectivity_mono),
   ("intro:connected", ``Ghosh2006.algebraicConnectivity_pos_iff),
   ("intro:components", ``Ghosh2006.eigenMultiplicity_zero),
   ("intro:cut", ``Ghosh2006.algebraicConnectivity_le_cut),
   ("intro:chain", ``Ghosh2006.distributionAt_spec),
   ("intro:mixing", ``Ghosh2006.mixing_rate),
   ("eq:2:le", ``Ghosh2006.exists_optimal_card_eq),
   ("eq:3", ``Ghosh2006.boolean_form),
   ("I.A:search", ``Ghosh2006.ncard_booleanFeasible),
   ("II:psd", ``Ghosh2006.posSemidef_weightedLaplacian),
   ("II:courant", ``Ghosh2006.lam_two_weightedLaplacian_isLeast),
   ("II:concave", ``Ghosh2006.concaveOn_lam_two),
   ("eq:5", ``Ghosh2006.relaxation),
   ("eq:6", ``Ghosh2006.semidefinite_program),
   ("II:boolean", ``Ghosh2006.boolean_solution),
   ("II:not-boolean", ``Ghosh2006.exists_no_boolean_solution),
   ("II:concave-k", ``Ghosh2006.concaveOn_relaxedValue),
   ("III:supergradient", ``Ghosh2006.supergradient),
   ("III:supergradient:min", ``Ghosh2006.supergradient_min),
   ("III:supergradient:fails", ``Ghosh2006.supergradient_fails),
   ("III:unique", ``Ghosh2006.fiedlerVector_unique),
   ("III:analytic", ``Ghosh2006.analyticWithinAt_lam_two),
   ("III:dL", ``Ghosh2006.weightedLaplacian_update),
   ("eq:7", ``Ghosh2006.partial_derivative),
   ("III:greedy", ``Ghosh2006.isGreedyChoice_iff),
   ("III:run", ``Ghosh2006.exists_greedyRun),
   ("III:not-isolated", ``Ghosh2006.algebraicConnectivity_addEdges_singleton),
   ("III:not-isolated:fails", ``Ghosh2006.not_isolated_fails),
   ("III:multiplicity", ``Ghosh2006.least_edges_to_increase),
   ("III:multiplicity:greedy", ``Ghosh2006.greedy_multiplicity),
   ("III:multiplicity:any", ``Ghosh2006.multiplicity_edges_not_enough),
   ("III:multiplicity:iff", ``Ghosh2006.algebraicConnectivity_lt_addEdges_iff),
   ("III.B.1:kernel", ``Ghosh2006.laplacian_mulVec_eq_zero_iff),
   ("III.B.1:basis", ``Ghosh2006.componentVector_spec),
   ("III.B.1:edge", ``Ghosh2006.greedy_connects),
   ("III.B.1:edge:fails", ``Ghosh2006.greedy_connects_fails),
   ("III.B.1:last", ``Ghosh2006.greedy_components),
   ("eq:8", ``Ghosh2006.lower_bound),
   ("eq:9", ``Ghosh2006.upper_bound),
   ("eq:10", ``Ghosh2006.weak_upper_bound),
   ("III.B.2:interlacing", ``Ghosh2006.interlacing),
   ("III.B.2:interlacing:fails", ``Ghosh2006.strict_interlacing_fails),
   ("eq:11", ``Ghosh2006.secular_equation),
   ("eq:11:fails", ``Ghosh2006.secular_roots_fails),
   ("III.B.2:test", ``Ghosh2006.one_le_secularSum_iff),
   ("eq:12", ``Ghosh2006.epsilon_spec),
   ("III.B.2:increasing", ``Ghosh2006.bounds_strictMono),
   ("III.B.2:maximizes", ``Ghosh2006.greedy_maximizes_bounds),
   ("eq:8:sharper", ``Ghosh2006.lower_bound_sharper),
   ("eq:9:sharper", ``Ghosh2006.lam_two_add_edgeMatrix_le_sum),
   ("III.C:sides", ``Ghosh2006.partition_sides),
   ("eq:13:objective", ``Ghosh2006.quad_laplacian),
   ("eq:13", ``Ghosh2006.linear_embedding),
   ("eq:13:trivial", ``Ghosh2006.linear_embedding_trivial),
   ("eq:14", ``Ghosh2006.budget_relaxation),
   ("V:substitution", ``Ghosh2006.budget_substitution),
   ("V:cost", ``Ghosh2006.budget_partial_derivative),
   ("V:removal", ``Ghosh2006.removal),
   ("horn1985:4.2", ``External.HornJohnson1985.second_smallest_isLeast),
   ("fiedler1973:3.2", ``External.Fiedler1973.corollary3_2),
   ("fiedler1973:intro:zero", ``External.Fiedler1973.algebraicConnectivity_eq_zero_iff),
   ("fallat2003:density", ``External.FallatKirklandPati2003.algebraicConnectivity_le_edgeDensity),
   ("sun2006:1.1", ``External.SunBoydXiaoDiaconis2006.totalVariation_le),
   ("boyd2004:3.2.3", ``External.BoydVandenberghe2004.concaveOn_of_isGLB),
   ("luenberger1969:8.3.1", ``External.Luenberger1969.convexOn_primal),
   ("bunch1978:1", ``External.BunchNielsenSorensen1978.interlacing),
   ("bunch1978:1:strict", ``External.BunchNielsenSorensen1978.update_mulVec_ne),
   ("golub1973:5", ``External.Golub1973.det_diagonal_add),
   ("golub1973:secular", ``External.Golub1973.det_eq_zero_iff)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Ghosh2006/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Ghosh2006Challenge.equation1,
   ``Ghosh2006Challenge.laplacian_spectrum,
   ``Ghosh2006Challenge.algebraicConnectivity_mono,
   ``Ghosh2006Challenge.algebraicConnectivity_pos_iff,
   ``Ghosh2006Challenge.eigenMultiplicity_zero,
   ``Ghosh2006Challenge.algebraicConnectivity_le_cut,
   ``Ghosh2006Challenge.mixing_rate,
   ``Ghosh2006Challenge.exists_optimal_card_eq,
   ``Ghosh2006Challenge.boolean_form,
   ``Ghosh2006Challenge.lam_two_weightedLaplacian_isLeast,
   ``Ghosh2006Challenge.concaveOn_lam_two,
   ``Ghosh2006Challenge.relaxation,
   ``Ghosh2006Challenge.semidefinite_program,
   ``Ghosh2006Challenge.boolean_solution,
   ``Ghosh2006Challenge.exists_no_boolean_solution,
   ``Ghosh2006Challenge.concaveOn_relaxedValue,
   ``Ghosh2006Challenge.supergradient_fails,
   ``Ghosh2006Challenge.supergradient,
   ``Ghosh2006Challenge.supergradient_min,
   ``Ghosh2006Challenge.fiedlerVector_unique,
   ``Ghosh2006Challenge.analyticWithinAt_lam_two,
   ``Ghosh2006Challenge.partial_derivative,
   ``Ghosh2006Challenge.isGreedyChoice_iff,
   ``Ghosh2006Challenge.not_isolated_fails,
   ``Ghosh2006Challenge.algebraicConnectivity_addEdges_singleton,
   ``Ghosh2006Challenge.least_edges_to_increase,
   ``Ghosh2006Challenge.greedy_multiplicity,
   ``Ghosh2006Challenge.multiplicity_edges_not_enough,
   ``Ghosh2006Challenge.greedy_connects_fails,
   ``Ghosh2006Challenge.greedy_connects,
   ``Ghosh2006Challenge.greedy_components,
   ``Ghosh2006Challenge.exists_greedyRun,
   ``Ghosh2006Challenge.lower_bound,
   ``Ghosh2006Challenge.upper_bound,
   ``Ghosh2006Challenge.weak_upper_bound,
   ``Ghosh2006Challenge.bounds_strictMono,
   ``Ghosh2006Challenge.greedy_maximizes_bounds,
   ``Ghosh2006Challenge.strict_interlacing_fails,
   ``Ghosh2006Challenge.interlacing,
   ``Ghosh2006Challenge.secular_roots_fails,
   ``Ghosh2006Challenge.secular_equation,
   ``Ghosh2006Challenge.linear_embedding,
   ``Ghosh2006Challenge.budget_relaxation,
   ``Ghosh2006Challenge.budget_partial_derivative,
   ``Ghosh2006Challenge.removal]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Ghosh2006` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Ghosh2006.Challenge && m != `Fiedler1973.Challenge &&
    [`Ghosh2006, `Fiedler1973, `NetSciConnectivity, `NetSciSpectral, `NetworkScience, `MarkovChains,
      `CslibFrontier].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
