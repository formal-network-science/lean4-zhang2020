module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Zhang2020/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Zhang2020 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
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
import all NetSciCommunityDetection
import all NetSciSbm
import all NetSciSbm.Blocks.Move
import all NetSciSbm.Count.Basic
import all NetSciSbm.Count.Configurations
import all NetSciSbm.Count.Directed
import all NetSciSbm.Count.Multigraphs
import all NetSciSbm.Count.SimpleGraphs
import all NetSciSbm.ForMathlib.Algebra.OrderedPairs
import all NetSciSbm.ForMathlib.Analysis.LogFactorial
import all NetSciSbm.ForMathlib.Combinatorics.BinaryEntropy
import all NetSciSbm.ForMathlib.Combinatorics.Compositions
import all NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
import all NetSciSbm.ForMathlib.Combinatorics.Multichoose
import all NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
import all NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
import all NetSciSbm.ForMathlib.Probability.MetropolisHastings
import all NetSciSbm.ForMathlib.Topology.HasSumPi
import all NetSciSbm.Likelihood.Microcanonical
import all NetSciSbm.Likelihood.Poisson
import all NetSciSbm.Prior.Partition
import all NetSciSbm.Prior.Simplex
import all Zhang2020.Artificial
import all Zhang2020.Basic.Algebra.BigOperators.FinPairsLt
import all Zhang2020.Basic.Analysis.SpecialFunctions.LogAsymptotics
import all Zhang2020.Basic.Analysis.SpecialFunctions.LogChoose
import all Zhang2020.Basic.Analysis.SpecialFunctions.MulLog
import all Zhang2020.Basic.Combinatorics.FiberSums
import all Zhang2020.Basic.Combinatorics.Multinomial
import all Zhang2020.Basic.Probability.MarkovChain.Aperiodic
import all Zhang2020.Basic.Probability.PoissonPMFReal
import all Zhang2020.Bayes.Canonical
import all Zhang2020.Bayes.Counting
import all Zhang2020.Bayes.Microcanonical
import all Zhang2020.Bayes.Moves
import all Zhang2020.Bayes.NonUniform
import all Zhang2020.Bayes.Priors
import all Zhang2020.Bayes.SimplexPrior
import all Zhang2020.BlockCounts
import all Zhang2020.Defs
import all Zhang2020.Empirical
import all Zhang2020.Equivalence
import all Zhang2020.External.Feller1968.Convergence
import all Zhang2020.External.Hastings1970.MetropolisHastings
import all Zhang2020.Inference
import all Zhang2020.Model
import all Zhang2020.Modularity
import all Zhang2020.NetworkCore
import all Zhang2020.PlantedPartition
import all Zhang2020.PoissonModel
import all Zhang2020.Resolution.Bayes
import all Zhang2020.Resolution.Derivative
import all Zhang2020.Resolution.ExactMaximizer
import all Zhang2020.Resolution.Merge
import all Zhang2020.Resolution.Modularity
import all Zhang2020.Resolution.Sparse
import all Zhang2020.Resolution.Stirling
import all Zhang2020.Solution
import all Zhang2020.Witnesses

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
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
  [("Markov chain convergence theorem (Feller)", ``External.Feller1968.tendsto_pow_apply),
   ("Hastings 1970, detailed balance", ``External.Hastings1970.detailed_balance),
   ("Hastings 1970, stationarity", ``External.Hastings1970.mhKernel_stationary),
   ("Hastings 1970, convergence", ``External.Hastings1970.tendsto_mhKernel_pow),
   ("Dirichlet integral", ``MeasureTheory.integral_lowerSimplex_pow),
   ("Dirichlet integral, any index type", ``MeasureTheory.integral_lowerSimplex_rpow_of_ne),
   ("King 2004, the pairings that make a multigraph", ``NetworkScience.Multigraph.card_isPairing_ofPairing_eq),
   ("Peixoto 2012, Eq. (39): the pairings with given block counts", ``Equiv.Perm.card_isPairing_classPairCount_mul),
   ("Peixoto 2017, Eq. (22): normalization of the partition prior", ``Zhang2020.eq22_sum),
   ("Peixoto 2017: normalization of the microcanonical likelihood", ``Zhang2020.eq29_sum),
   ("Peixoto 2017: normalization of the degree prior", ``Zhang2020.eq33_sum)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Zhang2020 artificial-params", ``Zhang2020.artificial_mean_degree),
   ("Zhang2020 artificial-params", ``Zhang2020.artificial_mean_degree_printed),
   ("Zhang2020 artificial-params", ``Zhang2020.artificial_mixing),
   ("Zhang2020 beta-choice", ``Zhang2020.beta_choice),
   ("Zhang2020 beta-choice", ``Zhang2020.beta_choice_paper),
   ("Zhang2020 eq47", ``Zhang2020.eq47),
   ("Zhang2020 eq:pp_canonical", ``Zhang2020.eq27),
   ("Zhang2020 eq:pp_micro", ``Zhang2020.eq28),
   ("Zhang2020 eq29", ``Zhang2020.eq29_sum),
   ("Zhang2020 micro-exact-degrees", ``Zhang2020.micro_exact_degrees),
   ("Zhang2020 arbitrary-degrees", ``Zhang2020.degreePrior_pos),
   ("Zhang2020 eq30", ``Zhang2020.eq30_sum),
   ("Zhang2020 eq31", ``Zhang2020.eq31_eq32),
   ("Zhang2020 eq33", ``Zhang2020.eq33_sum),
   ("Zhang2020 eq34", ``Zhang2020.eq35_sum),
   ("Zhang2020 eq37", ``Zhang2020.eq36_eq37),
   ("Zhang2020 eq37", ``Zhang2020.eq37_sum),
   ("Zhang2020 eq38", ``Zhang2020.eq38_eq39),
   ("Zhang2020 local-move", ``Zhang2020.local_move),
   ("Zhang2020 eqA1", ``Zhang2020.eqA1),
   ("Zhang2020 eqA2", ``Zhang2020.eqA2),
   ("Zhang2020 eqA3", ``Zhang2020.eqA3),
   ("Zhang2020 eqA4", ``Zhang2020.eqA4_eqA5),
   ("Zhang2020 eq:nupp", ``Zhang2020.eqA6_eq41),
   ("Zhang2020 eq:nupp", ``Zhang2020.eq41_sum),
   ("Zhang2020 eq:bprior", ``Zhang2020.eq22_sum),
   ("Zhang2020 eq:posterior", ``Zhang2020.eq20_sum),
   ("Zhang2020 eq24", ``Zhang2020.eq24),
   ("Zhang2020 eq25", ``Zhang2020.eq25_eq26),
   ("Zhang2020 interpretation", ``Zhang2020.interpretation),
   ("Zhang2020 lambda-bar-mean", ``Zhang2020.prior_mean_numEdges),
   ("Zhang2020 lambda-bar-mean", ``Zhang2020.lambda_bar_ne),
   ("Zhang2020 eq53", ``Zhang2020.eq53_eq55),
   ("Zhang2020 q_r", ``Zhang2020.modularity_eq_sum),
   ("Zhang2020 eqB3", ``Zhang2020.eqB3_hasSum),
   ("Zhang2020 ml-not-equivalent", ``Zhang2020.ml_not_equivalent),
   ("Zhang2020 eqB5", ``Zhang2020.eqB5_eqB6),
   ("Zhang2020 eqB7", ``Zhang2020.eqB7_eqB8),
   ("Zhang2020 eq43", ``Zhang2020.eq43_ratio),
   ("Zhang2020 PE-cancels", ``Zhang2020.posterior_PE_cancels),
   ("Zhang2020 mcmc-converges", ``Zhang2020.mcmc_converges),
   ("Zhang2020 mcmc-converges", ``Zhang2020.mh_needs_reverse_moves),
   ("Zhang2020 eq44", ``Zhang2020.eq44),
   ("Zhang2020 annealing", ``Zhang2020.annealing),
   ("Zhang2020 eq15", ``Zhang2020.eq15),
   ("Zhang2020 eq:q_const", ``Zhang2020.eq17),
   ("Zhang2020 eq:pre_Q", ``Zhang2020.eq18),
   ("Zhang2020 modularity-equivalence", ``Zhang2020.logLik_eq_modularity),
   ("Zhang2020 modularity-equivalence", ``Zhang2020.modularity_equivalence),
   ("Zhang2020 modularity-equivalence", ``Zhang2020.modularity_order_reversed),
   ("Zhang2020 footnote-E", ``Zhang2020.footnote_other_constant),
   ("Zhang2020 zhang-moore-statement", ``Zhang2020.exists_rates_of_gamma),
   ("Zhang2020 obs1-other-theta-hat", ``Zhang2020.obs1_theta_hat_eq),
   ("Zhang2020 obs1-unconstrained", ``Zhang2020.obs1_uniform),
   ("Zhang2020 obs1-unconstrained", ``Zhang2020.obs1_iff),
   ("Zhang2020 obs1-unconstrained", ``Zhang2020.obs1_counterexample),
   ("Zhang2020 obs2-breakdown", ``Zhang2020.obs2_breakdown),
   ("Zhang2020 obs2-ml-fixed-point", ``Zhang2020.obs2_ml_fixed_point),
   ("Zhang2020 obs2-newman-scheme", ``Zhang2020.obs2_newman_insufficient),
   ("Zhang2020 eq:sbm", ``Zhang2020.eq1_hasSum),
   ("Zhang2020 theta-hat-free", ``Zhang2020.thetaHat_free),
   ("Zhang2020 theta-hat-one", ``Zhang2020.mean_blockEdges),
   ("Zhang2020 theta-relative", ``Zhang2020.theta_relative),
   ("Zhang2020 eq3", ``Zhang2020.eq3),
   ("Zhang2020 theta-hat-disappears", ``Zhang2020.mle_mean_eq),
   ("Zhang2020 eq:pp_likelihood", ``Zhang2020.eq5),
   ("Zhang2020 eq6", ``Zhang2020.eq6),
   ("Zhang2020 assortative", ``Zhang2020.mean_edgesIn_edgesOut),
   ("Zhang2020 eq:mle_lin", ``Zhang2020.eq7_eq8_eq9),
   ("Zhang2020 eq10", ``Zhang2020.eq10),
   ("Zhang2020 uniform-freedom", ``Zhang2020.uniform_solves_eq10),
   ("Zhang2020 eq:mle_theta_alt", ``Zhang2020.eq11),
   ("Zhang2020 eq12", ``Zhang2020.eq12_eq13),
   ("Zhang2020 eq14", ``Zhang2020.eq14),
   ("Zhang2020 degrees-in-expectation", ``Zhang2020.degrees_in_expectation_iff),
   ("Zhang2020 degrees-in-expectation", ``Zhang2020.degrees_in_expectation_const_iff),
   ("Zhang2020 eq50", ``Zhang2020.ringLogPosterior_eq),
   ("Zhang2020 eq50", ``Zhang2020.eq50),
   ("Zhang2020 eq50", ``Zhang2020.eq50_printed_false),
   ("Zhang2020 eq51", ``Zhang2020.eq51),
   ("Zhang2020 eq52", ``Zhang2020.eq52),
   ("Zhang2020 scale-ln-N", ``Zhang2020.scale_log),
   ("Zhang2020 sparse-B1", ``Zhang2020.sparse_B1),
   ("Zhang2020 eq52", ``Zhang2020.exact_maximizer),
   ("Zhang2020 ring", ``Zhang2020.ring_exists),
   ("Zhang2020 ring", ``Zhang2020.ring_stats),
   ("Zhang2020 eq48", ``Zhang2020.eq48),
   ("Zhang2020 eq48", ``Zhang2020.eq48_printed_ne),
   ("Zhang2020 eq49", ``Zhang2020.eq49),
   ("Zhang2020 scale-sqrt-N", ``Zhang2020.modularity_scale),
   ("Zhang2020 merge", ``Zhang2020.merge_iff)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Zhang2020/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Zhang2020Challenge.eq1_hasSum,
   ``Zhang2020Challenge.eq24_prior,
   ``Zhang2020Challenge.eq27,
   ``Zhang2020Challenge.eq37_sum,
   ``Zhang2020Challenge.eq41_sum,
   ``Zhang2020Challenge.logLik_eq_modularity,
   ``Zhang2020Challenge.modularity_equivalence,
   ``Zhang2020Challenge.eq48,
   ``Zhang2020Challenge.eq49,
   ``Zhang2020Challenge.merge_iff,
   ``Zhang2020Challenge.eq52,
   ``Zhang2020Challenge.exact_maximizer]

/-- The declarations that the documents cite besides the paper's numbered results and the
Challenge's theorems: the paper's definitions of Eqs. (45) and (56), the bridges to the multigraphs
of the root library, and the merge of the ring of Section IV A in pairs. -/
meta def documentedResults : List Name :=
  [``Zhang2020.modularityPosterior,
   ``Zhang2020.overlapDistance,
   ``Zhang2020.adj_ofAdj,
   ``Zhang2020.degree_eq_degree_ofAdj,
   ``Zhang2020.numEdges_eq_numEdges_ofAdj,
   ``Zhang2020.groupSize_eq_blockSize,
   ``Zhang2020.blockEdges_eq_blockEdges_ofAdj,
   ``Zhang2020.blockDegree_eq_blockDegree_ofAdj,
   ``Zhang2020.isRing_mergePairs,
   ``Zhang2020.modularity_mergePairs,
   ``Zhang2020.pairMerge_logPosterior]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Zhang2020` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or a module of a library this
repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Zhang2020).isPrefixOf m && m != `Zhang2020.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m || (`NetSciSbm).isPrefixOf m ||
    (`MarkovChains).isPrefixOf m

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

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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
  for n in solutionResults ++ externalResults.map (·.2) ++ documentedResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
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
