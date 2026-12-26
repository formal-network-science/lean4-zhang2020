# Zhang, Peixoto 2020, in Lean

A Lean 4 formalization of Lizhi Zhang and Tiago P. Peixoto, "Statistical inference of assortative
community structures", Phys. Rev. Research 2, 043271 (2020),
<https://doi.org/10.1103/PhysRevResearch.2.043271> (arXiv:2006.14493).

The paper infers assortative communities with a nonparametric Bayesian form of the degree-corrected
planted partition model, uniform and non-uniform. It compares this inference with modularity
maximization, derives the marginal likelihoods of the models and their microcanonical forms, and
argues that the Bayesian method has no resolution limit: on a ring of `B` modules, the number of
groups that its posterior prefers grows like `N/ln N`, against `√N` for modularity.

Every mathematical claim of the paper is stated and proved here, with no assumption, in corrected
form where the paper is wrong; the empirical results, the costs of the algorithm and informal
remarks are not formalized ([the report](docs/Zhang2020/REPORT.md), Section 9). The results of Peixoto (2017) that
the paper uses, the normalizations of its partition prior, microcanonical likelihood and degree
prior, are proved by Peixoto's arguments, two of them in NetSciSbm, the library of the family of
the stochastic block model, from the counts of pairings of half-edges of King (2004) and Peixoto
(2012) in NetworkScience.

It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section II: the planted partition model, its maximum likelihood estimates and expected degrees | proved; Eq. (1) corrected |
| Section II A: modularity and maximum likelihood | proved, in corrected form (the equivalence needs `λ_in > λ_out`; the claim on uniform partitions has a counterexample) |
| Section III: the Bayesian marginal likelihoods, the microcanonical form, the priors | proved; Eq. (29) corrected |
| Section III A and Appendix A: the non-uniform model | proved; Eqs. (A2) and (A3) corrected |
| Section III B: the inference algorithm | proved; the convergence of Metropolis–Hastings for ergodic aperiodic proposals needs a further condition, which the reverse moves give |
| Section IV: the artificial networks | proved, in corrected form (`θ_i = B/N`, `β = Eμ`) |
| Section IV A: the resolution limit | proved, in corrected form (Eqs. (48) to (50)), with the maximum of the exact posterior located |
| Section V: model selection | proved; the empirical results are not formalized |
| Appendix B | proved |

## Main results

The theorems of the Challenge ([`palomar/Zhang2020/Challenge.lean`](palomar/Zhang2020/Challenge.lean)):

| Paper | Lean | Statement |
| --- | --- | --- |
| Eq. (1) | [`eq1_hasSum`](Zhang2020/PlantedPartition.lean#L57) | the Poisson degree-corrected SBM is a probability distribution on multigraphs |
| Eq. (24) | [`eq24_prior`](palomar/Zhang2020/Challenge.lean#L274) | the prior on `θ` is a probability measure on the simplices of the groups |
| Eq. (27) | [`eq27`](Zhang2020/Bayes/Canonical.lean#L67) | the marginal likelihood of the planted partition model, integrated over its parameters |
| Eqs. (37), (41) | [`eq37_sum`](Zhang2020/Bayes/Microcanonical.lean#L540), [`eq41_sum`](Zhang2020/Bayes/NonUniform.lean#L503) | the nonparametric marginal likelihoods are probability distributions on the multigraphs with `E` edges |
| Eqs. (15) to (19) | [`logLik_eq_modularity`](Zhang2020/Modularity.lean#L219), [`modularity_equivalence`](Zhang2020/Modularity.lean#L234) | at fixed rates the log-likelihood is `μ E Q_γ` plus a constant; for `λ_in > λ_out` it orders the partitions as the generalized modularity does |
| Eqs. (48), (49) | [`eq48`](Zhang2020/Resolution/Modularity.lean#L243), [`eq49`](Zhang2020/Resolution/Modularity.lean#L273), [`merge_iff`](Zhang2020/Resolution/Modularity.lean#L351) | the ring of modules has `Q = 1 - B/E - γ/B`, maximal at `√(γE)`; merging pairs of modules raises `Q` exactly when `B² > 2γE` |
| Eq. (52) | [`eq52`](Zhang2020/Resolution/Bayes.lean#L424), [`exact_maximizer`](Zhang2020/Resolution/Bayes.lean#L1053) | the Stirling form of the log-posterior, and the log-posterior up to the term that the paper drops, peak at `B ln N / N → (⟨k⟩ - 2)/2` |

## What the audit found

| | Finding |
| --- | --- |
| E5 | The unconstrained maximum likelihood fit gives `θ* = k/√(2E)` not only for uniform partitions, as the paper says, but also for every partition of zero modularity |
| E12 | The ring of modules has `Q = 1 - B/E - γ/B`, maximal at `√(γE)` (Fortunato and Barthélemy's result), not `1 - B/(2E) - γ/B` and `√(2γE)`; the printed `√(2γE)` is where merging pairs starts to raise `Q` |
| E13, E14 | The error of the Stirling form of Eq. (50) is of order `B ln((N + E)/B)`, not `O(ln B)`, and the paper does not show that the posterior peaks where its Stirling form does; it does, and Eq. (52) holds |
| E6, E9, E10 | `λ̄ = 2⟨E⟩/(B(B+1))`, not `2⟨E⟩/B²`; `θ_i = B/N`, not `1/B`; `β = Eμ`, not `2Eμ` |
| E4, E8 | The equivalence with modularity needs `λ_in > λ_out`; Metropolis–Hastings with ergodic aperiodic proposals need not converge, and does when the reverse of each proposed move can be proposed |
| E1, E7, E15 | Misprinted formulas: Eqs. (1), (29), (A2), (A3) |

The full list is in [the report](docs/Zhang2020/REPORT.md), Section 3. The proofs follow the paper's derivations,
except where the paper's step is wrong or has a gap ([the report](docs/Zhang2020/REPORT.md), Section 7).

## Trust

- `lake build` succeeds, with no `sorry` outside the Challenge.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks the axioms of every declaration: each uses only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution under Lean's kernel and NanoDa.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's derivation uses,
  with the differences recorded in [`route_differences.tsv`](docs/Zhang2020/route_differences.tsv).
- The statements, the proofs and the findings were reviewed by AI agents independent of their
  writers. No person has reviewed them.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | everything the statements use |
| [`Zhang2020/Basic`](Zhang2020/Basic), [`Zhang2020/External`](Zhang2020/External) | aperiodic matrices, the counts of tuples with given sums, Feller (1968) and Hastings (1970) |
| NetworkScience | the multigraphs, degrees and block counts that [`Zhang2020/NetworkCore.lean`](Zhang2020/NetworkCore.lean) relates to the paper's; the sums of the block counts and their behaviour under a coarsening of the partition; the counts of pairings of half-edges (King 2004; Peixoto 2012); the Dirichlet integral and the Poisson laws; the sums and products over the pairs `i < j` of a finite linear order |
| NetSciCommunityDetection | the hub's library, required by the collection's rules |
| NetSciSbm | the library of the family of the stochastic block model: the factorization of the likelihood of Eq. (1), the prior on `θ` of Eq. (24), the count of the partition prior of Eq. (22) and the microcanonical likelihood of Eq. (29) with its normalization; the change of the group sizes, block counts and block degrees when one node moves; the Metropolis–Hastings kernel, its detailed balance and its stationarity; Stirling's bounds on `log n!`, the Gamma integral of `x^n e^{-ax}` against the exponential density, the sum of a product of summable families over a finite product of types, and the pairs in a common fiber of a map |
| [lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains) (`MarkovChains`) | the convergence of a primitive finite chain to its stationary law, by Doeblin's contraction, and the primitivity of an irreducible matrix whose circuits have lengths of greatest common divisor `1`: with them, the convergence theorem for finite irreducible aperiodic chains |

## Palomar

The submission is [`palomar/Zhang2020/`](palomar/Zhang2020): [`Challenge.lean`](palomar/Zhang2020/Challenge.lean), [`Solution.lean`](palomar/Zhang2020/Solution.lean), [`comparator.json`](palomar/Zhang2020/comparator.json). Run
Comparator with `lake env lake comparator --config=palomar/Zhang2020/comparator.json`.

## Credits

Formalized by Claude Code (Anthropic's Claude Opus 5.5), at the request of The-Anh Vu-Le, with the
skill formalize-math-paper; how it was made is in [CREDITS.md](docs/Zhang2020/CREDITS.md). The paper in the
literature: [the report](docs/Zhang2020/REPORT.md), Section 10. License: Apache-2.0.
