# Audit of the paper and the formalization

Paper: Lizhi Zhang and Tiago P. Peixoto, *Statistical inference of assortative community
structures*, Phys. Rev. Research 2, 043271 (2020), <https://doi.org/10.1103/PhysRevResearch.2.043271>,
arXiv:2006.14493v3. The audit was made against the LaTeX source of arXiv v3, whose displayed equations
are those of the published version; the published version adds Eq. (56), the definition of the
overlap distance, and rewords a few sentences. Equation numbers are those of the published version,
(1) to (56), (A1) to (A6) and (B1) to (B8); section numbers are the paper's.

Status of the formalization:

- Every mathematical claim of the paper is stated in Lean, in [`Zhang2020/`](../../Zhang2020): its displayed
  equations, and the claims of its running text, footnotes and captions, except those that Section 9
  lists (the empirical results, the costs of the algorithm, informal remarks and claims about other
  models). Where the paper is wrong, the statement is the corrected one; where it is false, a
  theorem also refutes the printed version (Section 3).
- Every statement is proved, with no assumption. The results of Peixoto (2017) that the paper uses
  (the normalizations of its partition prior, microcanonical likelihood and degree prior) are proved
  by Peixoto's arguments: the first two from the library of the family of the stochastic block model,
  NetSciSbm, which proves them from the counts of pairings of half-edges of King (2004) and Peixoto
  (2012) in NetworkScience.
- The results that the paper cites in its arguments are proved: the convergence theorem for finite
  Markov chains (from the package MarkovChains), the Metropolis–Hastings chain of Hastings (1970),
  the Dirichlet integral and Stirling's bounds (Section 2).
- `lake build` succeeds with no `sorry` outside the Challenge. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks every
  declaration of the library: each uses only [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge ([`palomar/Zhang2020/Challenge.lean`](../../palomar/Zhang2020/Challenge.lean)) states the paper's main results in Mathlib's
  vocabulary, and the Solution proves them from the library; Comparator accepts it under Lean's
  kernel and NanoDa.
- The proofs follow the paper's derivations, except where the paper's step is wrong or has a gap
  (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E5: the unconstrained fit gives `θ* = k/√(2E)` also for every partition of zero modularity, not only for uniform ones; E6: the hyperparameter is `λ̄ = 2⟨E⟩/(B(B+1))`, not `2⟨E⟩/B²`; E9: the artificial networks need `θ_i = B/N`, not `1/B`; E10: the inverse temperature that makes the modularity distribution proportional to the likelihood is `β = Eμ`, not `2Eμ`; E12: the ring of modules has `Q = 1 - B/E - γ/B`, maximal at `√(γE)`, not `1 - B/(2E) - γ/B` and `√(2γE)`; E13: the error of the Stirling form of Eq. (50) is of order `B ln((N + E)/B)`, not `O(ln B)` |
| Misprints that change a formula | E1: Eq. (1), `(A_ii/2)!` for `(A_ii/2)!!`; E7: Eq. (29), `e_r!` and `A_ii!!` for `e_r!!` and `A_ii!`; E15: Eq. (A2) and the priors of Eq. (A3) |
| Gaps | E2: Eq. (11) does not follow from Eq. (9) as the paper says; E14: the maximum of the posterior is taken to be that of its Stirling form |
| Imprecise claims | E3: the degrees are reproduced in expectation exactly when the imposed `θ̂` solves Eq. (10) |
| Missing hypotheses | E4: the equivalence with modularity needs `λ_in > λ_out`; E8: Metropolis–Hastings with ergodic aperiodic proposals need not converge, and does when the reverse of each proposed move can be proposed; E11: the fitted rates of Eq. (47) need `e_r = 2E/B` |
| Typos | E16 |
| Redundant hypotheses | none of the paper's; Section 5 lists the conditions that the Lean statements do without |
| Use of cited results | Fortunato and Barthélemy (2007) re-derived incorrectly (E12); Metropolis and Hastings applied with an insufficient condition (E8); the others used correctly (Section 2) |

## 2. Results from prior work and how the paper uses them

### Proved

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Convergence of an irreducible aperiodic finite Markov chain to its stationary law | Section III B | Feller (1968), Section XV.7 | [`External.Feller1968.tendsto_pow_apply`](../../Zhang2020/External/Feller1968/Convergence.lean#L50) | Doeblin's, in the package MarkovChains ([`MarkovChain.tendsto_pow_apply`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Convergence/Basic.lean#L44)): irreducibility and aperiodicity make the matrix primitive ([`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`](https://github.com/vltanh/lean4-markov-chains/blob/0b2fef5ed2b7a675eba63ae77f493dd18f78d25d/MarkovChains/Period/Basic.lean#L102); the return times to a state form a numerical semigroup, which contains every large number), and some power of a primitive stochastic matrix contracts the vectors of total mass zero |
| Detailed balance and stationarity of the Metropolis–Hastings chain | Section III B | Hastings (1970), Section 2.2, Eqs. (4) to (6); Metropolis et al. (1953) | [`External.Hastings1970.detailed_balance`](../../Zhang2020/External/Hastings1970/MetropolisHastings.lean#L47), [`External.Hastings1970.mhKernel_stationary`](../../Zhang2020/External/Hastings1970/MetropolisHastings.lean#L55) | both sides of detailed balance are `min(π(x) q(x, y), π(y) q(y, x))` ([`ProbabilityTheory.MetropolisHastings.mul_kernel_comm`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Probability/MetropolisHastings.lean#L105) and [`ProbabilityTheory.MetropolisHastings.vecMul_kernel`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Probability/MetropolisHastings.lean#L112), in NetSciSbm; Hastings verifies Eq. (4) for any symmetric `s_ij`) |
| Convergence of the Metropolis–Hastings chain | Section III B | not in Hastings (1970), who cites Chung (1960) for the ergodic averages and leaves irreducibility to each application (Section 2.2) | [`External.Hastings1970.tendsto_mhKernel_pow`](../../Zhang2020/External/Hastings1970/MetropolisHastings.lean#L71) | the convergence theorem above, with irreducibility and aperiodicity inherited from the proposal when the reverse of each proposed move can be proposed |
| The normalization of the partition prior, Eq. (22) | Eq. (22) ("see Ref. [24] for a derivation") | Peixoto (2017) | [`Zhang2020.eq22_sum`](../../Zhang2020/Bayes/Priors.lean#L57) | Peixoto's: the labelled partitions with sizes `n` number `N!/∏ n_r!`, the sizes are the `C(N-1, B-1)` compositions of `N` ([`NetSciSbm.sum_surjective_prod_factorial_div`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Prior/Partition.lean#L55)), and `B` runs over `1` to `N` |
| The normalization of the microcanonical likelihood, Eq. (29) | Eqs. (29), (36), (37), (41) | Peixoto (2017) | [`Zhang2020.eq29_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L242) | Peixoto's, on the fibres of the uniform pairing of half-edges ([`NetSciSbm.hasSum_microLikelihood`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Likelihood/Microcanonical.lean#L142), with the bridge [`microLikelihood_eq_netSciSbm`](../../Zhang2020/Bayes/Microcanonical.lean#L206)): each multigraph comes from `∏ k_i!/(∏_{i<j} A_ij! ∏_i A_ii!!)` pairings ([`NetworkScience.Multigraph.card_isPairing_ofPairing_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/Multigraph/Configuration.lean#L74), after King 2004), and the pairings with block counts `e` number `∏ k_i!` times `∏ e_r!/(∏_{r<s} e_rs! ∏ e_rr!!)` ([`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454), the count of Eq. (39) of Peixoto 2012) |
| The normalization of the degree prior, Eq. (33) | Eqs. (33), (37), (41) | Peixoto (2017) | [`Zhang2020.eq33_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L457) | the prior is uniform over the `∏_r C(e_r + n_r - 1, e_r)` degree sequences (stars and bars) |
| The Dirichlet integral `∫ ∏ θ_i^{k_i} = ∏ k_i! / (∑ k + n - 1)!` over the simplex | Eqs. (24), (27), (A2) | standard | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) | induction on the coordinates, with Fubini and the Beta integral |
| Stirling's formula with explicit remainders | Eq. (50) | standard | Mathlib's `Stirling.stirlingSeq` bounds, and NetSciSbm's [`Stirling.log_factorial_le_stirling`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Analysis/LogFactorial.lean#L19) and [`Stirling.log_factorial_sub_nonneg_le`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/Analysis/LogFactorial.lean#L32) | Mathlib |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The Poisson law sums to `1` and has mean equal to its parameter | Eq. (1) and the means of Section II | Mathlib's `ProbabilityTheory.poissonMeasure`, with the products over the pairs of nodes in [`Zhang2020/PoissonModel.lean`](../../Zhang2020/PoissonModel.lean) |
| The Gamma integral `∫_0^∞ x^n e^{-ax} dx = n!/a^{n+1}` | Eqs. (27), (A2) | [`Real.integral_pow_mul_exp_neg_mul_Ioi`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/ForMathlib/MeasureTheory/ExpDensity.lean#L18), in NetSciSbm |
| The multinomial theorem, and the counts of compositions and of placements of `n` edges in `B` groups | Eqs. (22), (30), (33), (A4), (A5) | Mathlib's `Finset.sum_pow_eq_sum_piAntidiag`, and [`Zhang2020/Basic/Combinatorics`](../../Zhang2020/Basic/Combinatorics) |
| Fermat's theorem | Eqs. (7) to (9) | Mathlib's `IsLocalMax.hasDerivAt_eq_zero` |
| Gibbs' inequality | Eqs. (3), (11) | from `ln t ≤ t - 1` |
| The intermediate value theorem | Section II A | Mathlib |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Karrer and Newman (2011): the Poisson degree-corrected SBM | Eq. (1) | correct, with a misprinted denominator (E1) |
| Peixoto (2017): the partition prior, the microcanonical likelihood, the degree prior | Eqs. (22), (29), (33) | correct; Eq. (29) misprinted (E7) |
| Zhang and Moore (2014), Newman (2016): modularity as the likelihood of the planted partition model | Section II A | correct at fixed rates with `λ_in > λ_out` (E4) |
| Reichardt and Bornholdt (2006): generalized modularity | Eq. (19) | correct, with the factor `δ_{b_i b_j}` missing in print (E16) |
| Fortunato and Barthélemy (2007): the resolution limit | Eqs. (48), (49) | re-derived incorrectly (E12); the scale `O(√N)` stands |
| Metropolis et al. (1953), Hastings (1970) | Section III B | stated with an insufficient condition (E8) |
| Peixoto (2020), merge-split MCMC | Section III B | the algorithm, cited for its proposals; no mathematical claim depends on it |

Cited only for context, and used in no argument:

- the surveys and overviews of community detection: Fortunato (2010), Fortunato and Hric (2016),
  Porter, Onnela and Mucha (2009), Newman (2012), Peixoto (2019);
- the planted partition and block model literature: Bui et al. (1987), Dyer and Frieze (1989),
  Condon and Karp (2001), Wasserman and Anderson (1987), Reichardt and White (2007);
- modules in biology: Guimerà and Amaral (2005), Ravasz et al. (2002), Holme et al. (2003);
- modularity, its critiques and its resolution: Newman (2006), Blondel et al. (2008), Guimerà et al.
  (2004), McDiarmid and Skerman (2013, 2016, 2018), Bagrow (2012), Good et al. (2010), Ghasemian et
  al. (2019), Arenas et al. (2008), Ronhovde and Nussinov (2009, 2015), Lancichinetti and Fortunato
  (2011);
- the resolution of the SBM: Peixoto (2013, 2014);
- detectability: Decelle et al. (2011); minimum description length: Grünwald (2007); the overlap
  distance: Peixoto (2021); graph-tool: Peixoto (2014);
- other models for comparison: Yen and Larremore (2020), Zhang, Martin and Newman (2015), Gallagher et
  al. (2020), Boguñá et al. (2010), Newman and Peixoto (2015);
- the data sets of Section V.

## 3. Errors and gaps in the paper

### E1. Eq. (1): the denominator of the self-loops

TeX line 225: the factor of the self-loops at node `i` is printed
`e^{-θ_i²λ/2} (θ_i²λ/2)^{A_ii/2} / (A_ii/2)!!`. The number `A_ii/2` of self-loops is Poisson of mean
`θ_i²λ/2`, whose mass function has `(A_ii/2)!`; with `!!` the model is not normalized. Eq. (5), and
every later formula, use the correct form (`A_ii!! = 2^{A_ii/2} (A_ii/2)!` absorbs the factor
`2^{-A_ii/2}`). The results are unaffected. Lean: [`dcsbmLikelihood`](../../palomar/Zhang2020/Challenge.lean#L124) has `(A_ii/2)!`, and [`eq1_hasSum`](../../Zhang2020/PlantedPartition.lean#L57)
shows that it is a probability distribution.

### E2. Eq. (11) does not follow from Eq. (9)

TeX lines 311-317: "Note that we are allowed to make an arbitrary prior assumption for the values of
`θ̂_r` … In this case Eq. (9) becomes simply `θ*_i = k_i θ̂_r / e_{b_i}`." Putting an imposed `θ̂` into
Eq. (9) gives `θ_i = k_i / [2 e_in θ̂_{b_i}/∑θ̂² + e_out ∑_{r≠b_i} θ̂_r/∑_{r<s} θ̂_r θ̂_s]`, whose sum
over a group is `θ̂_r` only when `θ̂` solves Eq. (10). Under the constraint, the maximization of
`∑_{i ∈ r} k_i ln θ_i` with `∑_{i ∈ r} θ_i = θ̂_r` gives Eq. (11). Eq. (11) is right. Lean: [`eq11`](../../Zhang2020/PlantedPartition.lean#L842)
proves that `θ*` maximizes the likelihood under the constraint, by Gibbs' inequality (Section 7).

### E3. Section II, after Eq. (14): when the fitted model reproduces the degrees

TeX lines 332-336: "the inferred model generates the observed degrees in expectation … only if all
groups have the same sum of degrees `e_r = 2E/B` and all imposed `θ̂_r` are the same, or if we do not
impose any constraints on `θ̂_r`, and use Eq. (9) instead." The exact condition is that the imposed
`θ̂` solves Eq. (10) ([`degrees_in_expectation_iff`](../../Zhang2020/PlantedPartition.lean#L919)); for a constant `θ̂` it is `e_r = 2E/B`
([`degrees_in_expectation_const_iff`](../../Zhang2020/PlantedPartition.lean#L962)). An imposed `θ̂` that is not constant can solve Eq. (10): on the
multigraph of E5, `θ̂ = (1, 2)` does. The paper's second alternative covers it if "use Eq. (9)" is read
as "`θ̂` is the solution of Eq. (10)".

### E4. Section II A: the equivalence with modularity needs `λ_in > λ_out`

TeX lines 371-379: "maximizing the above likelihood with respect to the partition `b` alone, while
keeping `λ_in` and `λ_out` constant, is equivalent to maximizing the generalized modularity". The
log-likelihood is `μ E Q_γ(A, b)` plus a constant ([`logLik_eq_modularity`](../../Zhang2020/Modularity.lean#L219)), with
`μ = ln λ_in - ln λ_out`. For `λ_in > λ_out` the two order the partitions alike
([`modularity_equivalence`](../../Zhang2020/Modularity.lean#L234)); for `λ_in < λ_out`, maximizing the likelihood is minimizing `Q_γ`
([`modularity_order_reversed`](../../Zhang2020/Modularity.lean#L254)). The condition `λ_in > λ_out` is assortativity in the usual sense of
the word; the paper's own condition of assortativity, `λ_in ∑_r θ̂_r²/2 > λ_out ∑_{r<s} θ̂_r θ̂_s`
(TeX lines 275-277), neither implies it nor follows from it. It is a hypothesis of the Lean
statement.

### E5. Section II A, point 1: the unconstrained fit and modularity

TeX lines 395-403: "Not imposing any prior constraint on `θ̂_r` also does not yield the appropriate
value via Eq. (9) in general, and will result in the necessary value of `θ*_i` only for a particular
uniform partition of the network where `e_r = 2E/B`. … Therefore, the modularity of Eq. (19) is
consistent with maximum likelihood of the PP model only in the very narrow case where all groups
have the same sum of degrees." The second clause is false. With `θ = k/√(2E)`, Eq. (9) holds at a
node of positive degree when
`e_r (2 e_in/∑_s e_s² - e_out/∑_{s<t} e_s e_t) = 1 - 2E e_out/∑_{s<t} e_s e_t`, for every group `r`.
Either the coefficient of `e_r` is not zero, and then every `e_r` is equal, or it is zero, which is
`∑_r e_r² = 4E e_in`: the modularity at `γ = 1` is zero ([`obs1_iff`](../../Zhang2020/Modularity.lean#L585)). Counterexample
([`obs1_counterexample`](../../Zhang2020/Modularity.lean#L665)): the 3-regular multigraph on six nodes with the edge `{0,1}`, the cycle
`2-3-4-5-2` and the edges `{0,2}, {0,3}, {1,4}, {1,5}`, with groups `{0,1}` and `{2,3,4,5}`, has
`e_1 = 6 ≠ e_2 = 12`, and `θ = k/√(2E)` with `λ_in = λ_out = 1` maximizes the likelihood over all
positive parameters. The partitions of zero modularity are exactly those whose fitted rates are
`λ_in = λ_out = 1`: they fit no community structure, `μ = 0` and the resolution `γ` of Eq. (16) is
undefined there. The paper's conclusion, that the consistency with modularity is a narrow case,
stands.

### E6. Section III: the hyperparameter `λ̄`

TeX lines 524-525: "`λ̄` is a hyperparameter that determines the expected total number of edges,
with `λ̄ = 2⟨E⟩/B²`." With `θ̂_r = 1` and the priors of Eqs. (25) and (26) (means `2λ̄` and `λ̄`), the
expected number of edges is `B λ̄ + C(B,2) λ̄ = λ̄ B(B+1)/2` ([`prior_mean_numEdges`](../../Zhang2020/Bayes/Priors.lean#L182)), so
`λ̄ = 2⟨E⟩/(B(B+1))` ([`lambda_bar_ne`](../../Zhang2020/Bayes/Priors.lean#L216)). `λ̄` is integrated out or replaced later, and no result
depends on it.

### E7. Eq. (29): the microcanonical likelihood

TeX line 544: printed `∏_{r<s} e_rs! ∏_r e_rr!! ∏_i k_i! / (∏_r e_r!! ∏_{i<j} A_ij! ∏_i A_ii!)`. The
likelihood of Peixoto (2017) has `∏_r e_r!` and `∏_i A_ii!!`; with the printed form, the product of
Eq. (28) does not give Eq. (27), and it does not sum to `1`. Lean: [`microLikelihood`](../../Zhang2020/Bayes/Microcanonical.lean#L37) has the correct
form, [`eq28`](../../Zhang2020/Bayes/Microcanonical.lean#L159) proves Eq. (28), and [`eq29_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L242) its normalization.

### E8. Section III B: convergence of Metropolis–Hastings

TeX lines 704-707: "we are guaranteed to sample from the target distribution `P(b | A)`
asymptotically, provided our proposals `P(b' | b)` are ergodic and aperiodic." Counterexample
([`mh_needs_reverse_moves`](../../Zhang2020/Inference.lean#L114)): on three states with the uniform target, the proposal that stays or
moves to the next state of a cycle, each with probability `1/2`, is irreducible and aperiodic, but
every proposed move has acceptance `min(1, 0) = 0`, and the chain never moves. The chain converges
when, besides, the reverse of each proposed move can be proposed ([`mcmc_converges`](../../Zhang2020/Inference.lean#L97)), as the
merge-split proposals of the paper's algorithm allow; this condition suffices, and is not necessary.

### E9. Section IV: the parameters of the artificial networks

TeX lines 755-762: "with a choice of parameters given by `θ_i = 1/B`, `λ_in = c⟨k⟩N/B` and
`λ_out = (1-c)⟨k⟩N/[B(B-1)]`". With `B` groups of `N/B` nodes, `θ_i = 1/B` gives `θ̂_r = N/B²` and
expected degree `⟨k⟩N²/B⁴` ([`artificial_mean_degree_printed`](../../Zhang2020/Artificial.lean#L70)); `θ_i = B/N`, which makes `θ̂_r = 1`,
gives `⟨k⟩` ([`artificial_mean_degree`](../../Zhang2020/Artificial.lean#L55)). The text's description of the extreme cases holds
([`artificial_mixing`](../../Zhang2020/Artificial.lean#L87)).

### E10. Section IV: the inverse temperature of the modularity distribution

TeX lines 770-777: "We choose `β = 2Eμ = 2E ln(λ_in/λ_out)`, such that if `γ = γ_true` … the posterior
will be proportional to the likelihood of the true underlying model". Since
`ln P(A | λ_in, λ_out, θ*, b) = μ E Q + const`, the posterior `e^{βQ}/Z` is proportional to the
likelihood for `β = Eμ` ([`beta_choice`](../../Zhang2020/Artificial.lean#L131)); with `β = 2Eμ` it is proportional to its square
([`beta_choice_paper`](../../Zhang2020/Artificial.lean#L147)). Whether the numerical experiments used the printed value cannot be checked
from the paper.

### E11. Eq. (47): the fitted rates

TeX lines 782-784: "`λ*_in = B e_in/E` and `λ*_out = B e_out/[E(B-1)]` (assuming Eq. (17) holds)".
Under Eq. (17), Eqs. (7) and (8) give `λ*_in = 4E e_in/∑_r e_r²` and
`λ*_out = 2E e_out/∑_{r<s} e_r e_s`; these are the printed values when, besides, `e_r = 2E/B`
([`eq47`](../../Zhang2020/Artificial.lean#L161)). The networks of Section IV have equal groups, for which this holds on average.

### E12. Eqs. (48) and (49): the modularity of the ring of modules

TeX lines 844-856: printed `Q(A, b) = 1 - B/(2E) - γ/B` and `B* = √(2γE)`. The construction has
`e_rr = 2(E-B)/B` and `e_r = 2E/B`, so `Q = (1/2E) ∑_r (e_rr - γ e_r²/2E) = 1 - B/E - γ/B`
([`eq48`](../../Zhang2020/Resolution/Modularity.lean#L243), [`eq48_printed_ne`](../../Zhang2020/Resolution/Modularity.lean#L257)), maximal at `B* = √(γE)` ([`eq49`](../../Zhang2020/Resolution/Modularity.lean#L273)). This is Fortunato and Barthélemy's
`Q = 1 - m/L - 1/m` and `m* = √L` (their Eqs. 9 and 10) at `γ = 1`. The printed `√(2γE)` is the
number of groups above which merging consecutive groups in pairs raises `Q` ([`merge_iff`](../../Zhang2020/Resolution/Modularity.lean#L351)), the
threshold of their Eq. 17 and the limit `√(2m)` that Newman (2016) quotes; the claim that follows
Eq. (49), that communities are merged when `B > B*`, holds with the printed value. The resolution
scale `N/B* = O(√N)` is the same either way ([`modularity_scale`](../../Zhang2020/Resolution/Modularity.lean#L332)).

### E13. Eq. (50): the error of the Stirling form

TeX lines 873-882: `ln P(A, b) = G(B) + O(ln B)` up to constants, with
`G(B) = (E - N) ln B + 2(E-B) ln(E-B) + 2B ln B + 2(N-B) ln(N-B) + B - (2E+N-B) ln(2E+N-B)`. Expanding
each factorial with Stirling's formula, the terms `x ln x - x` give `G` without its term `+B`, and
the terms `½ ln(2πx)` of the four kinds of factorial that occur `B` times give
`(B/2) ln(4π² m(n-1)n/(2m+n+1))`, with `n = N/B` and `m = E/B - 1`. The error is at most a constant
times `B(1 + ln(n + m)) + ln(N + E)` ([`eq50`](../../Zhang2020/Resolution/Bayes.lean#L150)), of order `B ln((N + E)/B)`, and not `O(ln B)`:
comparing `B` and `2B` groups at the same `N` and `E` makes it grow like `B ln B`
([`eq50_printed_false`](../../Zhang2020/Resolution/Bayes.lean#L218)). Its derivative is of order `ln ln N` at the maximum, against `ln N` for `G'`,
so Eq. (52) holds ([`eq52`](../../Zhang2020/Resolution/Bayes.lean#L424), and E14).

### E14. Section IV A: the maximum of the posterior

TeX lines 867-893: the paper determines the number of groups that maximizes `ln P(A, b)` by setting
the derivative of its Stirling form `G` to zero. That the maximum of `ln P(A, b)` is near the root of
`G'` needs an argument, since the error of Eq. (50) is not small (E13). It holds: [`exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053)
shows that, for `E = ⌊⟨k⟩N/2⌋` with `⟨k⟩ > 2` and `N` large, `ln P(A, b)` of the construction, up to
the term that the paper drops (Section 6), under both models, is larger for `B ln N / N` near
`(⟨k⟩ - 2)/2` than away from it (Section 7). Read on one network, this compares partitions: merging
consecutive groups of a construction with `B` groups in pairs gives the construction with `B/2`
groups at the same `N` and `E`, and the term that the paper drops depends only on the network
([`pairMerge_logPosterior`](../../Zhang2020/Resolution/Merge.lean#L164)), so the comparison of the constructions with `B` and `B/2` groups is that
of the planted partition of one network with its merge in pairs.

### E15. Eqs. (A2) and (A3): the non-uniform model

TeX lines 1271-1286. Eq. (A2) lacks the factor `1/((2λ̄)^B λ̄)` and the factor
`∏_r (n_r - 1)!/(e_r + n_r - 1)!` that the integral gives, and writes `λ` for `λ̄`; Eq. (A3) has a
factor `P(E)` that does not belong to it, and in the display of its priors that follows, the
exponents `e_rr` of `P({e_rr} | λ̄, b)` should be `e_rr/2`, the numbers of edges inside the groups.
The final Eq. (41) is right ([`eqA6_eq41`](../../Zhang2020/Bayes/NonUniform.lean#L474)). Lean: [`eqA2`](../../Zhang2020/Bayes/NonUniform.lean#L248) and [`eqA3`](../../Zhang2020/Bayes/NonUniform.lean#L365) are the corrected forms.

### E16. Typos

- Eq. (11): `θ̂_r` for `θ̂_{b_i}`; Eq. (14): `e_r` for `e_{b_i}`.
- Eq. (19): the factor `δ_{b_i b_j}` is missing; as printed, `Q = 1 - γ` for every partition.
- Section III, after Eq. (23): "`C(B,2) λ_in` the number of edges outside communities" for
  `C(B,2) λ_out` ([`interpretation`](../../Zhang2020/Bayes/Priors.lean#L119)).
- Eq. (36): `P(e | e_in, e_out | b)` for `P(e | e_in, e_out, b)` (TeX line 597).
- Appendix A, the prior on `θ`: `δ(∑_r θ_i δ_{b_i,r} - 1)` for `δ(∑_i θ_i δ_{b_i,r} - 1)` (TeX line 1266).
- Eqs. (A2) and (A3): `P(A | λ, b)` for `P(A | λ̄, b)`.

Where a statement of the paper is false (E5, E6, E8 to E10, E12, E13), a theorem refutes the printed
version; the misprints (E1, E7, E15, E16) and the imprecise or incomplete statements (E3, E4, E11)
are formalized in their corrected forms.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Section II A, the equivalence with modularity (E4) | `λ_in > λ_out` | any `λ_in < λ_out` reverses the order ([`modularity_order_reversed`](../../Zhang2020/Modularity.lean#L254)) | [`modularity_equivalence`](../../Zhang2020/Modularity.lean#L234) |
| Section III B, convergence of Metropolis–Hastings (E8) | a condition beyond ergodicity and aperiodicity of the proposals, for example that the reverse of each proposed move can be proposed | [`mh_needs_reverse_moves`](../../Zhang2020/Inference.lean#L114) | [`mcmc_converges`](../../Zhang2020/Inference.lean#L97) |
| Eq. (47) (E11) | `e_r = 2E/B` | any partition with unequal `e_r` | [`eq47`](../../Zhang2020/Artificial.lean#L161) |

## 5. Redundant hypotheses

The paper states no hypothesis that its arguments do not use. The Lean statements do without some
standing assumptions of the paper, which makes them more general:

| Result | Condition not needed | Lean |
| --- | --- | --- |
| Eqs. (7) to (10), (11), (47); the characterization of the reproduced degrees; the convergence of Metropolis–Hastings | `A` is a multigraph | [`eq7_eq8_eq9`](../../Zhang2020/PlantedPartition.lean#L682), [`eq10`](../../Zhang2020/PlantedPartition.lean#L781), [`eq11`](../../Zhang2020/PlantedPartition.lean#L842), [`eq47`](../../Zhang2020/Artificial.lean#L161), [`degrees_in_expectation_iff`](../../Zhang2020/PlantedPartition.lean#L919), [`mcmc_converges`](../../Zhang2020/Inference.lean#L97) |
| The characterization of the reproduced degrees | at least two groups | [`degrees_in_expectation_iff`](../../Zhang2020/PlantedPartition.lean#L919) |
| Eqs. (36), (37), (A6), (41) as identities | every group nonempty | [`eq36_eq37`](../../Zhang2020/Bayes/Microcanonical.lean#L519), [`eqA6_eq41`](../../Zhang2020/Bayes/NonUniform.lean#L474) |
| Eq. (35) | `B ≥ 1` | [`eq35_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L487) |
| The construction of Section IV A | `B ≥ 2` | [`ring_exists`](../../Zhang2020/Resolution/Modularity.lean#L156) |

## 6. How the formalization reads the paper

- Nodes are `Fin N` and groups `Fin B` (the paper numbers from 1). A partition is `b : Fin N → Fin B`,
  surjective when the paper's `B(b)` is meant. A multigraph is its adjacency matrix: symmetric, with
  `A_ii` even, twice the number of self-loops ([`IsMultigraph`](../../palomar/Zhang2020/Challenge.lean#L78)). These are the degrees, numbers of
  edges, block sizes and block counts of the multigraphs of the collection's root library
  `NetworkScience` ([`Zhang2020/NetworkCore.lean`](../../Zhang2020/NetworkCore.lean)).
- The prior of Eq. (24), written with a delta function, is a measure ([`thetaPrior`](../../palomar/Zhang2020/Challenge.lean#L174)): in each group,
  `(n_r - 1)!` times Lebesgue measure on the coordinates of all nodes but the last, the last being
  `1` minus their sum.
- "The maximum likelihood estimate is given by" reads as: the printed values maximize the likelihood
  (Eqs. (3), (11)), or every maximizer with positive parameters satisfies the printed equations
  (Eqs. (7) to (10)). The latter concerns interior maxima, as the paper's conditions of first order do;
  [`obs1_counterexample`](../../Zhang2020/Modularity.lean#L665) exhibits one.
- "Up to unimportant additive constants" reads as an identity with an explicit constant that does not
  depend on the partition (Eqs. (15), (18)), or as the existence of such a constant (Eq. (50)).
- "Is a probability distribution" is stated for each prior and likelihood the paper introduces, as a
  sum (or integral) equal to `1`; the marginals of Eqs. (37) and (41) are normalized on `N ≥ 1` nodes
  (for `N = 0` the empty partition has no multigraph with an edge).
- The expected values of Section II are sums over all multigraphs against the Poisson model
  ([`dcsbmMean`](../../Zhang2020/Model.lean#L56)).
- Section IV A treats the number of groups `B` as a real variable in `G`, as the paper does. The
  log-posterior of the construction ([`ringLogPosterior`](../../palomar/Zhang2020/Challenge.lean#L236)) leaves out
  `ln(∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!))`, which depends on how the edges are placed; it is the
  same for all partitions of one network, and the paper drops it as a constant. The construction is any multigraph with the block counts of the ring
  ([`IsRing`](../../palomar/Zhang2020/Challenge.lean#L219)): `Q` and the marginal likelihoods depend only on them.
- Eq. (52) reads as: for `E = ⟨k⟩N/2`, the critical points and maxima of `G` on `(1, N/2)` have
  `B ln N / N → (⟨k⟩ - 2)/2` ([`eq52`](../../Zhang2020/Resolution/Bayes.lean#L424)); for `E = ⌊⟨k⟩N/2⌋`, so do the maxima of the log-posterior over
  the numbers of groups of the construction ([`exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053)). "For `⟨k⟩ < 2`, `B* = 1`" reads as
  `G(B) < G(1)` for `1 < B < E`.
- The local move of Section III reads as an explicit formula for the ratio of `P(A | b) P(b)` before
  and after moving a node, in terms of `e_in`, `e_out`, `e_r`, `e_s`, `n_r`, `n_s`, `B` and the edges of
  the node, for moves that keep every group nonempty.
- Section II A, point 2, reads as two statements: the profile likelihood and the modularity at each
  partition's own fitted `γ` order some partitions differently ([`obs2_breakdown`](../../Zhang2020/Modularity.lean#L969)), and a partition
  that maximizes the modularity at its own fitted `γ`, a fixed point of the updates of `γ` of
  Newman (2016), need not maximize the likelihood ([`obs2_newman_insufficient`](../../Zhang2020/Modularity.lean#L1060)). The partition of
  maximum likelihood is always such a fixed point ([`obs2_ml_fixed_point`](../../Zhang2020/Modularity.lean#L1041)).
- Appendix B reads with a type of networks that may be infinite, with the sums `Z(b)` finite.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Eq. (11), [`eq11`](../../Zhang2020/PlantedPartition.lean#L842) | puts the imposed `θ̂` into Eq. (9) | Gibbs' inequality within each group under the constraint | the paper's step is wrong as written | E2 |
| The merging of communities, [`merge_iff`](../../Zhang2020/Resolution/Modularity.lean#L351) | from the maximum of `Q(B)` over constructions with different `B` | compares, on one network, the planted partition with the partition that merges consecutive groups in pairs | the paper's step is wrong: the maximum of `Q(B)`, at `√(γE)`, locates the best merge of a construction into runs of consecutive groups ([`modularity_mergePairs`](../../Zhang2020/Resolution/Merge.lean#L186), for runs of two), not the number of groups above which merging raises `Q`, which is `√(2γE)` | E12 |
| The location of the maximum of the posterior, [`exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053) | the root of `G'` | the corrected bound of Eq. (50) at both numbers of groups, and a comparison of `G` with antiderivatives of bounds on `G'`, in three cases (below the window, above it, and `B = N`) | the paper's step has a gap that its own argument cannot fill (E13) | E14 |

Every other proof follows the paper's derivation, or, where the paper states a result without
derivation (Eqs. (3), (7) to (9), the normalizations), gives the standard one.
[`docs/Zhang2020/route_differences.tsv`](route_differences.tsv) records the departures of [`eq11`](../../Zhang2020/PlantedPartition.lean#L842) and [`merge_iff`](../../Zhang2020/Resolution/Modularity.lean#L351), whose routes
differ from the paper's; [`exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053) uses the results that the paper's derivation of Eq. (52)
uses, Eqs. (50) and (51), so its route is the paper's. The file also records differences that are
not departures: the identity `e_in + e_out = E` used throughout, and Eq. (15) used, in Eq. (18) and
footnote 2, in a form that allows `θ_i = 0` at nodes of degree `0`.

## 8. What each result depends on

Generated by [`scripts/Audit.lean`](../../scripts/Audit.lean): the results of prior work that each result's proof reaches
(`–` for none).

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| `zhang2020:artificial-params` | [`Zhang2020.artificial_mean_degree`](../../Zhang2020/Artificial.lean#L55) | – |
| `zhang2020:artificial-params` | [`Zhang2020.artificial_mean_degree_printed`](../../Zhang2020/Artificial.lean#L70) | – |
| `zhang2020:artificial-params` | [`Zhang2020.artificial_mixing`](../../Zhang2020/Artificial.lean#L87) | – |
| `zhang2020:beta-choice` | [`Zhang2020.beta_choice`](../../Zhang2020/Artificial.lean#L131) | – |
| `zhang2020:beta-choice` | [`Zhang2020.beta_choice_paper`](../../Zhang2020/Artificial.lean#L147) | – |
| `zhang2020:eq47` | [`Zhang2020.eq47`](../../Zhang2020/Artificial.lean#L161) | – |
| `zhang2020:eq:pp_canonical` | [`Zhang2020.eq27`](../../Zhang2020/Bayes/Canonical.lean#L67) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| `zhang2020:eq:pp_micro` | [`Zhang2020.eq28`](../../Zhang2020/Bayes/Microcanonical.lean#L159) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| `zhang2020:eq29` | [`Zhang2020.eq29_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L242) | [`NetworkScience.Multigraph.card_isPairing_ofPairing_eq`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/Multigraph/Configuration.lean#L74), [`Equiv.Perm.card_isPairing_classPairCount_mul`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Combinatorics/Pairing.lean#L454) |
| `zhang2020:micro-exact-degrees` | [`Zhang2020.micro_exact_degrees`](../../Zhang2020/Bayes/Microcanonical.lean#L284) | – |
| `zhang2020:arbitrary-degrees` | [`Zhang2020.degreePrior_pos`](../../Zhang2020/Bayes/Microcanonical.lean#L293) | – |
| `zhang2020:eq30` | [`Zhang2020.eq30_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L323) | – |
| `zhang2020:eq31` | [`Zhang2020.eq31_eq32`](../../Zhang2020/Bayes/Microcanonical.lean#L420) | – |
| `zhang2020:eq33` | [`Zhang2020.eq33_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L457) | – |
| `zhang2020:eq34` | [`Zhang2020.eq35_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L487) | – |
| `zhang2020:eq37` | [`Zhang2020.eq36_eq37`](../../Zhang2020/Bayes/Microcanonical.lean#L519) | – |
| `zhang2020:eq37` | [`Zhang2020.eq37_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L540) | [`Zhang2020.eq29_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L242), [`Zhang2020.eq33_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L457) |
| `zhang2020:eq38` | [`Zhang2020.eq38_eq39`](../../Zhang2020/Bayes/Microcanonical.lean#L683) | – |
| `zhang2020:local-move` | [`Zhang2020.local_move`](../../Zhang2020/Bayes/Moves.lean#L72) | – |
| `zhang2020:eqA1` | [`Zhang2020.eqA1`](../../Zhang2020/Bayes/NonUniform.lean#L169) | – |
| `zhang2020:eqA2` | [`Zhang2020.eqA2`](../../Zhang2020/Bayes/NonUniform.lean#L248) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| `zhang2020:eqA3` | [`Zhang2020.eqA3`](../../Zhang2020/Bayes/NonUniform.lean#L365) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| `zhang2020:eqA4` | [`Zhang2020.eqA4_eqA5`](../../Zhang2020/Bayes/NonUniform.lean#L409) | – |
| `zhang2020:eq:nupp` | [`Zhang2020.eqA6_eq41`](../../Zhang2020/Bayes/NonUniform.lean#L474) | – |
| `zhang2020:eq:nupp` | [`Zhang2020.eq41_sum`](../../Zhang2020/Bayes/NonUniform.lean#L503) | [`Zhang2020.eq29_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L242), [`Zhang2020.eq33_sum`](../../Zhang2020/Bayes/Microcanonical.lean#L457) |
| `zhang2020:eq:bprior` | [`Zhang2020.eq22_sum`](../../Zhang2020/Bayes/Priors.lean#L57) | – |
| `zhang2020:eq:posterior` | [`Zhang2020.eq20_sum`](../../Zhang2020/Bayes/Priors.lean#L91) | – |
| `zhang2020:eq24` | [`Zhang2020.eq24`](../../Zhang2020/Bayes/Priors.lean#L99) | [`MeasureTheory.integral_lowerSimplex_pow`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/MeasureTheory/Integral/Dirichlet.lean#L264) |
| `zhang2020:eq25` | [`Zhang2020.eq25_eq26`](../../Zhang2020/Bayes/Priors.lean#L111) | – |
| `zhang2020:interpretation` | [`Zhang2020.interpretation`](../../Zhang2020/Bayes/Priors.lean#L119) | – |
| `zhang2020:lambda-bar-mean` | [`Zhang2020.prior_mean_numEdges`](../../Zhang2020/Bayes/Priors.lean#L182) | – |
| `zhang2020:lambda-bar-mean` | [`Zhang2020.lambda_bar_ne`](../../Zhang2020/Bayes/Priors.lean#L216) | – |
| `zhang2020:eq53` | [`Zhang2020.eq53_eq55`](../../Zhang2020/Empirical.lean#L25) | – |
| `zhang2020:q_r` | [`Zhang2020.modularity_eq_sum`](../../Zhang2020/Empirical.lean#L41) | – |
| `zhang2020:eqB3` | [`Zhang2020.eqB3_hasSum`](../../Zhang2020/Equivalence.lean#L37) | – |
| `zhang2020:ml-not-equivalent` | [`Zhang2020.ml_not_equivalent`](../../Zhang2020/Equivalence.lean#L47) | – |
| `zhang2020:eqB5` | [`Zhang2020.eqB5_eqB6`](../../Zhang2020/Equivalence.lean#L77) | – |
| `zhang2020:eqB7` | [`Zhang2020.eqB7_eqB8`](../../Zhang2020/Equivalence.lean#L104) | – |
| `zhang2020:eq43` | [`Zhang2020.eq43_ratio`](../../Zhang2020/Inference.lean#L24) | – |
| `zhang2020:PE-cancels` | [`Zhang2020.posterior_PE_cancels`](../../Zhang2020/Inference.lean#L50) | – |
| `zhang2020:mcmc-converges` | [`Zhang2020.mcmc_converges`](../../Zhang2020/Inference.lean#L97) | [`External.Hastings1970.tendsto_mhKernel_pow`](../../Zhang2020/External/Hastings1970/MetropolisHastings.lean#L71) |
| `zhang2020:mcmc-converges` | [`Zhang2020.mh_needs_reverse_moves`](../../Zhang2020/Inference.lean#L114) | – |
| `zhang2020:eq44` | [`Zhang2020.eq44`](../../Zhang2020/Inference.lean#L152) | – |
| `zhang2020:annealing` | [`Zhang2020.annealing`](../../Zhang2020/Inference.lean#L170) | – |
| `zhang2020:eq15` | [`Zhang2020.eq15`](../../Zhang2020/Modularity.lean#L137) | – |
| `zhang2020:eq:q_const` | [`Zhang2020.eq17`](../../Zhang2020/Modularity.lean#L178) | – |
| `zhang2020:eq:pre_Q` | [`Zhang2020.eq18`](../../Zhang2020/Modularity.lean#L195) | – |
| `zhang2020:modularity-equivalence` | [`Zhang2020.logLik_eq_modularity`](../../Zhang2020/Modularity.lean#L219) | – |
| `zhang2020:modularity-equivalence` | [`Zhang2020.modularity_equivalence`](../../Zhang2020/Modularity.lean#L234) | – |
| `zhang2020:modularity-equivalence` | [`Zhang2020.modularity_order_reversed`](../../Zhang2020/Modularity.lean#L254) | – |
| `zhang2020:footnote-E` | [`Zhang2020.footnote_other_constant`](../../Zhang2020/Modularity.lean#L275) | – |
| `zhang2020:zhang-moore-statement` | [`Zhang2020.exists_rates_of_gamma`](../../Zhang2020/Modularity.lean#L313) | – |
| `zhang2020:obs1-other-theta-hat` | [`Zhang2020.obs1_theta_hat_eq`](../../Zhang2020/Modularity.lean#L428) | – |
| `zhang2020:obs1-unconstrained` | [`Zhang2020.obs1_uniform`](../../Zhang2020/Modularity.lean#L568) | – |
| `zhang2020:obs1-unconstrained` | [`Zhang2020.obs1_iff`](../../Zhang2020/Modularity.lean#L585) | – |
| `zhang2020:obs1-unconstrained` | [`Zhang2020.obs1_counterexample`](../../Zhang2020/Modularity.lean#L665) | – |
| `zhang2020:obs2-breakdown` | [`Zhang2020.obs2_breakdown`](../../Zhang2020/Modularity.lean#L969) | – |
| `zhang2020:obs2-ml-fixed-point` | [`Zhang2020.obs2_ml_fixed_point`](../../Zhang2020/Modularity.lean#L1041) | – |
| `zhang2020:obs2-newman-scheme` | [`Zhang2020.obs2_newman_insufficient`](../../Zhang2020/Modularity.lean#L1060) | – |
| `zhang2020:eq:sbm` | [`Zhang2020.eq1_hasSum`](../../Zhang2020/PlantedPartition.lean#L57) | – |
| `zhang2020:theta-hat-free` | [`Zhang2020.thetaHat_free`](../../Zhang2020/PlantedPartition.lean#L66) | – |
| `zhang2020:theta-hat-one` | [`Zhang2020.mean_blockEdges`](../../Zhang2020/PlantedPartition.lean#L93) | – |
| `zhang2020:theta-relative` | [`Zhang2020.theta_relative`](../../Zhang2020/PlantedPartition.lean#L117) | – |
| `zhang2020:eq3` | [`Zhang2020.eq3`](../../Zhang2020/PlantedPartition.lean#L424) | – |
| `zhang2020:theta-hat-disappears` | [`Zhang2020.mle_mean_eq`](../../Zhang2020/PlantedPartition.lean#L472) | – |
| `zhang2020:eq:pp_likelihood` | [`Zhang2020.eq5`](../../Zhang2020/PlantedPartition.lean#L507) | – |
| `zhang2020:eq6` | [`Zhang2020.eq6`](../../Zhang2020/PlantedPartition.lean#L520) | – |
| `zhang2020:assortative` | [`Zhang2020.mean_edgesIn_edgesOut`](../../Zhang2020/PlantedPartition.lean#L534) | – |
| `zhang2020:eq:mle_lin` | [`Zhang2020.eq7_eq8_eq9`](../../Zhang2020/PlantedPartition.lean#L682) | – |
| `zhang2020:eq10` | [`Zhang2020.eq10`](../../Zhang2020/PlantedPartition.lean#L781) | – |
| `zhang2020:uniform-freedom` | [`Zhang2020.uniform_solves_eq10`](../../Zhang2020/PlantedPartition.lean#L819) | – |
| `zhang2020:eq:mle_theta_alt` | [`Zhang2020.eq11`](../../Zhang2020/PlantedPartition.lean#L842) | – |
| `zhang2020:eq12` | [`Zhang2020.eq12_eq13`](../../Zhang2020/PlantedPartition.lean#L875) | – |
| `zhang2020:eq14` | [`Zhang2020.eq14`](../../Zhang2020/PlantedPartition.lean#L896) | – |
| `zhang2020:degrees-in-expectation` | [`Zhang2020.degrees_in_expectation_iff`](../../Zhang2020/PlantedPartition.lean#L919) | – |
| `zhang2020:degrees-in-expectation` | [`Zhang2020.degrees_in_expectation_const_iff`](../../Zhang2020/PlantedPartition.lean#L962) | – |
| `zhang2020:eq50` | [`Zhang2020.ringLogPosterior_eq`](../../Zhang2020/Resolution/Bayes.lean#L55) | – |
| `zhang2020:eq50` | [`Zhang2020.eq50`](../../Zhang2020/Resolution/Bayes.lean#L150) | – |
| `zhang2020:eq50` | [`Zhang2020.eq50_printed_false`](../../Zhang2020/Resolution/Bayes.lean#L218) | – |
| `zhang2020:eq51` | [`Zhang2020.eq51`](../../Zhang2020/Resolution/Bayes.lean#L274) | – |
| `zhang2020:eq52` | [`Zhang2020.eq52`](../../Zhang2020/Resolution/Bayes.lean#L424) | – |
| `zhang2020:scale-ln-N` | [`Zhang2020.scale_log`](../../Zhang2020/Resolution/Bayes.lean#L480) | – |
| `zhang2020:sparse-B1` | [`Zhang2020.sparse_B1`](../../Zhang2020/Resolution/Bayes.lean#L501) | – |
| `zhang2020:eq52` | [`Zhang2020.exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053) | – |
| `zhang2020:ring` | [`Zhang2020.ring_exists`](../../Zhang2020/Resolution/Modularity.lean#L156) | – |
| `zhang2020:ring` | [`Zhang2020.ring_stats`](../../Zhang2020/Resolution/Modularity.lean#L209) | – |
| `zhang2020:eq48` | [`Zhang2020.eq48`](../../Zhang2020/Resolution/Modularity.lean#L243) | – |
| `zhang2020:eq48` | [`Zhang2020.eq48_printed_ne`](../../Zhang2020/Resolution/Modularity.lean#L257) | – |
| `zhang2020:eq49` | [`Zhang2020.eq49`](../../Zhang2020/Resolution/Modularity.lean#L273) | – |
| `zhang2020:scale-sqrt-N` | [`Zhang2020.modularity_scale`](../../Zhang2020/Resolution/Modularity.lean#L332) | – |
| `zhang2020:merge` | [`Zhang2020.merge_iff`](../../Zhang2020/Resolution/Modularity.lean#L351) | – |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) finds every proof using the results that the paper's
derivation uses, except the differences recorded in [`docs/Zhang2020/route_differences.tsv`](route_differences.tsv), each
with its reason.

## 9. Not formalized

- The numerical and empirical results: Figs. 1 to 6, the comparisons of Section IV and Section V,
  and the description lengths quoted in the captions.
- The costs of the algorithm: `O(k_i)` per move and `O(N + E)` per sweep (Section III B). The
  locality of a move, on which they rest, is formalized ([`local_move`](../../Zhang2020/Bayes/Moves.lean#L72)).
- Informal statements with no precise mathematical content: that maximum likelihood inference of the
  planted partition model "is still prone to overfitting" (Section II A), that the approach "cannot
  find communities in fully random networks" because random data cannot be compressed (Section III),
  that `γ_true` would be "Bayes optimal" only with the true number of groups (Section IV), that the
  non-uniform model "should work better when the communities are sufficiently heterogeneous", and the
  sizes of the sets of parameters of the models (Section IV A).
- Claims about other works, cited for comparison: the resolution limit `O(√N)` of the SBM with
  noninformative priors and `O(N/ln N)` of the nested SBM (Peixoto 2013, 2014, 2017), the
  detectability threshold (footnote 4, Decelle et al. 2011), and the effect of `θ̂` on the marginal
  likelihood (footnote 1, Peixoto 2017).
- Moves that empty a group or create one (Section III): the local formula is stated for moves that
  keep the number of groups.
- The normalized maximum overlap distance of Eq. (56) is defined ([`overlapDistance`](../../Zhang2020/Empirical.lean#L49)); the paper makes
  no claim about it.

## 10. The paper in the literature

Searched on 2026-12-19: the APS page of the article, Crossref, arXiv, Semantic Scholar,
OpenCitations, OpenAlex (its listing of citing works was refused by its rate limit), the full texts
of the works below, and GitHub, the Lean Zulip and the Isabelle AFP for formalizations. Google
Scholar was not queried. The paper's own account of earlier work is its introduction and Section II A.

### Before the paper

- **The planted partition model.** Bui, Chaudhuri, Leighton and Sipser, Combinatorica 7, 171 (1987),
  Dyer and Frieze, J. Algorithms 10, 451 (1989), and Condon and Karp, Random Struct. Alg. 18, 116
  (2001) (all published) study the algorithmic recovery of planted bisections and partitions with
  fixed numbers and sizes of groups. The paper adds degree correction and infers the number of groups
  by Bayesian model selection.
- **The stochastic block model.** Holland, Laskey and Leinhardt, Social Networks 5, 109 (1983)
  (published), propose the stochastic blockmodel; the paper cites Wasserman and Anderson, Social
  Networks 9, 1 (1987), for it. [Karrer and Newman, PRE 83, 016107 (2011)](https://doi.org/10.1103/PhysRevE.83.016107)
  (published) introduce the Poisson degree-corrected SBM, the paper's Eq. (1).
- **Modularity.** Newman and Girvan, PRE 69, 026113 (2004), introduce modularity, which the paper
  cites through Newman, PNAS 103, 8577 (2006).
  [Reichardt and Bornholdt, PRE 74, 016110 (2006)](https://doi.org/10.1103/PhysRevE.74.016110)
  (published) introduce the resolution `γ` of the paper's Eq. (19).
- **The resolution limit.** [Fortunato and Barthélemy, PNAS 104, 36 (2007)](https://doi.org/10.1073/pnas.0605965104)
  (published) give, for `m` modules joined in a ring, `Q = 1 - m/L - 1/m`, maximal at `m* = √L`
  (their Eqs. 9 and 10), and show that two modules joined by single links merge when their internal
  link count is below `√(L/2)` (their Eq. 17). The paper's Eqs. (48) and (49) re-derive the first
  incorrectly (E12). [Lu, Cross and Szymanski](https://arxiv.org/abs/1902.04243) (arXiv February 2019;
  Information Sciences 525, 54 (2020)) bound the resolutions at which generalized modularity recovers
  SBM communities; the paper does not cite them.
- **Modularity as inference.** [Zhang and Moore, PNAS 111, 18144 (2014)](https://doi.org/10.1073/pnas.1409770111)
  (published) give, for each inverse temperature, degree-corrected SBM parameters with the Gibbs
  distribution of modularity. [Newman, PRE 94, 052315 (2016)](https://doi.org/10.1103/PhysRevE.94.052315)
  (published) shows that, at known rates and with expected counts `k_i k_j ω_rs/2m`, the
  log-likelihood of the degree-corrected planted partition model is generalized modularity up to an
  affine map, with `γ = (ω_in - ω_out)/(ln ω_in - ln ω_out)`, and proposes to alternate modularity
  maximization and re-estimation of the rates. The paper answers both (Section II A; E4, E5).
- **The Bayesian microcanonical SBM.** [Peixoto, PRE 95, 012317 (2017)](https://doi.org/10.1103/PhysRevE.95.012317)
  (published) gives the nonparametric microcanonical degree-corrected SBM, with a resolution limit
  `O(√N)` under noninformative priors and `O(N/ln N)` with nested priors; Peixoto (2019, a book
  chapter) reviews it. The paper builds on its priors and likelihood (Section 2).

### Concurrent work

Work that appeared on arXiv within about a year of the paper's first version (June 2020) and does
not cite it:

- [Legramanti, Rigon, Durante and Dunson](https://arxiv.org/abs/2007.08569) (arXiv July 2020; Ann.
  Appl. Stat. 16, 2369 (2022)) put Gibbs-type priors on partitions with an unrestricted block
  structure.

### Since the paper

- **Errata.** None found: the APS page links no erratum or comment, Crossref records no update of the
  DOI, and arXiv has only the three versions of June 2020. No citing work found points out an error
  in the paper's equations.
- **Implementation.** graph-tool's `PPBlockState` implements the uniform and non-uniform models.
- **Uses and tests.** [Peixoto, "Descriptive vs. inferential community detection"](https://arxiv.org/abs/2112.00183)
  (2021; Cambridge Elements, 2023) and [Peixoto and Kirkley](https://arxiv.org/abs/2210.09186)
  (PRE 108, 024309 (2023)) develop the critique of the equivalence with modularity, and compare the
  description lengths of the models on empirical networks.
  [Chodrow, Veldt and Benson](https://arxiv.org/abs/2101.09611) (Sci. Adv. 7, eabh1303 (2021)) carry
  the caveat on groups of equal volume to hypergraph modularity.
  [Aref, Mostajabdaveh and Chheda](https://arxiv.org/abs/2209.04562) (PRE 110, 044315 (2024)) report
  that on synthetic benchmarks the partitions of modularity maximizers reach lower median
  description lengths than those of graph-tool's planted partition model.
  [Park et al.](https://arxiv.org/abs/2408.10464) (2024) find that most clusters of the SBM that
  graph-tool selects are internally disconnected on large real networks, and
  [Vu-Le, Park, Chen and Warnow](https://doi.org/10.1007/s41109-025-00747-2) (Applied Network Science
  11, 2 (2025)) report that every graph-tool SBM, the flat planted partition model included (62.5% on
  average on non-bipartite real networks, the lowest share), returns mostly internally disconnected
  clusters.
- **Related models.** [Jiang and Tokdar, "Consistent Bayesian community detection"](https://arxiv.org/abs/2101.06531)
  (arXiv January 2021; preprint) claim posterior consistency for the number of communities under a
  prior on diagonally dominant, that is assortative, block matrices.
  [Amongero and De Blasi](https://arxiv.org/abs/2506.19576) (arXiv 2025, preprint) enforce
  assortativity through the prior with an unknown number of blocks;
  [Papamichalis and Ruane](https://arxiv.org/abs/2601.02828) (arXiv 2026, preprint) claim evidence
  thresholds for collapsed block models, among them a resolution limit for planted partitions under a
  conjugate model: merging the communities in pairs is preferred once their number exceeds a
  `K_res` of order `√(n/log n)`, that is `ν/log ν` at community size `ν` (their Theorem 4.5 and
  Corollary 4.6), and say that the paper does not quantify
  the cost of its assortative constraint when the data violate it. Jiang and Tokdar, and Amongero
  and De Blasi, do not cite the paper.

### Formalizations

None found of the paper, of the planted partition or stochastic block model, of modularity or of the
resolution limit, in Lean, Coq, Isabelle or HOL, outside the collection to which this
formalization belongs (formal-network-science, whose other repositories formalize other papers on
graph-tool's stochastic block models).

## 11. What's next

### Open directions

- **The scale of the Bayesian planted partition model beyond the ring.**
  [`exact_maximizer`](../../Zhang2020/Resolution/Bayes.lean#L1053) locates the maximum of the
  posterior for the construction of Section IV A. Read on one network
  ([`pairMerge_logPosterior`](../../Zhang2020/Resolution/Merge.lean#L164)), the same log-posterior
  also locates where the planted partition of the construction loses to its merge in pairs: at fixed
  `⟨k⟩ > 2`, for groups below about `ln N/(2a ln 2)` nodes, `a = (⟨k⟩ - 2)/2`, that is `1/(2 ln 2) ≈
  0.72` times the paper's `N/B*`, where the cycle rank `m - n + 1` of a module falls below about `½
  log₂(B n (m + 1))` (non-uniform model; by Stirling's formula with explicit remainders; not checked
  in Lean). Whether the planted partition is then the maximum over all partitions of the network,
  and not only over merges of consecutive groups, is open. A statement for general sparse networks
  with planted assortative communities, the number of groups that the posterior prefers as a
  function of `N`, `⟨k⟩` and the mixing, would turn the paper's "no resolution limit" into a theorem
  about the model rather than about one construction. Papamichalis and Ruane (2026, Theorem 4.5 and
  Corollary 4.6) claim a limit of order `√(n/log n)` communities for planted partitions under a
  conjugate model with a parameter for every pair of blocks; the degree-corrected, microcanonical
  model of the paper remains open.
- **Random networks.** The paper says that the method cannot find communities in fully random
  networks (Section III and the Conclusion), since random data cannot be compressed. For which
  random graphs, and which degree sequences, the one-group partition is the posterior mode of the
  planted partition model is open.
- **When maximum likelihood and modularity agree.** [`obs1_iff`](../../Zhang2020/Modularity.lean#L585) characterizes the partitions for which
  the unconstrained fit gives `θ* = k/√(2E)`: uniform ones and those of zero modularity. A
  characterization of the partitions at which the maximum likelihood fit of the planted partition
  model is modularity's, for some `γ`, over all partitions, would settle the question of Section II A.
- **Consistency of the Bayesian estimator.** van der Pas and van der Vaart, Bayesian Analysis 13, 767
  (2018), prove that the posterior mode of the Bayesian SBM with a known number of groups recovers the
  planted partition when the expected degree grows at least like `log² n`. Whether the maximum a
  posteriori partition of the degree-corrected microcanonical planted partition model, with an
  unknown number of groups, recovers the planted partition of networks sampled from it, and at which
  densities, is open; the paper's Fig. 1 shows it numerically.
- **The model on simple graphs.** The marginal likelihoods allow self-loops and multiple edges. A
  version normalized over simple graphs, which graph-tool's dense formulations approximate, would
  change the counts of Eqs. (29) and (37).

### Simpler proofs

- **Eqs. (7) to (9) and the counterexample of E5.** The log-likelihood of Eq. (5) is concave in
  `(ln θ, ln λ_in, ln λ_out)`: its terms are linear, or minus sums of exponentials of linear forms.
  So every positive solution of Eqs. (7) to (9) is a global maximizer, and with [`obs1_iff`](../../Zhang2020/Modularity.lean#L585) every
  uniform or zero-modularity partition has `θ* = k/√(2E)` as a maximum likelihood estimate. This
  would replace the inequality proof of [`obs1_counterexample`](../../Zhang2020/Modularity.lean#L665). Not checked in Lean.
- **The normalization of Eqs. (37) and (41) without Peixoto (2017).** Both use the microcanonical
  likelihood and the degree prior only through
  `∑_{A : e(A) = e} P(A | e, k(A), b) P(k(A) | e, b) = 1`, which follows from the normalization of the
  Poisson model (Eq. (1)), the Dirichlet moment and the uniqueness of the coefficients of a power
  series in several variables. Not checked in Lean.
- **Eq. (49).** `f(√(γE)) - f(x) = (x - √(γE))²/(Ex)` for `f(x) = 1 - x/E - γ/x` gives the maximum and its
  uniqueness at once. The formal proof follows the paper's derivative. Not checked in Lean.

### The formalization

- The paper's degrees, numbers of edges, group sizes, block counts and block degrees are those of the
  multigraphs of the collection's root library, `NetworkScience` ([`Zhang2020/NetworkCore.lean`](../../Zhang2020/NetworkCore.lean)).
  The library computes with its own definitions, which the Challenge needs; stating its lemmas on the
  root library's multigraphs would let other papers reuse them.
- The likelihood of Eq. (1), the prior on `θ` of Eq. (24), the partition prior's count of Eq. (22)
  and the microcanonical likelihood of Eq. (29) are those of NetSciSbm, the library of the family of
  the stochastic block model ([`dcsbmLikelihood_eq_exp_mul_prod_pow`](../../Zhang2020/PoissonModel.lean#L240), [`thetaPrior_eq_simplexPrior`](../../Zhang2020/Bayes/SimplexPrior.lean#L31),
  [`microLikelihood_eq_netSciSbm`](../../Zhang2020/Bayes/Microcanonical.lean#L206)). The change of the group sizes, block counts and block degrees
  when one node moves, on which the local formula of Section III rests, is NetSciSbm's
  ([`NetworkScience.Multigraph.Directed.blockEdges_update_add`](https://github.com/formal-network-science/lean4-netsci-sbm/blob/be7214ed6f0260fc6e52d0ed469b43dd8a02f63e/NetSciSbm/Blocks/Move.lean#L121)). The normalization of the degree
  prior, Eq. (33), is proved here.
- [`Zhang2020/Basic`](../../Zhang2020/Basic) holds general mathematics that Mathlib lacks: aperiodic matrices, the logarithm of a
  binomial coefficient, the counts of tuples with given sums and the Poisson laws of a real
  parameter (its README says where each could go). The Gamma integral of `x^n e^{-ax}`, Stirling's
  bounds with explicit remainders, the sums of products of summable families over a finite index and
  the Metropolis–Hastings kernel are general lemmas of NetSciSbm.
  [`Zhang2020/External/Feller1968`](../../Zhang2020/External/Feller1968) states the convergence theorem for finite irreducible aperiodic Markov chains and
  proves it from the package MarkovChains; [`Zhang2020/External/Hastings1970`](../../Zhang2020/External/Hastings1970) holds the
  Metropolis–Hastings chain, which other formalizations of samplers can reuse.
