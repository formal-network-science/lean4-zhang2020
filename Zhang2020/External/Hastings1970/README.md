# Hastings 1970: the Metropolis–Hastings chain

W. K. Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
Biometrika 57, 97–109 (1970), <https://doi.org/10.1093/biomet/57.1.97>, generalizing N. Metropolis,
A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller and E. Teller, *Equation of state calculations by
fast computing machines*, J. Chem. Phys. 21, 1087 (1953).

## Statements

`MetropolisHastings.lean`, namespace `External.Hastings1970`, on a finite set of states:

| Lean | Statement |
| --- | --- |
| `acceptance` | the acceptance probability `min(1, π(y) q(y, x) / (π(x) q(x, y)))` |
| `mhKernel` | the transition matrix: propose with `q`, accept with `acceptance`, otherwise stay |
| `detailed_balance` | `π(x) P(x, y) = π(y) P(y, x)` for a positive target `π` |
| `mhKernel_stationary` | `P` is row-stochastic and `π P = π` |
| `tendsto_mhKernel_pow` | `(P ^ n) x y → π y` for a proposal that is irreducible, aperiodic, and proposes the reverse of each move it proposes |

## How the papers use it

Zhang and Peixoto (2020), Section III B, sample the posterior over partitions with Metropolis–Hastings
moves and cite Refs. [Metropolis 1953, Hastings 1970] for the convergence of the chain to the
posterior when the proposals are ergodic and aperiodic. Hastings himself proves detailed balance
and stationarity, cites the theory of Markov chains for the long-run behaviour, and leaves
irreducibility to each application. The state space is the finite set of labelled partitions, and
the target is the posterior, which is positive.

## The argument

Detailed balance is Hastings's Eq. (4), which he verifies for a general symmetric `s_ij` from the
symmetry of `s_ij π_i q_ij`; for `x ≠ y` both sides are `min(π(x) q(x, y), π(y) q(y, x))`.
Stationarity follows by summing detailed balance over `x`. Both are proved in NetSciSbm
(`ProbabilityTheory.MetropolisHastings`), for proposals whose rows sum to at most `1`.
Convergence combines it with the convergence theorem for finite irreducible aperiodic chains
(`External.Feller1968.tendsto_pow_apply`, in [`Feller1968/`](../Feller1968)): when
`q(x, y) > 0 ↔ q(y, x) > 0` and `π > 0`, the chain has a positive entry wherever the proposal has
one, so it inherits the proposal's irreducibility and aperiodicity.
