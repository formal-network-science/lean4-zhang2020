# Feller 1968: the convergence of finite Markov chains

W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley,
New York, 1968, Section XV.7.

## Statements

`Convergence.lean`, namespace `External.Feller1968`, on a finite set of states:

| Lean | Statement |
| --- | --- |
| `tendsto_pow_apply` | `(P ^ n) x y → π y` for an irreducible aperiodic row-stochastic matrix `P` and a stationary distribution `π` of `P` (`π ≥ 0`, `∑ π = 1`, `π P = π`) |

Aperiodicity is `Matrix.IsAperiodic`, in
[`Zhang2020/Basic/Probability/MarkovChain/Aperiodic.lean`](../../Basic/Probability/MarkovChain/Aperiodic.lean): at every state, the return times
have greatest common divisor `1`.

## How the paper uses it

Zhang and Peixoto (2020), Section III B, sample the posterior over partitions with
Metropolis–Hastings moves and rely on the convergence of the chain to the posterior. The
convergence of the Metropolis–Hastings chain, `External.Hastings1970.tendsto_mhKernel_pow`, applies
this theorem to the chain's transition matrix.

## The argument

The theorem is proved from the package MarkovChains
([lean4-markov-chains](https://github.com/vltanh/lean4-markov-chains)). An irreducible nonnegative
matrix whose circuits have lengths of greatest common divisor `1` is primitive, some power of it
having all its entries positive (`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`: the
return times to a state form a numerical semigroup, which contains every large number). The powers
of a primitive row-stochastic matrix converge to its stationary law (`MarkovChain.tendsto_pow_apply`,
by Doeblin's contraction: some power of the matrix contracts the vectors of total mass zero, among
them the law concentrated at `x` minus `π`). Aperiodicity at any one state gives the condition on
the circuits.
