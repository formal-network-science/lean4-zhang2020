# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them
(`Combinatorics/`, `Probability/`, … in `Zhang2020/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib and lean4-netsci's
`NetworkScience/ForMathlib/`.

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).

| Module | Contents | Home in Mathlib |
| --- | --- | --- |
| `Algebra/BigOperators/FinPairsLt.lean` | a product over all pairs of `Fin n` as the pairs `i < j` of `f i j * f j i` times the diagonal; a symmetric double sum as its diagonal plus twice its sum over `i < j`; `∑_{r<s} c_r c_s`; the `C(n, 2)` pairs `r < s` and the products over them as a subtype; the pairs in a common fiber of a map, and the squares of the sums over the fibers | `Mathlib/Algebra/BigOperators/Fin.lean` |
| `Analysis/SpecialFunctions/LogAsymptotics.lean` | eventual bounds at infinity: `N / log N` above any constant, `P + Q log log N ≤ δ log N`, `R + S log N ≤ δ N` | `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean`, `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean` |
| `Analysis/SpecialFunctions/LogFactorial.lean` | two-sided bounds on `log n!` from Stirling's formula, and `log C(a, b)` through log factorials | `Mathlib/Analysis/SpecialFunctions/Stirling.lean` |
| `Analysis/SpecialFunctions/MulLog.lean` | the derivative of `f log f`, and elementary bounds on `x log x`, on `log B - log (B - 1)` and on `log 2`, `log 3` | `Mathlib/Analysis/SpecialFunctions/Log/NegMulLog.lean` |
| `Analysis/SpecialFunctions/PowMulExp.lean` | the integrals of `x^n e^{-a x}` over `(0, ∞)`, and against the exponential density of mean `m` | `Mathlib/Analysis/SpecialFunctions/Gamma/Basic.lean` |
| `Combinatorics/Compositions.lean` | the tuples of naturals with a given sum on any finite set (stars and bars), the compositions of `n` into positive parts, and the tuples with given sums over the fibers of a map | `Mathlib/Algebra/Order/Antidiag/` |
| `Combinatorics/Multinomial.lean` | the tuples of naturals with a given sum (stars and bars), the multinomial theorem with unit weights, the halves of a tuple of even numbers, and the factorials over a set of at most one element | `Mathlib/Algebra/Order/Antidiag/`, `Mathlib/Data/Nat/Choose/Multinomial.lean` |
| `MeasureTheory/Integral/DirichletFintype.lean` | the Dirichlet integral with natural exponents over the simplex of any finite index type | `Mathlib/Probability/Distributions/` |
| `MeasureTheory/PiCurry.lean` | currying functions on a sigma type of finite types preserves Lebesgue measure | `Mathlib/MeasureTheory/Constructions/Pi.lean` |
| `Probability/MarkovChain/Convergence.lean` | the convergence of the powers of an irreducible aperiodic stochastic matrix to its stationary distribution | `Mathlib/LinearAlgebra/Matrix/Stochastic.lean`, next to `Mathlib/LinearAlgebra/Matrix/Irreducible/` |
| `Probability/PoissonPMFReal.lean` | the Poisson mass function of a real parameter, and the products of Poisson laws over a finite type: their sum and the mean of a coordinate | `Mathlib/Probability/Distributions/Poisson/` |
| `Topology/InfiniteSumPi.lean` | the sum over the functions `ι → ℕ` of products of nonnegative summable families | `Mathlib/Topology/Algebra/InfiniteSum/Real.lean` |

The general lemmas that other papers of the collection also use are in lean4-netsci's
`NetworkScience/ForMathlib/`: the Poisson laws, Poisson splitting, sums over the pairs of `Fin n`,
the pairings of a finite set and the Dirichlet law.
