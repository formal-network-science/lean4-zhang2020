module

public import Zhang2020.External.Feller1968.Convergence
public import NetSciSbm.ForMathlib.Probability.MetropolisHastings
import NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible

/-! # The Metropolis–Hastings chain

Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
Biometrika 57, 97 (1970), Section 2.2, generalizing Metropolis, Rosenbluth, Rosenbluth, Teller and
Teller, J. Chem. Phys. 21, 1087 (1953): from the state `x`, propose `y` with probability `q(x, y)`
and accept it with probability `min(1, π(y) q(y, x) / (π(x) q(x, y)))`, otherwise stay at `x`
(Hastings's Eqs. (5) and (6), with Metropolis's choice `s^(M)`). Hastings shows that the chain
satisfies detailed balance with respect to `π` (his Eq. (4)), so that `π` is stationary; for its
long-run behaviour he cites the theory of Markov chains and leaves irreducibility to each
application. The convergence below combines detailed balance with the convergence theorem for
finite irreducible aperiodic chains. -/

@[expose] public section

open Filter Topology Finset Matrix

namespace External.Hastings1970

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The acceptance probability `min(1, π(y) q(y, x) / (π(x) q(x, y)))` (Hastings 1970, Eq. (6) with
Metropolis's choice `s^(M)`). -/
noncomputable def acceptance (π : S → ℝ) (q : Matrix S S ℝ) (x y : S) : ℝ :=
  min 1 (π y * q y x / (π x * q x y))

/-- The Metropolis–Hastings transition matrix (Hastings 1970, Eq. (5)): `q(x, y)` times the
acceptance for `y ≠ x`, and the rest of the mass at `x`. -/
noncomputable def mhKernel (π : S → ℝ) (q : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y => if x = y then 1 - ∑ z with z ≠ x, q x z * acceptance π q x z
    else q x y * acceptance π q x y

/-- The transition matrix is the kernel of the library of the family. -/
private lemma mhKernel_eq (π : S → ℝ) (q : Matrix S S ℝ) :
    mhKernel π q = ProbabilityTheory.MetropolisHastings.kernel π q := by
  funext x y
  simp only [mhKernel, Finset.filter_ne']
  rfl

/-- **Detailed balance** (Hastings 1970, Section 2.2, Eq. (4)): `π(x) P(x, y) = π(y) P(y, x)`, for a positive
target and a nonnegative proposal. -/
theorem detailed_balance (π : S → ℝ) (hπ : ∀ x, 0 < π x) (q : Matrix S S ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (x y : S) :
    π x * mhKernel π q x y = π y * mhKernel π q y x := by
  simp only [mhKernel_eq]
  exact ProbabilityTheory.MetropolisHastings.mul_kernel_comm hπ hq x y

/-- The Metropolis–Hastings matrix of a row-stochastic proposal is row-stochastic, and the target is
stationary (Hastings 1970, Section 2.2). -/
theorem mhKernel_stationary (π : S → ℝ) (hπ : ∀ x, 0 < π x) (q : Matrix S S ℝ)
    (hq : q ∈ Matrix.rowStochastic ℝ S) :
    mhKernel π q ∈ Matrix.rowStochastic ℝ S ∧ π ᵥ* mhKernel π q = π := by
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y => nonneg_of_mem_rowStochastic hq
  have hq1 : ∀ x, ∑ y, q x y ≤ 1 := fun x => (sum_row_of_mem_rowStochastic hq x).le
  rw [mhKernel_eq]
  exact ⟨ProbabilityTheory.MetropolisHastings.kernel_mem_rowStochastic hπ hq0 hq1,
    ProbabilityTheory.MetropolisHastings.vecMul_kernel hπ hq0 hq1⟩

/-- **The Metropolis–Hastings chain converges to its target**: for a positive target distribution and
a row-stochastic proposal that is irreducible and aperiodic and can propose the reverse of each move
it proposes (`q(x, y) > 0 ↔ q(y, x) > 0`), `(P ^ n) x y` tends to `π y`. The chain has a positive
entry wherever the proposal has one, so it inherits the proposal's irreducibility and aperiodicity,
and the convergence theorem for finite chains
(`External.Feller1968.tendsto_pow_apply`) applies with the stationary `π` of
`mhKernel_stationary`. -/
theorem tendsto_mhKernel_pow (π : S → ℝ) (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    (q : Matrix S S ℝ) (hq : q ∈ Matrix.rowStochastic ℝ S) (hirr : q.IsIrreducible)
    (hap : q.IsAperiodic) (hrev : ∀ x y, 0 < q x y ↔ 0 < q y x) (x y : S) :
    Tendsto (fun n => (mhKernel π q ^ n) x y) atTop (𝓝 (π y)) := by
  obtain ⟨hP, hstat⟩ := mhKernel_stationary π hπ q hq
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y => nonneg_of_mem_rowStochastic hq
  have hP0 : ∀ x y, 0 ≤ mhKernel π q x y := fun x y => nonneg_of_mem_rowStochastic hP
  -- the chain has a positive entry wherever the proposal has one
  have hpos : ∀ x y, 0 < q x y → 0 < mhKernel π q x y := fun x y hxy => by
    rw [mhKernel_eq]
    exact ProbabilityTheory.MetropolisHastings.kernel_pos hπ hq0
      (fun x => (sum_row_of_mem_rowStochastic hq x).le) hxy ((hrev x y).1 hxy)
  have hpow (k i j) (h : 0 < (q ^ k) i j) := pow_apply_pos_map id hq0 hP0 hpos h
  -- so it inherits the irreducibility and the aperiodicity of the proposal
  refine External.Feller1968.tendsto_pow_apply _ hP ?_ ?_ π (fun x => (hπ x).le) hπ1 hstat x y
  · refine (isIrreducible_iff_exists_pow_pos hP0).2 fun i j => ?_
    obtain ⟨k, hk, h⟩ := (isIrreducible_iff_exists_pow_pos hq0).1 hirr i j
    exact ⟨k, hk, hpow k i j h⟩
  · exact fun i d hd => hap i d fun k hk h => hd k hk (hpow k i i h)

end External.Hastings1970
