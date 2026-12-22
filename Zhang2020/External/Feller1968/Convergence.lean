module

public import Zhang2020.Basic.Probability.MarkovChain.Aperiodic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Real.Lemmas
import MarkovChains.Convergence.Basic
import MarkovChains.Period.Basic

/-! # Feller (1968): the convergence of finite irreducible aperiodic Markov chains

W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., Wiley,
1968, Section XV.7.

The transition matrix of a Markov chain on a finite set is a row-stochastic matrix `P`. If `P` is
irreducible and aperiodic, the rows of `P ^ n` converge to the stationary distribution: the law of
the chain after `n` steps, from any start, tends to it.

The statement is `tendsto_pow_apply`, proved from `MarkovChain.tendsto_pow_apply` of the package
MarkovChains (lean4-markov-chains). -/

@[expose] public section

open Filter Topology Matrix

namespace External.Feller1968

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The return times to any one state of an aperiodic matrix have greatest common divisor `1`, so
the lengths of all its circuits do: `P.IsCircuitGcd 1`, in the terms of the package MarkovChains. -/
private lemma isCircuitGcd_one [Nonempty S] {P : Matrix S S ℝ} (hap : P.IsAperiodic) :
    P.IsCircuitGcd 1 := fun d =>
  ⟨fun hd => by
    obtain ⟨i⟩ := ‹Nonempty S›
    obtain rfl := hap i d fun k hk hpos => hd k ⟨hk, i, hpos⟩
    exact dvd_rfl,
   fun hd k _ => hd.trans (one_dvd k)⟩

/-- **The convergence theorem for finite Markov chains** (Feller 1968, Section XV.7): for an
irreducible aperiodic row-stochastic matrix `P` with a stationary distribution `π` (`π P = π`,
`π ≥ 0`, `∑ π = 1`), every entry `(P ^ n) x y` tends to `π y`.

Proof, from the package MarkovChains. An irreducible nonnegative matrix whose circuits have lengths
of greatest common divisor `1` is primitive: some power has all its entries positive
(`Matrix.isPrimitive_iff_isIrreducible_and_isCircuitGcd_one`; the return times to a state form a
numerical semigroup, which contains every large number). Aperiodicity gives this condition at any
one state. For a primitive row-stochastic matrix, `(P ^ n) x y` tends to `π y`
(`MarkovChain.tendsto_pow_apply`, by Doeblin's contraction: some power of `P` contracts the vectors
of total mass zero, among them the law concentrated at `x` minus `π`). -/
theorem tendsto_pow_apply (P : Matrix S S ℝ)
    (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) (hap : P.IsAperiodic) (π : S → ℝ)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : π ᵥ* P = π) (x y : S) :
    Tendsto (fun n => (P ^ n) x y) atTop (𝓝 (π y)) := by
  have : Nonempty S := ⟨x⟩
  have hprim : P.IsPrimitive := (isPrimitive_iff_isIrreducible_and_isCircuitGcd_one
    fun _ _ => nonneg_of_mem_rowStochastic hP).2 ⟨hirr, isCircuitGcd_one hap⟩
  exact MarkovChain.tendsto_pow_apply hP hprim ⟨hπ0, hπ1, hπ⟩ x y

end External.Feller1968
