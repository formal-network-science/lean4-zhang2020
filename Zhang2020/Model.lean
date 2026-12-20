module

public import Zhang2020.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Filter.Extr

/-! # The models of Section II, and their notation

The quantities of the paper that the Challenge does not use: `θ̂_r` (Eq. (2)), the likelihood of the
planted partition model in the form of Eq. (5), the non-uniform likelihood of Eq. (A1), and the mean
of a function of the multigraph under the Poisson degree-corrected stochastic block model of
Eq. (1). -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- `θ̂_r = ∑_i θ_i δ_{b_i,r}`, Eq. (2) (`zhang2020:eq2`). -/
noncomputable def thetaHat (θ : Fin N → ℝ) (b : Fin N → Fin B) (r : Fin B) : ℝ :=
  ∑ i with b i = r, θ i

/-- `∑_{r<s} θ̂_r θ̂_s`. -/
noncomputable def thetaHatCross (θ : Fin N → ℝ) (b : Fin N → Fin B) : ℝ :=
  ∑ r, ∑ s with r < s, thetaHat θ b r * thetaHat θ b s

/-- `∑_r θ̂_r²`. -/
noncomputable def thetaHatSq (θ : Fin N → ℝ) (b : Fin N → Fin B) : ℝ :=
  ∑ r, thetaHat θ b r ^ 2

/-- The likelihood of the planted partition model in the form of Eq. (5)
(`zhang2020:eq:pp_likelihood`):
`e^{-λ_out ∑_{r<s} θ̂_r θ̂_s} λ_out^{e_out} e^{-λ_in ∑_r θ̂_r²/2} λ_in^{e_in} ∏_i θ_i^{k_i}
  / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def ppLikelihood (A : Fin N → Fin N → ℕ) (lin lout : ℝ) (θ : Fin N → ℝ)
    (b : Fin N → Fin B) : ℝ :=
  Real.exp (-(lout * thetaHatCross θ b)) * lout ^ edgesOut A b *
    Real.exp (-(lin * thetaHatSq θ b / 2)) * lin ^ edgesIn A b *
    (∏ i, θ i ^ degree A i) / adjFactorial A

/-- The likelihood of the non-uniform planted partition model in the form of Eq. (A1)
(`zhang2020:eqA1`):
`e^{-ω ∑_{r<s} θ̂_r θ̂_s} ω^{e_out} ∏_r e^{-λ_r θ̂_r²/2} λ_r^{e_rr/2} ∏_i θ_i^{k_i}
  / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def nuppLikelihood (A : Fin N → Fin N → ℕ) (lam : Fin B → ℝ) (ω : ℝ)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) : ℝ :=
  Real.exp (-(ω * thetaHatCross θ b)) * ω ^ edgesOut A b *
    (∏ r, Real.exp (-(lam r * thetaHat θ b r ^ 2 / 2)) * lam r ^ (blockEdges A b r r / 2)) *
    (∏ i, θ i ^ degree A i) / adjFactorial A

/-- The mean of `f(A)` under the Poisson degree-corrected stochastic block model of Eq. (1):
`∑_A f(A) P(A | λ, θ, b)`, over the multigraphs on `Fin N`. -/
noncomputable def dcsbmMean (f : (Fin N → Fin N → ℕ) → ℝ) (lam : Fin B → Fin B → ℝ)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) : ℝ :=
  ∑' A : {A : Fin N → Fin N → ℕ // IsMultigraph A}, f A.1 * dcsbmLikelihood A.1 lam θ b

end Zhang2020
