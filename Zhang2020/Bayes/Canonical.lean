module

public import Zhang2020.Bayes.Priors
public import Zhang2020.BlockCounts
public import Zhang2020.Basic.Analysis.SpecialFunctions.PowMulExp
public import Zhang2020.Bayes.SimplexPrior

/-! # Section III: the marginal likelihood of the canonical planted partition model

The integral of Eq. (21) with the priors of Eqs. (23) to (26), and its value, Eq. (27). -/

@[expose] public section

namespace Zhang2020

open Finset MeasureTheory

variable {N B : ℕ}

/-- `P(A | λ̄, b)`, the marginal likelihood of Eq. (21) (`zhang2020:eq:pp_marginal`) with the priors
of Eqs. (24) to (26): the likelihood of Eq. (5) integrated over `θ` against the uniform prior on the
simplices and over `λ_in`, `λ_out` against the exponential priors of means `2 λ̄` and `λ̄`. -/
noncomputable def canonicalMarginal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (lbar : ℝ) : ℝ :=
  ∫ lin in Set.Ioi 0, ∫ lout in Set.Ioi 0,
    (∫ θ, dcsbmLikelihood A (ppRates lin lout) θ b ∂(thetaPrior b)) *
      expDensity (2 * lbar) lin * expDensity lbar lout

/-- The right side of Eq. (27):
`e_in! e_out! / (2 λ̄² [B/2 + 1/(2λ̄)]^{e_in+1} [C(B,2) + 1/λ̄]^{e_out+1})
  ∏_r (n_r-1)!/(e_r+n_r-1)! ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def canonicalFormula (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (lbar : ℝ) : ℝ :=
  (edgesIn A b).factorial * (edgesOut A b).factorial /
      (2 * lbar ^ 2 * ((B : ℝ) / 2 + 1 / (2 * lbar)) ^ (edgesIn A b + 1) *
        ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) *
    (∏ r, ((groupSize b r - 1).factorial : ℝ) /
      (blockDegree A b r + groupSize b r - 1).factorial) *
    ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)

/-- The integral over `θ` of the likelihood of Eq. (5) against the prior of Eq. (24): on its
support `θ̂_r = 1`, and the integral of `∏_i θ_i^{k_i}` is the moment of the prior. -/
theorem integral_ppLikelihood (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lin lout : ℝ) :
    ∫ θ, dcsbmLikelihood A (ppRates lin lout) θ b ∂(thetaPrior b) =
      ((∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)) *
      (lin ^ edgesIn A b * Real.exp (-((B : ℝ) / 2 * lin))) *
      (lout ^ edgesOut A b * Real.exp (-((B.choose 2 : ℝ) * lout))) := by
  have hsupp : ∀ᵐ θ ∂(thetaPrior b), dcsbmLikelihood A (ppRates lin lout) θ b =
      (Real.exp (-((B.choose 2 : ℝ) * lout)) * lout ^ edgesOut A b *
        Real.exp (-((B : ℝ) / 2 * lin)) * lin ^ edgesIn A b / adjFactorial A) *
        ∏ i, θ i ^ degree A i := by
    filter_upwards [(eq24 b).2] with θ hθ
    have h1 : ∀ r, thetaHat θ b r = 1 := fun r => hθ.2 r (groupSize_pos_of_surjective hb r)
    rw [eq5 A hA, ppLikelihood, thetaHatCross_eq_of_thetaHat_eq_one h1,
        thetaHatSq_eq_of_thetaHat_eq_one h1,
      mul_comm lout, show lin * (B : ℝ) / 2 = (B : ℝ) / 2 * lin by ring]
    ring
  rw [integral_congr_ae hsupp, integral_const_mul, integral_prod_pow_thetaPrior,
    prod_moment_degree_eq]
  ring

/-- **Equation (27)** (`zhang2020:eq:pp_canonical`): the integral of Eq. (21) is
`e_in! e_out! / (2 λ̄² [B/2 + 1/(2λ̄)]^{e_in+1} [C(B,2) + 1/λ̄]^{e_out+1})
  ∏_r (n_r-1)!/(e_r+n_r-1)! ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`, for a partition into `B`
nonempty groups. -/
theorem eq27 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    canonicalMarginal A b lbar = canonicalFormula A b lbar := by
  set M : ℝ := (∏ r, ((groupSize b r - 1).factorial : ℝ) /
      (blockDegree A b r + groupSize b r - 1).factorial) *
    ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)
  have h2l : 0 < 2 * lbar := by positivity
  -- The integrals over `λ_in` and `λ_out` against their exponential priors.
  have hin : ∫ lin in Set.Ioi 0, lin ^ edgesIn A b * Real.exp (-((B : ℝ) / 2 * lin)) *
      expDensity (2 * lbar) lin =
        (edgesIn A b).factorial / (2 * lbar * ((B : ℝ) / 2 + 1 / (2 * lbar)) ^ (edgesIn A b + 1)) :=
    Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi _ (by positivity) h2l
  have hout : ∫ lout in Set.Ioi 0, lout ^ edgesOut A b *
      Real.exp (-((B.choose 2 : ℝ) * lout)) * expDensity lbar lout =
        (edgesOut A b).factorial / (lbar * ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) :=
    Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi _ (by positivity) hl
  have hsplit : ∀ lin lout : ℝ,
      (∫ θ, dcsbmLikelihood A (ppRates lin lout) θ b ∂(thetaPrior b)) *
          expDensity (2 * lbar) lin * expDensity lbar lout =
        (M * (lin ^ edgesIn A b * Real.exp (-((B : ℝ) / 2 * lin)) * expDensity (2 * lbar) lin)) *
          (lout ^ edgesOut A b * Real.exp (-((B.choose 2 : ℝ) * lout)) * expDensity lbar lout) := by
    intro lin lout
    rw [integral_ppLikelihood A hA b hb]
    ring
  unfold canonicalMarginal
  simp_rw [hsplit, integral_const_mul, hout, integral_mul_const, integral_const_mul, hin]
  have hX : 0 < (B : ℝ) / 2 + 1 / (2 * lbar) := by positivity
  have hY : 0 < (B.choose 2 : ℝ) + 1 / lbar := by positivity
  unfold canonicalFormula
  field_simp
  ring

end Zhang2020
