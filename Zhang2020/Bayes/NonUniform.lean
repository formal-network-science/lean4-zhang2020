module

public import Zhang2020.Bayes.Microcanonical
public import Zhang2020.BlockCounts
public import NetSciSbm.ForMathlib.MeasureTheory.ExpDensity
public import Zhang2020.Bayes.SimplexPrior
public import Zhang2020.Bayes.Counting

/-! # Section III A and Appendix A: the non-uniform planted partition model

The rates of Eq. (40), the likelihood of Eq. (A1), its marginal over the parameters (Eq. (A2)), the
microcanonical form (Eq. (A3)), the nonparametric priors of Eqs. (A4) and (A5), and the marginal
likelihood of Eqs. (A6) and (41).

The paper prints Eq. (A2) without the factors `(2 λ̄)^B λ̄` and `∏_r (n_r - 1)!/(e_r + n_r - 1)!` that
the integral gives, and with `λ` for `λ̄`; and Eq. (A3) with a factor `P(E)` and with `e_rr` for
`e_rr/2` in the exponents of `P({e_rr} | λ̄, b)`. The statements below are the corrected ones. -/

@[expose] public section

namespace Zhang2020

open Finset MeasureTheory

variable {N B : ℕ}

/-! ### The likelihood of Eq. (A1) -/

/-- `∑_ij f(b_i, b_j) θ_i θ_j = ∑_rs f(r, s) θ̂_r θ̂_s`. -/
private lemma sum_sum_group (f : Fin B → Fin B → ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    ∑ i, ∑ j, f (b i) (b j) * (θ i * θ j) =
      ∑ r, ∑ s, f r s * (thetaHat θ b r * thetaHat θ b s) := by
  have hfib : ∀ F : Fin N → ℝ, ∑ i, F i = ∑ r, ∑ i with b i = r, F i :=
    fun F => (sum_fiberwise univ b F).symm
  calc ∑ i, ∑ j, f (b i) (b j) * (θ i * θ j)
      = ∑ r, ∑ i with b i = r, ∑ s, ∑ j with b j = s, f (b i) (b j) * (θ i * θ j) := by
        rw [hfib]
        exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => hfib _
    _ = ∑ r, ∑ i with b i = r, ∑ s, ∑ j with b j = s, f r s * (θ i * θ j) := by
        refine sum_congr rfl fun r _ => sum_congr rfl fun i hi => sum_congr rfl fun s _ =>
          sum_congr rfl fun j hj => ?_
        rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
    _ = ∑ r, ∑ s, f r s * (thetaHat θ b r * thetaHat θ b s) := by
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [thetaHat, thetaHat, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

private lemma nuppRates_symm (lam : Fin B → ℝ) (ω : ℝ) (r s : Fin B) :
    nuppRates lam ω r s = nuppRates lam ω s r := by
  unfold nuppRates
  by_cases h : r = s
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The Poisson means of Eq. (1) sum to `ω ∑_{r<s} θ̂_r θ̂_s + ∑_r λ_r θ̂_r² / 2`. -/
private lemma exponent_eq (lam : Fin B → ℝ) (ω : ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    (∑ i, ∑ j with i < j, θ i * θ j * nuppRates lam ω (b i) (b j)) +
        ∑ i, θ i ^ 2 * nuppRates lam ω (b i) (b i) / 2 =
      ω * thetaHatCross θ b + ∑ r, lam r * thetaHat θ b r ^ 2 / 2 := by
  have h1 := Fin.sum_pairs_symm (fun i j => nuppRates lam ω (b i) (b j) * (θ i * θ j))
    (fun i j => by simp only [nuppRates_symm lam ω (b i), mul_comm (θ i)])
  have h2 := Fin.sum_pairs_symm
    (fun r s => nuppRates lam ω r s * (thetaHat θ b r * thetaHat θ b s))
    (fun r s => by simp only [nuppRates_symm lam ω r, mul_comm (thetaHat θ b r)])
  rw [sum_sum_group] at h1
  have hU : ∑ i, ∑ j with i < j, θ i * θ j * nuppRates lam ω (b i) (b j) =
      ∑ i, ∑ j with i < j, nuppRates lam ω (b i) (b j) * (θ i * θ j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hD : ∑ i, θ i ^ 2 * nuppRates lam ω (b i) (b i) / 2 =
      (∑ i, nuppRates lam ω (b i) (b i) * (θ i * θ i)) / 2 := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  have hR : ∑ r, nuppRates lam ω r r * (thetaHat θ b r * thetaHat θ b r) =
      ∑ r, lam r * thetaHat θ b r ^ 2 := by
    refine sum_congr rfl fun r _ => ?_
    rw [nuppRates, ite_eq_left rfl]
    ring
  have hC : ∑ r, ∑ s with r < s, nuppRates lam ω r s * (thetaHat θ b r * thetaHat θ b s) =
      ω * thetaHatCross θ b := by
    rw [thetaHatCross, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    simp only [nuppRates, ite_eq_right (mem_filter.1 hs).2.ne]
  rw [hU, hD, ← sum_div]
  rw [hR, hC] at h2
  linarith

/-- `∏_{i<j} (θ_i θ_j)^{A_ij} ∏_i θ_i^{A_ii} = ∏_i θ_i^{k_i}`. -/
private lemma theta_part {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (θ : Fin N → ℝ) :
    (∏ i, ∏ j with i < j, (θ i * θ j) ^ A i j) * ∏ i, θ i ^ A i i = ∏ i, θ i ^ degree A i := by
  simp only [degree, ← prod_pow_eq_pow_sum]
  rw [Fintype.prod_prod_eq_prod_lt_mul (fun i j => θ i ^ A i j)]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [mul_pow, hA.1 j i]

/-- `∏_{i<j} λ_{b_i b_j}^{A_ij} ∏_i λ_{b_i b_i}^{A_ii/2} = ω^{e_out} ∏_r λ_r^{e_rr/2}` for the rates of
Eq. (40). -/
private lemma rate_part {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (lam : Fin B → ℝ) (ω : ℝ)
    (b : Fin N → Fin B) :
    (∏ i, ∏ j with i < j, nuppRates lam ω (b i) (b j) ^ A i j) *
        ∏ i, nuppRates lam ω (b i) (b i) ^ (A i i / 2) =
      ω ^ edgesOut A b * ∏ r, lam r ^ (blockEdges A b r r / 2) := by
  have hpair : ∀ i j, nuppRates lam ω (b i) (b j) ^ A i j =
      ω ^ (if b i = b j then 0 else A i j) *
        ∏ r, lam r ^ (if b i = r ∧ b j = r then A i j else 0) := by
    intro i j
    by_cases h : b i = b j
    · simp [nuppRates, h, pow_ite, Finset.prod_ite_eq]
    · have : ∀ r, ¬(b i = r ∧ b j = r) := fun r hr => h (hr.1.trans hr.2.symm)
      simp [nuppRates, h, this]
  have hself : ∀ i, nuppRates lam ω (b i) (b i) ^ (A i i / 2) =
      ∏ r, lam r ^ (if b i = r then A i i / 2 else 0) := by
    intro i
    simp [nuppRates, pow_ite, Finset.prod_ite_eq]
  have hL1 : ∀ d : Fin N → Fin N → Fin B → ℕ,
      ∏ i, ∏ j with i < j, ∏ r, lam r ^ d i j r = ∏ r, lam r ^ (∑ i, ∑ j with i < j, d i j r) := by
    intro d
    calc ∏ i, ∏ j with i < j, ∏ r, lam r ^ d i j r
        = ∏ i, ∏ r, ∏ j with i < j, lam r ^ d i j r := prod_congr rfl fun i _ => prod_comm
      _ = ∏ r, ∏ i, ∏ j with i < j, lam r ^ d i j r := prod_comm
      _ = _ := prod_congr rfl fun r _ => by
          rw [← prod_pow_eq_pow_sum]
          exact prod_congr rfl fun i _ => prod_pow_eq_pow_sum _ _ _
  have hL2 : ∀ c : Fin N → Fin B → ℕ, ∏ i, ∏ r, lam r ^ c i r = ∏ r, lam r ^ (∑ i, c i r) := by
    intro c
    rw [prod_comm]
    exact prod_congr rfl fun r _ => prod_pow_eq_pow_sum _ _ _
  simp_rw [hpair, hself]
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [hL1, hL2, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun r _ => ?_
  rw [← pow_add]
  congr 1
  -- `e_rr = ∑_{i ∈ r} A_ii + 2 ∑_{i<j, b_i = b_j = r} A_ij`, with every `A_ii` even.
  have h := Fin.sum_pairs_symm (fun i j => if b i = r ∧ b j = r then A i j else 0)
    (fun i j => by simp only [hA.1 i j, and_comm])
  have hdiag : ∑ i, (if b i = r ∧ b i = r then A i i else 0) =
      2 * ∑ i, (if b i = r then A i i / 2 else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : b i = r
    · simp [hi, Nat.two_mul_div_two_of_even (hA.2 i)]
    · simp [hi]
  rw [hdiag] at h
  unfold blockEdges
  omega

/-- `∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)! = ∏_{i<j} A_ij! ∏_i A_ii!!`. -/
private lemma fact_part {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) :
    (∏ i, ∏ j with i < j, ((A i j).factorial : ℝ)) *
        ∏ i, ((2 : ℝ) ^ (A i i / 2) * (A i i / 2).factorial) = (adjFactorial A : ℝ) := by
  unfold adjFactorial
  push_cast
  congr 1
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ := hA.2 i
  rw [hm, ← two_mul, Nat.mul_div_cancel_left _ two_pos, Nat.doubleFactorial_two_mul]
  push_cast
  ring

/-- **Equation (A1)** (`zhang2020:eqA1`): with the rates of Eq. (40), the likelihood of Eq. (1) is
`e^{-ω ∑_{r<s} θ̂_r θ̂_s} ω^{e_out} ∏_r e^{-λ_r θ̂_r²/2} λ_r^{e_rr/2} ∏_i θ_i^{k_i}
  / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem eqA1 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (lam : Fin B → ℝ) (ω : ℝ)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    dcsbmLikelihood A (nuppRates lam ω) θ b = nuppLikelihood A lam ω θ b := by
  have hself : ∀ i, (θ i ^ 2 * nuppRates lam ω (b i) (b i) / 2) ^ (A i i / 2) =
      θ i ^ A i i * nuppRates lam ω (b i) (b i) ^ (A i i / 2) / 2 ^ (A i i / 2) := by
    intro i
    rw [div_pow, mul_pow, ← pow_mul, Nat.two_mul_div_two_of_even (hA.2 i)]
  have hexp : (∏ i, ∏ j with i < j, Real.exp (-(θ i * θ j * nuppRates lam ω (b i) (b j)))) *
      ∏ i, Real.exp (-(θ i ^ 2 * nuppRates lam ω (b i) (b i) / 2)) =
        Real.exp (-(ω * thetaHatCross θ b)) *
          ∏ r, Real.exp (-(lam r * thetaHat θ b r ^ 2 / 2)) := by
    simp only [← Real.exp_sum, ← Real.exp_add, sum_neg_distrib]
    congr 1
    linarith [exponent_eq lam ω θ b]
  unfold dcsbmLikelihood nuppLikelihood
  calc _ = ((∏ i, ∏ j with i < j, Real.exp (-(θ i * θ j * nuppRates lam ω (b i) (b j)))) *
        ∏ i, Real.exp (-(θ i ^ 2 * nuppRates lam ω (b i) (b i) / 2))) *
        (((∏ i, ∏ j with i < j, (θ i * θ j) ^ A i j) * ∏ i, θ i ^ A i i) *
          ((∏ i, ∏ j with i < j, nuppRates lam ω (b i) (b j) ^ A i j) *
            ∏ i, nuppRates lam ω (b i) (b i) ^ (A i i / 2))) /
        ((∏ i, ∏ j with i < j, ((A i j).factorial : ℝ)) *
          ∏ i, ((2 : ℝ) ^ (A i i / 2) * (A i i / 2).factorial)) := by
        simp_rw [hself]
        simp only [mul_pow, prod_mul_distrib, prod_div_distrib]
        ring
    _ = _ := by
        rw [hexp, theta_part hA, rate_part hA, fact_part hA, prod_mul_distrib]
        ring

/-- `P(A | λ̄, b)` of the non-uniform model: the likelihood of Eq. (A1) integrated over `θ` against
the prior of Eq. (24), over each `λ_r` against the exponential prior of mean `2 λ̄` and over `ω`
against the exponential prior of mean `λ̄` (Appendix A). -/
noncomputable def nuppCanonicalMarginal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (lbar : ℝ) :
    ℝ :=
  ∫ lam in Set.univ.pi fun _ : Fin B => Set.Ioi (0 : ℝ), ∫ ω in Set.Ioi 0,
    (∫ θ, dcsbmLikelihood A (nuppRates lam ω) θ b ∂(thetaPrior b)) *
      (∏ r, expDensity (2 * lbar) (lam r)) * expDensity lbar ω

/-! ### The marginal likelihood of Eq. (A2) -/

/-- The integral over `θ` of the likelihood of Eq. (A1) against the prior of Eq. (24): on its
support `θ̂_r = 1`, and the integral of `∏_i θ_i^{k_i}` is the moment of the prior. -/
private lemma integral_nuppLikelihood (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (hb : Function.Surjective b) (lam : Fin B → ℝ) (ω : ℝ) :
    ∫ θ, dcsbmLikelihood A (nuppRates lam ω) θ b ∂(thetaPrior b) =
      ((∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)) *
      (∏ r, lam r ^ (blockEdges A b r r / 2) * Real.exp (-(1 / 2 * lam r))) *
      (ω ^ edgesOut A b * Real.exp (-((B.choose 2 : ℝ) * ω))) := by
  have hsupp : ∀ᵐ θ ∂(thetaPrior b), dcsbmLikelihood A (nuppRates lam ω) θ b =
      (Real.exp (-((B.choose 2 : ℝ) * ω)) * ω ^ edgesOut A b *
        (∏ r, Real.exp (-(1 / 2 * lam r)) * lam r ^ (blockEdges A b r r / 2)) / adjFactorial A) *
        ∏ i, θ i ^ degree A i := by
    filter_upwards [(eq24 b).2] with θ hθ
    have h1 : ∀ r, thetaHat θ b r = 1 := fun r => hθ.2 r (groupSize_pos_of_surjective hb r)
    have hr : ∀ r, lam r * thetaHat θ b r ^ 2 / 2 = 1 / 2 * lam r := fun r => by
      rw [h1]
      ring
    rw [eqA1 A hA, nuppLikelihood, thetaHatCross_eq_of_thetaHat_eq_one h1, mul_comm ω]
    simp only [hr]
    ring
  rw [integral_congr_ae hsupp, integral_const_mul, integral_prod_pow_thetaPrior,
    prod_moment_degree_eq]
  simp only [prod_mul_distrib]
  ring

/-- The integral over `(0, ∞)^B` of a product of functions of each coordinate is the product of
their integrals over `(0, ∞)`. -/
private lemma setIntegral_univ_pi_prod (g : Fin B → ℝ → ℝ) :
    ∫ lam in Set.univ.pi (fun _ : Fin B => Set.Ioi (0 : ℝ)), ∏ r, g r (lam r) =
      ∏ r, ∫ x in Set.Ioi 0, g r x := by
  rw [show (volume : Measure (Fin B → ℝ)) = Measure.pi fun _ => volume from volume_pi,
    Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod g

/-- **Equation (A2)** (`zhang2020:eqA2`), corrected: the marginal likelihood of the non-uniform model
is `e_out! ∏_r (e_rr/2)! / ((2λ̄)^B λ̄ [1/2 + 1/(2λ̄)]^{e_in+B} [C(B,2) + 1/λ̄]^{e_out+1})
  ∏_r (n_r-1)!/(e_r+n_r-1)! ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem eqA2 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    nuppCanonicalMarginal A b lbar =
      (edgesOut A b).factorial * (∏ r, ((blockEdges A b r r / 2).factorial : ℝ)) /
          ((2 * lbar) ^ B * lbar * (1 / 2 + 1 / (2 * lbar)) ^ (edgesIn A b + B) *
            ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) *
        (∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) := by
  set M : ℝ := (∏ r, ((groupSize b r - 1).factorial : ℝ) /
      (blockDegree A b r + groupSize b r - 1).factorial) *
    ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)
  have h2l : 0 < 2 * lbar := by positivity
  -- The integrals over each `λ_r` and over `ω` against their exponential priors.
  have hlam : ∀ r, ∫ x in Set.Ioi 0, x ^ (blockEdges A b r r / 2) * Real.exp (-(1 / 2 * x)) *
      expDensity (2 * lbar) x = (blockEdges A b r r / 2).factorial /
        (2 * lbar * (1 / 2 + 1 / (2 * lbar)) ^ (blockEdges A b r r / 2 + 1)) :=
    fun r => Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi _ (by positivity) h2l
  have hω : ∫ ω in Set.Ioi 0, ω ^ edgesOut A b *
      Real.exp (-((B.choose 2 : ℝ) * ω)) * expDensity lbar ω =
        (edgesOut A b).factorial / (lbar * ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) :=
    Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi _ (by positivity) hl
  have hsplit : ∀ (lam : Fin B → ℝ) (ω : ℝ),
      (∫ θ, dcsbmLikelihood A (nuppRates lam ω) θ b ∂(thetaPrior b)) *
          (∏ r, expDensity (2 * lbar) (lam r)) * expDensity lbar ω =
        (M * ∏ r, (lam r ^ (blockEdges A b r r / 2) * Real.exp (-(1 / 2 * lam r)) *
          expDensity (2 * lbar) (lam r))) *
          (ω ^ edgesOut A b * Real.exp (-((B.choose 2 : ℝ) * ω)) * expDensity lbar ω) := by
    intro lam ω
    rw [integral_nuppLikelihood A hA b hb]
    simp only [prod_mul_distrib]
    ring
  unfold nuppCanonicalMarginal
  simp_rw [hsplit, integral_const_mul, hω, integral_mul_const, integral_const_mul]
  rw [setIntegral_univ_pi_prod (fun r x => x ^ (blockEdges A b r r / 2) *
    Real.exp (-(1 / 2 * x)) * expDensity (2 * lbar) x)]
  simp_rw [hlam]
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        sum_blockEdges_self_div_two_eq_edgesIn hA]
  have hX : 0 < (1 : ℝ) / 2 + 1 / (2 * lbar) := by positivity
  have hY : 0 < (B.choose 2 : ℝ) + 1 / lbar := by positivity
  field_simp
  ring

/-- `P(e | {e_rr}, e_out, b)` (Appendix A): the uniform multinomial of the `e_out` edges over the
pairs of groups, `e_out! / (C(B,2)^{e_out} ∏_{r<s} e_rs!)`, on the symmetric matrices with even
diagonal `{e_rr}` and `e_out` edges between groups. -/
noncomputable def offBlockPrior (e : Fin B → Fin B → ℕ) (diag : Fin B → ℕ) (eout : ℕ) : ℝ :=
  if (∀ r s, e r s = e s r) ∧ (∀ r, e r r = diag r) ∧ ∑ r, ∑ s with r < s, e r s = eout then
    (eout.factorial : ℝ) / ((B.choose 2 : ℝ) ^ eout * ∏ r, ∏ s with r < s, ((e r s).factorial : ℝ))
  else 0

/-! ### The microcanonical form -/

private lemma adjFactorial_ne_zero (A : Fin N → Fin N → ℕ) : (adjFactorial A : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ =>
    Nat.factorial_ne_zero _) (prod_ne_zero_iff.2 fun _ _ => (Nat.doubleFactorial_pos _).ne'))

/-- `P(A | e, k, b)` at the block counts and degrees of `A`. -/
private lemma microLikelihood_self (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    microLikelihood A (blockEdges A b) (degree A) b =
      (∏ r, ∏ s with r < s, ((blockEdges A b r s).factorial : ℝ)) *
          (∏ r, (Nat.doubleFactorial (blockEdges A b r r) : ℝ)) *
          (∏ i, ((degree A i).factorial : ℝ)) /
        ((∏ r, ((blockDegree A b r).factorial : ℝ)) * adjFactorial A) := by
  unfold microLikelihood
  rw [ite_eq_left ⟨fun i => rfl, fun r s => rfl⟩]
  simp only [rowSum, sum_blockEdges_eq_blockDegree]

/-- `P(k | e, b)` at the block counts and degrees of `A`. -/
private lemma degreePrior_self (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    degreePrior (degree A) (blockEdges A b) b =
      (∏ r, ((blockDegree A b r).factorial : ℝ)) *
        ∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial := by
  unfold degreePrior
  rw [ite_eq_left (fun r => by rw [rowSum, sum_blockEdges_eq_blockDegree]; rfl)]
  simp only [rowSum, sum_blockEdges_eq_blockDegree]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun r _ => by ring

/-- `P(e | {e_rr}, e_out, b)` at the block counts of a multigraph. -/
private lemma offBlockPrior_self {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    offBlockPrior (blockEdges A b) (fun r => blockEdges A b r r) (edgesOut A b) =
      (edgesOut A b).factorial / ((B.choose 2 : ℝ) ^ edgesOut A b *
        ∏ r, ∏ s with r < s, ((blockEdges A b r s).factorial : ℝ)) := by
  unfold offBlockPrior
  rw [ite_eq_left ⟨blockEdges_comm hA.1 b, fun r => rfl, sum_sum_lt_blockEdges_eq_edgesOut hA.1 b⟩]

/-- `∏_r e_rr!! = 2^{e_in} ∏_r (e_rr/2)!` for a multigraph. -/
private lemma prod_doubleFactorial {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∏ r, (Nat.doubleFactorial (blockEdges A b r r) : ℝ) =
      2 ^ edgesIn A b * ∏ r, ((blockEdges A b r r / 2).factorial : ℝ) := by
  rw [← sum_blockEdges_self_div_two_eq_edgesIn hA b, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  obtain ⟨m, hm⟩ := even_blockEdges_self hA b r
  rw [hm, ← two_mul, Nat.mul_div_cancel_left _ two_pos, Nat.doubleFactorial_two_mul]
  push_cast
  ring

/-- `∏_r P(e_rr | λ̄) = λ̄^{e_in} / (λ̄ + 1)^{e_in + B}` for a multigraph. -/
private lemma prod_geomPrior {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (b : Fin N → Fin B)
    (lbar : ℝ) :
    ∏ r, geomPrior lbar (blockEdges A b r r / 2) =
      lbar ^ edgesIn A b / (lbar + 1) ^ (edgesIn A b + B) := by
  unfold geomPrior
  rw [prod_div_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_blockEdges_self_div_two_eq_edgesIn hA]

/-- **Equation (A3)** (`zhang2020:eqA3`), corrected: the marginal likelihood of Eq. (A2) is the
microcanonical model
`P(A | e, k, b) P(k | e, b) P(e | {e_rr}, e_out, b) ∏_r P(e_rr | λ̄) P(e_out | λ̄, b)`, with the
geometric priors `P(e_rr | λ̄) = λ̄^{e_rr/2} / (λ̄ + 1)^{e_rr/2+1}` on the numbers `e_rr/2` of edges
inside the groups and `P(e_out | λ̄, b) = geomPrior (C(B,2) λ̄)`. -/
theorem eqA3 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    nuppCanonicalMarginal A b lbar =
      microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
        offBlockPrior (blockEdges A b) (fun r => blockEdges A b r r) (edgesOut A b) *
        (∏ r, geomPrior lbar (blockEdges A b r r / 2)) *
        geomPrior ((B.choose 2 : ℝ) * lbar) (edgesOut A b) := by
  rw [eqA2 A hA b hb lbar hl, microLikelihood_self, degreePrior_self, offBlockPrior_self hA,
    prod_geomPrior hA, prod_doubleFactorial hA, geomPrior]
  have hC := choose_two_pow_edgesOut_ne_zero A b
  have hF := adjFactorial_ne_zero A
  have hQ : (∏ r, ∏ s with r < s, ((blockEdges A b r s).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => by positivity
  have hD : (∏ r, ((blockDegree A b r).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have hC0 : (0 : ℝ) ≤ B.choose 2 := by positivity
  have h1 : (1 : ℝ) / 2 + 1 / (2 * lbar) = (lbar + 1) / (2 * lbar) := by
    field_simp
  have h2 : (B.choose 2 : ℝ) + 1 / lbar = ((B.choose 2 : ℝ) * lbar + 1) / lbar := by
    field_simp
  rw [h1, h2, div_pow, div_pow, mul_pow]
  field_simp
  ring

/-- `P({e_rr} | e_in, b)`, Eq. (A5) (`zhang2020:eqA5`): uniform over the ways of placing the `e_in`
edges inside the `B` groups, `C(B + e_in - 1, e_in)^{-1}`, on the even diagonals with
`∑_r e_rr/2 = e_in`. -/
noncomputable def diagPrior (diag : Fin B → ℕ) (ein : ℕ) : ℝ :=
  if (∀ r, Even (diag r)) ∧ ∑ r, diag r / 2 = ein then
    1 / ((B + ein - 1).choose ein : ℝ)
  else 0

/-- `P(e_in | E, b)`, Eq. (A5) (`zhang2020:eqA5`): uniform on `[0, E]` when `B > 1`, and `e_in = E`
when `B = 1`. -/
noncomputable def edgeInPrior (B : ℕ) (ein E : ℕ) : ℝ :=
  edgeSplitPrior B ein (E - ein) E

/-- The diagonals with `e_in` edges inside the groups (each `e_rr ≤ 2 e_in`). -/
def diagonals (B ein : ℕ) : Finset (Fin B → ℕ) :=
  (Fintype.piFinset fun _ => range (2 * ein + 1)).filter
    fun d => (∀ r, Even (d r)) ∧ ∑ r, d r / 2 = ein

/-- **Equations (A4) and (A5)** (`zhang2020:eqA4`): `P({e_rr} | e_in, b)` is a probability
distribution on the diagonals with `e_in` edges inside the groups, and `P(e_in | E, b)` on `[0, E]`. -/
theorem eqA4_eqA5 (hB : 1 ≤ B) (ein E : ℕ) :
    ∑ d ∈ diagonals B ein, diagPrior d ein = 1 ∧ ∑ n ∈ range (E + 1), edgeInPrior B n E = 1 := by
  refine ⟨?_, ?_⟩
  · -- Uniform over the `C(B + e_in - 1, e_in)` diagonals.
    have hch : ((B + ein - 1).choose ein : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    rw [sum_congr rfl fun d hd => by rw [diagPrior, ite_eq_left (mem_filter.1 hd).2], sum_const,
      diagonals, card_diagonals, nsmul_eq_mul, mul_one_div_cancel hch]
  · -- Uniform on `[0, E]`, or `e_in = E` for one group.
    have hsplit : ∀ n ∈ range (E + 1), edgeInPrior B n E =
        if B = 1 then (if E - n = 0 then 1 else 0) else 1 / ((E : ℝ) + 1) := by
      intro n hn
      rw [edgeInPrior, edgeSplitPrior, ite_eq_left (by have := mem_range.1 hn; omega)]
    rw [sum_congr rfl hsplit]
    by_cases h1 : B = 1
    · simp only [h1, ite_true]
      rw [sum_eq_single E (fun n hn hne => ite_eq_right (by have := mem_range.1 hn; omega))
        (fun h => absurd (mem_range.2 (Nat.lt_succ_self E)) h), Nat.sub_self, ite_eq_left rfl]
    · simp only [h1, ite_false, sum_const, card_range, nsmul_eq_mul]
      push_cast
      field_simp

/-- The nonparametric marginal likelihood of the non-uniform model, Eq. (A6) (`zhang2020:eqA6`):
`P(A | e, k, b) P(k | e, b) P(e | {e_rr}, e_out, b) P({e_rr} | e_in, b) P(e_in | E, b) P(E)`. -/
noncomputable def nuppNonparametricMarginal (PE : ℕ → ℝ) (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
    offBlockPrior (blockEdges A b) (fun r => blockEdges A b r r) (edgesOut A b) *
    diagPrior (fun r => blockEdges A b r r) (edgesIn A b) *
    edgeInPrior B (edgesIn A b) (numEdges A) * PE (numEdges A)

/-- `P({e_rr} | e_in, b)` at the block counts of a multigraph. -/
private lemma diagPrior_self {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (b : Fin N → Fin B) :
    diagPrior (fun r => blockEdges A b r r) (edgesIn A b) =
      1 / ((B + edgesIn A b - 1).choose (edgesIn A b) : ℝ) := by
  unfold diagPrior
  rw [ite_eq_left
      ⟨fun r => even_blockEdges_self hA b r, sum_blockEdges_self_div_two_eq_edgesIn hA b⟩]

/-- `P(e_in | E, b)` at the edges of a multigraph: `1/(E+1)^{1-δ_{B,1}}`. -/
private lemma edgeInPrior_self {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (b : Fin N → Fin B) :
    edgeInPrior B (edgesIn A b) (numEdges A) =
      1 / ((numEdges A : ℝ) + 1) ^ (if B = 1 then 0 else 1) := by
  have h6 := eq6 A hA b
  unfold edgeInPrior edgeSplitPrior
  rw [ite_eq_left (by omega)]
  by_cases h1 : B = 1
  · have h0 := edgesOut_eq_zero_of_le_one h1.le A b
    rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h1]
    simp
  · rw [ite_eq_right h1, ite_eq_right h1, pow_one]

/-- `C(B + e_in - 1, e_in) ≠ 0`: with no group there is no edge inside groups. -/
private lemma choose_edgesIn_ne_zero (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ((B + edgesIn A b - 1).choose (edgesIn A b) : ℝ) ≠ 0 := by
  refine Nat.cast_ne_zero.2 (Nat.choose_pos ?_).ne'
  rcases Nat.eq_zero_or_pos B with h | h
  · rw [edgesIn_eq_zero_of_eq_zero h]
    exact Nat.zero_le _
  · omega

/-- **Equations (A6) and (41)** (`zhang2020:eq:nupp`): the nonparametric marginal likelihood of the
non-uniform model is `P(E)` times
`e_out! ∏_r e_rr!! / (C(B,2)^{e_out} (E+1)^{1-δ_{B,1}}) C(B+e_in-1, e_in)^{-1}
  ∏_r (n_r-1)!/(e_r+n_r-1)! ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem eqA6_eq41 (PE : ℕ → ℝ) (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    :
    nuppNonparametricMarginal PE A b = nuppMarginal A b * PE (numEdges A) := by
  unfold nuppNonparametricMarginal nuppMarginal
  rw [microLikelihood_self, degreePrior_self, offBlockPrior_self hA, diagPrior_self hA,
    edgeInPrior_self hA]
  have hC := choose_two_pow_edgesOut_ne_zero A b
  have hF := adjFactorial_ne_zero A
  have hch := choose_edgesIn_ne_zero A b
  have hQ : (∏ r, ∏ s with r < s, ((blockEdges A b r s).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ => by positivity
  have hD : (∏ r, ((blockDegree A b r).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ => by positivity
  have hE : ((numEdges A : ℝ) + 1) ^ (if B = 1 then 0 else 1) ≠ 0 := by positivity
  field_simp

/-- `P(A | e, k, b) = 0` unless `e` and `k` are the block counts and the degrees of `A`. -/
private lemma microLikelihood_eq_zero {A : Fin N → Fin N → ℕ} {e : Fin B → Fin B → ℕ}
    {k : Fin N → ℕ} {b : Fin N → Fin B} (h : e ≠ blockEdges A b ∨ k ≠ degree A) :
    microLikelihood A e k b = 0 := by
  unfold microLikelihood
  refine ite_eq_right fun hc => ?_
  rcases h with h | h
  · exact h (funext fun r => funext fun s => (hc.2 r s).symm)
  · exact h (funext fun i => (hc.1 i).symm)

/-- **The marginal likelihood of Eq. (41) is a probability distribution** (`zhang2020:eq:nupp`):
`P(A | b) / P(E)` sums to `1` over the multigraphs with `E` edges, for a partition into nonempty
groups, on at least one node. -/
theorem eq41_sum (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, nuppMarginal A b = 1 := by
  have hB : 1 ≤ B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (b ⟨0, hN⟩).elim0
  -- The chain of conditional probabilities of Eq. (A6) at given `e_in`, `e` and `k`.
  set G : (Fin N → Fin N → ℕ) → ℕ → (Fin B → Fin B → ℕ) → (Fin N → ℕ) → ℝ := fun A ein e k =>
    microLikelihood A e k b * degreePrior k e b *
      (offBlockPrior e (fun r => e r r) (E - ein) * diagPrior (fun r => e r r) ein) *
      edgeInPrior B ein E with hG
  -- Each multigraph with `E` edges contributes at its own `e_in`, `e` and `k` only.
  have hterm : ∀ A ∈ multigraphsWithEdges N E, nuppMarginal A b =
      ∑ ein ∈ range (E + 1), ∑ e ∈ blockMatrices B ein (E - ein),
        ∑ k ∈ degreeSequences e b, G A ein e k := by
    intro A hAm
    obtain ⟨-, hA, hE⟩ := mem_filter.1 hAm
    have h6 := eq6 A hA b
    have hein : edgesIn A b ∈ range (E + 1) := mem_range.2 (by omega)
    have hemem : blockEdges A b ∈ blockMatrices B (edgesIn A b) (E - edgesIn A b) := by
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun r => Fintype.mem_piFinset.2 fun s =>
        mem_range.2 ?_, blockEdges_comm hA.1 b, even_blockEdges_self hA b,
        sum_blockEdges_self_div_two_eq_edgesIn hA b, ?_⟩
      · have := blockEdges_le_two_mul_numEdges hA b r s
        omega
      · rw [sum_sum_lt_blockEdges_eq_edgesOut hA.1 b]
        omega
    have hkmem : degree A ∈ degreeSequences (blockEdges A b) b := by
      refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, fun r => ?_⟩
      · simp only [rowSum, sum_blockEdges_eq_blockDegree, sum_blockDegree_eq_sum_degree]
        have := single_le_sum (f := degree A) (fun i _ => Nat.zero_le _) (mem_univ i)
        omega
      · rw [rowSum, sum_blockEdges_eq_blockDegree]
        rfl
    have hval := eqA6_eq41 (fun _ => 1) A hA b
    rw [mul_one] at hval
    rw [← hval, nuppNonparametricMarginal, hE, sum_eq_single (edgesIn A b),
      sum_eq_single (blockEdges A b), sum_eq_single (degree A)]
    · simp only [hG]
      rw [show E - edgesIn A b = edgesOut A b by omega, mul_one]
      ring
    · intro k _ hk
      simp only [hG, microLikelihood_eq_zero (Or.inr hk), zero_mul]
    · exact fun h => absurd hkmem h
    · intro e _ he
      refine sum_eq_zero fun k _ => ?_
      simp only [hG, microLikelihood_eq_zero (Or.inl he), zero_mul]
    · exact fun h => absurd hemem h
    · intro ein _ hne
      refine sum_eq_zero fun e he => sum_eq_zero fun k _ => ?_
      have hne' : e ≠ blockEdges A b := by
        rintro rfl
        exact hne
            ((mem_filter.1 he).2.2.2.1.symm.trans (sum_blockEdges_self_div_two_eq_edgesIn hA b))
      simp only [hG, microLikelihood_eq_zero (Or.inl hne'), zero_mul]
    · exact fun h => absurd hein h
  -- At given `e_in`, `e` and `k`, the multigraphs sum to `1` (Eq. (29)).
  have hinner : ∀ ein ∈ range (E + 1), ∀ e ∈ blockMatrices B ein (E - ein),
      ∀ k ∈ degreeSequences e b, ∑ A ∈ multigraphsWithEdges N E, G A ein e k =
        degreePrior k e b *
          (offBlockPrior e (fun r => e r r) (E - ein) * diagPrior (fun r => e r r) ein) *
          edgeInPrior B ein E := by
    intro ein hein e he k hk
    obtain ⟨-, hsym, heven, hin, hout⟩ := mem_filter.1 he
    have hk' := (mem_filter.1 hk).2
    have hsumk : (∑ i, k i) / 2 = E := by
      have h1 : ∑ i, k i = ∑ r, rowSum e r := by
        rw [← sum_fiberwise univ b k]
        exact sum_congr rfl fun r _ => hk' r
      have h2 : ∑ r, rowSum e r = ∑ r, e r r + 2 * ∑ r, ∑ s with r < s, e r s :=
        Fin.sum_pairs_symm e hsym
      have h3 := Finset.sum_eq_two_mul_sum_div_two_of_even heven
      have := mem_range.1 hein
      rw [h1, h2, h3, hin, hout]
      omega
    have hmicro : ∑ A ∈ multigraphsWithEdges N E, microLikelihood A e k b = 1 := by
      rw [← eq29_sum e hsym heven k b hk', multigraphsWithDegrees, hsumk]
      refine (sum_filter_of_ne fun A _ h => ?_).symm
      by_contra hc
      exact h (microLikelihood_eq_zero (Or.inr fun hk => hc fun i => by rw [hk]))
    simp only [hG]
    rw [← sum_mul, ← sum_mul, ← sum_mul, hmicro, one_mul]
  -- The block matrices, then `e_in`, are normalized (Eqs. (A4) and (A5)).
  have hX : ∀ ein ∈ range (E + 1), (∑ e ∈ blockMatrices B ein (E - ein),
      offBlockPrior e (fun r => e r r) (E - ein) * diagPrior (fun r => e r r) ein) *
        edgeInPrior B ein E = edgeInPrior B ein E := by
    intro ein hein
    by_cases h1 : B = 1 ∧ E - ein ≠ 0
    · have h0 : edgeInPrior B ein E = 0 := by
        rw [edgeInPrior, edgeSplitPrior, ite_eq_left (by have := mem_range.1 hein; omega),
          ite_eq_left h1.1, ite_eq_right h1.2]
      rw [h0, mul_zero]
    · have hcond : B = 1 → E - ein = 0 := fun h => by
        by_contra h'
        exact h1 ⟨h, h'⟩
      have hsum : ∑ e ∈ blockMatrices B ein (E - ein),
          offBlockPrior e (fun r => e r r) (E - ein) * diagPrior (fun r => e r r) ein = 1 := by
        calc _ = ∑ e ∈ blockMatrices B ein (E - ein), ((E - ein).factorial : ℝ) /
              ((B.choose 2 : ℝ) ^ (E - ein) * ∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) *
                (1 / ((B + ein - 1).choose ein : ℝ)) := by
              refine sum_congr rfl fun e he => ?_
              obtain ⟨-, hsym, heven, hin, hout⟩ := mem_filter.1 he
              rw [offBlockPrior, ite_eq_left ⟨hsym, fun r => rfl, hout⟩, diagPrior,
                ite_eq_left ⟨heven, hin⟩]
          _ = 1 := sum_blockMatrices_prior hB ein (E - ein) hcond
      rw [hsum, one_mul]
  rw [sum_congr rfl hterm, sum_comm]
  calc ∑ ein ∈ range (E + 1), ∑ A ∈ multigraphsWithEdges N E,
        ∑ e ∈ blockMatrices B ein (E - ein), ∑ k ∈ degreeSequences e b, G A ein e k
      = ∑ ein ∈ range (E + 1), ∑ e ∈ blockMatrices B ein (E - ein),
          ∑ k ∈ degreeSequences e b, degreePrior k e b *
            (offBlockPrior e (fun r => e r r) (E - ein) * diagPrior (fun r => e r r) ein) *
            edgeInPrior B ein E := by
        refine sum_congr rfl fun ein hein => ?_
        rw [sum_comm]
        refine sum_congr rfl fun e he => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k hk => hinner ein hein e he k hk
    _ = ∑ ein ∈ range (E + 1), edgeInPrior B ein E := by
        refine sum_congr rfl fun ein hein => Eq.trans ?_ (hX ein hein)
        rw [sum_mul]
        refine sum_congr rfl fun e _ => ?_
        rw [← sum_mul, ← sum_mul, eq33_sum e b hb, one_mul]
    _ = 1 := (eqA4_eqA5 hB 0 E).2

end Zhang2020
