module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # The integrals of `x^n e^{-a x}` over `(0, ∞)`

`∫_0^∞ x^n e^{-a x} dx = n! / a^{n+1}` for `a > 0`, from `Real.integral_rpow_mul_exp_neg_mul_Ioi`,
and its form against the exponential density of mean `m`, `e^{-x/m}/m`: its total mass `1`, its
mean `m`, and `∫_0^∞ x^n e^{-a x} e^{-x/m}/m dx = n! / (m (a + 1/m)^{n+1})`. -/

@[expose] public section

open Real MeasureTheory Set

/-- `∫_0^∞ x^n e^{-a x} dx = n! / a^{n+1}` for `a > 0`. -/
theorem Real.integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ n * exp (-(a * x)) = n.factorial / a ^ (n + 1) := by
  have key := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) ha
  have hn : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [add_sub_cancel_right, rpow_natCast, Gamma_nat_eq_factorial] at key
  rw [key, hn, rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

/-- The integrand `x^n e^{-a x}` is integrable on `(0, ∞)` for `a > 0`. -/
theorem Real.integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ n * exp (-(a * x))) (Ioi 0) :=
  .of_integral_ne_zero (by rw [Real.integral_pow_mul_exp_neg_mul_Ioi n ha]; positivity)

/-- Against the exponential density of mean `m > 0`, for `a ≥ 0`:
`∫_0^∞ x^n e^{-a x} e^{-x/m}/m dx = n! / (m (a + 1/m)^{n+1})`. -/
theorem Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi (n : ℕ) {a m : ℝ} (ha : 0 ≤ a)
    (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), x ^ n * exp (-(a * x)) * (exp (-x / m) / m) =
      n.factorial / (m * (a + 1 / m) ^ (n + 1)) := by
  have hc : 0 < a + 1 / m := by positivity
  have h : ∀ x : ℝ, x ^ n * exp (-(a * x)) * (exp (-x / m) / m) =
      1 / m * (x ^ n * exp (-((a + 1 / m) * x))) := by
    intro x
    rw [show -((a + 1 / m) * x) = -(a * x) + -x / m by ring, exp_add]
    ring
  simp_rw [h]
  rw [integral_const_mul, Real.integral_pow_mul_exp_neg_mul_Ioi n hc]
  field_simp

/-- The integrand of `Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi` is integrable on
`(0, ∞)`. -/
theorem Real.integrableOn_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi (n : ℕ) {a m : ℝ} (ha : 0 ≤ a)
    (hm : 0 < m) :
    IntegrableOn (fun x : ℝ => x ^ n * exp (-(a * x)) * (exp (-x / m) / m)) (Ioi 0) :=
  .of_integral_ne_zero (by rw
      [Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi n ha hm]; positivity)

/-- The exponential density of mean `m > 0` has total mass `1` on `(0, ∞)`. -/
theorem Real.integral_exp_neg_div_div_Ioi {m : ℝ} (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), exp (-x / m) / m = 1 := by
  have h := Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi 0 le_rfl hm
  simp only [pow_zero, zero_mul, neg_zero, exp_zero, one_mul, zero_add, Nat.factorial_zero,
    Nat.cast_one, pow_one] at h
  rw [h]
  field_simp

/-- The exponential density of mean `m > 0` has mean `m`. -/
theorem Real.integral_mul_exp_neg_div_div_Ioi {m : ℝ} (hm : 0 < m) :
    ∫ x in Ioi (0 : ℝ), x * (exp (-x / m) / m) = m := by
  have h := Real.integral_pow_mul_exp_neg_mul_mul_exp_neg_div_Ioi 1 le_rfl hm
  simp only [pow_one, zero_mul, neg_zero, exp_zero, mul_one, zero_add, Nat.factorial_one,
    Nat.cast_one] at h
  rw [h, show (1 + 1 : ℕ) = 2 from rfl, div_pow, one_pow]
  field_simp

/-- The exponential density of mean `m > 0` is integrable on `(0, ∞)`. -/
theorem Real.integrableOn_exp_neg_div_div_Ioi {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun x : ℝ => exp (-x / m) / m) (Ioi 0) :=
  .of_integral_ne_zero (by rw [Real.integral_exp_neg_div_div_Ioi hm]; exact one_ne_zero)

/-- `x e^{-x/m}/m` is integrable on `(0, ∞)` for `m > 0`. -/
theorem Real.integrableOn_mul_exp_neg_div_div_Ioi {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun x : ℝ => x * (exp (-x / m) / m)) (Ioi 0) :=
  .of_integral_ne_zero (by rw [Real.integral_mul_exp_neg_div_div_Ioi hm]; exact hm.ne')
