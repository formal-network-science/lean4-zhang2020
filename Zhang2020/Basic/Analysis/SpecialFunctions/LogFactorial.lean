module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Cast

/-! # Two-sided bounds on `log n!` from Stirling's formula

For `n ≥ 1`, `log n! = n log n - n + (log n)/2 + c_n` with `log(2π)/2 ≤ c_n ≤ 1`: the lower bound is
`Stirling.le_log_factorial_stirling`, and the upper bound (`Stirling.log_factorial_le_stirling`)
comes from `stirlingSeq n ≤ stirlingSeq 1 = e/√2`. The logarithm of a binomial coefficient is
`log C(a, b) = log a! - log b! - log (a - b)!`. -/

@[expose] public section

open Real

namespace Stirling

/-- `log n! ≤ n log n - n + (log n)/2 + 1` for `n ≥ 1`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.log n.factorial ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hle : stirlingSeq (k + 1) ≤ stirlingSeq 1 := stirlingSeq'_antitone (Nat.zero_le k)
  rw [stirlingSeq_one] at hle
  have hpos : 0 < stirlingSeq (k + 1) := stirlingSeq'_pos k
  have hlog : Real.log (stirlingSeq (k + 1)) ≤ Real.log (exp 1 / √2) := log_le_log hpos hle
  rw [log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num),
    log_stirlingSeq_formula] at hlog
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [log_div hk.ne' (exp_pos 1).ne', log_exp, log_mul (by norm_num) hk.ne'] at hlog
  have h2 : 0 < Real.log 2 := log_pos (by norm_num)
  nlinarith

/-- `log n! - (n log n - n)` lies between `(log n)/2 + log(2π)/2` and `(log n)/2 + 1` for
`n ≥ 1`. -/
theorem log_factorial_sub_mem {n : ℕ} (hn : n ≠ 0) :
    Real.log n / 2 + Real.log (2 * π) / 2 ≤ Real.log n.factorial - (n * Real.log n - n) ∧
      Real.log n.factorial - (n * Real.log n - n) ≤ Real.log n / 2 + 1 := by
  constructor
  · have := le_log_factorial_stirling hn
    linarith
  · have := log_factorial_le_stirling hn
    linarith

/-- `0 ≤ log n! - (n log n - n) ≤ log (n + 1) + 1` for every `n`. -/
theorem log_factorial_sub_nonneg_le (n : ℕ) :
    0 ≤ Real.log n.factorial - (n * Real.log n - n) ∧
      Real.log n.factorial - (n * Real.log n - n) ≤ Real.log (n + 1) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨h1, h2⟩ := log_factorial_sub_mem hn.ne'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := log_nonneg hn1
  have h2pi : 0 ≤ Real.log (2 * π) := log_nonneg (by nlinarith [two_le_pi])
  have hmono : Real.log n ≤ Real.log (n + 1) := log_le_log (by linarith) (by linarith)
  constructor <;> linarith

end Stirling

/-- `ln C(a, b) = ln a! - ln b! - ln (a - b)!` for `b ≤ a`. -/
theorem Real.log_choose {a b : ℕ} (h : b ≤ a) :
    Real.log ((a.choose b : ℕ) : ℝ) = Real.log (a.factorial : ℝ) - Real.log (b.factorial : ℝ) -
      Real.log ((a - b).factorial : ℝ) := by
  rw [Nat.cast_choose ℝ h, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring
