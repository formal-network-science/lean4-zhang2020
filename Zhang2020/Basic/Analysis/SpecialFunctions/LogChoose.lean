module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-! # The logarithm of a binomial coefficient

`log C(a, b) = log a! - log b! - log (a - b)!` for `b ≤ a`. -/

@[expose] public section

/-- `ln C(a, b) = ln a! - ln b! - ln (a - b)!` for `b ≤ a`. -/
theorem Real.log_choose {a b : ℕ} (h : b ≤ a) :
    Real.log ((a.choose b : ℕ) : ℝ) = Real.log (a.factorial : ℝ) - Real.log (b.factorial : ℝ) -
      Real.log ((a - b).factorial : ℝ) := by
  rw [Nat.cast_choose ℝ h, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring
