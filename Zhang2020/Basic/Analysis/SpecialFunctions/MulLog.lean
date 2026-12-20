module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Elementary bounds on `x log x`

The derivative of `f log f`; the bounds `x - 1 ≤ x log x ≤ x (x - 1)` and the bounds on
`u log u - p log p` from `log y ≤ y - 1`; the bounds on `log B - log (B - 1)`, on
`B (log B - log (B - 1))` and on the difference of `x log x - x` at `B - 1` and `B`; and
`log 2 ≤ 1`, `log 3 ≤ 2`. -/

@[expose] public section

/-- `d/dx (f log f) = f' (log f + 1)`. -/
theorem HasDerivAt.mul_log {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ≠ 0) :
    HasDerivAt (fun y => f y * Real.log (f y)) (f' * (Real.log (f x) + 1)) x := by
  have h := hf.mul (hf.log hx)
  convert h using 1
  field_simp

/-- `x ln x ≥ x - 1` and `x ln x ≤ x (x - 1)` for `x > 0`. -/
theorem Real.mul_log_bounds {x : ℝ} (hx : 0 < x) :
    x - 1 ≤ x * Real.log x ∧ x * Real.log x ≤ x * (x - 1) := by
  have h1 := Real.one_sub_inv_le_log_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos hx
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hx.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at this
    exact this
  · exact mul_le_mul_of_nonneg_left h2 hx.le

/-- `u ln u - p ln p` between `(u - p)(ln p + 1)` and `(u - p)(ln u + 1)` for `0 < p ≤ u`. -/
theorem Real.mul_log_sub_mul_log_bounds {p u : ℝ} (hp : 0 < p) (hpu : p ≤ u) :
    (u - p) * (Real.log p + 1) ≤ u * Real.log u - p * Real.log p ∧
      u * Real.log u - p * Real.log p ≤ (u - p) * (Real.log u + 1) := by
  have hu : 0 < u := lt_of_lt_of_le hp hpu
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hu.ne' hp.ne'] at h1
  rw [Real.log_div hp.ne' hu.ne'] at h2
  have e1 : p * (u / p - 1) = u - p := by field_simp
  have e2 : u * (p / u - 1) = p - u := by field_simp
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hp.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left h2 hu.le
    nlinarith

/-- `ln(B/(B - 1)) ≤ 1/(B - 1)` for `B > 1`. -/
theorem Real.log_sub_log_sub_one_le {B : ℝ} (hB : 1 < B) :
    Real.log B - Real.log (B - 1) ≤ 1 / (B - 1) := by
  rw [← Real.log_div (by linarith) (by linarith)]
  have := Real.log_le_sub_one_of_pos (show 0 < B / (B - 1) by
    exact div_pos (by linarith) (by linarith))
  have h : B / (B - 1) - 1 = 1 / (B - 1) := by field_simp; ring
  linarith

/-- `-ln B ≤ ((B - 1) ln(B - 1) - (B - 1)) - (B ln B - B) ≤ 1` for `B ≥ 2`. -/
theorem Real.mul_log_sub_one_sub_mul_log_bounds {B : ℝ} (hB : 2 ≤ B) :
    -Real.log B ≤ (B - 1) * Real.log (B - 1) - (B - 1) - (B * Real.log B - B) ∧
      (B - 1) * Real.log (B - 1) - (B - 1) - (B * Real.log B - B) ≤ 1 := by
  have hl1 : 0 ≤ Real.log (B - 1) := Real.log_nonneg (by linarith)
  have hle : Real.log (B - 1) ≤ Real.log B := Real.log_le_log (by linarith) (by linarith)
  have hd := Real.log_sub_log_sub_one_le (show 1 < B by linarith)
  have hd' : (B - 1) * (Real.log B - Real.log (B - 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ B - 1 by linarith)
    rwa [mul_one_div_cancel (by linarith)] at this
  constructor
  · nlinarith
  · nlinarith

/-- `0 ≤ B (ln B - ln(B - 1)) ≤ 2` for `B ≥ 2`. -/
theorem Real.mul_log_sub_log_sub_one_bounds {B : ℝ} (hB : 2 ≤ B) :
    0 ≤ B * (Real.log B - Real.log (B - 1)) ∧ B * (Real.log B - Real.log (B - 1)) ≤ 2 := by
  have hle : Real.log (B - 1) ≤ Real.log B := Real.log_le_log (by linarith) (by linarith)
  have hd := Real.log_sub_log_sub_one_le (show 1 < B by linarith)
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · have h1 : B * (Real.log B - Real.log (B - 1)) ≤ B * (1 / (B - 1)) :=
      mul_le_mul_of_nonneg_left hd (by linarith)
    have h2 : B * (1 / (B - 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    linarith

/-- `ln 2 ≤ 1` and `ln 3 ≤ 2`. -/
theorem Real.log_two_le_one_and_log_three_le_two : Real.log 2 ≤ 1 ∧ Real.log 3 ≤ 2 := by
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  constructor <;> linarith
