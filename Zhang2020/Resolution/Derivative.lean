module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The sign of `dG/dB` (Eq. (51)) for a sparse network

With `E = κN/2`, `κ > 2` and `a = (κ - 2)/2 = E/N - 1`, on `0 < B ≤ N/2` the derivative of Eq. (51),
`(E - N)/B + ln((N + 2E - B) B² / ((E - B)² (N - B)²))`, is `aN/B + 2 ln B - 3 ln N + ψ(B/N)` with
`ψ(y) = ln(1 + κ - y) - 2 ln(κ/2 - y) - 2 ln(1 - y)` bounded on `[0, 1/2]`
(`stirlingDeriv_le`, `le_stirlingDeriv`). So for large `N`, with `x = B ln N / N`, it is negative
when `x ≥ a + δ` (`eventually_stirlingDeriv_neg`) and positive when `x ≤ a - δ`
(`eventually_stirlingDeriv_pos`). -/

@[expose] public section

open Filter Real

namespace Zhang2020

/-- The logarithm in Eq. (51), split into its factors. -/
private theorem log_stirlingDeriv_split {κ N B : ℝ} (hκ : 1 < κ) (hN : 0 < N) (hB : 0 < B)
    (hBN : B ≤ N / 2) :
    Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) =
      Real.log (N + κ * N - B) + 2 * Real.log B - 2 * Real.log (κ * N / 2 - B) -
        2 * Real.log (N - B) := by
  have h1 : 0 < N + κ * N - B := by nlinarith
  have h2 : 0 < κ * N / 2 - B := by nlinarith
  have h3 : 0 < N - B := by linarith
  rw [show N + 2 * (κ * N / 2) - B = N + κ * N - B by ring,
    Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- The upper bound `dG/dB ≤ aN/B + 2 ln B - 3 ln N + K₁` on `0 < B ≤ N/2`. -/
theorem stirlingDeriv_le {κ N B : ℝ} (hκ : 2 < κ) (hN : 0 < N) (hB : 0 < B) (hBN : B ≤ N / 2) :
    (κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) ≤
      (κ - 2) / 2 * N / B + 2 * Real.log B - 3 * Real.log N +
        (Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2) := by
  rw [log_stirlingDeriv_split (by linarith) hN hB hBN]
  have e1 : Real.log (N + κ * N - B) ≤ Real.log (1 + κ) + Real.log N := by
    rw [← Real.log_mul (by linarith) hN.ne']
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have e2 : Real.log ((κ - 1) / 2) + Real.log N ≤ Real.log (κ * N / 2 - B) := by
    rw [← Real.log_mul (by linarith) hN.ne']
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have e3 : Real.log N - Real.log 2 ≤ Real.log (N - B) := by
    rw [← Real.log_div hN.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  have e4 : (κ * N / 2 - N) / B = (κ - 2) / 2 * N / B := by ring
  rw [e4]
  linarith

/-- The lower bound `dG/dB ≥ aN/B + 2 ln B - 3 ln N + K₂` on `0 < B ≤ N/2`. -/
theorem le_stirlingDeriv {κ N B : ℝ} (hκ : 2 < κ) (hN : 0 < N) (hB : 0 < B) (hBN : B ≤ N / 2) :
    (κ - 2) / 2 * N / B + 2 * Real.log B - 3 * Real.log N +
        (Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2)) ≤
      (κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) := by
  rw [log_stirlingDeriv_split (by linarith) hN hB hBN]
  have e1 : Real.log (1 / 2 + κ) + Real.log N ≤ Real.log (N + κ * N - B) := by
    rw [← Real.log_mul (by linarith) hN.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have e2 : Real.log (κ * N / 2 - B) ≤ Real.log (κ / 2) + Real.log N := by
    rw [← Real.log_mul (by linarith) hN.ne']
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  have e3 : Real.log (N - B) ≤ Real.log N := Real.log_le_log (by linarith) (by linarith)
  have e4 : (κ * N / 2 - N) / B = (κ - 2) / 2 * N / B := by ring
  rw [e4]
  linarith

/-- **`dG/dB < 0` above the window**: for `δ > 0` and large `N`, every `0 < B ≤ N/2` with
`B ln N / N ≥ a + δ` has `dG/dB < 0`. -/
theorem eventually_stirlingDeriv_neg {κ δ : ℝ} (hκ : 2 < κ) (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ B, 0 < B → B ≤ N / 2 → (κ - 2) / 2 + δ ≤ B * Real.log N / N →
      (κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) < 0 := by
  set a := (κ - 2) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  set K₁ := Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2 with hK₁
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (max 0 (K₁ * (a + δ) / δ)),
    eventually_gt_atTop 0] with N hL hN B hB hBN hx
  have hL0 : 0 < Real.log N := lt_of_le_of_lt (le_max_left _ _) hL
  have hLK : K₁ * (a + δ) / δ < Real.log N := lt_of_le_of_lt (le_max_right _ _) hL
  have hup := stirlingDeriv_le hκ hN hB hBN
  have hlogB : Real.log B ≤ Real.log N := Real.log_le_log hB (by linarith)
  -- `aN/B ≤ a ln N / (a + δ)`
  have hNB : N / B ≤ Real.log N / (a + δ) := by
    rw [div_le_div_iff₀ hB (by linarith)]
    rw [le_div_iff₀ hN] at hx
    linarith
  have haNB : a * N / B ≤ a * (Real.log N / (a + δ)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hNB ha0.le
  have hfin : a * (Real.log N / (a + δ)) - Real.log N + K₁ < 0 := by
    have h1 : K₁ * (a + δ) < δ * Real.log N := by
      rwa [div_lt_iff₀ hδ, mul_comm (Real.log N)] at hLK
    have h2 : a * (Real.log N / (a + δ)) - Real.log N + K₁ =
        (K₁ * (a + δ) - δ * Real.log N) / (a + δ) := by
      field_simp; ring
    rw [h2]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

/-- **`dG/dB > 0` below the window**: for `0 < δ < a` and large `N`, every `0 < B ≤ N/2` with
`B ln N / N ≤ a - δ` has `dG/dB > 0`. -/
theorem eventually_stirlingDeriv_pos {κ δ : ℝ} (hκ : 2 < κ) (hδ : 0 < δ) (hδa : δ < (κ - 2) / 2) :
    ∀ᶠ N : ℝ in atTop, ∀ B, 0 < B → B ≤ N / 2 → B * Real.log N / N ≤ (κ - 2) / 2 - δ →
      0 < (κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) := by
  set a := (κ - 2) / 2 with ha
  set K₂ := Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2) with hK₂
  set K := 2 * Real.log (4 / δ) - 2 - K₂ with hK
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (max 0 (K * (a - δ) * 2 / δ)),
    eventually_gt_atTop 0] with N hL hN B hB hBN hx
  have hL0 : 0 < Real.log N := lt_of_le_of_lt (le_max_left _ _) hL
  have hLK : K * (a - δ) * 2 / δ < Real.log N := lt_of_le_of_lt (le_max_right _ _) hL
  have hlow := le_stirlingDeriv hκ hN hB hBN
  set u := N / B with hu
  have hu0 : 0 < u := div_pos hN hB
  -- `ln B = ln N - ln u`
  have hlogB : Real.log B = Real.log N - Real.log u := by
    rw [hu, Real.log_div hN.ne' hB.ne']; ring
  -- `ln u ≤ (δ/4) u + ln(4/δ) - 1`
  have hlogu : Real.log u ≤ δ / 4 * u + Real.log (4 / δ) - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < δ / 4 * u by positivity)
    rw [Real.log_mul (by positivity) hu0.ne'] at h
    have : Real.log (δ / 4) = - Real.log (4 / δ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  -- `u ≥ ln N / (a - δ)`
  have hux : Real.log N ≤ (a - δ) * u := by
    rw [hu, mul_div_assoc']
    rw [div_le_iff₀ hN] at hx
    rw [le_div_iff₀ hB]
    linarith
  have haNB : a * N / B = a * u := by rw [hu, mul_div_assoc]
  have hmain : 0 < a * u - 2 * Real.log u - Real.log N + K₂ := by
    have h1 : K * (a - δ) * 2 < δ * Real.log N := by
      rwa [div_lt_iff₀ hδ, mul_comm (Real.log N)] at hLK
    have hamd : 0 < a - δ := by linarith
    -- `(δ/2) u ≥ (δ/2) ln N / (a - δ)`
    have h2 : δ / 2 * Real.log N ≤ (a - δ) * (δ / 2 * u) := by nlinarith
    have h3 : K < δ / 2 * u := by
      by_contra hc
      push Not at hc
      have : (a - δ) * (δ / 2 * u) ≤ (a - δ) * K := mul_le_mul_of_nonneg_left hc hamd.le
      nlinarith
    nlinarith
  linarith

end Zhang2020
