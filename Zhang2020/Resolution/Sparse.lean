module

public import Zhang2020.Defs

/-! # The Stirling form `G` of Eq. (50) for `⟨k⟩ < 2`

With `E = κN/2`, `0 < κ < 2` (so `E < N`): the derivative of Eq. (51) is negative on `(0, E/2]` once
`N ≥ 12` (`stirlingDeriv_neg_of_lt_two`), and on `[E/2, E)` the value of `G` is at most
`(E/2) ln N + O(N)` (`stirlingLogPosterior_le_of_lt_two`), while `G(1) ≥ (N - 3) ln N - O(N)`
(`le_stirlingLogPosterior_one_of_lt_two`). -/

@[expose] public section

namespace Zhang2020

/-- For `0 < κ < 2`, `N ≥ 12` and `0 < B ≤ E/2`, the derivative of Eq. (51) is negative. -/
theorem stirlingDeriv_neg_of_lt_two {κ N B : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2) (hN : 12 ≤ N)
    (hB : 0 < B)
    (hBE : B ≤ κ * N / 2 / 2) :
    (κ * N / 2 - N) / B +
      Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) < 0 := by
  set E := κ * N / 2 with hE
  have hN0 : 0 < N := by linarith
  have hE0 : 0 < E := by positivity
  have hEN : E < N := by rw [hE]; nlinarith
  have h1 : (E - N) / B < 0 := div_neg_of_neg_of_pos (by linarith) hB
  have hEB : E / 2 ≤ E - B := by linarith
  have hNB : N / 2 ≤ N - B := by linarith
  have hnum : 0 ≤ (N + 2 * E - B) * B ^ 2 := by
    have : 0 ≤ N + 2 * E - B := by linarith
    positivity
  have hden : (N + 2 * E - B) * B ^ 2 ≤ (E - B) ^ 2 * (N - B) ^ 2 := by
    have a1 : N + 2 * E - B ≤ 3 * N := by linarith
    have a2 : B ^ 2 ≤ (E / 2) ^ 2 := pow_le_pow_left₀ hB.le hBE 2
    have a3 : (E / 2) ^ 2 ≤ (E - B) ^ 2 := pow_le_pow_left₀ (by positivity) hEB 2
    have a4 : (N / 2) ^ 2 ≤ (N - B) ^ 2 := pow_le_pow_left₀ (by positivity) hNB 2
    have a5 : (N + 2 * E - B) * B ^ 2 ≤ 3 * N * (E / 2) ^ 2 :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    have a6 : 3 * N * (E / 2) ^ 2 ≤ (E / 2) ^ 2 * (N / 2) ^ 2 := by
      have : 0 ≤ (E / 2) ^ 2 := by positivity
      nlinarith
    have a7 : (E / 2) ^ 2 * (N / 2) ^ 2 ≤ (E - B) ^ 2 * (N - B) ^ 2 :=
      mul_le_mul a3 a4 (by positivity) (by positivity)
    linarith
  have h2 : Real.log ((N + 2 * E - B) * B ^ 2 / ((E - B) ^ 2 * (N - B) ^ 2)) ≤ 0 := by
    apply Real.log_nonpos (div_nonneg hnum (by positivity))
    rw [div_le_one (by have : 0 < E - B := by linarith
                       have : 0 < N - B := by linarith
                       positivity)]
    exact hden
  linarith

/-- For `0 < κ < 2`, `N ≥ 1` and `E/2 ≤ B < E`, `G(B) ≤ (E/2) ln N + N (ln(4/κ) + 1)`. -/
theorem stirlingLogPosterior_le_of_lt_two {κ N B : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2) (hN : 1 ≤ N)
    (hB1 : κ * N / 2 / 2 ≤ B) (hB2 : B < κ * N / 2) :
    stirlingLogPosterior N (κ * N / 2) B ≤
      κ * N / 2 / 2 * Real.log N + N * (Real.log (4 / κ) + 1) := by
  set E := κ * N / 2 with hE
  set L := Real.log N with hL
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hN
  have hE0 : 0 < E := by positivity
  have hEN : E < N := by rw [hE]; nlinarith
  have hB0 : 0 < B := by linarith
  have hlogE : Real.log E = Real.log (κ / 2) + L := by
    rw [hE, show κ * N / 2 = κ / 2 * N by ring, Real.log_mul (by positivity) hN0.ne']
  have hlogE2 : Real.log (E / 2) = Real.log (κ / 4) + L := by
    rw [hE, show κ * N / 2 / 2 = κ / 4 * N by ring, Real.log_mul (by positivity) hN0.ne']
  have hk2 : Real.log (κ / 2) < 0 := Real.log_neg (by positivity) (by linarith)
  have hk4 : Real.log (κ / 4) = - Real.log (4 / κ) := by
    rw [← Real.log_inv, inv_div]
  have hk4' : 0 < Real.log (4 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ0]; linarith)
  -- the six terms of `G`
  have t1 : (E - N) * Real.log B ≤ (E - N) * Real.log (E / 2) :=
    mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity) hB1) (by linarith)
  have t2 : 2 * (E - B) * Real.log (E - B) ≤ 2 * (E - B) * Real.log E :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have t3 : 2 * B * Real.log B ≤ 2 * B * Real.log E :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hB0 hB2.le) (by linarith)
  have t4 : 2 * (N - B) * Real.log (N - B) ≤ 2 * (N - B) * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have t6 : (2 * E + N - B) * L ≤ (2 * E + N - B) * Real.log (2 * E + N - B) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hN0 (by linarith)) (by linarith)
  unfold stirlingLogPosterior
  rw [hlogE] at t2 t3
  rw [hlogE2, hk4] at t1
  have hmain : (E - N) * (-Real.log (4 / κ) + L) + 2 * (E - B) * (Real.log (κ / 2) + L) +
      2 * B * (Real.log (κ / 2) + L) + 2 * (N - B) * L + B - (2 * E + N - B) * L =
      (E - B) * L + (N - E) * Real.log (4 / κ) + 2 * E * Real.log (κ / 2) + B := by ring
  have h1 : (E - B) * L ≤ E / 2 * L := mul_le_mul_of_nonneg_right (by linarith) hL0
  have h2 : (N - E) * Real.log (4 / κ) ≤ N * Real.log (4 / κ) :=
    mul_le_mul_of_nonneg_right (by linarith) hk4'.le
  have h3 : 2 * E * Real.log (κ / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hk2.le
  nlinarith

/-- For `0 < κ < 2`, `N ≥ 2` and `E ≥ 2`,
`G(1) ≥ (N - 3) ln N - N (2 ln(4/κ) + 2 ln 2 + 3 ln 3)`. -/
theorem le_stirlingLogPosterior_one_of_lt_two {κ N : ℝ} (hκ0 : 0 < κ) (hκ : κ < 2) (hN : 2 ≤ N)
    (hE2 : 2 ≤ κ * N / 2) :
    (N - 3) * Real.log N - N * (2 * Real.log (4 / κ) + 2 * Real.log 2 + 3 * Real.log 3) ≤
      stirlingLogPosterior N (κ * N / 2) 1 := by
  set E := κ * N / 2 with hE
  set L := Real.log N with hL
  have hN0 : 0 < N := by linarith
  have hEN : E < N := by rw [hE]; nlinarith
  have hlogE2 : Real.log (E / 2) = -Real.log (4 / κ) + L := by
    rw [hE, show κ * N / 2 / 2 = κ / 4 * N by ring, Real.log_mul (by positivity) hN0.ne',
      ← Real.log_inv, inv_div]
  have hk4' : 0 < Real.log (4 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ0]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have t2 : 2 * (E - 1) * Real.log (E / 2) ≤ 2 * (E - 1) * Real.log (E - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have t4 : 2 * (N - 1) * Real.log (N / 2) ≤ 2 * (N - 1) * Real.log (N - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  have t6 : (2 * E + N - 1) * Real.log (2 * E + N - 1) ≤ (2 * E + N - 1) * Real.log (3 * N) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith)
  rw [hlogE2] at t2
  rw [Real.log_div hN0.ne' two_ne_zero] at t4
  rw [Real.log_mul (by norm_num) hN0.ne'] at t6
  unfold stirlingLogPosterior
  simp only [Real.log_one, mul_zero, zero_add, add_zero, mul_one]
  have h1 : -(2 * (E - 1) * Real.log (4 / κ)) ≥ -(2 * N * Real.log (4 / κ)) := by
    have := mul_le_mul_of_nonneg_right (show E - 1 ≤ N by linarith) hk4'.le
    linarith
  have h2 : (2 * E + N - 1) * Real.log 3 ≤ 3 * N * Real.log 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hl3.le
  nlinarith

end Zhang2020
