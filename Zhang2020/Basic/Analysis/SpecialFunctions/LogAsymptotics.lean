module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Eventual bounds with logarithms

For large `N`: `N / log N` exceeds any constant, `P + Q log log N ≤ δ log N` and
`R + S log N ≤ δ N` for every `δ > 0`; all from `log = o(id)` at infinity. -/

@[expose] public section

open Filter

/-- For large `N`, `N / ln N` exceeds any constant. -/
theorem Real.eventually_le_div_log (c : ℝ) : ∀ᶠ N : ℝ in atTop, c ≤ N / Real.log N := by
  have h := Real.isLittleO_log_id_atTop.def (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, eventually_gt_atTop (Real.exp 1)] with N hN hN1
  have hN0 : 0 < N := lt_trans (Real.exp_pos 1) hN1
  have hL : 1 < Real.log N := by rw [Real.lt_log_iff_exp_lt hN0]; exact hN1
  simp only [Real.norm_eq_abs, id, abs_of_pos hN0, abs_of_pos (by linarith : (0 : ℝ) < Real.log N)]
    at hN
  rw [le_div_iff₀ (by linarith)]
  have hc : c ≤ |c| + 1 := by linarith [le_abs_self c]
  have : (|c| + 1) * Real.log N ≤ N := by
    have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ |c| + 1)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  nlinarith

/-- For large `N`, `P + Q ln ln N ≤ δ ln N`. -/
theorem Real.eventually_add_mul_log_log_le_mul_log (P Q : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, P + Q * Real.log (Real.log N) ≤ δ * Real.log N := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (c := δ / 2 / (|Q| + 1)) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (2 * |P| / δ + 1)] with N hN hL
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  simp only [Function.comp, Real.norm_eq_abs, id, abs_of_pos hL0] at hN
  have h1 : Q * Real.log (Real.log N) ≤ |Q| * (δ / 2 / (|Q| + 1) * Real.log N) := by
    calc Q * Real.log (Real.log N) ≤ |Q| * |Real.log (Real.log N)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |Q| * (δ / 2 / (|Q| + 1) * Real.log N) := mul_le_mul_of_nonneg_left hN (abs_nonneg Q)
  have h2 : |Q| * (δ / 2 / (|Q| + 1) * Real.log N) ≤ δ / 2 * Real.log N := by
    rw [← mul_assoc, ← mul_div_assoc, mul_comm |Q| (δ / 2), mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hL0.le
    have : |Q| / (|Q| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h3 : P ≤ δ / 2 * Real.log N := by
    have : 2 * |P| / δ ≤ Real.log N := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith [le_abs_self P]
  linarith

/-- For large `N`, `R + S ln N ≤ δ N`. -/
theorem Real.eventually_add_mul_log_le_mul (R S : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, R + S * Real.log N ≤ δ * N := by
  have h := Real.isLittleO_log_id_atTop.def (c := δ / 2 / (|S| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (2 * |R| / δ + 1)] with N hN hN1
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN1
  simp only [Real.norm_eq_abs, id, abs_of_pos hN0] at hN
  have h1 : S * Real.log N ≤ |S| * (δ / 2 / (|S| + 1) * N) := by
    calc S * Real.log N ≤ |S| * |Real.log N| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |S| * (δ / 2 / (|S| + 1) * N) := mul_le_mul_of_nonneg_left hN (abs_nonneg S)
  have h2 : |S| * (δ / 2 / (|S| + 1) * N) ≤ δ / 2 * N := by
    rw [← mul_assoc, ← mul_div_assoc, mul_comm |S| (δ / 2), mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ hN0.le
    have : |S| / (|S| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h3 : R ≤ δ / 2 * N := by
    have : 2 * |R| / δ ≤ N := by linarith
    rw [div_le_iff₀ hδ] at this
    linarith [le_abs_self R]
  linarith
