module

public import Zhang2020.Resolution.Stirling
public import Zhang2020.Resolution.Derivative
public import Zhang2020.Basic.Analysis.SpecialFunctions.LogAsymptotics
public import Zhang2020.Basic.Analysis.SpecialFunctions.MulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The main term of `ln P(A, b)` around the window of Eq. (52)

With `a = (⟨k⟩ - 2)/2` and `x = B ln N / N`, the leading part of `G(B') - G(B)` is
`N (φ(x') - φ(x))` with `φ(x) = a ln x - x`, concave with its maximum at `x = a`. For
`0 < ε ≤ a` the minimum of `φ` over the window `|x' - a| ≤ ε/2` exceeds its maximum over
`|x - a| ≥ ε` by a positive amount (`exists_gap_below_window`, `exists_gap_above_window`), from
`ln((1 + v/2)/(1 - v)) > 3v/2` and `ln((1 - v/2)/(1 + v)) > -3v/2` for `v = ε/a`
(`lt_log_one_add_half_sub_log_one_sub`, `log_one_add_sub_log_one_sub_half_lt`). The other terms of
`G` and the remainders of Stirling's formula are of the order of `(N / ln N) ln ln N` near the
window. -/

@[expose] public section

open Filter Real

namespace Zhang2020

/-- `ln((1 + v/2)/(1 - v)) > 3v/2` for `0 < v < 1`. -/
private theorem lt_log_one_add_half_sub_log_one_sub {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    3 * v / 2 < Real.log (1 + v / 2) - Real.log (1 - v) := by
  set f : ℝ → ℝ := fun t => Real.log (1 + t / 2) - Real.log (1 - t) - 3 * t / 2 with hf
  have hderiv : ∀ t, 0 ≤ t → t < 1 →
      HasDerivAt f (3 * t * (1 + t) / (2 * (2 + t) * (1 - t))) t := by
    intro t ht0 ht1
    have h1 : HasDerivAt (fun t : ℝ => 1 + t / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h3 := ((h1.log (by linarith)).sub (h2.log (by linarith))).sub
      ((hasDerivAt_id t).const_mul (3 / 2))
    convert h3 using 1
    · ext s; simp [hf]; ring
    · have : (1 : ℝ) - t ≠ 0 := by linarith
      have : (2 : ℝ) + t ≠ 0 := by linarith
      field_simp
      ring
  have hmono : StrictMonoOn f (Set.Icc 0 v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 v) (fun t ht => ?_) fun t ht => ?_
    · exact (hderiv t ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      rw [(hderiv t ht.1.le (by linarith [ht.2])).deriv]
      have : 0 < 1 - t := by linarith [ht.2]
      have : 0 < t := ht.1
      positivity
  have := hmono ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv
  simp only [hf, zero_div, add_zero, sub_zero, Real.log_one, mul_zero] at this
  linarith

/-- `ln((1 + v)/(1 - v/2)) < 3v/2` for `0 < v ≤ 1`. -/
private theorem log_one_add_sub_log_one_sub_half_lt {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    Real.log (1 + v) - Real.log (1 - v / 2) < 3 * v / 2 := by
  set g : ℝ → ℝ := fun t => 3 * t / 2 - Real.log (1 + t) + Real.log (1 - t / 2) with hg
  have hderiv : ∀ t, 0 ≤ t → t ≤ 1 →
      HasDerivAt g (3 * t * (1 - t) / (2 * (1 + t) * (2 - t))) t := by
    intro t ht0 ht1
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun t : ℝ => 1 - t / 2) (-(1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_sub 1
    have h3 := (((hasDerivAt_id t).const_mul (3 / 2)).sub (h1.log (by linarith))).add
      (h2.log (by linarith))
    convert h3 using 1
    · ext s; simp [hg]; ring
    · have : (1 : ℝ) + t ≠ 0 := by linarith
      have : (2 : ℝ) - t ≠ 0 := by linarith
      field_simp
      ring
  have hmono : StrictMonoOn g (Set.Icc 0 v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 v) (fun t ht => ?_) fun t ht => ?_
    · exact (hderiv t ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      rw [(hderiv t ht.1.le (by linarith [ht.2])).deriv]
      have : 0 < 1 - t := by linarith [ht.2]
      have : 0 < 2 - t := by linarith [ht.2]
      have : 0 < t := ht.1
      positivity
  have := hmono ⟨le_rfl, hv.le⟩ ⟨hv.le, le_rfl⟩ hv
  simp only [hg, zero_div, add_zero, sub_zero, Real.log_one, mul_zero] at this
  linarith

/-- `φ(x) = a ln x - x` increases on `(0, a]`, strictly below `a`. -/
private theorem phi_mono {a w u : ℝ} (hw : 0 < w) (hwu : w ≤ u) (hu : u ≤ a) :
    a * Real.log w - w ≤ a * Real.log u - u := by
  have hu0 : 0 < u := lt_of_lt_of_le hw hwu
  have h := Real.log_le_sub_one_of_pos (div_pos hw hu0)
  rw [Real.log_div hw.ne' hu0.ne'] at h
  have e : u * (w / u - 1) = w - u := by field_simp
  have h2 := mul_le_mul_of_nonneg_left h hu0.le
  have h3 : u * (Real.log w - Real.log u) ≥ a * (Real.log w - Real.log u) := by
    have : Real.log w - Real.log u ≤ 0 := by
      have := Real.log_le_log hw hwu; linarith
    nlinarith
  nlinarith

/-- `φ` increases strictly on `(0, a]`. -/
private theorem phi_strictMono {a w u : ℝ} (hw : 0 < w) (hwu : w < u) (hu : u < a) :
    a * Real.log w - w < a * Real.log u - u := by
  have hu0 : 0 < u := lt_trans hw hwu
  have h := Real.log_le_sub_one_of_pos (div_pos hw hu0)
  rw [Real.log_div hw.ne' hu0.ne'] at h
  have e : u * (w / u - 1) = w - u := by field_simp
  have h2 := mul_le_mul_of_nonneg_left h hu0.le
  have hl : Real.log w - Real.log u < 0 := by
    have := Real.log_lt_log hw hwu; linarith
  have h3 : u * (Real.log w - Real.log u) > a * (Real.log w - Real.log u) := by nlinarith
  nlinarith

/-- `φ(x) = a ln x - x` decreases on `[a, ∞)`, with
`φ(x) ≤ φ(w) - (x - w)(1 - a/w)` for `a ≤ w ≤ x`. -/
private theorem phi_drop {a w x : ℝ} (ha : 0 < a) (haw : a ≤ w) (hwx : w ≤ x) :
    a * Real.log x - x ≤ a * Real.log w - w - (x - w) * (1 - a / w) := by
  have hw : 0 < w := lt_of_lt_of_le ha haw
  have hx : 0 < x := lt_of_lt_of_le hw hwx
  have h := Real.log_le_sub_one_of_pos (div_pos hx hw)
  rw [Real.log_div hx.ne' hw.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have e : a * (x / w - 1) = (x - w) * (a / w) := by field_simp
  nlinarith

/-- **Below the window**: for `0 < ε < a`, `φ(x') - φ(x) ≥ c > 0` for every `0 < x ≤ a - ε` and
every `|x' - a| ≤ ε/2`. -/
theorem exists_gap_below_window {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a) :
    ∃ c > 0, ∀ x x', 0 < x → x ≤ a - ε → |x' - a| ≤ ε / 2 →
      c ≤ (a * Real.log x' - x') - (a * Real.log x - x) := by
  set c := min (a * Real.log (a - ε / 2) - (a - ε / 2)) (a * Real.log (a + ε / 2) - (a + ε / 2)) -
    (a * Real.log (a - ε) - (a - ε)) with hc
  have h1 : a * Real.log (a - ε) - (a - ε) < a * Real.log (a - ε / 2) - (a - ε / 2) :=
    phi_strictMono (by linarith) (by linarith) (by linarith)
  have h2 : a * Real.log (a - ε) - (a - ε) < a * Real.log (a + ε / 2) - (a + ε / 2) := by
    have hv := lt_log_one_add_half_sub_log_one_sub (v := ε / a) (div_pos hε ha)
        (by rw [div_lt_one ha]; exact hεa)
    have e1 : Real.log (a + ε / 2) = Real.log a + Real.log (1 + ε / a / 2) := by
      rw [← Real.log_mul ha.ne' (by positivity)]; congr 1; field_simp
    have e2 : Real.log (a - ε) = Real.log a + Real.log (1 - ε / a) := by
      have : 0 < 1 - ε / a := by rw [sub_pos, div_lt_one ha]; exact hεa
      rw [← Real.log_mul ha.ne' this.ne']
      congr 1; field_simp
    rw [e1, e2]
    have := mul_lt_mul_of_pos_left hv ha
    have e3 : a * (3 * (ε / a) / 2) = 3 * ε / 2 := by field_simp
    nlinarith
  refine ⟨c, sub_pos.2 (lt_min h1 h2), fun x x' hx hxa hx' => ?_⟩
  rw [abs_le] at hx'
  have hphix : a * Real.log x - x ≤ a * Real.log (a - ε) - (a - ε) :=
    phi_mono hx hxa (by linarith)
  have hphix' : min (a * Real.log (a - ε / 2) - (a - ε / 2))
      (a * Real.log (a + ε / 2) - (a + ε / 2)) ≤ a * Real.log x' - x' := by
    rcases le_total x' a with h | h
    · exact le_trans (min_le_left _ _) (phi_mono (by linarith) (by linarith) h)
    · refine le_trans (min_le_right _ _) ?_
      have := phi_drop ha h (show x' ≤ a + ε / 2 by linarith)
      have : 0 ≤ (a + ε / 2 - x') * (1 - a / x') := by
        apply mul_nonneg (by linarith)
        rw [sub_nonneg, div_le_one (by linarith)]; exact h
      linarith
  linarith

/-- **Above the window**: for `0 < ε ≤ a`, `φ(x') - φ(x) ≥ c + (x - (a + ε)) ε/(a + ε)` with
`c > 0`, for every `x ≥ a + ε` and every `|x' - a| ≤ ε/2`. -/
theorem exists_gap_above_window {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε ≤ a) :
    ∃ c > 0, ∀ x x', a + ε ≤ x → |x' - a| ≤ ε / 2 →
      c + (x - (a + ε)) * (ε / (a + ε)) ≤ (a * Real.log x' - x') - (a * Real.log x - x) := by
  set c := min (a * Real.log (a - ε / 2) - (a - ε / 2)) (a * Real.log (a + ε / 2) - (a + ε / 2)) -
    (a * Real.log (a + ε) - (a + ε)) with hc
  have h1 : a * Real.log (a + ε) - (a + ε) < a * Real.log (a - ε / 2) - (a - ε / 2) := by
    have hv := log_one_add_sub_log_one_sub_half_lt (v := ε / a) (div_pos hε ha)
        (by rw [div_le_one ha]; exact hεa)
    have e1 : Real.log (a + ε) = Real.log a + Real.log (1 + ε / a) := by
      rw [← Real.log_mul ha.ne' (by positivity)]; congr 1; field_simp
    have e2 : Real.log (a - ε / 2) = Real.log a + Real.log (1 - ε / a / 2) := by
      have : 0 < 1 - ε / a / 2 := by
        have : ε / a ≤ 1 := by rw [div_le_one ha]; exact hεa
        linarith
      rw [← Real.log_mul ha.ne' this.ne']
      congr 1; field_simp
    rw [e1, e2]
    have := mul_lt_mul_of_pos_left hv ha
    have e3 : a * (3 * (ε / a) / 2) = 3 * ε / 2 := by field_simp
    nlinarith
  have h2 : a * Real.log (a + ε) - (a + ε) < a * Real.log (a + ε / 2) - (a + ε / 2) := by
    have := phi_drop ha (show a ≤ a + ε / 2 by linarith) (show a + ε / 2 ≤ a + ε by linarith)
    have : 0 < (a + ε - (a + ε / 2)) * (1 - a / (a + ε / 2)) := by
      apply mul_pos (by linarith)
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    linarith
  refine ⟨c, sub_pos.2 (lt_min h1 h2), fun x x' hx hx' => ?_⟩
  rw [abs_le] at hx'
  have hphix := phi_drop ha (show a ≤ a + ε by linarith) hx
  have e : 1 - a / (a + ε) = ε / (a + ε) := by field_simp; ring
  rw [e] at hphix
  have hphix' : min (a * Real.log (a - ε / 2) - (a - ε / 2))
      (a * Real.log (a + ε / 2) - (a + ε / 2)) ≤ a * Real.log x' - x' := by
    rcases le_total x' a with h | h
    · exact le_trans (min_le_left _ _) (phi_mono (by linarith) (by linarith) h)
    · refine le_trans (min_le_right _ _) ?_
      have := phi_drop ha h (show x' ≤ a + ε / 2 by linarith)
      have : 0 ≤ (a + ε / 2 - x') * (1 - a / x') := by
        apply mul_nonneg (by linarith)
        rw [sub_nonneg, div_le_one (by linarith)]; exact h
      linarith
  linarith

/-- The antiderivative `A N ln t + 2t ln t - 2t - 3t ln N + K t` of the bounds on `G'` in the variable
`X = t ln N / N`: `A N (ln N - ln ln N) + N (A ln X - X) + (N/ln N)(2X ln X - 2X(ln ln N + 1) + K X)`. -/
theorem antiderivative_eq_window_form {N t : ℝ} (A K : ℝ) (hN : 1 < N) (ht : 0 < t) :
    A * N * Real.log t + 2 * t * Real.log t - 2 * t - 3 * Real.log N * t + K * t =
      A * N * (Real.log N - Real.log (Real.log N)) +
        N * (A * Real.log (t * Real.log N / N) - t * Real.log N / N) +
        N / Real.log N * (2 * (t * Real.log N / N) * Real.log (t * Real.log N / N) -
          2 * (t * Real.log N / N) * (Real.log (Real.log N) + 1) + K * (t * Real.log N / N)) := by
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hX : Real.log (t * Real.log N / N) = Real.log t + Real.log (Real.log N) - Real.log N := by
    rw [Real.log_div (by positivity) hN0.ne', Real.log_mul ht.ne' hL.ne']
  rw [hX]
  field_simp
  ring

/-- `ψ(u) = -(u - 1) ln(u - 1) - (E - u) ln(E - u)` increases on `[2, E/2]`, with
`ψ(t) - ψ(s) ≤ (t - s)(ln(E - s) - ln(s - 1))`. -/
theorem psi_sub_bounds {E s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ E / 2) :
    0 ≤ (-(t - 1) * Real.log (t - 1) - (E - t) * Real.log (E - t)) -
        (-(s - 1) * Real.log (s - 1) - (E - s) * Real.log (E - s)) ∧
      (-(t - 1) * Real.log (t - 1) - (E - t) * Real.log (E - t)) -
          (-(s - 1) * Real.log (s - 1) - (E - s) * Real.log (E - s)) ≤
        (t - s) * (Real.log (E - s) - Real.log (s - 1)) := by
  obtain ⟨h1, h2⟩ := Real.mul_log_sub_mul_log_bounds (p := s - 1) (u := t - 1) (by linarith)
      (by linarith)
  obtain ⟨h3, h4⟩ := Real.mul_log_sub_mul_log_bounds (p := E - t) (u := E - s) (by linarith)
      (by linarith)
  have hl : Real.log (t - 1) ≤ Real.log (E - t) := Real.log_le_log (by linarith) (by linarith)
  have hts : 0 ≤ t - s := by linarith
  constructor
  · have := mul_le_mul_of_nonneg_left hl hts
    nlinarith
  · nlinarith

/-- **The uniform model against the non-uniform one** for the construction: with `E = B(m + 1)`,
`ringLogPosteriorUnif - ringLogPosterior = ln (E - 1)! + E - 1 + ψ(B) - r(B - 1) - B r(m)` with
`ψ(B) = -(B - 1) ln(B - 1) - (E - B) ln(E - B)`. -/
theorem ringLogPosteriorUnif_sub_ringLogPosterior (n m B : ℕ) (hm : 1 ≤ m) (hB : 2 ≤ B) :
    ringLogPosteriorUnif n m B - ringLogPosterior n m B =
      Real.log ((B * (m + 1) - 1).factorial : ℝ) + ((B : ℝ) * (m + 1) - 1) +
        (-((B : ℝ) - 1) * Real.log ((B : ℝ) - 1) -
          ((B : ℝ) * (m + 1) - B) * Real.log ((B : ℝ) * (m + 1) - B)) -
        stirlingRem (B - 1) - B * stirlingRem m := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hch1 : Real.log (((B + B * m - 1).choose (B * m) : ℕ) : ℝ) =
      Real.log ((B * (m + 1) - 1).factorial : ℝ) - Real.log ((B * m).factorial : ℝ) -
        Real.log ((B - 1).factorial : ℝ) := by
    rw [Real.log_choose (by omega), show B + B * m - 1 - B * m = B - 1 by omega,
      show B + B * m - 1 = B * (m + 1) - 1 by rw [Nat.mul_succ]; omega]
  have hdf : Real.log ((Nat.doubleFactorial (2 * m) : ℕ) : ℝ) =
      m * Real.log 2 + Real.log (m.factorial : ℝ) := by
    rw [Nat.doubleFactorial_two_mul]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc1 : ((B - 1 : ℕ) : ℝ) = B - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hB2 : Real.log ((B : ℝ) / 2) = Real.log B - Real.log 2 :=
    Real.log_div hB0.ne' two_ne_zero
  have hBm : ((B : ℝ) * (m + 1) - B) * Real.log ((B : ℝ) * (m + 1) - B) =
      B * m * (Real.log B + Real.log m) := by
    rw [show (B : ℝ) * (m + 1) - B = B * m by ring, Real.log_mul hB0.ne' hm0.ne']
  unfold ringLogPosteriorUnif ringLogPosterior
  rw [hch1, hdf, hB2, hBm, log_factorial_eq_stirlingRem (B - 1), log_factorial_eq_stirlingRem m,
      hc1]
  push_cast
  ring

/-- The size `B (1 + ln(n + m)) + ln(N + E)` of the error of Eq. (50) in the variable
`x = B ln N / N`, for `n + m ≤ (N + E)/B` and `E ≤ κN/2`:
at most `(N / ln N)(x (1 + ln(1 + κ/2) + ln ln N) - x ln x) + ln(1 + κ/2) + ln N`. -/
theorem eq50_error_le {N E B κ n m x : ℝ} (hN : 1 < N) (hB : 0 < B) (hE : 0 ≤ E) (hκ : 0 < κ)
    (hEκ : E ≤ κ * N / 2) (hnm0 : 0 < n + m) (hnm : n + m ≤ (N + E) / B)
    (hx : x = B * Real.log N / N) :
    B * (1 + Real.log (n + m)) + Real.log (N + E) ≤
      N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) - x * Real.log x) +
        Real.log (1 + κ / 2) + Real.log N := by
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hx0 : 0 < x := by rw [hx]; positivity
  have hBx : B = N / Real.log N * x := by rw [hx]; field_simp
  have h1 : Real.log (n + m) ≤ Real.log (1 + κ / 2) + Real.log (Real.log N) - Real.log x := by
    have h2 : n + m ≤ (1 + κ / 2) * Real.log N / x := by
      calc n + m ≤ (N + E) / B := hnm
        _ ≤ (1 + κ / 2) * N / B := by
            apply div_le_div_of_nonneg_right _ hB.le; nlinarith
        _ = (1 + κ / 2) * Real.log N / x := by rw [hBx]; field_simp
    calc Real.log (n + m) ≤ Real.log ((1 + κ / 2) * Real.log N / x) := Real.log_le_log hnm0 h2
      _ = _ := by
        rw [Real.log_div (by positivity) hx0.ne', Real.log_mul (by positivity) hL.ne']
  have h3 : Real.log (N + E) ≤ Real.log (1 + κ / 2) + Real.log N := by
    rw [← Real.log_mul (by positivity) hN0.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h4 : B * (1 + Real.log (n + m)) ≤
      B * (1 + (Real.log (1 + κ / 2) + Real.log (Real.log N) - Real.log x)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  rw [hBx] at h4
  have e : N / Real.log N * x * (1 + (Real.log (1 + κ / 2) + Real.log (Real.log N) - Real.log x)) =
      N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) - x * Real.log x) := by
    ring
  rw [hBx]
  linarith

/-- `G(N/2) - G(N) ≥ -N ((κ/2 + 2) ln 2 + ln(κ + 1)/2)` for `2N ≤ E ≤ κN/2`. -/
theorem neg_le_stirlingLogPosterior_half_sub {N E κ : ℝ} (hN : 1 < N) (hE : 2 * N ≤ E)
    (hEκ : E ≤ κ * N / 2) :
    -(N * ((κ / 2 + 2) * Real.log 2 + Real.log (κ + 1) / 2)) ≤
      stirlingLogPosterior N E (N / 2) - stirlingLogPosterior N E N := by
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  have hκ : 4 ≤ κ := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : Real.log (N / 2) = Real.log N - Real.log 2 := Real.log_div hN0.ne' two_ne_zero
  obtain ⟨d1, -⟩ := Real.mul_log_sub_mul_log_bounds (p := E - N) (u := E - N / 2) (by linarith)
      (by linarith)
  obtain ⟨-, d2⟩ := Real.mul_log_sub_mul_log_bounds (p := 2 * E) (u := 2 * E + N / 2) (by linarith)
      (by linarith)
  have l1 : Real.log N ≤ Real.log (E - N) := Real.log_le_log hN0 (by linarith)
  have l2 : Real.log (2 * E + N / 2) ≤ Real.log (κ + 1) + Real.log N := by
    rw [← Real.log_mul (by linarith) hN0.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  unfold stirlingLogPosterior
  rw [show N - N / 2 = N / 2 by ring, show 2 * E + N - N / 2 = 2 * E + N / 2 by ring,
    show 2 * E + N - N = 2 * E by ring, sub_self, hhalf]
  simp only [mul_zero, zero_mul, add_zero]
  have h1 : (E - N / 2 - (E - N)) * (Real.log (E - N) + 1) ≥ N / 2 * (Real.log N + 1) := by
    rw [show E - N / 2 - (E - N) = N / 2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (2 * E + N / 2 - 2 * E) * (Real.log (2 * E + N / 2) + 1) ≤
      N / 2 * (Real.log (κ + 1) + Real.log N + 1) := by
    rw [show 2 * E + N / 2 - 2 * E = N / 2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (E - N) * Real.log 2 ≤ κ * N / 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hl2.le
  have h4 : 0 ≤ N / 2 * Real.log N := by positivity
  nlinarith

/-- **The comparison below the window**, with the main term `N (φ_A(x') - φ_A(x))` of
`G(B') - G(B)` for `A` within `1/N` of `a`, its correction of order `(N / ln N) ln ln N`, and the
errors `X`, `X'` of Eq. (50) at `B` and `B'` (`eq50_error_le`): for large `N`, every `x ≤ a - ε` and
`|x' - a| ≤ ε/2` give `g - (|K| + 1)(X + X') - ln N - 1 > 0`. -/
theorem eventually_compare_below_window {a ε c K K₂s ℓ : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (_hεa : ε ≤ a) (hc : 0 < c)
    (hK₂s : 0 ≤ K₂s) (hℓ : 0 ≤ ℓ) :
    ∀ᶠ N : ℝ in atTop, ∀ A K₂ x x' g X X' : ℝ, a - 1 / N ≤ A → A ≤ a → -K₂s ≤ K₂ →
      2 * Real.log N / N ≤ x → x ≤ a - ε → |x' - a| ≤ ε / 2 →
      c ≤ (a * Real.log x' - x') - (a * Real.log x - x) →
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
          N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
            2 * (x' - x) * (Real.log (Real.log N) + 1) + K₂ * (x' - x)) ≤ g →
      X ≤ N / Real.log N * (x * (1 + ℓ + Real.log (Real.log N)) - x * Real.log x) + ℓ +
        Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + ℓ + Real.log (Real.log N)) - x' * Real.log x') + ℓ +
        Real.log N →
      0 < g - (|K| + 1) * (X + X') - Real.log N - 1 := by
  filter_upwards [Real.eventually_add_mul_log_log_le_mul_log
      (2 + 2 * a ^ 2 + 3 * a + 3 * a / 2 * K₂s +
      (|K| + 1) * (5 * a / 2 * (1 + ℓ) + 2)) (3 * a + (|K| + 1) * (5 * a / 2)) (by positivity :
        0 < c / 3),
    Real.eventually_add_mul_log_le_mul (|Real.log (3 * a / 2)| + 2 * (|K| + 1) * ℓ + 1)
        (2 + 2 * (|K| + 1))
      (by positivity : 0 < c / 3),
    eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hev1 hev2 hN hL1 A K₂ x x' g X X' hA1 hA2 hK₂ hx1 hx2 hx' hcφ hg hX hX'
  set L := Real.log N with hLdef
  set lL := Real.log L with hlL
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hlL0 : 0 ≤ lL := Real.log_nonneg hL1
  set U := N / L with hU
  have hU0 : 0 < U := div_pos hN0 hL0
  have hUL : U * L = N := by rw [hU]; field_simp
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  rw [abs_le] at hx'
  have hx'0 : a / 2 ≤ x' := by linarith [_hεa]
  have hx'1 : x' ≤ 3 * a / 2 := by linarith
  have hx'pos : 0 < x' := by linarith
  have hxx' : x < x' := by linarith
  set K' := |K| + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  -- the main term, with `A` for `a`
  have hd0 : 0 ≤ Real.log x' - Real.log x := by
    have := Real.log_le_log hx0 hxx'.le; linarith
  have hd1 : Real.log x' - Real.log x ≤ |Real.log (3 * a / 2)| + L := by
    have h1 : Real.log x' ≤ |Real.log (3 * a / 2)| :=
      le_trans (Real.log_le_log hx'pos hx'1) (le_abs_self _)
    have h2 : Real.log (2 * L / N) ≤ Real.log x := Real.log_le_log (by positivity) hx1
    rw [Real.log_div (by positivity) hN0.ne', Real.log_mul two_ne_zero hL0.ne'] at h2
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  have hNA0 : 0 ≤ N * (a - A) := mul_nonneg hN0.le (by linarith)
  have hNA1 : N * (a - A) ≤ 1 := by
    have : a - A ≤ 1 / N := by linarith
    calc N * (a - A) ≤ N * (1 / N) := mul_le_mul_of_nonneg_left this hN0.le
      _ = 1 := by field_simp
  have hcorr : N * (a - A) * (Real.log x' - Real.log x) ≤ |Real.log (3 * a / 2)| + L := by
    calc N * (a - A) * (Real.log x' - Real.log x) ≤ 1 * (Real.log x' - Real.log x) :=
          mul_le_mul_of_nonneg_right hNA1 hd0
      _ ≤ _ := by linarith
  have hmain : N * c - (|Real.log (3 * a / 2)| + L) ≤
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) := by
    have := mul_le_mul_of_nonneg_left hcφ hN0.le
    have e : N * ((A * Real.log x' - x') - (A * Real.log x - x)) =
        N * ((a * Real.log x' - x') - (a * Real.log x - x)) -
          N * (a - A) * (Real.log x' - Real.log x) := by ring
    linarith
  -- the correction of order `(N / ln N) ln ln N`
  obtain ⟨b1, -⟩ := Real.mul_log_bounds hx'pos
  obtain ⟨b2, b3⟩ := Real.mul_log_bounds hx0
  have hbr : -(2 + 2 * a ^ 2 + 3 * a + 3 * a / 2 * K₂s + 3 * a * lL) ≤
      2 * x' * Real.log x' - 2 * x * Real.log x - 2 * (x' - x) * (lL + 1) + K₂ * (x' - x) := by
    have e1 : x * (x - 1) ≤ a ^ 2 := by
      have hxa : x ≤ a := by linarith
      have := mul_le_mul hxa hxa hx0.le ha.le
      nlinarith [this]
    have e2 : (x' - x) * (lL + 1) ≤ 3 * a / 2 * (lL + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e3 : -K₂s * (x' - x) ≤ K₂ * (x' - x) := mul_le_mul_of_nonneg_right hK₂ (by linarith)
    have e4 : K₂s * (x' - x) ≤ K₂s * (3 * a / 2) := mul_le_mul_of_nonneg_left (by linarith) hK₂s
    linarith
  have hUbr := mul_le_mul_of_nonneg_left hbr hU0.le
  -- the errors of Eq. (50)
  have hXs : X + X' ≤ U * (5 * a / 2 * (1 + ℓ + lL) + 2) + 2 * ℓ + 2 * L := by
    have e1 : x * (1 + ℓ + lL) ≤ a * (1 + ℓ + lL) := mul_le_mul_of_nonneg_right (by linarith)
      (by linarith)
    have e2 : x' * (1 + ℓ + lL) ≤ 3 * a / 2 * (1 + ℓ + lL) :=
      mul_le_mul_of_nonneg_right hx'1 (by linarith)
    have e3 : U * (x * (1 + ℓ + lL) - x * Real.log x) ≤ U * (a * (1 + ℓ + lL) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0.le
    have e4 : U * (x' * (1 + ℓ + lL) - x' * Real.log x') ≤ U * (3 * a / 2 * (1 + ℓ + lL) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0.le
    linarith
  have hKX := mul_le_mul_of_nonneg_left hXs hK'0.le
  -- for large `N` the main term wins
  have hev1' := mul_le_mul_of_nonneg_left hev1 hU0.le
  have hcN : U * (c / 3 * L) = c / 3 * N := by rw [← hUL]; ring
  have hcN0 : 0 < c * N := mul_pos hc hN0
  linarith

/-- **The comparison above the window**, for `a + ε ≤ x ≤ (ln N)/2`, `|x' - a| ≤ ε/2`: the main
term `N (φ_A(x') - φ_A(x))` grows like `N (x - a - ε) ε/(a + ε)`, against the corrections of
order `(N / ln N) x ln ln N` (from `G`, from `ψ` of the uniform model, and from the errors `X`,
`X'` of Eq. (50)). -/
theorem eventually_compare_above_window {a ε c K K₁s ℓ M : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hεa : ε ≤ a) (hc : 0 < c)
    (hK₁s : 0 ≤ K₁s) (hℓ : 0 ≤ ℓ) :
    ∀ᶠ N : ℝ in atTop, ∀ A K₁ x x' g p X X' : ℝ, a - 1 / N ≤ A → A ≤ a → K₁ ≤ K₁s →
      a + ε ≤ x → x ≤ Real.log N / 2 → |x' - a| ≤ ε / 2 →
      c + (x - (a + ε)) * (ε / (a + ε)) ≤ (a * Real.log x' - x') - (a * Real.log x - x) →
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
          N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
            2 * (x' - x) * (Real.log (Real.log N) + 1) + K₁ * (x' - x)) ≤ g →
      -(N / Real.log N * x * (M + Real.log (Real.log N))) ≤ p →
      X ≤ N / Real.log N * (x * (1 + ℓ + Real.log (Real.log N)) - x * Real.log x) + ℓ +
        Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + ℓ + Real.log (Real.log N)) - x' * Real.log x') + ℓ +
        Real.log N →
      0 < g + p - (|K| + 1) * (X + X') - Real.log N - 1 := by
  have hη : 0 < ε / (a + ε) := by positivity
  filter_upwards [Real.eventually_add_mul_log_log_le_mul_log
      (K₁s + M + (|K| + 1) * (1 + ℓ + |Real.log (a + ε)|)) (1 + (|K| + 1)) hη,
    Real.eventually_add_mul_log_log_le_mul_log (2 + 3 * a + (a + ε) *
        (K₁s + M + (|K| + 1) * (1 + ℓ + |Real.log (a + ε)|)) +
        (|K| + 1) * (3 * a / 2 * (1 + ℓ) + 1)) (3 * a + (a + ε) * (1 + (|K| + 1)) +
        (|K| + 1) * (3 * a / 2)) (by positivity : 0 < c / 3),
    Real.eventually_add_mul_log_le_mul (2 * (|K| + 1) * ℓ + 1) (2 * (|K| + 1) + 1)
        (by positivity : 0 < c / 3),
    eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with N hev1 hev2 hev3 hN hL1 A K₁ x x' g p X X' hA1 hA2 hK₁ hx1 hx2 hx' hcφ hg hp hX hX'
  set L := Real.log N with hLdef
  set lL := Real.log L with hlL
  set η := ε / (a + ε) with hηdef
  set K' := |K| + 1 with hK'
  set l₂ := Real.log (a + ε) with hl₂
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hlL0 : 0 ≤ lL := Real.log_nonneg hL1
  set U := N / L with hU
  have hU0 : 0 < U := div_pos hN0 hL0
  have hUL : U * L = N := by rw [hU]; field_simp
  have hK'0 : 0 < K' := by positivity
  have hx0 : 0 < x := by linarith
  rw [abs_le] at hx'
  have hx'1 : x' ≤ 3 * a / 2 := by linarith
  have hx'pos : 0 < x' := by linarith
  have hxx' : x' < x := by linarith
  have hw0 : 0 ≤ x - (a + ε) := by linarith
  -- the main term, with `A` for `a`
  have hmain : N * (c + (x - (a + ε)) * η) ≤ N * ((A * Real.log x' - x') - (A * Real.log x - x)) := by
    have h1 := mul_le_mul_of_nonneg_left hcφ hN0.le
    have h2 : 0 ≤ N * ((A - a) * (Real.log x' - Real.log x)) := by
      apply mul_nonneg hN0.le
      apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      have := Real.log_le_log hx'pos hxx'.le; linarith
    have e : N * ((A * Real.log x' - x') - (A * Real.log x - x)) =
        N * ((a * Real.log x' - x') - (a * Real.log x - x)) +
          N * ((A - a) * (Real.log x' - Real.log x)) := by ring
    linarith
  -- the correction of `G`
  obtain ⟨b1, -⟩ := Real.mul_log_bounds hx'pos
  have hlogx : Real.log x ≤ lL := Real.log_le_log hx0 (by linarith)
  have hbr : -(2 + 3 * a * (lL + 1)) - K₁s * x ≤
      2 * x' * Real.log x' - 2 * x * Real.log x - 2 * (x' - x) * (lL + 1) + K₁ * (x' - x) := by
    have e1 : 0 ≤ x * (lL - Real.log x) := mul_nonneg hx0.le (by linarith)
    have e2 : x' * (lL + 1) ≤ 3 * a / 2 * (lL + 1) := mul_le_mul_of_nonneg_right hx'1 (by linarith)
    have e3 : K₁ * (x - x') ≤ K₁s * (x - x') := mul_le_mul_of_nonneg_right hK₁ (by linarith)
    have e4 : K₁s * (x - x') ≤ K₁s * x := mul_le_mul_of_nonneg_left (by linarith) hK₁s
    linarith
  have hUbr := mul_le_mul_of_nonneg_left hbr hU0.le
  -- the errors of Eq. (50)
  have hXs : X + X' ≤ U * (x * (1 + ℓ + lL + |l₂|)) + U * (3 * a / 2 * (1 + ℓ + lL) + 1) +
      2 * ℓ + 2 * L := by
    have e1 : -(x * Real.log x) ≤ x * |l₂| := by
      have : -|l₂| ≤ Real.log x :=
        le_trans (neg_abs_le _) (Real.log_le_log (by positivity) hx1)
      nlinarith
    have e2 : U * (x * (1 + ℓ + lL) - x * Real.log x) ≤ U * (x * (1 + ℓ + lL + |l₂|)) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0.le
    obtain ⟨b2, -⟩ := Real.mul_log_bounds hx'pos
    have e3 : x' * (1 + ℓ + lL) ≤ 3 * a / 2 * (1 + ℓ + lL) :=
      mul_le_mul_of_nonneg_right hx'1 (by linarith)
    have e4 : U * (x' * (1 + ℓ + lL) - x' * Real.log x') ≤ U * (3 * a / 2 * (1 + ℓ + lL) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0.le
    linarith
  have hKX := mul_le_mul_of_nonneg_left hXs hK'0.le
  -- for large `N` the main term wins
  have hev1' : U * (x - (a + ε)) * (K₁s + M + K' * (1 + ℓ + |l₂|) + (1 + K') * lL) ≤
      (x - (a + ε)) * η * N := by
    calc U * (x - (a + ε)) * (K₁s + M + K' * (1 + ℓ + |l₂|) + (1 + K') * lL) ≤
          U * (x - (a + ε)) * (η * L) :=
          mul_le_mul_of_nonneg_left hev1 (mul_nonneg hU0.le hw0)
      _ = (x - (a + ε)) * η * N := by rw [← hUL]; ring
  have hev2' := mul_le_mul_of_nonneg_left hev2 hU0.le
  have hcN : U * (c / 3 * L) = c / 3 * N := by rw [← hUL]; ring
  have hcN0 : 0 < c * N := mul_pos hc hN0
  linarith

/-- **The comparison at `B = N`**, through `B = N/2` (`x = (ln N)/2`): the main term
`N (φ_A(x') - φ_A((ln N)/2))` is of the order of `N ln N`, against `G(N/2) - G(N) ≥ -N Q₄`
(`neg_le_stirlingLogPosterior_half_sub`) and corrections of the order of `N ln ln N`. -/
theorem eventually_compare_at_top {a ε c K K₁s ℓ ℓ₂ M Q₄ : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hεa : ε ≤ a)
    (hc : 0 < c) (hK₁s : 0 ≤ K₁s) (hℓ : 0 ≤ ℓ) :
    ∀ᶠ N : ℝ in atTop, ∀ A K₁ x' g₁ g₂ p X X' : ℝ, a - 1 / N ≤ A → A ≤ a → K₁ ≤ K₁s →
      |x' - a| ≤ ε / 2 →
      c + (Real.log N / 2 - (a + ε)) * (ε / (a + ε)) ≤
        (a * Real.log x' - x') - (a * Real.log (Real.log N / 2) - Real.log N / 2) →
      N * ((A * Real.log x' - x') - (A * Real.log (Real.log N / 2) - Real.log N / 2)) +
          N / Real.log N * (2 * x' * Real.log x' -
            2 * (Real.log N / 2) * Real.log (Real.log N / 2) -
            2 * (x' - Real.log N / 2) * (Real.log (Real.log N) + 1) +
            K₁ * (x' - Real.log N / 2)) ≤ g₁ →
      -(N * Q₄) ≤ g₂ →
      -(N * (M + Real.log (Real.log N))) ≤ p →
      X ≤ N * (1 + ℓ₂) + ℓ + Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + ℓ + Real.log (Real.log N)) - x' * Real.log x') + ℓ +
        Real.log N →
      0 < g₁ + g₂ + p - (|K| + 1) * (X + X') - Real.log N - 1 := by
  have hη : 0 < ε / (a + ε) := by positivity
  filter_upwards [Real.eventually_add_mul_log_log_le_mul_log
      ((a + ε) * (ε / (a + ε)) + K₁s / 2 + Q₄ + M + (|K| + 1) * (1 + ℓ₂))
      1 (by positivity : 0 < ε / (a + ε) / 4),
    Real.eventually_add_mul_log_log_le_mul_log (2 + 3 * a + (|K| + 1) * (3 * a / 2 * (1 + ℓ) + 1))
        (3 * a + (|K| + 1) * (3 * a / 2))
      (by positivity : 0 < ε / (a + ε) / 8),
    Real.eventually_add_mul_log_le_mul (2 * (|K| + 1) * ℓ + 1) (2 * (|K| + 1) + 1)
        (by positivity : 0 < ε / (a + ε) / 8),
    eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (3 * a)]
    with N hev1 hev2 hev3 hN hL1 hL3 A K₁ x' g₁ g₂ p X X' hA1 hA2 hK₁ hx' hcφ hg₁ hg₂ hp hX hX'
  set L := Real.log N with hLdef
  set lL := Real.log L with hlL
  set η := ε / (a + ε) with hηdef
  set K' := |K| + 1 with hK'
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < L := by linarith
  have hlL0 : 0 ≤ lL := Real.log_nonneg hL1
  set U := N / L with hU
  have hU0 : 0 < U := div_pos hN0 hL0
  have hUL : U * L = N := by rw [hU]; field_simp
  have hK'0 : 0 < K' := by positivity
  rw [abs_le] at hx'
  have hx'1 : x' ≤ 3 * a / 2 := by linarith
  have hx'pos : 0 < x' := by linarith
  have hy0 : 0 < L / 2 := by positivity
  have hxy : x' ≤ L / 2 := by linarith
  -- the main term, with `A` for `a`
  have hmain : N * (c + (L / 2 - (a + ε)) * η) ≤
      N * ((A * Real.log x' - x') - (A * Real.log (L / 2) - L / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hcφ hN0.le
    have h2 : 0 ≤ N * ((A - a) * (Real.log x' - Real.log (L / 2))) := by
      apply mul_nonneg hN0.le
      apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      have := Real.log_le_log hx'pos hxy; linarith
    have e : N * ((A * Real.log x' - x') - (A * Real.log (L / 2) - L / 2)) =
        N * ((a * Real.log x' - x') - (a * Real.log (L / 2) - L / 2)) +
          N * ((A - a) * (Real.log x' - Real.log (L / 2))) := by ring
    linarith
  -- the correction of `G` at `x = (ln N)/2`
  obtain ⟨b1, -⟩ := Real.mul_log_bounds hx'pos
  have hlogy : Real.log (L / 2) ≤ lL := Real.log_le_log hy0 (by linarith)
  have hbr : -(2 + 3 * a * (lL + 1)) - K₁s * (L / 2) ≤
      2 * x' * Real.log x' - 2 * (L / 2) * Real.log (L / 2) - 2 * (x' - L / 2) * (lL + 1) +
        K₁ * (x' - L / 2) := by
    have e1 : 0 ≤ L / 2 * (lL - Real.log (L / 2)) := mul_nonneg hy0.le (by linarith)
    have e2 : x' * (lL + 1) ≤ 3 * a / 2 * (lL + 1) := mul_le_mul_of_nonneg_right hx'1 (by linarith)
    have e3 : K₁ * (L / 2 - x') ≤ K₁s * (L / 2 - x') := mul_le_mul_of_nonneg_right hK₁ (by linarith)
    have e4 : K₁s * (L / 2 - x') ≤ K₁s * (L / 2) := mul_le_mul_of_nonneg_left (by linarith) hK₁s
    linarith
  have hUbr := mul_le_mul_of_nonneg_left hbr hU0.le
  have hUy : U * (K₁s * (L / 2)) = K₁s * N / 2 := by rw [← hUL]; ring
  -- the errors of Eq. (50)
  have hXs : X + X' ≤ N * (1 + ℓ₂) + U * (3 * a / 2 * (1 + ℓ + lL) + 1) + 2 * ℓ + 2 * L := by
    have e3 : x' * (1 + ℓ + lL) ≤ 3 * a / 2 * (1 + ℓ + lL) :=
      mul_le_mul_of_nonneg_right hx'1 (by linarith)
    have e4 : U * (x' * (1 + ℓ + lL) - x' * Real.log x') ≤ U * (3 * a / 2 * (1 + ℓ + lL) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hU0.le
    linarith
  have hKX := mul_le_mul_of_nonneg_left hXs hK'0.le
  -- for large `N` the main term, of the order of `N ln N`, wins
  have hev1' := mul_le_mul_of_nonneg_left hev1 hN0.le
  have hev2' := mul_le_mul_of_nonneg_left hev2 hU0.le
  have hev2'' : U * (η / 8 * L) = η / 8 * N := by rw [← hUL]; ring
  have hNL : η / 4 * N ≤ η / 4 * N * L := by
    have := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ η / 4 * N)
    linarith
  have hcN0 : 0 < c * N := mul_pos hc hN0
  linarith

end Zhang2020
