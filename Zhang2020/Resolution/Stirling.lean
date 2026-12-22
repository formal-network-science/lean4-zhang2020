module

public import Zhang2020.Defs
public import Zhang2020.Basic.Analysis.SpecialFunctions.LogChoose
public import NetSciSbm.ForMathlib.Analysis.LogFactorial
public import Zhang2020.Basic.Analysis.SpecialFunctions.MulLog
public import Mathlib.Data.Nat.Choose.Cast

/-! # Stirling's formula for `ln P(A, b)` of the construction of Section IV A

Writing every factorial that depends on `B` as `ln x! = x ln x - x + r(x)`, the terms
`x ln x - x` of `ringLogPosterior n m B` add up exactly to
`G(B) - B + C(N, E)` (`ringLogPosterior_sub_eq_ringStirlingRem`), with `N = nB`, `E = B(m + 1)`,
`G` of Eq. (50) and
`C(N, E) = E ln 2 + N ln N - 2N - ln(E + 1) - ln (E - 1)! - ln N! - ln (N - 1)! - ln N`, up to the
terms `2((B - 1) ln(B - 1) - (B - 1) - (B ln B - B)) + B ln(B/(B - 1))` that come from
`ln (B - 1)!` and `ln C(B, 2)`. The remainders `r(x)` are bounded by Stirling's formula. -/

@[expose] public section

namespace Zhang2020

/-- `r(x) = ln x! - (x ln x - x)`, the remainder of Stirling's formula at first order. -/
noncomputable def stirlingRem (x : ℕ) : ℝ :=
  Real.log (x.factorial : ℝ) - ((x : ℝ) * Real.log x - x)

/-- The constant `C(N, E)` of Eq. (50):
`E ln 2 + N ln N - 2N - ln(E + 1) - ln (E - 1)! - ln N! - ln (N - 1)! - ln N`. -/
noncomputable def stirlingConst (N E : ℕ) : ℝ :=
  E * Real.log 2 + N * Real.log N - 2 * N - Real.log ((E : ℝ) + 1) -
    Real.log ((E - 1).factorial : ℝ) - Real.log (N.factorial : ℝ) -
    Real.log ((N - 1).factorial : ℝ) - Real.log N

/-- `ln x! = x ln x - x + r(x)`. -/
theorem log_factorial_eq_stirlingRem (x : ℕ) :
    Real.log (x.factorial : ℝ) = (x : ℝ) * Real.log x - x + stirlingRem x := by
  unfold stirlingRem; ring

/-- `(N - B) ln(N - B) = B(n - 1) ln(n - 1) + B(n - 1) ln B` for `N = nB`, `n ≥ 1`. -/
private theorem mul_log_mul_sub {n B : ℝ} (hn : 1 ≤ n) (hB : 0 < B) :
    (n * B - B) * Real.log (n * B - B) =
      B * (n - 1) * Real.log (n - 1) + B * (n - 1) * Real.log B := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h; simp
  · rw [show n * B - B = B * (n - 1) by ring, Real.log_mul hB.ne' (by linarith)]
    ring

/-- The right-hand side of the Stirling decomposition `ringLogPosterior_sub_eq_ringStirlingRem`:
`-B + 2((B - 1) ln(B - 1) - (B - 1) - (B ln B - B)) + B (ln B - ln(B - 1))` plus the remainders
`r(B) + B r(m) + r(Bm) + 2 r(B - 1) + B r(n - 1) - B r(2m + n + 1) + B r(n) + r(B(n - 1))`. -/
noncomputable def ringStirlingRem (n m B : ℕ) : ℝ :=
  -(B : ℝ) + 2 * (((B : ℝ) - 1) * Real.log ((B : ℝ) - 1) - ((B : ℝ) - 1) -
      ((B : ℝ) * Real.log B - B)) + B * (Real.log B - Real.log ((B : ℝ) - 1)) +
    (stirlingRem B + B * stirlingRem m + stirlingRem (B * m) + 2 * stirlingRem (B - 1) + B *
        stirlingRem (n - 1) -
      B * stirlingRem (2 * (m + 1) + n - 1) + B * stirlingRem n + stirlingRem (n * B - B))

/-- **The Stirling decomposition of `ln P(A, b)`** for the construction: with `N = nB`,
`E = B(m + 1)`, `ringLogPosterior n m B - G(B) - C(N, E) = ringStirlingRem n m B`. -/
theorem ringLogPosterior_sub_eq_ringStirlingRem (n m B : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 2 ≤ B) :
    ringLogPosterior n m B - stirlingLogPosterior (n * B) (B * (m + 1)) B -
        stirlingConst (n * B) (B * (m + 1)) = ringStirlingRem n m B := by
  have hBn : B ≤ n * B := Nat.le_mul_of_pos_left B hn
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  -- the binomial coefficients and the double factorial as factorials
  have hch1 : Real.log (((B + B * m - 1).choose (B * m) : ℕ) : ℝ) =
      Real.log ((B * (m + 1) - 1).factorial : ℝ) - Real.log ((B * m).factorial : ℝ) -
        Real.log ((B - 1).factorial : ℝ) := by
    rw [Real.log_choose (by omega), show B + B * m - 1 - B * m = B - 1 by omega,
      show B + B * m - 1 = B * (m + 1) - 1 by rw [Nat.mul_succ]; omega]
  have hch2 : Real.log (((n * B - 1).choose (B - 1) : ℕ) : ℝ) =
      Real.log ((n * B - 1).factorial : ℝ) - Real.log ((B - 1).factorial : ℝ) -
        Real.log ((n * B - B).factorial : ℝ) := by
    rw [Real.log_choose (by omega), show n * B - 1 - (B - 1) = n * B - B by omega]
  have hch3 : Real.log ((B.choose 2 : ℕ) : ℝ) =
      Real.log B + Real.log ((B : ℝ) - 1) - Real.log 2 := by
    rw [Nat.cast_choose_two, Real.log_div (by nlinarith) two_ne_zero,
      Real.log_mul hB0.ne' (by linarith)]
  have hdf : Real.log ((Nat.doubleFactorial (2 * m) : ℕ) : ℝ) =
      m * Real.log 2 + Real.log (m.factorial : ℝ) := by
    rw [Nat.doubleFactorial_two_mul]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  -- casts of the natural subtractions
  have hc1 : ((B - 1 : ℕ) : ℝ) = B - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hc2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hc3 : ((2 * (m + 1) + n - 1 : ℕ) : ℝ) = 2 * (m + 1) + n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc4 : ((n * B - B : ℕ) : ℝ) = n * B - B := by rw [Nat.cast_sub hBn]; push_cast; ring
  -- logarithms of products
  have l1 : Real.log ((n : ℝ) * B) = Real.log n + Real.log B := Real.log_mul hn0.ne' hB0.ne'
  have l2 : Real.log ((B : ℝ) * m) = Real.log B + Real.log m := Real.log_mul hB0.ne' hm0.ne'
  have l3 : Real.log ((B : ℝ) * (m + 1) - B) = Real.log B + Real.log m := by
    rw [show (B : ℝ) * (m + 1) - B = B * m by ring, l2]
  have hq : (0 : ℝ) < 2 * (m + 1) + n - 1 := by linarith
  have l4 : Real.log (2 * ((B : ℝ) * (m + 1)) + n * B - B) =
      Real.log B + Real.log (2 * ((m : ℝ) + 1) + n - 1) := by
    rw [show 2 * ((B : ℝ) * (m + 1)) + n * B - B = B * (2 * (m + 1) + n - 1) by ring,
      Real.log_mul hB0.ne' hq.ne']
  have l6 := mul_log_mul_sub hn1 hB0
  unfold ringLogPosterior stirlingLogPosterior stirlingConst ringStirlingRem
  rw [hch1, hch2, hch3, hdf]
  simp only [log_factorial_eq_stirlingRem]
  push_cast
  rw [hc1, hc2, hc3, hc4, l1, l2, l3, l4]
  linear_combination (-1 : ℝ) * l6

/-- `0 ≤ r(x) ≤ ln(x + 1) + 1`. -/
theorem stirlingRem_bounds (x : ℕ) :
    0 ≤ stirlingRem x ∧ stirlingRem x ≤ Real.log ((x : ℝ) + 1) + 1 :=
  Stirling.log_factorial_sub_nonneg_le x

/-- `(ln x)/2 ≤ r(x) ≤ (ln x)/2 + 1` for `x ≥ 1`. -/
private theorem stirlingRem_bounds_of_one_le {x : ℕ} (hx : 1 ≤ x) :
    Real.log x / 2 ≤ stirlingRem x ∧ stirlingRem x ≤ Real.log x / 2 + 1 := by
  have h1 := Stirling.le_log_factorial_stirling (show x ≠ 0 by omega)
  have h2 := Stirling.log_factorial_le_stirling (show x ≠ 0 by omega)
  have : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  exact ⟨by unfold stirlingRem; linarith, by unfold stirlingRem; linarith⟩

/-- The decomposition at `n = t`, `m = t - 1`, `B = 2t` grows like `2 t ln t`:
`ringStirlingRem t (t - 1) (2t) ≥ 2 t ln t - 8t - 2 ln t - 2`. -/
theorem le_ringStirlingRem_double (t : ℕ) (ht : 2 ≤ t) :
    2 * t * Real.log t - 8 * t - 2 * Real.log t - 2 ≤ ringStirlingRem t (t - 1) (2 * t) := by
  have hT : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hT0 : (0 : ℝ) ≤ (t : ℝ) := by linarith
  have hlogT : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨hl2, hl3⟩ := Real.log_two_le_one_and_log_three_le_two
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold ringStirlingRem
  push_cast
  have hS := Real.mul_log_sub_one_sub_mul_log_bounds (show (2 : ℝ) ≤ 2 * (t : ℝ) by linarith)
  have hR := Real.mul_log_sub_log_sub_one_bounds (show (2 : ℝ) ≤ 2 * (t : ℝ) by linarith)
  have h2T : Real.log (2 * (t : ℝ)) = Real.log 2 + Real.log (t : ℝ) := Real.log_mul two_ne_zero (by linarith)
  -- the remainders
  have f1 := (stirlingRem_bounds_of_one_le (show 1 ≤ t - 1 by omega)).1
  have f2 := (stirlingRem_bounds_of_one_le (show 1 ≤ t by omega)).1
  have f3 := (stirlingRem_bounds_of_one_le (show 1 ≤ 2 * (t - 1 + 1) + t - 1 by omega)).2
  have c1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c3 : ((2 * (t - 1 + 1) + t - 1 : ℕ) : ℝ) = 3 * (t : ℝ) - 1 := by
    rw [show 2 * (t - 1 + 1) + t - 1 = 3 * t - 1 by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [c1] at f1
  rw [c3] at f3
  have n1 := (stirlingRem_bounds (2 * t)).1
  have n2 := (stirlingRem_bounds (2 * t * (t - 1))).1
  have n3 := (stirlingRem_bounds (2 * t - 1)).1
  have n4 := (stirlingRem_bounds (t * (2 * t) - 2 * t)).1
  -- the logarithms in terms of `ln t`
  have g1 : Real.log (t : ℝ) - Real.log 2 ≤ Real.log ((t : ℝ) - 1) := by
    rw [← Real.log_div (by linarith) two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have g2 : Real.log (3 * (t : ℝ) - 1) ≤ Real.log 3 + Real.log (t : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  -- the terms with a factor `2t`
  have p1 : 2 * (t : ℝ) * (Real.log ((t : ℝ) - 1) / 2) ≤ 2 * (t : ℝ) * stirlingRem (t - 1) :=
    mul_le_mul_of_nonneg_left f1 (by linarith)
  have p2 : 2 * (t : ℝ) * (Real.log (t : ℝ) / 2) ≤ 2 * (t : ℝ) * stirlingRem t :=
    mul_le_mul_of_nonneg_left f2 (by linarith)
  have p3 : 2 * (t : ℝ) * stirlingRem (2 * (t - 1 + 1) + t - 1) ≤ 2 * (t : ℝ) *
      (Real.log (3 * (t : ℝ) - 1) / 2 + 1) :=
    mul_le_mul_of_nonneg_left f3 (by linarith)
  have q1 : (t : ℝ) * (Real.log (t : ℝ) - Real.log 2) ≤ (t : ℝ) * Real.log ((t : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left g1 hT0
  have q2 : (t : ℝ) * Real.log (3 * (t : ℝ) - 1) ≤ (t : ℝ) * (Real.log 3 + Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_left g2 hT0
  have q3 : (t : ℝ) * Real.log 2 ≤ (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left hl2 hT0; linarith
  have q4 : (t : ℝ) * Real.log 3 ≤ 2 * (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left hl3 hT0; linarith
  rw [h2T] at hS hR ⊢
  linarith

/-- The decomposition at `n = 2t`, `m = 2t - 1`, `B = t` grows like `t ln t`:
`ringStirlingRem (2t) (2t - 1) t ≤ t ln t + 4t + 7 ln t + 12`. -/
theorem ringStirlingRem_single_le (t : ℕ) (ht : 2 ≤ t) :
    ringStirlingRem (2 * t) (2 * t - 1) t ≤ t * Real.log t + 4 * t + 7 * Real.log t + 12 := by
  have hT : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hT0 : (0 : ℝ) ≤ (t : ℝ) := by linarith
  have hlogT : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by linarith)
  obtain ⟨hl2, hl3⟩ := Real.log_two_le_one_and_log_three_le_two
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hS := Real.mul_log_sub_one_sub_mul_log_bounds hT
  have hR := Real.mul_log_sub_log_sub_one_bounds hT
  unfold ringStirlingRem
  have h2T : Real.log (2 * (t : ℝ)) = Real.log 2 + Real.log (t : ℝ) := Real.log_mul two_ne_zero (by linarith)
  have hsq : Real.log (2 * (t : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (t : ℝ) := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; push_cast; ring
  -- the remainders
  have r1 := (stirlingRem_bounds t).2
  have r2 := (stirlingRem_bounds_of_one_le (show 1 ≤ 2 * t - 1 by omega)).2
  have r3 := (stirlingRem_bounds (t * (2 * t - 1))).2
  have r4 := (stirlingRem_bounds (t - 1)).2
  have r5 := (stirlingRem_bounds_of_one_le (show 1 ≤ 2 * (2 * t - 1 + 1) + 2 * t - 1 by omega)).1
  have r6 := (stirlingRem_bounds_of_one_le (show 1 ≤ 2 * t by omega)).2
  have r7 := (stirlingRem_bounds (2 * t * t - t)).2
  have c2 : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((t * (2 * t - 1) : ℕ) : ℝ) = (t : ℝ) * (2 * (t : ℝ) - 1) := by push_cast [c2]; ring
  have c4 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c5 : ((2 * (2 * t - 1 + 1) + 2 * t - 1 : ℕ) : ℝ) = 6 * (t : ℝ) - 1 := by
    rw [show 2 * (2 * t - 1 + 1) + 2 * t - 1 = 6 * t - 1 by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  have c6 : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
  have c7 : ((2 * t * t - t : ℕ) : ℝ) = 2 * (t : ℝ) ^ 2 - (t : ℝ) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [c2] at r2
  rw [c3] at r3
  rw [c4] at r4
  rw [c5] at r5
  rw [c6] at r6
  rw [c7] at r7
  -- the logarithms in terms of `ln t`
  have g1 : Real.log ((t : ℝ) + 1) ≤ Real.log 2 + Real.log (t : ℝ) := by
    rw [← h2T]; exact Real.log_le_log (by linarith) (by linarith)
  have g2 : Real.log (2 * (t : ℝ) - 1) ≤ Real.log 2 + Real.log (t : ℝ) := by
    rw [← h2T]; exact Real.log_le_log (by linarith) (by linarith)
  have g3 : Real.log ((t : ℝ) * (2 * (t : ℝ) - 1) + 1) ≤ Real.log 2 + 2 * Real.log (t : ℝ) := by
    rw [← hsq]; exact Real.log_le_log (by nlinarith) (by nlinarith)
  have g4 : Real.log ((t : ℝ) - 1 + 1) = Real.log (t : ℝ) := by ring_nf
  have g5 : Real.log (t : ℝ) ≤ Real.log (6 * (t : ℝ) - 1) := Real.log_le_log (by linarith) (by linarith)
  have g7 : Real.log (2 * (t : ℝ) ^ 2 - (t : ℝ) + 1) ≤ Real.log 2 + 2 * Real.log (t : ℝ) := by
    rw [← hsq]; exact Real.log_le_log (by nlinarith) (by nlinarith)
  -- the terms with a factor `t`
  have p2 : (t : ℝ) * stirlingRem (2 * t - 1) ≤ (t : ℝ) * (Real.log (2 * (t : ℝ) - 1) / 2 + 1) :=
    mul_le_mul_of_nonneg_left r2 hT0
  have p5 : (t : ℝ) * (Real.log (6 * (t : ℝ) - 1) / 2) ≤ (t : ℝ) * stirlingRem
      (2 * (2 * t - 1 + 1) + 2 * t - 1) :=
    mul_le_mul_of_nonneg_left r5 hT0
  have p6 : (t : ℝ) * stirlingRem (2 * t) ≤ (t : ℝ) * (Real.log (2 * (t : ℝ)) / 2 + 1) :=
    mul_le_mul_of_nonneg_left r6 hT0
  have q2 : (t : ℝ) * Real.log (2 * (t : ℝ) - 1) ≤ (t : ℝ) * (Real.log 2 + Real.log (t : ℝ)) :=
    mul_le_mul_of_nonneg_left g2 hT0
  have q5 : (t : ℝ) * Real.log (t : ℝ) ≤ (t : ℝ) * Real.log (6 * (t : ℝ) - 1) := mul_le_mul_of_nonneg_left g5 hT0
  have q3 : (t : ℝ) * Real.log 2 ≤ (t : ℝ) := by
    have := mul_le_mul_of_nonneg_left hl2 hT0; linarith
  rw [h2T] at p6
  rw [g4] at r4
  linarith

end Zhang2020
