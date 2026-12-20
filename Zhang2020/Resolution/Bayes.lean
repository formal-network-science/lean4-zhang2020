module

public import Zhang2020.Resolution.Modularity
public import Zhang2020.Bayes.NonUniform
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Zhang2020.Resolution.Derivative
public import Zhang2020.Resolution.Sparse
public import Zhang2020.Resolution.Stirling
public import Zhang2020.Resolution.ExactMaximizer
public import Zhang2020.Basic.Analysis.SpecialFunctions.LogAsymptotics
public import Zhang2020.Basic.Analysis.SpecialFunctions.MulLog

/-! # Section IV A: the Bayesian planted partition model has no resolution limit

The joint log-probability `ln P(A, b)` of the construction of Section IV A under the non-uniform
model (Eqs. (41) and (22)) and under the uniform one (Eqs. (37) and (22)), its Stirling form `G(B)`
(Eq. (50)), the derivative of `G` (Eq. (51)), and the number of groups that maximizes it (Eq. (52)).

The paper states Eq. (50) with an error `O(ln B)`. The error of the Stirling form is of the order of
`B ln((N + E)/B)`: the next order of Stirling's formula contributes
`(B/2) ln(4π² m(n-1)n/(2m+n+1))`, and the term `+B` of `G` has no counterpart at the order
`x ln x - x` (`eq50`, `eq50_printed_false`). The location of the maximum of `G` is as the paper
states (`eq52`). The paper takes the maximum of `ln P(A, b)` to be that of `G`; `exact_maximizer`
locates the maximum of `ln P(A, b)` without the term that the paper drops. -/

@[expose] public section

open Filter Topology Finset

namespace Zhang2020

variable {N B : ℕ}

/-- The logarithm of the product of factors of `ln P(A, b)` for the construction. -/
private theorem log_ring_form {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 X : ℝ} (B : ℕ) (h1 : 0 < a1)
    (h2 : 0 < a2) (h3 : 0 < a3) (h4 : 0 < a4) (h5 : 0 < a5) (h6 : 0 < a6) (h7 : 0 < a7)
    (h8 : 0 < a8) (h9 : 0 < a9) (h10 : 0 < a10) (h11 : 0 < a11) (hX : 0 < X) :
    Real.log (a1 * a2 ^ B / (a3 ^ B * a4) / a5 * (a6 / a7) ^ B * X * (a8 ^ B / a9 / a10 / a11)) =
      Real.log a1 + B * Real.log a2 - B * Real.log a3 - Real.log a4 - Real.log a5 +
        B * (Real.log a6 - Real.log a7) + B * Real.log a8 - Real.log a9 - Real.log a10 -
        Real.log a11 + Real.log X := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hX.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) h5.ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul h1.ne' (by positivity),
    Real.log_mul (by positivity) h4.ne', Real.log_div (by positivity) h11.ne',
    Real.log_div (by positivity) h10.ne', Real.log_div (by positivity) h9.ne', Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_div h6.ne' h7.ne', Real.log_pow]
  ring

/-- **`ln P(A, b)` of the construction** (`zhang2020:eq50`): for a multigraph with the structure of
Section IV A, `B ≥ 2` groups of `n` nodes, `ln P(A, b)` is `ringLogPosterior` (non-uniform model) or
`ringLogPosteriorUnif` (uniform model) plus `ln(∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!))`. -/
theorem ringLogPosterior_eq (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hB : 2 ≤ B) (n m : ℕ) (hn : ∀ r, groupSize b r = n)
    (hring : IsRing A b m) :
    Real.log (nuppMarginal A b * partitionPrior b) =
        ringLogPosterior n m B + Real.log ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) ∧
      Real.log (ppMarginal A b * partitionPrior b) =
        ringLogPosteriorUnif n m B +
          Real.log ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) := by
  obtain ⟨hE, -, hin, hout⟩ := ring_stats A hA b hB m hring
  have hdeg : ∀ r, blockDegree A b r = 2 * (m + 1) := fun r => by
    rw [blockDegree_of_isRing hB A b m hring r]; ring
  have hin' : edgesIn A b = B * m := by
    rw [hin, hE, show B * (m + 1) = B * m + B by ring]; omega
  have hn1 : 1 ≤ n := by
    obtain ⟨i, hi⟩ := hb ⟨0, by omega⟩
    rw [← hn ⟨0, by omega⟩]
    exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  have hN : N = n * B := by
    have h := Finset.card_eq_sum_card_fiberwise (f := b) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    simp only [groupSize] at hn
    simp [hn, mul_comm]
  subst hN
  have hB1 : B ≠ 1 := by omega
  have hX : 0 < (∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A := by
    have : 0 < adjFactorial A := by
      unfold adjFactorial
      exact Nat.mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.factorial_pos _)
        (Finset.prod_pos fun i _ => Nat.doubleFactorial_pos _)
    have : (0 : ℝ) < adjFactorial A := by exact_mod_cast this
    positivity
  set X := (∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A with hXdef
  have hprior : partitionPrior b = ((n.factorial : ℝ)) ^ B / ((n * B).factorial : ℝ) /
      ((n * B - 1).choose (B - 1) : ℝ) / ((n * B : ℕ) : ℝ) := by
    simp only [partitionPrior, hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos_choose2 : (0 : ℝ) < (B.choose 2 : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos_cE : (0 : ℝ) < ((B + B * m - 1).choose (B * m) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos_cN : (0 : ℝ) < ((n * B - 1).choose (B - 1) : ℕ) := by
    have : B ≤ n * B := Nat.le_mul_of_pos_left B (by omega)
    exact_mod_cast Nat.choose_pos (by omega)
  have hpos_E : (0 : ℝ) < ((B * (m + 1) + 1 : ℕ) : ℝ) := by positivity
  have hpos_N : (0 : ℝ) < ((n * B : ℕ) : ℝ) := by
    have : 0 < n * B := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  constructor
  · have hnupp : nuppMarginal A b = (B.factorial : ℝ) * ((Nat.doubleFactorial (2 * m) : ℕ) : ℝ) ^ B /
        (((B.choose 2 : ℕ) : ℝ) ^ B * ((B * (m + 1) + 1 : ℕ) : ℝ)) /
        (((B + B * m - 1).choose (B * m) : ℕ) : ℝ) *
        (((n - 1).factorial : ℝ) / ((2 * (m + 1) + n - 1).factorial : ℝ)) ^ B * X := by
      simp only [nuppMarginal, hout, hin', hring.1, hdeg, hn, hE, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ite_eq_right hB1, pow_one, div_pow]
      push_cast
      ring
    rw [hnupp, hprior, log_ring_form B (by positivity) (by positivity) hpos_choose2 hpos_E
      hpos_cE (by positivity) (by positivity) (by positivity) (by positivity) hpos_cN hpos_N hX]
    unfold ringLogPosterior
    ring
  · have hpp : ppMarginal A b = ((B * m).factorial : ℝ) * (B.factorial : ℝ) /
        (((B : ℝ) / 2) ^ (B * m) * ((B.choose 2 : ℕ) : ℝ) ^ B * ((B * (m + 1) + 1 : ℕ) : ℝ)) *
        (((n - 1).factorial : ℝ) / ((2 * (m + 1) + n - 1).factorial : ℝ)) ^ B * X := by
      simp only [ppMarginal, hout, hin', hdeg, hn, hE, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ite_eq_right hB1, pow_one, div_pow]
      push_cast
      ring
    have hB0 : (0 : ℝ) < (B : ℝ) / 2 := by
      have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
      positivity
    rw [hpp, hprior]
    rw [show ((B * m).factorial : ℝ) * (B.factorial : ℝ) /
        (((B : ℝ) / 2) ^ (B * m) * ((B.choose 2 : ℕ) : ℝ) ^ B * ((B * (m + 1) + 1 : ℕ) : ℝ)) *
        (((n - 1).factorial : ℝ) / ((2 * (m + 1) + n - 1).factorial : ℝ)) ^ B * X *
        (((n.factorial : ℝ)) ^ B / ((n * B).factorial : ℝ) /
          ((n * B - 1).choose (B - 1) : ℝ) / ((n * B : ℕ) : ℝ)) =
        (B.factorial : ℝ) * (1 : ℝ) ^ B / (((B.choose 2 : ℕ) : ℝ) ^ B * ((B * (m + 1) + 1 : ℕ) : ℝ)) /
          (((B : ℝ) / 2) ^ (B * m) / ((B * m).factorial : ℝ)) *
          (((n - 1).factorial : ℝ) / ((2 * (m + 1) + n - 1).factorial : ℝ)) ^ B * X *
          (((n.factorial : ℝ)) ^ B / ((n * B).factorial : ℝ) /
            ((n * B - 1).choose (B - 1) : ℝ) / ((n * B : ℕ) : ℝ)) by
      rw [one_pow]; field_simp]
    rw [log_ring_form B (by positivity) one_pos hpos_choose2 hpos_E
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hpos_cN
      hpos_N hX]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    unfold ringLogPosteriorUnif
    simp only [Real.log_one, mul_zero]
    push_cast
    ring

/-- **Equation (50)** (`zhang2020:eq50`), corrected: up to a constant that depends on `N` and `E`
alone, `ln P(A, b)` of the construction is `G(B)` with an error at most
`K (B (1 + ln(n + m)) + ln(N + E))`, `n = N/B` and `m = E/B - 1`. The paper states an error `O(ln B)`. -/
theorem eq50 :
    ∃ (C : ℕ → ℕ → ℝ) (K : ℝ), ∀ n m B : ℕ, 1 ≤ n → 1 ≤ m → 2 ≤ B →
      |ringLogPosterior n m B - stirlingLogPosterior (n * B) (B * (m + 1)) B -
          C (n * B) (B * (m + 1))| ≤
        K * (B * (1 + Real.log (n + m)) + Real.log (n * B + B * (m + 1))) := by
  refine ⟨stirlingConst, 12, fun n m B hn hm hB => ?_⟩
  rw [ringLogPosterior_sub_eq_ringStirlingRem n m B hn hm hB]
  unfold ringStirlingRem
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hB0 : (0 : ℝ) ≤ B := by linarith
  set L₁ := Real.log ((n : ℝ) + m) with hL₁
  set L₂ := Real.log ((n : ℝ) * B + B * (m + 1)) with hL₂
  have hL₁0 : 0 ≤ L₁ := Real.log_nonneg (by linarith)
  have hNE : (B : ℝ) + 1 ≤ (n : ℝ) * B + B * (m + 1) := by nlinarith
  have hS := Real.mul_log_sub_one_sub_mul_log_bounds hB2
  have hR := Real.mul_log_sub_log_sub_one_bounds hB2
  have hlogB : Real.log B ≤ L₂ := Real.log_le_log (by linarith) (by linarith)
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hL₂0 : 0 ≤ L₂ := le_trans hlogB0 hlogB
  -- the remainders of Stirling's formula and their bounds
  have r1 := stirlingRem_bounds B
  have r2 := stirlingRem_bounds m
  have r3 := stirlingRem_bounds (B * m)
  have r4 := stirlingRem_bounds (B - 1)
  have r5 := stirlingRem_bounds (n - 1)
  have r6 := stirlingRem_bounds (2 * (m + 1) + n - 1)
  have r7 := stirlingRem_bounds n
  have r8 := stirlingRem_bounds (n * B - B)
  have b1 : Real.log ((B : ℝ) + 1) ≤ L₂ := Real.log_le_log (by positivity) hNE
  have b2 : Real.log ((m : ℝ) + 1) ≤ L₁ := Real.log_le_log (by positivity) (by linarith)
  have b3 : Real.log (((B * m : ℕ) : ℝ) + 1) ≤ L₂ := by
    push_cast; exact Real.log_le_log (by positivity) (by nlinarith)
  have b4 : Real.log (((B - 1 : ℕ) : ℝ) + 1) ≤ L₂ := by
    rw [Nat.cast_sub (by omega)]; push_cast
    rw [show (B : ℝ) - 1 + 1 = B by ring]; exact hlogB
  have b5 : Real.log (((n - 1 : ℕ) : ℝ) + 1) ≤ L₁ := by
    rw [Nat.cast_sub hn]; push_cast
    exact Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have b6 : Real.log (((2 * (m + 1) + n - 1 : ℕ) : ℝ) + 1) ≤ L₁ + 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have h1 : Real.log (2 * ((m : ℝ) + 1) + n - 1 + 1) ≤ Real.log (3 * ((n : ℝ) + m)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith
  have b7 : Real.log ((n : ℝ) + 1) ≤ L₁ := Real.log_le_log (by positivity) (by linarith)
  have b8 : Real.log (((n * B - B : ℕ) : ℝ) + 1) ≤ L₂ := by
    rw [Nat.cast_sub (Nat.le_mul_of_pos_left B hn)]; push_cast
    exact Real.log_le_log (by nlinarith) (by nlinarith)
  -- the terms with a factor `B`
  have p2 : B * stirlingRem m ≤ B * (L₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hB0
  have p5 : B * stirlingRem (n - 1) ≤ B * (L₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hB0
  have p6 : B * stirlingRem (2 * (m + 1) + n - 1) ≤ B * (L₁ + 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  have p7 : B * stirlingRem n ≤ B * (L₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hB0
  have q2 : 0 ≤ B * stirlingRem m := mul_nonneg hB0 r2.1
  have q5 : 0 ≤ B * stirlingRem (n - 1) := mul_nonneg hB0 r5.1
  have q6 : 0 ≤ B * stirlingRem (2 * (m + 1) + n - 1) := mul_nonneg hB0 r6.1
  have q7 : 0 ≤ B * stirlingRem n := mul_nonneg hB0 r7.1
  have hBL : 0 ≤ (B : ℝ) * L₁ := mul_nonneg hB0 hL₁0
  rw [abs_le]
  constructor <;> linarith

/-- **The error of Eq. (50) is not `O(ln B)`** (`zhang2020:eq50`): no constant `C(N, E)` and bound
`K ln B`, however large `N` and `B` are taken, make the printed Eq. (50) hold. -/
theorem eq50_printed_false :
    ¬ ∃ (C : ℕ → ℕ → ℝ) (K : ℝ) (N₀ B₀ : ℕ), ∀ n m B : ℕ, 1 ≤ n → 1 ≤ m → B₀ ≤ B → N₀ ≤ n * B →
      |ringLogPosterior n m B - stirlingLogPosterior (n * B) (B * (m + 1)) B -
          C (n * B) (B * (m + 1))| ≤ K * Real.log B := by
  rintro ⟨C, K, N₀, B₀, h⟩
  -- `t` groups of `2t` nodes against `2t` groups of `t` nodes, with `N = E = 2t²`, for `t` large
  set M : ℝ := Real.exp 25 + 2 * (9 + 2 * |K|) + 2 * (15 + |K|) with hM
  set t : ℕ := max (B₀ + N₀ + 2) ⌈M⌉₊ with ht
  have ht0 : B₀ + N₀ + 2 ≤ t := le_max_left _ _
  have ht2 : 2 ≤ t := by omega
  have htM : M ≤ (t : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast le_max_right _ _)
  have hNt : N₀ ≤ 2 * t * t := le_trans (by omega : N₀ ≤ t) (Nat.le_mul_of_pos_left t (by omega))
  have h1 := h (2 * t) (2 * t - 1) t (by omega) (by omega) (by omega) hNt
  have h2 := h t (t - 1) (2 * t) (by omega) (by omega) (by omega)
    (by rw [show t * (2 * t) = 2 * t * t by ring]; exact hNt)
  have d1 := ringLogPosterior_sub_eq_ringStirlingRem (2 * t) (2 * t - 1) t (by omega) (by omega) ht2
  have d2 := ringLogPosterior_sub_eq_ringStirlingRem t (t - 1) (2 * t) (by omega) (by omega)
      (by omega)
  have e1 : t * (2 * t) = 2 * t * t := by ring
  have e2 : 2 * t * (t - 1 + 1) = t * (2 * t - 1 + 1) := by
    rw [show t - 1 + 1 = t by omega, show 2 * t - 1 + 1 = 2 * t by omega]; ring
  rw [e1, e2] at h2 d2
  rw [abs_le] at h1 h2
  -- the two decompositions differ by `t ln t` to leading order
  have lo := le_ringStirlingRem_double t ht2
  have up := ringStirlingRem_single_le t ht2
  set L := Real.log (t : ℝ) with hL
  have hlog2t : Real.log ((2 * t : ℕ) : ℝ) = Real.log 2 + L := by
    push_cast; exact Real.log_mul two_ne_zero (by positivity)
  rw [hlog2t] at h2
  have hT : (0 : ℝ) ≤ t := by positivity
  have hexp : Real.exp 25 ≤ (t : ℝ) := by
    have : 0 ≤ 2 * (9 + 2 * |K|) + 2 * (15 + |K|) := by positivity
    linarith
  have hL25 : 25 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le (by linarith [Real.exp_pos 25])]; exact hexp
  have hL0 : 0 ≤ L := by linarith
  have hl2 : Real.log 2 ≤ 1 := Real.log_two_le_one_and_log_three_le_two.1
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK1 : K * L ≤ |K| * L := mul_le_mul_of_nonneg_right (le_abs_self K) hL0
  have hK2 : K * (Real.log 2 + L) ≤ |K| * (Real.log 2 + L) :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
  have hK3 : |K| * Real.log 2 ≤ |K| := by
    have := mul_le_mul_of_nonneg_left hl2 (abs_nonneg K); linarith
  have m1 : (t : ℝ) * 25 ≤ t * L := mul_le_mul_of_nonneg_left hL25 hT
  have m2 : (9 + 2 * |K|) * L ≤ (t : ℝ) / 2 * L := by
    refine mul_le_mul_of_nonneg_right ?_ hL0
    have : 0 ≤ Real.exp 25 + 2 * (15 + |K|) := by positivity
    linarith
  have m3 : 15 + |K| ≤ (t : ℝ) / 2 := by
    have : 0 ≤ Real.exp 25 + 2 * (9 + 2 * |K|) := by positivity
    linarith
  nlinarith

/-- **Equation (51)** (`zhang2020:eq51`): for `0 < B < E` and `B < N`,
`dG/dB = (E - N)/B + ln((N + 2E - B) B² / ((E - B)² (N - B)²))`. -/
theorem eq51 (N E B : ℝ) (hB : 0 < B) (hBE : B < E) (hBN : B < N) :
    HasDerivAt (stirlingLogPosterior N E)
      ((E - N) / B + Real.log ((N + 2 * E - B) * B ^ 2 / ((E - B) ^ 2 * (N - B) ^ 2))) B := by
  have hid : HasDerivAt (fun x : ℝ => x) 1 B := hasDerivAt_id B
  have hEB : HasDerivAt (fun x : ℝ => E - x) (-1) B := by
    simpa using (hasDerivAt_id B).const_sub E
  have hNB : HasDerivAt (fun x : ℝ => N - x) (-1) B := by
    simpa using (hasDerivAt_id B).const_sub N
  have hT : HasDerivAt (fun x : ℝ => 2 * E + N - x) (-1) B := by
    simpa using (hasDerivAt_id B).const_sub (2 * E + N)
  have hE0 : E - B ≠ 0 := by linarith
  have hN0 : N - B ≠ 0 := by linarith
  have hT0 : 2 * E + N - B ≠ 0 := by linarith
  have d1 := (Real.hasDerivAt_log hB.ne').const_mul (E - N)
  have d2 := (HasDerivAt.mul_log hEB hE0).const_mul 2
  have d3 := (HasDerivAt.mul_log hid hB.ne').const_mul 2
  have d4 := (HasDerivAt.mul_log hNB hN0).const_mul 2
  have d6 := HasDerivAt.mul_log hT hT0
  have hsum := ((((d1.add d2).add d3).add d4).add hid).sub d6
  convert hsum using 1
  · funext x
    simp only [stirlingLogPosterior, Pi.add_apply, Pi.sub_apply]
    ring
  · have hT' : N + 2 * E - B ≠ 0 := by linarith
    rw [Real.log_div (mul_ne_zero hT' (pow_ne_zero 2 hB.ne'))
        (mul_ne_zero (pow_ne_zero 2 hE0) (pow_ne_zero 2 hN0)),
      Real.log_mul hT' (pow_ne_zero 2 hB.ne'),
      Real.log_mul (pow_ne_zero 2 hE0) (pow_ne_zero 2 hN0), Real.log_pow, Real.log_pow, Real.log_pow,
      show N + 2 * E - B = 2 * E + N - B by ring]
    field_simp
    ring


/-- `G'(B)` of Eq. (51) with `E = κN/2`, on `0 < B ≤ N/2`. -/
private theorem hasDerivAt_stirlingLogPosterior {κ N B : ℝ} (hκ : 2 < κ) (hN : 0 < N) (hB : 0 < B)
    (hBN : B ≤ N / 2) :
    HasDerivAt (stirlingLogPosterior N (κ * N / 2))
      ((κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2))) B :=
  eq51 N (κ * N / 2) B hB (by nlinarith) (by linarith)

/-- `G` is continuous on `[c, d] ⊆ (0, N/2]`. -/
private theorem continuousOn_stirlingLogPosterior {κ N c d : ℝ} (hκ : 2 < κ) (hN : 0 < N)
    (hc : 0 < c) (hd : d ≤ N / 2) :
    ContinuousOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc c d) := fun _t ht =>
  (hasDerivAt_stirlingLogPosterior hκ hN (lt_of_lt_of_le hc ht.1)
      (le_trans ht.2 hd)).continuousAt.continuousWithinAt

/-- `G` increases on `[c, d] ⊆ (0, N/2]` where `G' > 0`. -/
private theorem strictMonoOn_stirlingLogPosterior {κ N c d : ℝ} (hκ : 2 < κ) (hN : 0 < N)
    (hc : 0 < c) (hd : d ≤ N / 2)
    (hpos : ∀ t ∈ Set.Ioo c d, 0 < (κ * N / 2 - N) / t +
      Real.log ((N + 2 * (κ * N / 2) - t) * t ^ 2 / ((κ * N / 2 - t) ^ 2 * (N - t) ^ 2))) :
    StrictMonoOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc c d) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc c d)
      (continuousOn_stirlingLogPosterior hκ hN hc hd) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_stirlingLogPosterior hκ hN (lt_trans hc ht.1) (le_trans ht.2.le hd)).deriv]
  exact hpos t ht

/-- `G` decreases on `[c, d] ⊆ (0, N/2]` where `G' < 0`. -/
private theorem strictAntiOn_stirlingLogPosterior {κ N c d : ℝ} (hκ : 2 < κ) (hN : 0 < N)
    (hc : 0 < c) (hd : d ≤ N / 2)
    (hneg : ∀ t ∈ Set.Ioo c d, (κ * N / 2 - N) / t +
      Real.log ((N + 2 * (κ * N / 2) - t) * t ^ 2 / ((κ * N / 2 - t) ^ 2 * (N - t) ^ 2)) < 0) :
    StrictAntiOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc c d) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc c d)
      (continuousOn_stirlingLogPosterior hκ hN hc hd) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_stirlingLogPosterior hκ hN (lt_trans hc ht.1) (le_trans ht.2.le hd)).deriv]
  exact hneg t ht

/-- The sign of `G'` below the window, as an eventual statement for every `ε > 0` (vacuous when
`ε ≥ a`, since `B ln N / N > 0`). -/
private theorem eventually_stirlingDeriv_pos_of_lt {κ ε : ℝ} (hκ : 2 < κ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ε < (κ - 2) / 2 → ∀ B, 0 < B → B ≤ N / 2 →
      B * Real.log N / N ≤ (κ - 2) / 2 - ε →
      0 < (κ * N / 2 - N) / B +
        Real.log ((N + 2 * (κ * N / 2) - B) * B ^ 2 / ((κ * N / 2 - B) ^ 2 * (N - B) ^ 2)) := by
  by_cases h : ε < (κ - 2) / 2
  · exact (eventually_stirlingDeriv_pos hκ hε h).mono fun N hN _ => hN
  · exact Eventually.of_forall fun N h' => absurd h' h

/-- **Every maximizer of `G` on `[1, N/2]` is in the window** `|B ln N / N - a| < ε`, for large
`N`. -/
private theorem eventually_isMaxOn_mem_window {κ ε : ℝ} (hκ : 2 < κ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ B ∈ Set.Icc 1 (N / 2),
      IsMaxOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (N / 2)) B →
      |B * Real.log N / N - (κ - 2) / 2| < ε := by
  set a := (κ - 2) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  filter_upwards [eventually_stirlingDeriv_neg hκ (half_pos hε),
      eventually_stirlingDeriv_pos_of_lt hκ (half_pos hε),
    eventually_gt_atTop 0, Real.eventually_le_div_log (1 / (a + ε / 2)),
    Real.tendsto_log_atTop.eventually_gt_atTop (2 * a)] with N hneg hpos hN hNL hL B hB hmax
  rw [← ha] at hneg hpos
  have hL0 : 0 < Real.log N := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB.1
  by_contra hcon
  rw [not_lt, le_abs'] at hcon
  rcases hcon with hlow | hup
  · -- `x ≤ a - ε`: `G` increases on `[1, B₁]`, `B₁ = (a - ε/2) N / ln N`
    have hx : B * Real.log N / N ≤ a - ε := by linarith
    have hxpos : 0 < B * Real.log N / N := by positivity
    have hεa : ε < a := by linarith
    set B₁ := (a - ε / 2) * N / Real.log N with hB₁
    have hB₁N : B₁ ≤ N / 2 := by
      rw [hB₁, div_le_div_iff₀ hL0 two_pos]; nlinarith
    have hBB₁ : B < B₁ := by
      rw [hB₁, lt_div_iff₀ hL0]
      have : B * Real.log N ≤ (a - ε) * N := by
        rw [div_le_iff₀ hN] at hx; linarith
      nlinarith
    have hmono := strictMonoOn_stirlingLogPosterior hκ hN one_pos hB₁N fun t ht => by
      refine hpos (by linarith) t (lt_trans one_pos ht.1) (le_trans ht.2.le hB₁N) ?_
      rw [div_le_iff₀ hN]
      have : t * Real.log N < B₁ * Real.log N := mul_lt_mul_of_pos_right ht.2 hL0
      rw [hB₁, div_mul_cancel₀ _ hL0.ne'] at this
      linarith
    have h1 := hmono ⟨hB.1, hBB₁.le⟩ ⟨le_trans hB.1 hBB₁.le, le_rfl⟩ hBB₁
    have h2 := (isMaxOn_iff.1 hmax) B₁ ⟨le_trans hB.1 hBB₁.le, hB₁N⟩
    linarith
  · -- `x ≥ a + ε`: `G` decreases on `[B₂, N/2]`, `B₂ = (a + ε/2) N / ln N`
    have hx : a + ε ≤ B * Real.log N / N := by linarith
    set B₂ := (a + ε / 2) * N / Real.log N with hB₂
    have hB₂1 : 1 ≤ B₂ := by
      rw [hB₂, mul_div_assoc]
      have : 1 / (a + ε / 2) * (a + ε / 2) ≤ N / Real.log N * (a + ε / 2) :=
        mul_le_mul_of_nonneg_right hNL (by positivity)
      rw [one_div_mul_cancel (by positivity)] at this
      linarith
    have hB₂B : B₂ < B := by
      rw [hB₂, div_lt_iff₀ hL0]
      have : (a + ε) * N ≤ B * Real.log N := by
        rw [le_div_iff₀ hN] at hx; linarith
      nlinarith
    have hanti := strictAntiOn_stirlingLogPosterior hκ hN
        (lt_of_lt_of_le one_pos hB₂1) le_rfl fun t ht => by
      refine hneg t (lt_trans (lt_of_lt_of_le one_pos hB₂1) ht.1) ht.2.le ?_
      rw [le_div_iff₀ hN]
      have : B₂ * Real.log N < t * Real.log N := mul_lt_mul_of_pos_right ht.1 hL0
      rw [hB₂, div_mul_cancel₀ _ hL0.ne'] at this
      linarith
    have h1 := hanti ⟨le_rfl, le_trans hB₂B.le hB.2⟩ ⟨hB₂B.le, hB.2⟩ hB₂B
    have h2 := (isMaxOn_iff.1 hmax) B₂ ⟨hB₂1, le_trans hB₂B.le hB.2⟩
    linarith

/-- **Equation (52)** (`zhang2020:eq52`): for a sparse network, `E = ⟨k⟩N/2` with `⟨k⟩ > 2`, and `N`
large, Eq. (51) has a solution in `(1, N/2)`, and every solution there, and every maximizer of `G`
on `[1, N/2]`, is `B* = (⟨k⟩ - 2)/2 ⋅ N/ln N` to leading order: `B* ln N / N → (⟨k⟩ - 2)/2`. -/
theorem eq52 (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (∃ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0) ∧
      (∀ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0 →
        |B * Real.log N / N - (κ - 2) / 2| < ε) ∧
      ∀ B ∈ Set.Icc 1 (N / 2),
        IsMaxOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (N / 2)) B →
        |B * Real.log N / N - (κ - 2) / 2| < ε := by
  set a := (κ - 2) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  filter_upwards [eventually_isMaxOn_mem_window hκ hε,
    eventually_isMaxOn_mem_window hκ (half_pos ha0), eventually_stirlingDeriv_neg hκ hε,
    eventually_stirlingDeriv_pos_of_lt hκ hε, eventually_gt_atTop 2,
    Real.eventually_le_div_log (2 / a),
    Real.tendsto_log_atTop.eventually_gt_atTop (3 * a)] with N hwin hwin2 hneg hpos hN hNL hL
  rw [← ha] at hwin hwin2 hneg hpos
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := by linarith
  refine ⟨?_, fun B hB hd => ?_, hwin⟩
  · -- a maximizer of `G` on `[1, N/2]` exists and is inside `(1, N/2)`, where `G' = 0`
    obtain ⟨B, hB, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc 1 (N / 2))).exists_isMaxOn
      ⟨1, le_rfl, by linarith⟩ (continuousOn_stirlingLogPosterior hκ hN0 one_pos le_rfl)
    have hw := hwin2 B hB hmax
    rw [abs_lt] at hw
    have hB0 : 0 < B := lt_of_lt_of_le one_pos hB.1
    have hB1 : 1 < B := by
      have h1 : a / 2 * N < B * Real.log N := by
        have := hw.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ hN0] at this; linarith
      have h2 : 2 / a * Real.log N ≤ N := by rwa [le_div_iff₀ hL0] at hNL
      have h3 : Real.log N ≤ a / 2 * N := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ a / 2)
        rw [← mul_assoc, show a / 2 * (2 / a) = 1 by field_simp, one_mul] at this
        exact this
      by_contra hc; push Not at hc
      nlinarith
    have hBN : B < N / 2 := by
      have h1 : B * Real.log N < 3 * a / 2 * N := by
        have := hw.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hN0] at this; linarith
      by_contra hc; push Not at hc
      nlinarith
    refine ⟨B, ⟨hB1, hBN⟩, ?_⟩
    exact (hmax.isLocalMax (Icc_mem_nhds hB1 hBN)).deriv_eq_zero
  · -- a solution of Eq. (51) in `(1, N/2)` is in the window
    have hB0 : 0 < B := lt_trans one_pos hB.1
    rw [(eq51 N (κ * N / 2) B hB0 (by nlinarith [hB.2]) (by linarith [hB.2])).deriv] at hd
    by_contra hcon
    rw [not_lt, le_abs'] at hcon
    rcases hcon with hlow | hup
    · have hxpos : 0 < B * Real.log N / N := by positivity
      have := hpos (by linarith) B hB0 hB.2.le (by linarith)
      linarith
    · have := hneg B hB0 hB.2.le (by linarith)
      linarith

/-- **The groups have size `O(ln N)`** (`zhang2020:scale-ln-N`, Section IV A, after Eq. (52)): for
`⟨k⟩ > 2`, every maximizer `B*` of `G` on `[1, N/2]` has `N / B* ≤ C ln N` for large `N`. -/
theorem scale_log (κ : ℝ) (hκ : 2 < κ) :
    ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, ∀ B ∈ Set.Icc 1 (N / 2),
      IsMaxOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (N / 2)) B → N / B ≤ C * Real.log N := by
  set a := (κ - 2) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  refine ⟨2 / a, ?_⟩
  filter_upwards [(eq52 κ hκ (a / 2) (half_pos ha0)), eventually_gt_atTop 0] with N h hN B hB hmax
  rw [← ha] at h
  have hw := h.2.2 B hB hmax
  rw [abs_lt] at hw
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB.1
  have h1 : a / 2 * N < B * Real.log N := by
    have := hw.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ hN] at this; linarith
  rw [div_le_iff₀ hB0]
  have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 / a)
  rw [show 2 / a * (a / 2 * N) = N by field_simp] at h2
  linarith [show 2 / a * (B * Real.log N) = 2 / a * Real.log N * B by ring]

/-- **For `⟨k⟩ < 2` the maximum is at `B = 1`** (`zhang2020:sparse-B1`, Section IV A, after Eq. (52)):
for a sparse network with `E = ⟨k⟩N/2`, `0 < ⟨k⟩ < 2`, and `N` large, `G(B) < G(1)` for every
`1 < B < E`. -/
theorem sparse_B1 (κ : ℝ) (hκ0 : 0 < κ) (hκ : κ < 2) :
    ∀ᶠ N : ℝ in atTop, ∀ B ∈ Set.Ioo 1 (κ * N / 2),
      stirlingLogPosterior N (κ * N / 2) B < stirlingLogPosterior N (κ * N / 2) 1 := by
  set c := 3 * Real.log (4 / κ) + 2 * Real.log 2 + 3 * Real.log 3 + 1 with hc
  have hk4' : 0 < Real.log (4 / κ) := Real.log_pos (by rw [lt_div_iff₀ hκ0]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by rw [hc]; positivity
  filter_upwards [eventually_ge_atTop 12, eventually_ge_atTop (8 / κ),
    Real.tendsto_log_atTop.eventually_gt_atTop (4 * c)] with N hN12 hNk hL B hB
  have hN0 : 0 < N := by linarith
  have hE4 : 4 ≤ κ * N / 2 := by
    rw [div_le_iff₀ hκ0] at hNk; linarith
  have hEN : κ * N / 2 < N := by nlinarith
  by_cases hBE : B ≤ κ * N / 2 / 2
  · -- `G` decreases on `[1, E/2]`, where `G' < 0`
    have hanti : StrictAntiOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (κ * N / 2 / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 1 (κ * N / 2 / 2)) ?_ ?_
      · intro t ht
        exact (eq51 N (κ * N / 2) t (by linarith [ht.1]) (by linarith [ht.2])
          (by linarith [ht.2])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(eq51 N (κ * N / 2) t (by linarith [ht.1]) (by linarith [ht.2])
          (by linarith [ht.2])).deriv]
        exact stirlingDeriv_neg_of_lt_two hκ0 hκ hN12 (by linarith [ht.1]) ht.2.le
    exact hanti ⟨le_rfl, by linarith⟩ ⟨hB.1.le, hBE⟩ hB.1
  · -- on `[E/2, E)`, `G(B) ≤ (E/2) ln N + O(N) < (N - 3) ln N - O(N) ≤ G(1)`
    push Not at hBE
    have h1 := stirlingLogPosterior_le_of_lt_two hκ0 hκ (by linarith) hBE.le hB.2
    have h2 := le_stirlingLogPosterior_one_of_lt_two (N := N) hκ0 hκ (by linarith) (by linarith)
    have hL0 : 0 < Real.log N := by linarith
    have h3 : N / 4 ≤ N - 3 - κ * N / 2 / 2 := by linarith
    have h4 : N / 4 * Real.log N ≤ (N - 3 - κ * N / 2 / 2) * Real.log N :=
      mul_le_mul_of_nonneg_right h3 hL0.le
    have h5 : N / 4 * (4 * c) < N / 4 * Real.log N := mul_lt_mul_of_pos_left hL (by positivity)
    nlinarith

/-- The antiderivative `A N ln t + 2t ln t - 2t - 3t ln N + K t` of `A N/t + 2 ln t - 3 ln N + K`. -/
private theorem hasDerivAt_antiderivative (A N K : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => A * N * Real.log u + 2 * u * Real.log u - 2 * u -
        3 * Real.log N * u + K * u)
      (A * N / t + 2 * Real.log t - 3 * Real.log N + K) t := by
  have d1 := (Real.hasDerivAt_log ht.ne').const_mul (A * N)
  have d2 := (HasDerivAt.mul_log (hasDerivAt_id t) ht.ne').const_mul 2
  have d3 := (hasDerivAt_id t).const_mul 2
  have d4 := (hasDerivAt_id t).const_mul (3 * Real.log N)
  have d5 := (hasDerivAt_id t).const_mul K
  have h := (((d1.add d2).sub d3).sub d4).add d5
  convert h using 1
  · ext u; simp only [Pi.add_apply, Pi.sub_apply, id]; ring
  · simp only [id]; field_simp; ring

/-- **`G` against the antiderivative of the lower bound on `G'`**: on `0 < s ≤ t ≤ N/2`, with
`E = κN/2`, `G(t) - G(s) ≥ Λ(t) - Λ(s)` for `Λ(u) = a N ln u + 2u ln u - 2u - 3u ln N + K₂ u`. -/
private theorem antiderivative_sub_le_stirling_sub {κ N s t : ℝ} (hκ : 2 < κ) (hN : 0 < N)
    (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ N / 2) :
    ((κ - 2) / 2 * N * Real.log t + 2 * t * Real.log t - 2 * t - 3 * Real.log N * t +
        (Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2)) * t) -
      ((κ - 2) / 2 * N * Real.log s + 2 * s * Real.log s - 2 * s - 3 * Real.log N * s +
        (Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2)) * s) ≤
      stirlingLogPosterior N (κ * N / 2) t - stirlingLogPosterior N (κ * N / 2) s := by
  set Λ : ℝ → ℝ := fun u => (κ - 2) / 2 * N * Real.log u + 2 * u * Real.log u - 2 * u -
    3 * Real.log N * u + (Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2)) * u with hΛ
  have hH : ∀ u ∈ Set.Icc s t, HasDerivAt (fun u => stirlingLogPosterior N (κ * N / 2) u - Λ u)
      (((κ * N / 2 - N) / u + Real.log ((N + 2 * (κ * N / 2) - u) * u ^ 2 /
        ((κ * N / 2 - u) ^ 2 * (N - u) ^ 2))) - ((κ - 2) / 2 * N / u + 2 * Real.log u -
          3 * Real.log N + (Real.log (1 / 2 + κ) - 2 * Real.log (κ / 2)))) u := fun u hu =>
    (hasDerivAt_stirlingLogPosterior hκ hN (lt_of_lt_of_le hs hu.1) (le_trans hu.2 ht)).sub
      (hasDerivAt_antiderivative _ _ _ (lt_of_lt_of_le hs hu.1))
  have hmono : MonotoneOn (fun u => stirlingLogPosterior N (κ * N / 2) u - Λ u) (Set.Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu => (hH u hu).continuousAt.continuousWithinAt) (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hH u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hH u ⟨hu.1.le, hu.2.le⟩).deriv]
      have := le_stirlingDeriv hκ hN (lt_trans hs hu.1) (le_trans hu.2.le ht)
      linarith
  have := hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [hΛ] at this
  linarith

/-- **`G` against the antiderivative of the upper bound on `G'`**: on `0 < s ≤ t ≤ N/2`, with
`E = κN/2`, `G(t) - G(s) ≤ Υ(t) - Υ(s)` for `Υ(u) = a N ln u + 2u ln u - 2u - 3u ln N + K₁ u`. -/
private theorem stirling_sub_le_antiderivative_sub {κ N s t : ℝ} (hκ : 2 < κ) (hN : 0 < N)
    (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ N / 2) :
    stirlingLogPosterior N (κ * N / 2) t - stirlingLogPosterior N (κ * N / 2) s ≤
      ((κ - 2) / 2 * N * Real.log t + 2 * t * Real.log t - 2 * t - 3 * Real.log N * t +
          (Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2) * t) -
        ((κ - 2) / 2 * N * Real.log s + 2 * s * Real.log s - 2 * s - 3 * Real.log N * s +
          (Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2) * s) := by
  set Υ : ℝ → ℝ := fun u => (κ - 2) / 2 * N * Real.log u + 2 * u * Real.log u - 2 * u -
    3 * Real.log N * u + (Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2) * u
    with hΥ
  have hH : ∀ u ∈ Set.Icc s t, HasDerivAt (fun u => stirlingLogPosterior N (κ * N / 2) u - Υ u)
      (((κ * N / 2 - N) / u + Real.log ((N + 2 * (κ * N / 2) - u) * u ^ 2 /
        ((κ * N / 2 - u) ^ 2 * (N - u) ^ 2))) - ((κ - 2) / 2 * N / u + 2 * Real.log u -
          3 * Real.log N +
          (Real.log (1 + κ) - 2 * Real.log ((κ - 1) / 2) + 2 * Real.log 2))) u := fun u hu =>
    (hasDerivAt_stirlingLogPosterior hκ hN (lt_of_lt_of_le hs hu.1) (le_trans hu.2 ht)).sub
      (hasDerivAt_antiderivative _ _ _ (lt_of_lt_of_le hs hu.1))
  have hanti : AntitoneOn (fun u => stirlingLogPosterior N (κ * N / 2) u - Υ u) (Set.Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u hu => (hH u hu).continuousAt.continuousWithinAt) (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Icc] at hu
      exact (hH u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(hH u ⟨hu.1.le, hu.2.le⟩).deriv]
      have := stirlingDeriv_le hκ hN (lt_trans hs hu.1) (le_trans hu.2.le ht)
      linarith
  have := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [hΥ] at this
  linarith

/-- The block numbers of the construction for an admissible `B`: `n = N/B ≥ 1` nodes and
`m = E/B - 1 ≥ 1` internal edges in each group, with `nB = N` and `B(m + 1) = E`. -/
private theorem ringAdmissible_data {N E B : ℕ} (hN : 0 < N) (hB : RingAdmissible N E B) :
    1 ≤ N / B ∧ 1 ≤ E / B - 1 ∧ N / B * B = N ∧ B * (E / B - 1 + 1) = E := by
  obtain ⟨hB2, hBN, hBE, hBE2⟩ := hB
  have hBleN : B ≤ N := Nat.le_of_dvd hN hBN
  have hEB : 2 ≤ E / B := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  refine ⟨Nat.div_pos hBleN (by omega), by omega, Nat.div_mul_cancel hBN, ?_⟩
  rw [show E / B - 1 + 1 = E / B by omega]
  exact Nat.mul_div_cancel' hBE

/-- **The last step of the comparison**: from the error bounds of Eq. (50) at `B` and `B'`, the
difference of the uniform and non-uniform models (`ringLogPosteriorUnif_sub_ringLogPosterior`),
and a lower bound `Z > 0` on `G(B') - G(B)` net of the errors, `ln P(A, b)` is larger at `B'`
under both models. -/
private theorem compare_final {F F' Fu Fu' G G' C K X X' D₀ ψ ψ' R R' L p : ℝ}
    (h1 : |F - G - C| ≤ K * X) (h2 : |F' - G' - C| ≤ K * X') (hX : 0 ≤ X) (hX' : 0 ≤ X')
    (hL : 0 ≤ L) (hu : Fu - F = D₀ + ψ - R) (hu' : Fu' - F' = D₀ + ψ' - R') (hR : 0 ≤ R)
    (hR' : R' ≤ L + 1 + X') (hp : p ≤ 0) (hpψ : p ≤ ψ' - ψ)
    (hZ : 0 < G' - G + p - (|K| + 1) * (X + X') - L - 1) : F < F' ∧ Fu < Fu' := by
  rw [abs_le] at h1 h2
  have k1 : K * X ≤ |K| * X := mul_le_mul_of_nonneg_right (le_abs_self K) hX
  have k2 : K * X' ≤ |K| * X' := mul_le_mul_of_nonneg_right (le_abs_self K) hX'
  constructor <;> linarith

/-- The loss of `ψ` of the uniform model above the window: for `2 ≤ B' ≤ t ≤ E/2` with
`B' ln N / N ≥ a/2` and `E ≤ κN/2`, `ψ(t) - ψ(B') ≤ t (ln(2κ/a) + ln ln N)`. -/
private theorem psi_sub_le {N E κ a B' t : ℝ} (hN : 1 < N) (ha : 0 < a) (hκ : 0 < κ) (hB' : 2 ≤ B')
    (hB't : B' ≤ t) (ht : t ≤ E / 2) (hEκ : E ≤ κ * N / 2) (hx' : a / 2 ≤ B' * Real.log N / N) :
    (-(t - 1) * Real.log (t - 1) - (E - t) * Real.log (E - t)) -
        (-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) ≤
      t * (Real.log (2 * κ / a) + Real.log (Real.log N)) := by
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos hN
  obtain ⟨-, h⟩ := psi_sub_bounds hB' hB't ht
  have hd0 : 0 ≤ Real.log (E - B') - Real.log (B' - 1) := by
    have := Real.log_le_log (by linarith) (show B' - 1 ≤ E - B' by linarith); linarith
  have hd1 : Real.log (E - B') - Real.log (B' - 1) ≤
      Real.log (2 * κ / a) + Real.log (Real.log N) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_mul (by positivity) hL.ne']
    apply Real.log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    have h1 : a / 2 * N ≤ B' * Real.log N := by rwa [le_div_iff₀ hN0] at hx'
    have h2 : a * (E - B') ≤ a * (κ * N / 2) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    have h3 : 2 * κ / a * Real.log N * (B' - 1) * a = 2 * κ * (Real.log N * (B' - 1)) := by
      field_simp
    have h4 : κ * (a / 2 * N) ≤ κ * (B' * Real.log N) := mul_le_mul_of_nonneg_left h1 hκ.le
    have h5 : 2 * κ * (Real.log N * (B' - 1)) ≥ κ * (B' * Real.log N) := by
      have : 0 ≤ κ * Real.log N * (B' - 2) := mul_nonneg (mul_nonneg hκ.le hL.le) (by linarith)
      linarith
    rw [← mul_le_mul_iff_of_pos_right ha]
    nlinarith
  have h6 : (t - B') * (Real.log (E - B') - Real.log (B' - 1)) ≤
      t * (Real.log (2 * κ / a) + Real.log (Real.log N)) := by
    calc (t - B') * (Real.log (E - B') - Real.log (B' - 1)) ≤
          t * (Real.log (E - B') - Real.log (B' - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hd0
      _ ≤ _ := mul_le_mul_of_nonneg_left hd1 (by linarith)
  linarith

/-- **Below the window**, at the level of real numbers: `B < B' ≤ N/2`, with `G` compared to the
antiderivative of the lower bound on `G'` (`antiderivative_sub_le_stirling_sub`). -/
private theorem compare_below_window {κ ε K κ' N E B B' F F' Fu Fu' Cv X X' D₀ R R' : ℝ}
    (hlowN : ∀ A K₂ x x' g X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A →
      A ≤ (κ - 2) / 2 → -(2 * Real.log (κ / 2)) ≤ K₂ → 2 * Real.log N / N ≤ x →
      x ≤ (κ - 2) / 2 - ε → |x' - (κ - 2) / 2| ≤ ε / 2 →
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
          N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
            2 * (x' - x) * (Real.log (Real.log N) + 1) + K₂ * (x' - x)) ≤ g →
      X ≤ N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x * Real.log x) + Real.log (1 + κ / 2) + Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
      0 < g - (|K| + 1) * (X + X') - Real.log N - 1)
    (hN1 : 1 < N) (hκ'2 : 2 < κ') (hEκ' : E = κ' * N / 2)
    (hA1 : (κ - 2) / 2 - 1 / N ≤ (κ' - 2) / 2) (hA2 : (κ' - 2) / 2 ≤ (κ - 2) / 2)
    (hK₂ : -(2 * Real.log (κ / 2)) ≤ Real.log (1 / 2 + κ') - 2 * Real.log (κ' / 2))
    (hBr : 2 ≤ B) (hBB' : B < B') (hB'half : B' ≤ N / 2) (hB'E : 2 * B' ≤ E)
    (hxlo : B * Real.log N / N ≤ (κ - 2) / 2 - ε)
    (hx' : |B' * Real.log N / N - (κ - 2) / 2| ≤ ε / 2)
    (hX : X ≤ N / Real.log N * (B * Real.log N / N * (1 + Real.log (1 + κ / 2) +
      Real.log (Real.log N)) - B * Real.log N / N * Real.log (B * Real.log N / N)) +
      Real.log (1 + κ / 2) + Real.log N)
    (hX' : X' ≤ N / Real.log N * (B' * Real.log N / N * (1 + Real.log (1 + κ / 2) +
      Real.log (Real.log N)) - B' * Real.log N / N * Real.log (B' * Real.log N / N)) +
      Real.log (1 + κ / 2) + Real.log N)
    (hX0 : 0 ≤ X) (hX0' : 0 ≤ X')
    (h50 : |F - stirlingLogPosterior N E B - Cv| ≤ K * X)
    (h50' : |F' - stirlingLogPosterior N E B' - Cv| ≤ K * X')
    (hu : Fu - F = D₀ + (-(B - 1) * Real.log (B - 1) - (E - B) * Real.log (E - B)) - R)
    (hu' : Fu' - F' = D₀ + (-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) - R')
    (hR0 : 0 ≤ R) (hR' : R' ≤ Real.log N + 1 + X') : F < F' ∧ Fu < Fu' := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos hN1
  have hG := antiderivative_sub_le_stirling_sub hκ'2 hN0 (by linarith : (0 : ℝ) < B) hBB'.le hB'half
  rw [← hEκ', antiderivative_eq_window_form _ _ hN1 (by linarith : (0 : ℝ) < B'),
    antiderivative_eq_window_form _ _ hN1 (by linarith : (0 : ℝ) < B)] at hG
  have hx2 : 2 * Real.log N / N ≤ B * Real.log N / N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBr hL0.le) hN0.le
  have hZ := hlowN ((κ' - 2) / 2) (Real.log (1 / 2 + κ') - 2 * Real.log (κ' / 2))
    (B * Real.log N / N) (B' * Real.log N / N)
    (stirlingLogPosterior N E B' - stirlingLogPosterior N E B) _ _ hA1 hA2 hK₂ hx2 hxlo hx'
    (by linarith [hG]) hX hX'
  have hψ := (psi_sub_bounds (E := E) hBr hBB'.le (by linarith)).1
  exact compare_final h50 h50' hX0 hX0' hL0.le hu hu' hR0 hR' le_rfl hψ (by linarith [hZ])

/-- **Above the window with `B ≤ N/2`**, at the level of real numbers: `B' < B ≤ N/2`, with `G`
compared to the antiderivative of the upper bound on `G'` (`stirling_sub_le_antiderivative_sub`). -/
private theorem compare_above_window {κ ε K κ' N E B B' F F' Fu Fu' Cv X X' D₀ R R' K₁s cu : ℝ}
    (hupN : ∀ A K₁ x x' g p X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A → A ≤ (κ - 2) / 2 → K₁ ≤ K₁s →
      (κ - 2) / 2 + ε ≤ x → x ≤ Real.log N / 2 → |x' - (κ - 2) / 2| ≤ ε / 2 →
      cu + (x - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
        ((κ - 2) / 2 * Real.log x' - x') - ((κ - 2) / 2 * Real.log x - x) →
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
          N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
            2 * (x' - x) * (Real.log (Real.log N) + 1) + K₁ * (x' - x)) ≤ g →
      -(N / Real.log N * x * (Real.log (2 * κ / ((κ - 2) / 2)) + Real.log (Real.log N))) ≤ p →
      X ≤ N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x * Real.log x) + Real.log (1 + κ / 2) + Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
      0 < g + p - (|K| + 1) * (X + X') - Real.log N - 1)
    (hwu : ∀ x x', (κ - 2) / 2 + ε ≤ x → |x' - (κ - 2) / 2| ≤ ε / 2 →
      cu + (x - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
        ((κ - 2) / 2 * Real.log x' - x') - ((κ - 2) / 2 * Real.log x - x))
    (hκ : 2 < κ) (hN1 : 1 < N) (hκ'2 : 2 < κ') (hEκ' : E = κ' * N / 2) (hE1 : E ≤ κ * N / 2)
    (hA1 : (κ - 2) / 2 - 1 / N ≤ (κ' - 2) / 2) (hA2 : (κ' - 2) / 2 ≤ (κ - 2) / 2)
    (hK₁ : Real.log (1 + κ') - 2 * Real.log ((κ' - 1) / 2) + 2 * Real.log 2 ≤ K₁s)
    (hB'r : 2 ≤ B') (hB'B : B' < B) (hBhalf : B ≤ N / 2) (hBE : 2 * B ≤ E)
    (hxhi : (κ - 2) / 2 + ε ≤ B * Real.log N / N)
    (hx' : |B' * Real.log N / N - (κ - 2) / 2| ≤ ε / 2)
    (hx'lo : (κ - 2) / 2 / 2 ≤ B' * Real.log N / N)
    (hX : X ≤ N / Real.log N * (B * Real.log N / N * (1 + Real.log (1 + κ / 2) +
      Real.log (Real.log N)) - B * Real.log N / N * Real.log (B * Real.log N / N)) +
      Real.log (1 + κ / 2) + Real.log N)
    (hX' : X' ≤ N / Real.log N * (B' * Real.log N / N * (1 + Real.log (1 + κ / 2) +
      Real.log (Real.log N)) - B' * Real.log N / N * Real.log (B' * Real.log N / N)) +
      Real.log (1 + κ / 2) + Real.log N)
    (hX0 : 0 ≤ X) (hX0' : 0 ≤ X')
    (h50 : |F - stirlingLogPosterior N E B - Cv| ≤ K * X)
    (h50' : |F' - stirlingLogPosterior N E B' - Cv| ≤ K * X')
    (hu : Fu - F = D₀ + (-(B - 1) * Real.log (B - 1) - (E - B) * Real.log (E - B)) - R)
    (hu' : Fu' - F' = D₀ + (-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) - R')
    (hR0 : 0 ≤ R) (hR' : R' ≤ Real.log N + 1 + X') : F < F' ∧ Fu < Fu' := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos hN1
  have ha0 : 0 < (κ - 2) / 2 := by linarith
  have hxL : B * Real.log N / N ≤ Real.log N / 2 := by
    rw [div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_right hBhalf hL0.le
    linarith
  have hG := stirling_sub_le_antiderivative_sub hκ'2 hN0 (by linarith : (0 : ℝ) < B') hB'B.le hBhalf
  rw [← hEκ', antiderivative_eq_window_form _ _ hN1 (by linarith : (0 : ℝ) < B),
    antiderivative_eq_window_form _ _ hN1 (by linarith : (0 : ℝ) < B')] at hG
  have hψ := psi_sub_le (E := E) (κ := κ) (a := (κ - 2) / 2) hN1 ha0 (by linarith) hB'r
    hB'B.le (by linarith) hE1 hx'lo
  have hψ0 := (psi_sub_bounds (E := E) hB'r hB'B.le (by linarith)).1
  have hp : -(N / Real.log N * (B * Real.log N / N) *
      (Real.log (2 * κ / ((κ - 2) / 2)) + Real.log (Real.log N))) ≤
      (-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) -
        (-(B - 1) * Real.log (B - 1) - (E - B) * Real.log (E - B)) := by
    have : N / Real.log N * (B * Real.log N / N) = B := by field_simp
    rw [this]; linarith [hψ]
  have hZ := hupN ((κ' - 2) / 2) (Real.log (1 + κ') - 2 * Real.log ((κ' - 1) / 2) + 2 * Real.log 2)
    (B * Real.log N / N) (B' * Real.log N / N)
    (stirlingLogPosterior N E B' - stirlingLogPosterior N E B) _ _ _ hA1 hA2 hK₁ hxhi hxL hx'
    (hwu _ _ hxhi hx') (by linarith [hG]) hp hX hX'
  exact compare_final h50 h50' hX0 hX0' hL0.le hu hu' hR0 hR' (by linarith [hψ0]) le_rfl
    (by linarith [hZ])

/-- **Above the window with `B = N`**, at the level of real numbers, through `B = N/2`. -/
private theorem compare_at_top {κ ε K κ' N E B' F F' Fu Fu' Cv X X' D₀ R R' K₁s cu : ℝ}
    (htopN : ∀ A K₁ x' g₁ g₂ p X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A → A ≤ (κ - 2) / 2 → K₁ ≤ K₁s →
      |x' - (κ - 2) / 2| ≤ ε / 2 →
      cu + (Real.log N / 2 - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
        ((κ - 2) / 2 * Real.log x' - x') -
          ((κ - 2) / 2 * Real.log (Real.log N / 2) - Real.log N / 2) →
      N * ((A * Real.log x' - x') - (A * Real.log (Real.log N / 2) - Real.log N / 2)) +
          N / Real.log N * (2 * x' * Real.log x' -
            2 * (Real.log N / 2) * Real.log (Real.log N / 2) -
            2 * (x' - Real.log N / 2) * (Real.log (Real.log N) + 1) +
            K₁ * (x' - Real.log N / 2)) ≤ g₁ →
      -(N * ((κ / 2 + 2) * Real.log 2 + Real.log (κ + 1) / 2)) ≤ g₂ →
      -(N * (Real.log (2 * κ / ((κ - 2) / 2)) + Real.log (Real.log N))) ≤ p →
      X ≤ N * (1 + Real.log (κ / 2)) + Real.log (1 + κ / 2) + Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
      0 < g₁ + g₂ + p - (|K| + 1) * (X + X') - Real.log N - 1)
    (hwu : ∀ x x', (κ - 2) / 2 + ε ≤ x → |x' - (κ - 2) / 2| ≤ ε / 2 →
      cu + (x - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
        ((κ - 2) / 2 * Real.log x' - x') - ((κ - 2) / 2 * Real.log x - x))
    (hκ : 2 < κ) (hN1 : 1 < N) (hκ'2 : 2 < κ') (hEκ' : E = κ' * N / 2) (hE1 : E ≤ κ * N / 2)
    (hA1 : (κ - 2) / 2 - 1 / N ≤ (κ' - 2) / 2) (hA2 : (κ' - 2) / 2 ≤ (κ - 2) / 2)
    (hK₁ : Real.log (1 + κ') - 2 * Real.log ((κ' - 1) / 2) + 2 * Real.log 2 ≤ K₁s)
    (hB'r : 2 ≤ B') (hB'half : B' ≤ N / 2) (h2N : 2 * N ≤ E)
    (hwin : (κ - 2) / 2 + ε ≤ Real.log N / 2)
    (hx' : |B' * Real.log N / N - (κ - 2) / 2| ≤ ε / 2)
    (hx'lo : (κ - 2) / 2 / 2 ≤ B' * Real.log N / N)
    (hX : X ≤ N * (1 + Real.log (κ / 2)) + Real.log (1 + κ / 2) + Real.log N)
    (hX' : X' ≤ N / Real.log N * (B' * Real.log N / N * (1 + Real.log (1 + κ / 2) +
      Real.log (Real.log N)) - B' * Real.log N / N * Real.log (B' * Real.log N / N)) +
      Real.log (1 + κ / 2) + Real.log N)
    (hX0 : 0 ≤ X) (hX0' : 0 ≤ X')
    (h50 : |F - stirlingLogPosterior N E N - Cv| ≤ K * X)
    (h50' : |F' - stirlingLogPosterior N E B' - Cv| ≤ K * X')
    (hu : Fu - F = D₀ + (-(N - 1) * Real.log (N - 1) - (E - N) * Real.log (E - N)) - R)
    (hu' : Fu' - F' = D₀ + (-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) - R')
    (hR0 : 0 ≤ R) (hR' : R' ≤ Real.log N + 1 + X') : F < F' ∧ Fu < Fu' := by
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos hN1
  have ha0 : 0 < (κ - 2) / 2 := by linarith
  have hG := stirling_sub_le_antiderivative_sub hκ'2 hN0 (by linarith : (0 : ℝ) < B') hB'half le_rfl
  rw [← hEκ', antiderivative_eq_window_form _ _ hN1 (by positivity : (0 : ℝ) < N / 2),
    antiderivative_eq_window_form _ _ hN1 (by linarith : (0 : ℝ) < B'),
    show N / 2 * Real.log N / N = Real.log N / 2 by field_simp] at hG
  have hg₂ := neg_le_stirlingLogPosterior_half_sub hN1 h2N hE1
  have hψ := psi_sub_le (E := E) (κ := κ) (a := (κ - 2) / 2) (t := N) hN1 ha0 (by linarith)
    hB'r (by linarith) (by linarith) hE1 hx'lo
  have hψ0 := (psi_sub_bounds (E := E) hB'r (by linarith : B' ≤ N) (by linarith)).1
  have hZ := htopN ((κ' - 2) / 2)
    (Real.log (1 + κ') - 2 * Real.log ((κ' - 1) / 2) + 2 * Real.log 2)
    (B' * Real.log N / N)
    (stirlingLogPosterior N E B' - stirlingLogPosterior N E (N / 2))
    (stirlingLogPosterior N E (N / 2) - stirlingLogPosterior N E N)
    ((-(B' - 1) * Real.log (B' - 1) - (E - B') * Real.log (E - B')) -
      (-(N - 1) * Real.log (N - 1) - (E - N) * Real.log (E - N))) _ _ hA1 hA2 hK₁ hx'
    (hwu _ _ hwin hx') (by linarith [hG]) hg₂ (by linarith [hψ]) hX hX'
  exact compare_final h50 h50' hX0 hX0' hL0.le hu hu' hR0 hR' (by linarith [hψ0]) le_rfl
    (by linarith [hZ])

/-- The comparisons below the window, above it and at `B = N` (`eventually_compare_below_window`,
`eventually_compare_above_window`, `eventually_compare_at_top`) hold together for large `N`, with
`ln N` beyond the window. -/
private theorem eventually_compare {κ ε K cu : ℝ} (_hκ : 2 < κ) (hε : 0 < ε) (hεκ : ε ≤ (κ - 2) / 2)
    (hcu : 0 < cu) :
    ∀ᶠ N : ℝ in atTop,
      (∀ A K₂ x x' g X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A →
        A ≤ (κ - 2) / 2 → -(2 * Real.log (κ / 2)) ≤ K₂ → 2 * Real.log N / N ≤ x →
        x ≤ (κ - 2) / 2 - ε → |x' - (κ - 2) / 2| ≤ ε / 2 →
        N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
            N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
              2 * (x' - x) * (Real.log (Real.log N) + 1) + K₂ * (x' - x)) ≤ g →
        X ≤ N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
          x * Real.log x) + Real.log (1 + κ / 2) + Real.log N →
        X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
          x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
        0 < g - (|K| + 1) * (X + X') - Real.log N - 1) ∧
      (∀ A K₁ x x' g p X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A → A ≤ (κ - 2) / 2 →
        K₁ ≤ max 0 (Real.log (1 + κ) - 2 * Real.log (κ / 4) + 2 * Real.log 2) →
        (κ - 2) / 2 + ε ≤ x → x ≤ Real.log N / 2 → |x' - (κ - 2) / 2| ≤ ε / 2 →
        cu + (x - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
          ((κ - 2) / 2 * Real.log x' - x') - ((κ - 2) / 2 * Real.log x - x) →
        N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
            N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
              2 * (x' - x) * (Real.log (Real.log N) + 1) + K₁ * (x' - x)) ≤ g →
        -(N / Real.log N * x * (Real.log (2 * κ / ((κ - 2) / 2)) + Real.log (Real.log N))) ≤ p →
        X ≤ N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
          x * Real.log x) + Real.log (1 + κ / 2) + Real.log N →
        X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
          x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
        0 < g + p - (|K| + 1) * (X + X') - Real.log N - 1) ∧
      (∀ A K₁ x' g₁ g₂ p X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A → A ≤ (κ - 2) / 2 →
        K₁ ≤ max 0 (Real.log (1 + κ) - 2 * Real.log (κ / 4) + 2 * Real.log 2) →
        |x' - (κ - 2) / 2| ≤ ε / 2 →
        cu + (Real.log N / 2 - ((κ - 2) / 2 + ε)) * (ε / ((κ - 2) / 2 + ε)) ≤
          ((κ - 2) / 2 * Real.log x' - x') -
            ((κ - 2) / 2 * Real.log (Real.log N / 2) - Real.log N / 2) →
        N * ((A * Real.log x' - x') - (A * Real.log (Real.log N / 2) - Real.log N / 2)) +
            N / Real.log N * (2 * x' * Real.log x' -
              2 * (Real.log N / 2) * Real.log (Real.log N / 2) -
              2 * (x' - Real.log N / 2) * (Real.log (Real.log N) + 1) +
              K₁ * (x' - Real.log N / 2)) ≤ g₁ →
        -(N * ((κ / 2 + 2) * Real.log 2 + Real.log (κ + 1) / 2)) ≤ g₂ →
        -(N * (Real.log (2 * κ / ((κ - 2) / 2)) + Real.log (Real.log N))) ≤ p →
        X ≤ N * (1 + Real.log (κ / 2)) + Real.log (1 + κ / 2) + Real.log N →
        X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
          x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
        0 < g₁ + g₂ + p - (|K| + 1) * (X + X') - Real.log N - 1) ∧
      4 / (κ - 2) + 2 ≤ N ∧ 2 * ((κ - 2) / 2 + ε) + 3 * ((κ - 2) / 2) + 1 ≤ Real.log N := by
  have ha0 : 0 < (κ - 2) / 2 := by linarith [_hκ]
  have hℓ : 0 ≤ Real.log (1 + κ / 2) := Real.log_nonneg (by linarith)
  have hK₂s : 0 ≤ 2 * Real.log (κ / 2) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ κ / 2 by linarith); linarith
  have hK₁s0 : (0 : ℝ) ≤ max 0 (Real.log (1 + κ) - 2 * Real.log (κ / 4) + 2 * Real.log 2) :=
    le_max_left _ _
  have hlow : ∀ᶠ N : ℝ in atTop, ∀ A K₂ x x' g X X' : ℝ, (κ - 2) / 2 - 1 / N ≤ A →
      A ≤ (κ - 2) / 2 → -(2 * Real.log (κ / 2)) ≤ K₂ → 2 * Real.log N / N ≤ x →
      x ≤ (κ - 2) / 2 - ε → |x' - (κ - 2) / 2| ≤ ε / 2 →
      N * ((A * Real.log x' - x') - (A * Real.log x - x)) +
          N / Real.log N * (2 * x' * Real.log x' - 2 * x * Real.log x -
            2 * (x' - x) * (Real.log (Real.log N) + 1) + K₂ * (x' - x)) ≤ g →
      X ≤ N / Real.log N * (x * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x * Real.log x) + Real.log (1 + κ / 2) + Real.log N →
      X' ≤ N / Real.log N * (x' * (1 + Real.log (1 + κ / 2) + Real.log (Real.log N)) -
        x' * Real.log x') + Real.log (1 + κ / 2) + Real.log N →
      0 < g - (|K| + 1) * (X + X') - Real.log N - 1 := by
    by_cases h : ε < (κ - 2) / 2
    · obtain ⟨cl, hcl, hwl⟩ := exists_gap_below_window ha0 hε h
      filter_upwards [eventually_compare_below_window (K := K) ha0 hε hεκ hcl hK₂s hℓ,
          eventually_gt_atTop 1]
        with N hN hN1 A K₂ x x' g X X' h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hx0 : 0 < x := lt_of_lt_of_le (by have := Real.log_pos hN1; positivity) h4
      exact hN A K₂ x x' g X X' h1 h2 h3 h4 h5 h6 (hwl x x' hx0 h5 h6) h7 h8 h9
    · filter_upwards [eventually_gt_atTop 1] with N hN1 A K₂ x x' g X X' _ _ _ h4 h5
      have hx0 : 0 < x := lt_of_lt_of_le (by have := Real.log_pos hN1; positivity) h4
      exact absurd (by linarith) h
  exact hlow.and ((eventually_compare_above_window (K := K)
      (M := Real.log (2 * κ / ((κ - 2) / 2))) ha0 hε hεκ hcu hK₁s0 hℓ).and
    ((eventually_compare_at_top (K := K) (ℓ₂ := Real.log (κ / 2))
      (M := Real.log (2 * κ / ((κ - 2) / 2)))
      (Q₄ := (κ / 2 + 2) * Real.log 2 + Real.log (κ + 1) / 2) ha0 hε hεκ hcu hK₁s0 hℓ).and
    ((eventually_ge_atTop (4 / (κ - 2) + 2)).and
      (Real.tendsto_log_atTop.eventually_ge_atTop
        (2 * ((κ - 2) / 2 + ε) + 3 * ((κ - 2) / 2) + 1)))))

/-- The sizes for `E = ⌊κN/2⌋` and `N ≥ 4/(κ - 2) + 2`: with `κ' = 2E/N`, `(κ + 2)/2 ≤ κ' ≤ κ`,
`A = (κ' - 2)/2` within `1/N` of `a = (κ - 2)/2`, and the bounds on the constants `K₁(κ')`,
`K₂(κ')` of `stirlingDeriv_le` and `le_stirlingDeriv`. -/
private theorem kappa_facts {κ N E : ℝ} (hκ : 2 < κ) (hNbig : 4 / (κ - 2) + 2 ≤ N)
    (hE1 : E ≤ κ * N / 2) (hE2 : κ * N / 2 < E + 1) :
    1 < N ∧ 2 < 2 * E / N ∧ E = 2 * E / N * N / 2 ∧
      (κ - 2) / 2 - 1 / N ≤ (2 * E / N - 2) / 2 ∧ (2 * E / N - 2) / 2 ≤ (κ - 2) / 2 ∧
      -(2 * Real.log (κ / 2)) ≤ Real.log (1 / 2 + 2 * E / N) - 2 * Real.log (2 * E / N / 2) ∧
      Real.log (1 + 2 * E / N) - 2 * Real.log ((2 * E / N - 1) / 2) + 2 * Real.log 2 ≤
        max 0 (Real.log (1 + κ) - 2 * Real.log (κ / 4) + 2 * Real.log 2) := by
  have h4κ : 0 < 4 / (κ - 2) := div_pos (by norm_num) (by linarith)
  have hN1 : (1 : ℝ) < N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hκN : 4 ≤ (κ - 2) * N := by
    have h1 := mul_le_mul_of_nonneg_left hNbig (by linarith : (0 : ℝ) ≤ κ - 2)
    have h2 : (κ - 2) * (4 / (κ - 2) + 2) = 4 + 2 * (κ - 2) := by field_simp
    nlinarith
  have hκ'κ : 2 * E / N ≤ κ := by rw [div_le_iff₀ hN0]; linarith
  have hκ'lo : (κ + 2) / 2 ≤ 2 * E / N := by rw [le_div_iff₀ hN0]; nlinarith
  refine ⟨hN1, by linarith, by field_simp, ?_, by linarith, ?_, ?_⟩
  · have key : (κ * N / 2 - 1) / N ≤ E / N := div_le_div_of_nonneg_right (by linarith) hN0.le
    have e1 : (κ - 2) / 2 - 1 / N = (κ * N / 2 - 1) / N - 1 := by field_simp; ring
    have e2 : (2 * E / N - 2) / 2 = E / N - 1 := by ring
    linarith
  · have h1 : 0 ≤ Real.log (1 / 2 + 2 * E / N) := Real.log_nonneg (by linarith)
    have h2 : Real.log (2 * E / N / 2) ≤ Real.log (κ / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have h1 : Real.log (1 + 2 * E / N) ≤ Real.log (1 + κ) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (κ / 4) ≤ Real.log ((2 * E / N - 1) / 2) :=
      Real.log_le_log (by linarith) (by linarith)
    linarith

/-- The data of one admissible number of groups `B`: Eq. (50) at `B` with its error `X`, the bound
on `X` of `eq50_error_le` (and at `B = N`), the uniform model against the non-uniform one
(`ringLogPosteriorUnif_sub_ringLogPosterior`) with its remainder `R`, and the sizes of `B`. -/
private theorem group_data {C : ℕ → ℕ → ℝ} {K κ : ℝ}
    (hCK : ∀ n m B : ℕ, 1 ≤ n → 1 ≤ m → 2 ≤ B →
      |ringLogPosterior n m B - stirlingLogPosterior (n * B) (B * (m + 1)) B -
          C (n * B) (B * (m + 1))| ≤
        K * (B * (1 + Real.log (n + m)) + Real.log (n * B + B * (m + 1))))
    {N E B : ℕ} (hN1 : (1 : ℝ) < N) (hκ : 0 < κ) (hE1 : (E : ℝ) ≤ κ * N / 2)
    (hB : RingAdmissible N E B) :
    ∃ X R : ℝ,
      |ringLogPosterior (N / B) (E / B - 1) B - stirlingLogPosterior N E B - C N E| ≤ K * X ∧
      0 ≤ X ∧
      X ≤ N / Real.log N * ((B : ℝ) * Real.log N / N * (1 + Real.log (1 + κ / 2) +
        Real.log (Real.log N)) - (B : ℝ) * Real.log N / N * Real.log ((B : ℝ) * Real.log N / N)) +
        Real.log (1 + κ / 2) + Real.log N ∧
      ((B : ℝ) = N → X ≤ N * (1 + Real.log (κ / 2)) + Real.log (1 + κ / 2) + Real.log N) ∧
      ringLogPosteriorUnif (N / B) (E / B - 1) B - ringLogPosterior (N / B) (E / B - 1) B =
        (Real.log ((E - 1).factorial : ℝ) + ((E : ℝ) - 1)) +
          (-((B : ℝ) - 1) * Real.log ((B : ℝ) - 1) - (E - B) * Real.log (E - B)) - R ∧
      0 ≤ R ∧ R ≤ Real.log N + 1 + X ∧
      (2 : ℝ) ≤ B ∧ 2 * (B : ℝ) ≤ E ∧ (B : ℝ) ≤ N := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hNnat : 0 < N := by exact_mod_cast hN0
  obtain ⟨hn1, hm1, hnB, hmB⟩ := ringAdmissible_data hNnat hB
  obtain ⟨hB2, hBN, hBE, hBE2⟩ := hB
  have hBr : (2 : ℝ) ≤ B := by exact_mod_cast hB2
  have hBE2r : 2 * (B : ℝ) ≤ E := by exact_mod_cast hBE2
  have hBNr : (B : ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hNnat hBN
  have e1 : ((N / B : ℕ) : ℝ) * B = N := by exact_mod_cast hnB
  have e2 : (B : ℝ) * ((E / B - 1 : ℕ) + 1) = E := by exact_mod_cast hmB
  have hn1r : (1 : ℝ) ≤ ((N / B : ℕ) : ℝ) := by exact_mod_cast hn1
  have hm1r : (1 : ℝ) ≤ ((E / B - 1 : ℕ) : ℝ) := by exact_mod_cast hm1
  have h50 := hCK (N / B) (E / B - 1) B hn1 hm1 hB2
  rw [e1, e2, hnB, hmB] at h50
  have hu := ringLogPosteriorUnif_sub_ringLogPosterior (N / B) (E / B - 1) B hm1 hB2
  rw [e2, hmB] at hu
  set X := (B : ℝ) * (1 + Real.log (((N / B : ℕ) : ℝ) + ((E / B - 1 : ℕ) : ℝ))) +
    Real.log ((N : ℝ) + E) with hXdef
  have hNE : 0 ≤ Real.log ((N : ℝ) + E) := Real.log_nonneg (by linarith)
  have hlnm : 0 ≤ Real.log (((N / B : ℕ) : ℝ) + ((E / B - 1 : ℕ) : ℝ)) :=
    Real.log_nonneg (by linarith)
  refine ⟨X, stirlingRem (B - 1) + B * stirlingRem (E / B - 1), h50, by positivity, ?_, ?_,
    by rw [hu]; ring, ?_, ?_, hBr, hBE2r, hBNr⟩
  · exact eq50_error_le (N := N) (E := E) (B := B) (κ := κ) (n := ((N / B : ℕ) : ℝ))
      (m := ((E / B - 1 : ℕ) : ℝ)) (x := (B : ℝ) * Real.log N / N) hN1 (by linarith)
      (by positivity) hκ hE1 (by linarith)
      (by rw [le_div_iff₀ (by linarith)]; nlinarith) rfl
  · intro hBN'
    have hnm : ((N / B : ℕ) : ℝ) + ((E / B - 1 : ℕ) : ℝ) = E / N := by
      rw [eq_div_iff hN0.ne', ← hBN']; linarith
    rw [hXdef, hnm, hBN']
    have h1 : Real.log (E / N) ≤ Real.log (κ / 2) :=
      Real.log_le_log (div_pos (by linarith) hN0) (by rw [div_le_iff₀ hN0]; linarith)
    have h2 : Real.log ((N : ℝ) + E) ≤ Real.log (1 + κ / 2) + Real.log N := by
      rw [← Real.log_mul (by linarith) hN0.ne']
      exact Real.log_le_log (by linarith) (by nlinarith)
    have := mul_le_mul_of_nonneg_left h1 hN0.le
    linarith
  · exact add_nonneg (stirlingRem_bounds _).1 (mul_nonneg (by linarith) (stirlingRem_bounds _).1)
  · have r1 := (stirlingRem_bounds (B - 1)).2
    have r2 := (stirlingRem_bounds (E / B - 1)).2
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at r1
    have r3 : Real.log B ≤ Real.log N := Real.log_le_log (by linarith) hBNr
    have r4 : Real.log (((E / B - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (((N / B : ℕ) : ℝ) + ((E / B - 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have r5 : (B : ℝ) * stirlingRem (E / B - 1) ≤
        B * (1 + Real.log (((N / B : ℕ) : ℝ) + ((E / B - 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- **The exact posterior has its maximum at `B* ≈ (⟨k⟩ - 2)/2 ⋅ N/ln N`**
(`zhang2020:eq52`, `zhang2020:uniform-same`, Section IV A): for `E = ⌊⟨k⟩N/2⌋`, `⟨k⟩ > 2`, and `N`
large, every number of groups `B` of the construction with `B ln N / N` at least `ε` from
`(⟨k⟩ - 2)/2` has a smaller `ln P(A, b)` than every `B'` within `ε/2` of it, under the non-uniform
and under the uniform model, for every `0 < ε ≤ (⟨k⟩ - 2)/2`: the maximizer has
`B ln N / N → (⟨k⟩ - 2)/2`. (For `ε ≥ ⟨k⟩ - 2` the window around `(⟨k⟩ - 2)/2` reaches `B' = 2`, where
`ln P(A, b)` is smaller by about `(⟨k⟩ - 2)/2 ⋅ N ln N`.)

Departure from the paper: the paper takes the number of groups that maximizes `ln P(A, b)` to be the
root of the derivative of its Stirling form `G` (Eqs. (50) to (52)), which needs an argument since the
error of Eq. (50) is not small. The proof bounds that error at both numbers of groups by the
corrected Eq. (50), and compares `G` with antiderivatives of bounds on `G'`, below the window, above
it, and at `B = N`. -/
theorem exact_maximizer (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) (hεκ : ε ≤ (κ - 2) / 2) :
    ∃ N₀ : ℕ, ∀ N E B B' : ℕ, N₀ ≤ N → E = ⌊κ * N / 2⌋₊ → RingAdmissible N E B →
      RingAdmissible N E B' →
      |(B' : ℝ) * Real.log N / N - (κ - 2) / 2| ≤ ε / 2 →
      ε ≤ |(B : ℝ) * Real.log N / N - (κ - 2) / 2| →
      ringLogPosterior (N / B) (E / B - 1) B < ringLogPosterior (N / B') (E / B' - 1) B' ∧
        ringLogPosteriorUnif (N / B) (E / B - 1) B < ringLogPosteriorUnif (N / B') (E / B' - 1) B' := by
  obtain ⟨C, K, hCK⟩ := eq50
  have ha0 : 0 < (κ - 2) / 2 := by linarith
  obtain ⟨cu, hcu, hwu⟩ := exists_gap_above_window ha0 hε hεκ
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 (eventually_compare (K := K) hκ hε hεκ hcu)
  refine ⟨⌈R⌉₊, fun N E B B' hN hE hB hB' hx' hx => ?_⟩
  have hNR : R ≤ (N : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast hN)
  obtain ⟨hlowN, hupN, htopN, hNbig, hLbig⟩ := hR N hNR
  have hE1 : (E : ℝ) ≤ κ * N / 2 := by
    rw [hE]; exact Nat.floor_le (by positivity)
  have hE2 : κ * N / 2 < E + 1 := by rw [hE]; exact Nat.lt_floor_add_one _
  obtain ⟨hN1, hκ'2, hEκ', hA1, hA2, hK₂, hK₁⟩ := kappa_facts hκ hNbig hE1 hE2
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 < Real.log N := Real.log_pos hN1
  obtain ⟨X, Rm, h50, hX0, hX, hXN, hu, hR0, -, hBr, hBE2r, -⟩ :=
    group_data hCK hN1 (by linarith) hE1 hB
  obtain ⟨X', Rm', h50', hX0', hX', -, hu', -, hR', hB'r, hB'E2r, hB'Nr⟩ :=
    group_data hCK hN1 (by linarith) hE1 hB'
  have hx'b := abs_le.1 hx'
  have hx'lo : (κ - 2) / 2 / 2 ≤ (B' : ℝ) * Real.log N / N := by linarith [hx'b.1]
  have hx'L : (B' : ℝ) * Real.log N / N ≤ Real.log N / 2 := by linarith [hx'b.2]
  have hB'half : (B' : ℝ) ≤ N / 2 := by
    rw [div_le_iff₀ hN0] at hx'L
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hL0
    linarith
  rw [le_abs'] at hx
  rcases hx with hlo | hhi
  · -- below the window: `B < B'`
    have hBB' : (B : ℝ) < B' := by
      have h1 : (B : ℝ) * Real.log N / N < B' * Real.log N / N := by linarith [hx'b.1]
      have h2 := (div_lt_div_iff_of_pos_right hN0).1 h1
      exact lt_of_mul_lt_mul_right h2 hL0.le
    exact compare_below_window hlowN hN1 hκ'2 hEκ' hA1 hA2 hK₂ hBr hBB' hB'half hB'E2r
        (by linarith) hx'
      hX hX' hX0 hX0' h50 h50' hu hu' hR0 hR'
  · -- above the window: `B' < B`
    have hxhi : (κ - 2) / 2 + ε ≤ (B : ℝ) * Real.log N / N := by linarith
    have hB'B : (B' : ℝ) < B := by
      have h1 : (B' : ℝ) * Real.log N / N < B * Real.log N / N := by linarith [hx'b.2]
      have h2 := (div_lt_div_iff_of_pos_right hN0).1 h1
      exact lt_of_mul_lt_mul_right h2 hL0.le
    by_cases h2B : 2 * B ≤ N
    · -- `B ≤ N/2`
      have hBhalf : (B : ℝ) ≤ N / 2 := by
        have : (2 : ℝ) * B ≤ N := by exact_mod_cast h2B
        linarith
      exact compare_above_window hupN hwu hκ hN1 hκ'2 hEκ' hE1 hA1 hA2 hK₁ hB'r hB'B hBhalf hBE2r
          hxhi hx'
        hx'lo hX hX' hX0 hX0' h50 h50' hu hu' hR0 hR'
    · -- `B = N`
      have hBeq : B = N := by
        have hNnat : 0 < N := by exact_mod_cast hN0
        obtain ⟨-, hBN, -, -⟩ := hB
        obtain ⟨k, hk⟩ := hBN
        rcases k with _ | _ | k
        · simp at hk; omega
        · simpa using hk.symm
        · exfalso; apply h2B
          rw [hk]
          nlinarith
      have hBN' : (B : ℝ) = N := by exact_mod_cast hBeq
      have h2N : 2 * (N : ℝ) ≤ E := by rw [← hBN']; exact hBE2r
      have hXN' := hXN hBN'
      rw [hBN'] at h50 hu
      exact compare_at_top htopN hwu hκ hN1 hκ'2 hEκ' hE1 hA1 hA2 hK₁ hB'r hB'half h2N
        (by linarith) hx' hx'lo hXN' hX' hX0 hX0' h50 h50' hu hu' hR0 hR'

end Zhang2020
