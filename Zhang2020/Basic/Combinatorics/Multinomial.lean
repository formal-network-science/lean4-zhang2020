module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Field

/-! # Tuples of natural numbers with a given sum

The tuples `x` supported on a finite set `s` with sum `n` number `C(#s + n - 1, n)` (stars and
bars, `Finset.card_piAntidiag_nat`), and the multinomial theorem with unit weights normalizes the
uniform multinomial law: `∑_{∑ x = n} n! / (|s|^n ∏_i x_i!) = 1`
(`Finset.sum_piAntidiag_factorial_div_eq_one`). A tuple of even numbers sums to twice the sum of
its halves, and over a set of at most one element the product of the factorials is the factorial of
the sum. -/

@[expose] public section

open Finset

/-- **Stars and bars**: the tuples `x` supported on `s` with `∑_{i ∈ s} x i = n` number
`C(#s + n - 1, n)`. -/
theorem Finset.card_piAntidiag_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (n : ℕ) :
    #(piAntidiag s n) = (#s + n - 1).choose n := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := s) n
  rw [finsuppAntidiag, card_map, card_attach] at h
  exact h

/-- For `d` with even entries, `∑_r d_r = 2 ∑_r d_r / 2`. -/
theorem Finset.sum_eq_two_mul_sum_div_two_of_even {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ r, Even (d r)) :
    ∑ r, d r = 2 * ∑ r, d r / 2 := by
  rw [mul_sum]
  exact sum_congr rfl fun r _ => (Nat.two_mul_div_two_of_even (hd r)).symm

/-- The multinomial theorem with unit weights: `∑_d n! / (c^n ∏_i d_i!) = 1`, over the `d` with sum
`n` on a set of `c` elements, when `c^n ≠ 0`. -/
theorem Finset.sum_piAntidiag_factorial_div_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (n : ℕ)
    (h : (#s : ℝ) ^ n ≠ 0) :
    ∑ d ∈ piAntidiag s n, (n.factorial : ℝ) / ((#s : ℝ) ^ n * ∏ i ∈ s, ((d i).factorial : ℝ)) =
      1 := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag s (fun _ => (1 : ℝ)) n
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_pow, Finset.prod_const_one] at hpow
  calc ∑ d ∈ piAntidiag s n, (n.factorial : ℝ) / ((#s : ℝ) ^ n * ∏ i ∈ s, ((d i).factorial : ℝ))
      = ∑ d ∈ piAntidiag s n, (Nat.multinomial s d : ℝ) / (#s : ℝ) ^ n := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [mem_piAntidiag] at hd
        have hspec := Nat.multinomial_spec s d
        rw [hd.1] at hspec
        have hp : (∏ i ∈ s, ((d i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => by positivity
        rw [← hspec]
        push_cast
        field_simp
    _ = (#s : ℝ) ^ n / (#s : ℝ) ^ n := by rw [← Finset.sum_div, ← hpow]
    _ = 1 := div_self h

/-- **The multinomial theorem** for `∑ 1`: `∑_{∑ x = n} n! / (|ι|^n ∏ x_i!) = 1`. -/
theorem Fintype.sum_piAntidiag_factorial_div_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (hc : (Fintype.card ι : ℝ) ^ n ≠ 0) :
    ∑ x ∈ piAntidiag (univ : Finset ι) n,
      (n.factorial : ℝ) / ((Fintype.card ι : ℝ) ^ n * ∏ i, ((x i).factorial : ℝ)) = 1 :=
  Finset.sum_piAntidiag_factorial_div_eq_one univ n hc

/-- Over a set of at most one element, the product of the factorials is the factorial of the sum. -/
theorem Finset.prod_factorial_of_card_le_one {ι : Type*} {s : Finset ι} (hs : #s ≤ 1) (k : ι → ℕ) :
    ∏ i ∈ s, ((k i).factorial : ℝ) = ((∑ i ∈ s, k i).factorial : ℝ) := by
  rcases s.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  · have : s = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => card_le_one.1 hs x hx a ha⟩
    simp [this]
