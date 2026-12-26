module

public import NetSciSbm.ForMathlib.Algebra.OrderedPairs
public import Mathlib.Tactic.LinearCombination

/-! # The pairs `i < j` of `Fin n`

A symmetric function on the pairs of `Fin n` sums to its diagonal plus twice its sum over the pairs
`i < j` (`Fin.sum_pairs_symm`, from `Fintype.sum_sum_eq_sum_lt_add`), and
`∑_{r<s} c_r c_s = ((∑ c)² - ∑ c²)/2` (`Fin.sum_pairs_lt_mul`). For a map `b : Fin N → Fin B`,
`∑_r (∑_{b i = r} x_i)² = ∑_{i, j} [b i = b j] x_i x_j`. The number of the pairs `i < j`, and the
products over them as a subtype, are in NetworkScience (`Fintype.card_subtype_fst_lt_snd`,
`Fintype.prod_lt_eq_prod_subtype`). -/

@[expose] public section

open Finset

/-- A symmetric function on the pairs of `Fin n` sums to its diagonal plus twice its sum over the
pairs `i < j`. -/
theorem Fin.sum_pairs_symm {R : Type*} [CommSemiring R] {n : ℕ} (M : Fin n → Fin n → R)
    (hM : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, M i j = ∑ i, M i i + 2 * ∑ i, ∑ j with i < j, M i j := by
  rw [Fintype.sum_sum_eq_sum_lt_add, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← hM i j, two_mul]

/-- `∑_{r<s} c_r c_s = ((∑_r c_r)² - ∑_r c_r²)/2`. -/
theorem Fin.sum_pairs_lt_mul {n : ℕ} (c : Fin n → ℝ) :
    ∑ r, ∑ s with r < s, c r * c s = ((∑ r, c r) ^ 2 - ∑ r, c r ^ 2) / 2 := by
  have h := Fin.sum_pairs_symm (fun r s => c r * c s) (fun r s => mul_comm _ _)
  simp only [← Finset.sum_mul_sum, ← sq] at h
  rw [h]
  ring

/-- A constant summed over the pairs `r < s` of `Fin B` is `B (B - 1) / 2` times the constant. -/
theorem Fin.sum_pairs_lt_const {B : ℕ} (x : ℝ) :
    ∑ r : Fin B, ∑ s with r < s, x = B * (B - 1) / 2 * x := by
  have h := Fintype.sum_sum_eq_sum_lt_add (fun (_ _ : Fin B) => x)
  have h1 : ∑ _r : Fin B, ∑ _s : Fin B, x = B * B * x := by simp; ring
  have h2 : ∑ _r : Fin B, x = B * x := by simp
  have h3 : ∑ r : Fin B, ∑ s with r < s, (x + x) = 2 * ∑ r : Fin B, ∑ s with r < s, x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [h1, h3, h2] at h
  linear_combination (-1 / 2 : ℝ) * h

/-- `∑_r (∑_{b i = r} x_i)² = ∑_{i, j} [b i = b j] x_i x_j`. -/
theorem Fin.sum_sq_sum_fiberwise {N B : ℕ} (b : Fin N → Fin B) (x : Fin N → ℝ) :
    ∑ r, (∑ i with b i = r, x i) ^ 2 = ∑ i, ∑ j, if b i = b j then x i * x j else 0 := by
  rw [← Fintype.sum_sum_sum_ite_and_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : b i = r <;> by_cases hj : b j = r <;> simp [hi, hj]
