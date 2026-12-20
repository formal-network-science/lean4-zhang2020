module

public import NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.LinearCombination

/-! # The pairs `i < j` of `Fin n`

A product over all pairs of `Fin n` is the product over the pairs `i < j` of `f i j * f j i` times
the diagonal (`Fin.prod_pairs_split_lt`, from `Fin.prod_pairs_split`); a symmetric function sums
to its diagonal plus twice its sum over the pairs `i < j` (`Fin.sum_pairs_symm`), and
`∑_{r<s} c_r c_s = ((∑ c)² - ∑ c²)/2` (`Fin.sum_pairs_lt_mul`). The pairs `r < s` of `Fin B` are
`C(B, 2)`, and index the products over them as a subtype. For a map `b : Fin N → Fin B`, the pairs
of indices with `b i = b j` are the pairs in a common fiber, and
`∑_r (∑_{b i = r} x_i)² = ∑_{i, j} [b i = b j] x_i x_j`. -/

@[expose] public section

open Finset

/-- A product over all pairs of `Fin n` is the product over the pairs `i < j` of `f i j * f j i`,
times the product over the diagonal. -/
@[to_additive /-- A sum over all pairs of `Fin n` is the sum over the pairs `i < j` of
`f i j + f j i`, plus the sum over the diagonal. -/]
theorem Fin.prod_pairs_split_lt {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    ∏ i, ∏ j, f i j = (∏ i, ∏ j with i < j, (f i j * f j i)) * ∏ i, f i i := by
  rw [Fin.prod_pairs_split]
  congr 1
  simp_rw [Finset.prod_mul_distrib]

/-- A symmetric function on the pairs of `Fin n` sums to its diagonal plus twice its sum over the
pairs `i < j`. -/
theorem Fin.sum_pairs_symm {R : Type*} [CommSemiring R] {n : ℕ} (M : Fin n → Fin n → R)
    (hM : ∀ i j, M i j = M j i) :
    ∑ i, ∑ j, M i j = ∑ i, M i i + 2 * ∑ i, ∑ j with i < j, M i j := by
  rw [Fin.sum_pairs_split_lt, add_comm, mul_sum]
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
  have h := Fin.sum_pairs_split_lt (fun (_ _ : Fin B) => x)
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

/-- The pairs `r < s` of `Fin B` are `C(B, 2)`. -/
theorem Fin.sum_card_filter_lt (B : ℕ) : ∑ r : Fin B, #{s | r < s} = B.choose 2 := by
  simp_rw [filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => B - 1 - i), sum_range_reflect (fun i => i) B,
    sum_range_id, Nat.choose_two_right]

/-- A product over the pairs `r < s` of `Fin B` is a product over the subtype of these pairs. -/
@[to_additive /-- A sum over the pairs `r < s` of `Fin B` is a sum over the subtype of these
pairs. -/]
theorem Fin.prod_pairs_lt_eq_prod_subtype {B : ℕ} {M : Type*} [CommMonoid M]
    (g : Fin B → Fin B → M) :
    ∏ r, ∏ s with r < s, g r s = ∏ p : {p : Fin B × Fin B // p.1 < p.2}, g p.1.1 p.1.2 := by
  rw [← prod_subtype (univ.filter fun p : Fin B × Fin B => p.1 < p.2) (by simp)
    (fun p => g p.1 p.2), prod_filter, ← univ_product_univ, prod_product]
  exact prod_congr rfl fun r _ => by rw [prod_filter]

/-- The subtype of the pairs `r < s` of `Fin B` has `C(B, 2)` elements. -/
theorem Fin.card_pairs_lt (B : ℕ) : Fintype.card {p : Fin B × Fin B // p.1 < p.2} = B.choose 2 := by
  rw [← Fin.sum_card_filter_lt, Fintype.card_eq_sum_ones,
      ← Fin.sum_pairs_lt_eq_sum_subtype (fun _ _ => 1)]
  simp

/-- The pairs of indices with `b i = b j`, grouped by the common value of `b`. -/
theorem Fin.sum_pairs_same_group {N B : ℕ} {M : Type*} [AddCommMonoid M] (b : Fin N → Fin B)
    (f : Fin N → Fin N → M) :
    ∑ r, ∑ i, ∑ j, (if b i = r ∧ b j = r then f i j else 0) =
      ∑ i, ∑ j, if b i = b j then f i j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b i = b j
  · rw [Finset.sum_eq_single (b i)]
    · simp [h]
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ¬ (b i = r ∧ b j = r) := fun hr => h (hr.1.trans hr.2.symm)
    simp [this]

/-- `∑_r (∑_{b i = r} x_i)² = ∑_{i, j} [b i = b j] x_i x_j`. -/
theorem Fin.sum_sq_sum_fiberwise {N B : ℕ} (b : Fin N → Fin B) (x : Fin N → ℝ) :
    ∑ r, (∑ i with b i = r, x i) ^ 2 = ∑ i, ∑ j, if b i = b j then x i * x j else 0 := by
  rw [← Fin.sum_pairs_same_group]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : b i = r <;> by_cases hj : b j = r <;> simp [hi, hj]
