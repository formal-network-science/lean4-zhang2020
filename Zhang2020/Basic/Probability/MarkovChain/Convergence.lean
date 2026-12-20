module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Convergence of finite Markov chains

The transition matrix of a Markov chain on a finite set is a row-stochastic matrix `P`. If `P` is
irreducible and aperiodic, the rows of `P ^ n` converge to the stationary distribution: the law of
the chain after `n` steps, from any start, tends to it (the convergence theorem for finite Markov
chains; Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed., 1968,
Section XV.7). -/

@[expose] public section

open Filter Topology

namespace Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A nonnegative square matrix is aperiodic when, at every index, the lengths of the closed paths
of positive entries have greatest common divisor `1`: every `d` that divides each `k > 0` with
`(P ^ k) i i > 0` is `1`. -/
def IsAperiodic (P : Matrix S S ℝ) : Prop :=
  ∀ i, ∀ d : ℕ, (∀ k, 0 < k → 0 < (P ^ k) i i → d ∣ k) → d = 1

/-- For a nonnegative matrix, `(P ^ a) i l (P ^ b) l j ≤ (P ^ (a + b)) i j`: the paths through `l`
are among the paths from `i` to `j`. -/
private lemma pow_apply_mul_pow_apply_le {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (a b : ℕ)
    (i l j : S) : (P ^ a) i l * (P ^ b) l j ≤ (P ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun z => (P ^ a) i z * (P ^ b) z j)
    (fun z _ => mul_nonneg (pow_apply_nonneg hP a i z) (pow_apply_nonneg hP b z j))
    (Finset.mem_univ l)

/-- For a nonnegative aperiodic matrix, `(P ^ m) i i > 0` for every large `m`: the return times to
`i` form an additive semigroup whose greatest common divisor is `1`, and such a semigroup contains
every large number (Schur's theorem, `Nat.exists_mem_closure_of_ge`). -/
private lemma exists_forall_ge_pow_apply_self_pos {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hap : P.IsAperiodic) (i : S) : ∃ n, ∀ m ≥ n, 0 < (P ^ m) i i := by
  let s : Set ℕ := {k | 0 < k ∧ 0 < (P ^ k) i i}
  have hgcd : Nat.setGcd s = 1 := hap i _ fun k hk hpos => Nat.setGcd_dvd_of_mem ⟨hk, hpos⟩
  obtain ⟨n, hn⟩ := Nat.exists_mem_closure_of_ge s
  refine ⟨n, fun m hm => ?_⟩
  exact AddSubmonoid.closure_induction (s := s) (motive := fun m _ => 0 < (P ^ m) i i)
    (fun k (hk : k ∈ s) => hk.2)
    (by simp) (fun a b _ _ ha hb => (mul_pos ha hb).trans_le (pow_apply_mul_pow_apply_le hP a b i i i))
    (hn m hm (hgcd ▸ one_dvd m))

/-- A nonnegative irreducible aperiodic matrix is primitive: some power has all its entries
positive. From `i`, wait at `i` for any large number of steps, then follow a path to `j`. -/
private lemma exists_pow_apply_pos {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (hirr : P.IsIrreducible) (hap : P.IsAperiodic) : ∃ K, ∀ i j, 0 < (P ^ K) i j := by
  choose n hn using exists_forall_ge_pow_apply_self_pos hP hap
  choose k _ hk using (isIrreducible_iff_exists_pow_pos hP).1 hirr
  refine ⟨Finset.univ.sup n + Finset.univ.sup (fun p : S × S => k p.1 p.2), fun i j => ?_⟩
  have h1 : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  have h2 : k i j ≤ Finset.univ.sup (fun p : S × S => k p.1 p.2) :=
    Finset.le_sup (f := fun p : S × S => k p.1 p.2) (Finset.mem_univ (i, j))
  obtain ⟨c, hc⟩ : ∃ c, Finset.univ.sup n + Finset.univ.sup (fun p : S × S => k p.1 p.2) =
      c + k i j := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  rw [hc]
  exact (mul_pos (hn i c (by omega)) (hk i j)).trans_le (pow_apply_mul_pow_apply_le hP c _ i i j)

section Averages

omit [DecidableEq S]

variable [Nonempty S] {w : S → ℝ}

/-- An average of `v` is at least its minimum. -/
private lemma inf'_le_sum_mul (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (v : S → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v ≤ ∑ z, w z * v z :=
  calc Finset.univ.inf' Finset.univ_nonempty v
      = ∑ z, w z * Finset.univ.inf' Finset.univ_nonempty v := by
        rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ z, w z * v z := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ z)) (hw0 z)

/-- An average of `v` is at most its maximum. -/
private lemma sum_mul_le_sup' (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (v : S → ℝ) :
    ∑ z, w z * v z ≤ Finset.univ.sup' Finset.univ_nonempty v :=
  calc ∑ z, w z * v z ≤ ∑ z, w z * Finset.univ.sup' Finset.univ_nonempty v :=
        Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ z)) (hw0 z)
    _ = Finset.univ.sup' Finset.univ_nonempty v := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Doeblin's bound**: an average of `v` with weights at least `δ` is at most its maximum minus
`δ` times its oscillation (the weight `δ` at the minimum). -/
private lemma sum_mul_le_sup'_sub (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) {δ : ℝ}
    (hδ : ∀ z, δ ≤ w z) (v : S → ℝ) :
    ∑ z, w z * v z ≤ Finset.univ.sup' Finset.univ_nonempty v -
      δ * (Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v) := by
  set M := Finset.univ.sup' Finset.univ_nonempty v
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  have key : ∑ z, w z * v z = M - ∑ z, w z * (M - v z) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, sub_sub_cancel]
  have h1 : w z₀ * (M - v z₀) ≤ ∑ z, w z * (M - v z) :=
    Finset.single_le_sum (f := fun z => w z * (M - v z))
      (fun z _ => mul_nonneg (hw0 z) (sub_nonneg.2 (Finset.le_sup' _ (Finset.mem_univ z))))
      (Finset.mem_univ z₀)
  have h2 : δ * (M - Finset.univ.inf' Finset.univ_nonempty v) ≤ w z₀ * (M - v z₀) := by
    rw [hz₀]
    exact mul_le_mul_of_nonneg_right (hδ z₀) (sub_nonneg.2 (Finset.le_sup' _ (Finset.mem_univ z₀)))
  linarith

end Averages

/-- **The convergence theorem for finite Markov chains**: for an irreducible aperiodic
row-stochastic matrix `P` with a stationary distribution `π` (`π P = π`, `π ≥ 0`, `∑ π = 1`), every
entry `(P ^ n) x y` tends to `π y`.

The proof is Doeblin's argument. An irreducible aperiodic matrix is primitive: some power `P ^ K`
has all its entries at least some `δ > 0`. Each column of `P ^ (k + n)` is a row-stochastic average
of the same column of `P ^ n`, so its maximum does not grow and its minimum does not shrink, and
after `K` steps the gap between them shrinks by the factor `1 - δ`; hence the gap tends to `0`. The
entry `π y` of `π = π P ^ n` is an average of the column `y` of `P ^ n`, so it lies between the
minimum and the maximum, and every entry of the column tends to it. -/
theorem tendsto_pow_apply_of_isIrreducible_of_isAperiodic (P : Matrix S S ℝ)
    (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible) (hap : P.IsAperiodic) (π : S → ℝ)
    (hπ0 : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hπ : π ᵥ* P = π) (x y : S) :
    Tendsto (fun n => (P ^ n) x y) atTop (𝓝 (π y)) := by
  have : Nonempty S := ⟨x⟩
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => nonneg_of_mem_rowStochastic hP
  have hrow : ∀ k i, ∑ j, (P ^ k) i j = 1 := fun k i =>
    sum_row_of_mem_rowStochastic (pow_mem hP k) i
  have hrow0 : ∀ k i j, 0 ≤ (P ^ k) i j := fun k => pow_apply_nonneg hP0 k
  -- `P ^ K` has all its entries at least `δ > 0`
  obtain ⟨K, hK⟩ := exists_pow_apply_pos hP0 hirr hap
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ i j, δ ≤ (P ^ K) i j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty (fun p : S × S => (P ^ K) p.1 p.2),
      (Finset.lt_inf'_iff _).2 fun p _ => hK p.1 p.2,
      fun i j => Finset.inf'_le (f := fun p : S × S => (P ^ K) p.1 p.2) (Finset.mem_univ (i, j))⟩
  -- the maximum `M n` and the minimum `m n` of the column `y` of `P ^ n`
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ,
      M = fun n => Finset.univ.sup' Finset.univ_nonempty fun z => (P ^ n) z y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ,
      m = fun n => Finset.univ.inf' Finset.univ_nonempty fun z => (P ^ n) z y := ⟨_, rfl⟩
  have hcol : ∀ k n z, (P ^ (k + n)) z y = ∑ w, (P ^ k) z w * (P ^ n) w y := fun k n z => by
    rw [pow_add, Matrix.mul_apply]
  have hmx : ∀ n z, m n ≤ (P ^ n) z y := fun n z => by
    rw [hm]; exact Finset.inf'_le (fun z => (P ^ n) z y) (Finset.mem_univ z)
  have hMx : ∀ n z, (P ^ n) z y ≤ M n := fun n z => by
    rw [hM]; exact Finset.le_sup' (fun z => (P ^ n) z y) (Finset.mem_univ z)
  -- the column is averaged at each step, so its oscillation does not grow
  have hM1 : ∀ k n, M (k + n) ≤ M n := fun k n => by
    rw [hM]
    exact Finset.sup'_le _ _ fun z _ => (hcol k n z).trans_le
      (sum_mul_le_sup' (hrow0 k z) (hrow k z) _)
  have hm1 : ∀ k n, m n ≤ m (k + n) := fun k n => by
    rw [hm]
    exact Finset.le_inf' _ _ fun z _ => (hcol k n z).symm ▸
      (inf'_le_sum_mul (hrow0 k z) (hrow k z) _)
  -- and every `K` steps it shrinks by the factor `1 - δ`
  have hMK : ∀ n, M (K + n) ≤ M n - δ * (M n - m n) := fun n => by
    conv_lhs => rw [hM]
    exact Finset.sup'_le _ _ fun z _ => (hcol K n z).trans_le <| hM ▸ hm ▸
      sum_mul_le_sup'_sub (hrow0 K z) (hrow K z) (hδK z) _
  have hosc0 : ∀ n, 0 ≤ M n - m n := fun n => sub_nonneg.2 ((hmx n x).trans (hMx n x))
  have hanti : Antitone fun n => M n - m n := antitone_nat_of_succ_le fun n => by
    have h1 := hM1 1 n; have h2 := hm1 1 n
    rw [add_comm 1 n] at h1 h2
    show M (n + 1) - m (n + 1) ≤ M n - m n
    linarith
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hosc0 n⟩
  set L := ⨅ n, (M n - m n)
  have hL0 : 0 ≤ L := le_ciInf hosc0
  have hLK : L ≤ (1 - δ) * L :=
    le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat K).2 hlim) (hlim.const_mul (1 - δ))
      fun n => by have := hMK n; have := hm1 K n; rw [add_comm n K]; linarith
  have hL : L = 0 := le_antisymm (by nlinarith) hL0
  rw [hL] at hlim
  -- `π y` is an average of the column, so it lies between its minimum and its maximum
  have hπn : ∀ n, π ᵥ* (P ^ n) = π := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, hπ]
  have hπy : ∀ n, π y = ∑ z, π z * (P ^ n) z y := fun n => by
    conv_lhs => rw [← hπn n]
    rfl
  have hπm : ∀ n, m n ≤ π y := fun n => by
    rw [hπy n, hm]; exact inf'_le_sum_mul hπ0 hπ1 _
  have hπM : ∀ n, π y ≤ M n := fun n => by
    rw [hπy n, hM]; exact sum_mul_le_sup' hπ0 hπ1 _
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim)
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  have := hmx n x; have := hMx n x; have := hπm n; have := hπM n
  constructor <;> linarith

end Matrix
