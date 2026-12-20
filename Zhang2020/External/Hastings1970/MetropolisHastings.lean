module

public import Zhang2020.Basic.Probability.MarkovChain.Convergence

/-! # The Metropolis–Hastings chain

Hastings, *Monte Carlo sampling methods using Markov chains and their applications*,
Biometrika 57, 97 (1970), Section 2.2, generalizing Metropolis, Rosenbluth, Rosenbluth, Teller and
Teller, J. Chem. Phys. 21, 1087 (1953): from the state `x`, propose `y` with probability `q(x, y)`
and accept it with probability `min(1, π(y) q(y, x) / (π(x) q(x, y)))`, otherwise stay at `x`
(Hastings's Eqs. (5) and (6), with Metropolis's choice `s^(M)`). Hastings shows that the chain
satisfies detailed balance with respect to `π` (his Eq. (4)), so that `π` is stationary; for its
long-run behaviour he cites the theory of Markov chains and leaves irreducibility to each
application. The convergence below combines detailed balance with the convergence theorem for
finite irreducible aperiodic chains. -/

@[expose] public section

open Filter Topology Finset Matrix

namespace External.Hastings1970

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The acceptance probability `min(1, π(y) q(y, x) / (π(x) q(x, y)))` (Hastings 1970, Eq. (6) with
Metropolis's choice `s^(M)`). -/
noncomputable def acceptance (π : S → ℝ) (q : Matrix S S ℝ) (x y : S) : ℝ :=
  min 1 (π y * q y x / (π x * q x y))

/-- The Metropolis–Hastings transition matrix (Hastings 1970, Eq. (5)): `q(x, y)` times the
acceptance for `y ≠ x`, and the rest of the mass at `x`. -/
noncomputable def mhKernel (π : S → ℝ) (q : Matrix S S ℝ) : Matrix S S ℝ :=
  fun x y => if x = y then 1 - ∑ z with z ≠ x, q x z * acceptance π q x z
    else q x y * acceptance π q x y

private lemma mhKernel_self (π : S → ℝ) (q : Matrix S S ℝ) (x : S) :
    mhKernel π q x x = 1 - ∑ z with z ≠ x, q x z * acceptance π q x z :=
  ite_eq_left rfl

private lemma mhKernel_of_ne {π : S → ℝ} {q : Matrix S S ℝ} {x y : S} (h : x ≠ y) :
    mhKernel π q x y = q x y * acceptance π q x y :=
  ite_eq_right h

omit [Fintype S] [DecidableEq S] in
private lemma acceptance_nonneg {π : S → ℝ} (hπ : ∀ x, 0 < π x) {q : Matrix S S ℝ}
    (hq : ∀ x y, 0 ≤ q x y) (x y : S) : 0 ≤ acceptance π q x y :=
  le_min zero_le_one (div_nonneg (mul_nonneg (hπ y).le (hq y x)) (mul_nonneg (hπ x).le (hq x y)))

/-- The chain stays at `x` at least as often as the proposal does: `q(x, x) ≤ P(x, x)`, since the
acceptance probabilities are at most `1`. -/
private lemma le_mhKernel_self {π : S → ℝ} {q : Matrix S S ℝ} (hq : q ∈ Matrix.rowStochastic ℝ S)
    (x : S) : q x x ≤ mhKernel π q x x := by
  rw [mhKernel_self]
  have h1 : ∑ z with z ≠ x, q x z * acceptance π q x z ≤ ∑ z with z ≠ x, q x z :=
    Finset.sum_le_sum fun z _ =>
      mul_le_of_le_one_right (nonneg_of_mem_rowStochastic hq) (min_le_left _ _)
  have h2 : q x x + ∑ z with z ≠ x, q x z = 1 := by
    rw [Finset.filter_ne', Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    exact sum_row_of_mem_rowStochastic hq x
  linarith

/-- If every positive entry of the nonnegative matrix `A` is a positive entry of the nonnegative
matrix `B`, every positive entry of `A ^ k` is a positive entry of `B ^ k`. -/
private lemma pow_apply_pos_of_pos {A B : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (hAB : ∀ i j, 0 < A i j → 0 < B i j) (k : ℕ) (i j : S)
    (h : 0 < (A ^ k) i j) : 0 < (B ^ k) i j := by
  induction k generalizing j with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at h ⊢
    obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (by simpa using h)
    have hAk := pow_apply_nonneg hA k i l
    have h1 : 0 < (A ^ k) i l := lt_of_le_of_ne hAk fun h0 => by simp [← h0] at hl
    have h2 : 0 < A l j := lt_of_le_of_ne (hA l j) fun h0 => by simp [← h0] at hl
    exact Finset.sum_pos' (fun z _ => mul_nonneg (pow_apply_nonneg hB k i z) (hB z j))
      ⟨l, Finset.mem_univ l, mul_pos (ih l h1) (hAB l j h2)⟩

/-- **Detailed balance** (Hastings 1970, Section 2.2, Eq. (4)): `π(x) P(x, y) = π(y) P(y, x)`, for a positive
target and a nonnegative proposal. -/
theorem detailed_balance (π : S → ℝ) (hπ : ∀ x, 0 < π x) (q : Matrix S S ℝ)
    (hq : ∀ x y, 0 ≤ q x y) (x y : S) :
    π x * mhKernel π q x y = π y * mhKernel π q y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  simp only [mhKernel_of_ne hxy, mhKernel_of_ne hxy.symm, acceptance, ← mul_assoc]
  -- with `a = π(x) q(x, y)` and `b = π(y) q(y, x)`, the two sides are `a min(1, b/a)` and
  -- `b min(1, a/b)`; one of the two acceptance probabilities is `1`
  have ha : 0 ≤ π x * q x y := mul_nonneg (hπ x).le (hq x y)
  have hb : 0 ≤ π y * q y x := mul_nonneg (hπ y).le (hq y x)
  rcases le_total (π x * q x y) (π y * q y x) with hab | hab
  · rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0]; simp
    rw [min_eq_left ((one_le_div ha0).2 hab), min_eq_right ((div_le_one (ha0.trans_le hab)).2 hab),
      mul_one, mul_div_cancel₀ _ (ha0.trans_le hab).ne']
  · rcases hb.eq_or_lt with hb0 | hb0
    · rw [← hb0]; simp
    rw [min_eq_right ((div_le_one (hb0.trans_le hab)).2 hab), min_eq_left ((one_le_div hb0).2 hab),
      mul_one, mul_div_cancel₀ _ (hb0.trans_le hab).ne']

/-- The Metropolis–Hastings matrix of a row-stochastic proposal is row-stochastic, and the target is
stationary (Hastings 1970, Section 2.2). -/
theorem mhKernel_stationary (π : S → ℝ) (hπ : ∀ x, 0 < π x) (q : Matrix S S ℝ)
    (hq : q ∈ Matrix.rowStochastic ℝ S) :
    mhKernel π q ∈ Matrix.rowStochastic ℝ S ∧ π ᵥ* mhKernel π q = π := by
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y => nonneg_of_mem_rowStochastic hq
  have hsum : ∀ x, ∑ y, mhKernel π q x y = 1 := fun x => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), mhKernel_self, ← Finset.filter_ne',
      Finset.sum_congr rfl fun y hy => mhKernel_of_ne (Finset.mem_filter.1 hy).2.symm]
    ring
  have hP0 : ∀ x y, 0 ≤ mhKernel π q x y := fun x y => by
    rcases eq_or_ne x y with rfl | hxy
    · exact (hq0 x x).trans (le_mhKernel_self hq x)
    · rw [mhKernel_of_ne hxy]
      exact mul_nonneg (hq0 x y) (acceptance_nonneg hπ hq0 x y)
  refine ⟨mem_rowStochastic_iff_sum.2 ⟨hP0, hsum⟩, funext fun y => ?_⟩
  calc (π ᵥ* mhKernel π q) y = ∑ x, π x * mhKernel π q x y := rfl
    _ = ∑ x, π y * mhKernel π q y x :=
      Finset.sum_congr rfl fun x _ => detailed_balance π hπ q hq0 x y
    _ = π y := by rw [← Finset.mul_sum, hsum, mul_one]

/-- **The Metropolis–Hastings chain converges to its target**: for a positive target distribution and
a row-stochastic proposal that is irreducible and aperiodic and can propose the reverse of each move
it proposes (`q(x, y) > 0 ↔ q(y, x) > 0`), `(P ^ n) x y` tends to `π y`. The chain has a positive
entry wherever the proposal has one, so it inherits the proposal's irreducibility and aperiodicity,
and the convergence theorem for finite chains
(`Matrix.tendsto_pow_apply_of_isIrreducible_of_isAperiodic`) applies with the stationary `π` of
`mhKernel_stationary`. -/
theorem tendsto_mhKernel_pow (π : S → ℝ) (hπ : ∀ x, 0 < π x) (hπ1 : ∑ x, π x = 1)
    (q : Matrix S S ℝ) (hq : q ∈ Matrix.rowStochastic ℝ S) (hirr : q.IsIrreducible)
    (hap : q.IsAperiodic) (hrev : ∀ x y, 0 < q x y ↔ 0 < q y x) (x y : S) :
    Tendsto (fun n => (mhKernel π q ^ n) x y) atTop (𝓝 (π y)) := by
  obtain ⟨hP, hstat⟩ := mhKernel_stationary π hπ q hq
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y => nonneg_of_mem_rowStochastic hq
  have hP0 : ∀ x y, 0 ≤ mhKernel π q x y := fun x y => nonneg_of_mem_rowStochastic hP
  -- the chain has a positive entry wherever the proposal has one
  have hpos : ∀ x y, 0 < q x y → 0 < mhKernel π q x y := fun x y hxy => by
    rcases eq_or_ne x y with rfl | hne
    · exact hxy.trans_le (le_mhKernel_self hq x)
    · rw [mhKernel_of_ne hne]
      exact mul_pos hxy (lt_min one_pos
        (div_pos (mul_pos (hπ y) ((hrev x y).1 hxy)) (mul_pos (hπ x) hxy)))
  have hpow := pow_apply_pos_of_pos hq0 hP0 hpos
  -- so it inherits the irreducibility and the aperiodicity of the proposal
  refine tendsto_pow_apply_of_isIrreducible_of_isAperiodic _ hP ?_ ?_ π (fun x => (hπ x).le) hπ1
    hstat x y
  · refine (isIrreducible_iff_exists_pow_pos hP0).2 fun i j => ?_
    obtain ⟨k, hk, h⟩ := (isIrreducible_iff_exists_pow_pos hq0).1 hirr i j
    exact ⟨k, hk, hpow k i j h⟩
  · exact fun i d hd => hap i d fun k hk h => hd k hk (hpow k i i h)

end External.Hastings1970
