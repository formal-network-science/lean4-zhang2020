module

public import Zhang2020.Model
public import Zhang2020.PoissonModel
public import Zhang2020.BlockCounts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Section II: the planted partition model and its maximum likelihood

The Poisson degree-corrected stochastic block model of Eq. (1), the freedom in `θ̂_r` (Eqs. (2) and
(3)), the planted partition model (Eqs. (4) to (6)), its maximum likelihood estimates (Eqs. (7) to
(11)) and the expected degrees they give (Eqs. (12) to (14)).

The paper calls a set of parameters "the maximum likelihood estimate" when it maximizes the
likelihood, and states the estimates of Eqs. (3) and (7) to (9) without derivation. The statements
below say that every maximizer with positive parameters satisfies the printed equations (Eqs. (7) to
(10)), or that the printed values are maximizers (Eqs. (3) and (11)), as the paper uses each of them.
-/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-! ### The Poisson degree-corrected stochastic block model -/

private lemma ppRates_symm (lin lout : ℝ) (r s : Fin B) :
    ppRates lin lout r s = ppRates lin lout s r := by
  unfold ppRates
  by_cases h : r = s
  · simp [h]
  · simp [h, Ne.symm h]

private lemma ppRates_nonneg {lin lout : ℝ} (hin : 0 ≤ lin) (hout : 0 ≤ lout) (r s : Fin B) :
    0 ≤ ppRates lin lout r s := by
  unfold ppRates
  split_ifs <;> assumption

/-- The likelihood of Eq. (1) depends on the parameters only through the means
`θ_i θ_j λ_{b_i b_j}`. -/
private lemma dcsbmLikelihood_congr (A : Fin N → Fin N → ℕ) (lam lam' : Fin B → Fin B → ℝ)
    (θ θ' : Fin N → ℝ) (b : Fin N → Fin B)
    (h : ∀ i j, θ' i * θ' j * lam' (b i) (b j) = θ i * θ j * lam (b i) (b j)) :
    dcsbmLikelihood A lam' θ' b = dcsbmLikelihood A lam θ b := by
  have hdiag : ∀ i, θ' i ^ 2 * lam' (b i) (b i) = θ i ^ 2 * lam (b i) (b i) := fun i => by
    rw [sq, sq, h]
  unfold dcsbmLikelihood
  simp only [h, hdiag]

/-- **Equation (1)** (`zhang2020:eq:sbm`): `P(A | λ, θ, b)` is a probability distribution on the
multigraphs on `Fin N`, for nonnegative `λ` and `θ`. -/
theorem eq1_hasSum (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s) (θ : Fin N → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    HasSum (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} => dcsbmLikelihood A.1 lam θ b) 1 := by
  exact hasSum_dcsbmLikelihood lam hlam θ hθ b

/-- **`θ̂_r` can be fixed without loss of generality** (`zhang2020:theta-hat-free`, Section II,
after Eq. (2)): the Poisson means are the products `θ_i θ_j λ_{b_i b_j}`, so for any positive
targets `c_r` there are parameters with `θ̂_r = c_r` that give the same means, hence the same
likelihood of every multigraph. -/
theorem thetaHat_free (lam : Fin B → Fin B → ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B)
    (hθ : ∀ r, 0 < thetaHat θ b r) (c : Fin B → ℝ) (hc : ∀ r, 0 < c r) :
    ∃ (lam' : Fin B → Fin B → ℝ) (θ' : Fin N → ℝ), (∀ r, thetaHat θ' b r = c r) ∧
      (∀ i j, θ' i * θ' j * lam' (b i) (b j) = θ i * θ j * lam (b i) (b j)) ∧
      ∀ A, dcsbmLikelihood A lam' θ' b = dcsbmLikelihood A lam θ b := by
  have hne : ∀ r, thetaHat θ b r ≠ 0 := fun r => (hθ r).ne'
  have hcne : ∀ r, c r ≠ 0 := fun r => (hc r).ne'
  have hmean : ∀ i j, (θ i * c (b i) / thetaHat θ b (b i)) * (θ j * c (b j) / thetaHat θ b (b j)) *
      (lam (b i) (b j) * thetaHat θ b (b i) * thetaHat θ b (b j) / (c (b i) * c (b j))) =
      θ i * θ j * lam (b i) (b j) := by
    intro i j
    have := hne (b i); have := hne (b j); have := hcne (b i); have := hcne (b j)
    field_simp
  refine ⟨fun r s => lam r s * thetaHat θ b r * thetaHat θ b s / (c r * c s),
    fun i => θ i * c (b i) / thetaHat θ b (b i), fun r => ?_, hmean,
    fun A => dcsbmLikelihood_congr A _ _ _ _ b hmean⟩
  have hr : ∀ i ∈ univ.filter (fun i => b i = r),
      θ i * c (b i) / thetaHat θ b (b i) = θ i * (c r / thetaHat θ b r) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
    ring
  rw [thetaHat, Finset.sum_congr rfl hr, ← Finset.sum_mul, ← thetaHat]
  field_simp [hne r]

/-- **With `θ̂_r = 1`, `λ_rs` is the expected number of edges between `r` and `s`, or twice it for
`r = s`** (`zhang2020:theta-hat-one`, Section II, after Eq. (2)): in general the mean of `e_rs` is
`λ_rs θ̂_r θ̂_s`, for a symmetric `λ`. -/
theorem mean_blockEdges (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (hsymm : ∀ r s, lam r s = lam s r) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B)
    (r s : Fin B) :
    dcsbmMean (fun A => (blockEdges A b r s : ℝ)) lam θ b =
      lam r s * thetaHat θ b r * thetaHat θ b s := by
  rw [dcsbmMean_linear _ (fun i j => if b i = r ∧ b j = s then 1 else 0) _ lam hlam hsymm θ hθ
    b]
  · have h := sum_sum_theta_mul_eq_sum_sum_thetaHat θ b
      (fun r' s' => if r' = r ∧ s' = s then lam r' s' else 0)
    have h1 : ∀ i j, (if b i = r ∧ b j = s then (1 : ℝ) else 0) * (θ i * θ j * lam (b i) (b j)) =
        θ i * θ j * (if b i = r ∧ b j = s then lam (b i) (b j) else 0) := by
      intro i j
      split_ifs <;> ring
    simp only [h1, h]
    simp [ite_and, Finset.sum_ite_eq']
  · intro A _
    unfold blockEdges
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- **`θ_i` is the relative probability of node `i` within its group** (`zhang2020:theta-relative`,
Section II, after Eq. (2), and Section III, after Eq. (23)): the expected degree of `i` is
`θ_i / θ̂_{b_i}` times the expected sum of the degrees of its group, for a symmetric `λ`. -/
theorem theta_relative (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (hsymm : ∀ r s, lam r s = lam s r) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B)
    (i : Fin N) (hpos : 0 < thetaHat θ b (b i)) :
    dcsbmMean (fun A => (degree A i : ℝ)) lam θ b =
      θ i / thetaHat θ b (b i) * dcsbmMean (fun A => (blockDegree A b (b i) : ℝ)) lam θ b := by
  rw [dcsbmMean_degree lam hlam hsymm θ hθ b i, dcsbmMean_blockDegree lam hlam hsymm θ hθ b (b i)]
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### Maximization of the factors of the likelihood -/

/-- `x^n ≤ t^n e^{n (x/t - 1)}`, from `y ≤ e^{y - 1}`: the maximum of `x^n e^{-n x / t}` is at
`x = t`. -/
private lemma pow_le_exp (x t : ℝ) (n : ℕ) (hx : 0 ≤ x) (ht : n = 0 ∨ 0 < t) :
    x ^ n ≤ t ^ n * Real.exp (n * (x / t - 1)) := by
  rcases ht with rfl | ht
  · simp
  have h1 : x / t ≤ Real.exp (x / t - 1) := by linarith [Real.add_one_le_exp (x / t - 1)]
  have h2 : (x / t) ^ n ≤ Real.exp (x / t - 1) ^ n :=
    pow_le_pow_left₀ (div_nonneg hx ht.le) h1 n
  calc x ^ n = t ^ n * (x / t) ^ n := by rw [div_pow]; field_simp
    _ ≤ t ^ n * Real.exp (x / t - 1) ^ n := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = t ^ n * Real.exp (n * (x / t - 1)) := by rw [Real.exp_natCast_mul]

private lemma prod_pow_le_exp {ι : Type*} (s : Finset ι) (x t : ι → ℝ) (n : ι → ℕ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (ht : ∀ i ∈ s, n i = 0 ∨ 0 < t i) :
    ∏ i ∈ s, x i ^ n i ≤ (∏ i ∈ s, t i ^ n i) * Real.exp (∑ i ∈ s, n i * (x i / t i - 1)) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i hi => pow_nonneg (hx i hi) _)
    fun i hi => pow_le_exp _ _ _ (hx i hi) (ht i hi)

private lemma blockEdges_eq_filter (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r s : Fin B) :
    blockEdges A b r s = ∑ i with b i = r, ∑ j with b j = s, A i j := by
  unfold blockEdges
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [h]
  · simp [h]

private lemma blockEdges_le_blockDegree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (r s : Fin B) : blockEdges A b r s ≤ blockDegree A b r := by
  rw [blockEdges_eq_filter]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma le_blockEdges (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i j : Fin N) :
    A i j ≤ blockEdges A b (b i) (b j) := by
  unfold blockEdges
  calc A i j = if b i = b i ∧ b j = b j then A i j else 0 := by simp
    _ ≤ ∑ j', if b i = b i ∧ b j' = b j then A i j' else 0 :=
      Finset.single_le_sum (f := fun j' => if b i = b i ∧ b j' = b j then A i j' else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    _ ≤ ∑ i', ∑ j', if b i' = b i ∧ b j' = b j then A i' j' else 0 :=
      Finset.single_le_sum (f := fun i' => ∑ j', if b i' = b i ∧ b j' = b j then A i' j' else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- `∑_ij A_ij F_{b_i b_j} = ∑_rs e_rs F_rs`. -/
private lemma sum_block (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (F : Fin B → Fin B → ℝ) :
    ∑ i, ∑ j, (A i j : ℝ) * F (b i) (b j) = ∑ r, ∑ s, (blockEdges A b r s : ℝ) * F r s := by
  rw [← Finset.sum_fiberwise univ b]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_fiberwise univ b]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [blockEdges_eq_filter]
  push_cast
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

private lemma sum_blockDegree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∑ r, (blockDegree A b r : ℝ) = ∑ i, (degree A i : ℝ) := by
  unfold blockDegree
  push_cast
  exact Finset.sum_fiberwise univ b fun i => (degree A i : ℝ)

/-- The maximum likelihood rates of Eq. (3), `λ*_rs = e_rs / (θ̂_r θ̂_s)`, for imposed `θ̂ = c`. -/
noncomputable def mleRates (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (r s : Fin B) : ℝ :=
  blockEdges A b r s / (c r * c s)

/-- The maximum likelihood `θ` of Eqs. (3) and (11), `θ*_i = k_i θ̂_{b_i} / e_{b_i}`, for imposed
`θ̂ = c`. -/
noncomputable def mleTheta (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (i : Fin N) : ℝ :=
  degree A i * c (b i) / blockDegree A b (b i)

private lemma mleTheta_nonneg (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (i : Fin N) : 0 ≤ mleTheta A b c i := by
  unfold mleTheta
  have := (hc (b i)).le
  positivity

private lemma mleTheta_pos (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (i : Fin N) (hk : 0 < degree A i) : 0 < mleTheta A b c i := by
  unfold mleTheta
  have := hc (b i)
  have : 0 < blockDegree A b (b i) := hk.trans_le (degree_le_blockDegree A b i)
  positivity

/-- The `θ*` of Eq. (3) meets the constraint `θ̂ = c` in every group with `e_r > 0`. -/
private lemma thetaHat_mleTheta (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (r : Fin B) (hr : 0 < blockDegree A b r) : thetaHat (mleTheta A b c) b r = c r := by
  have h : ∀ i ∈ univ.filter (fun i => b i = r),
      mleTheta A b c i = degree A i * (c r / blockDegree A b r) := by
    intro i hi
    unfold mleTheta
    rw [(Finset.mem_filter.mp hi).2]
    ring
  rw [thetaHat, Finset.sum_congr rfl h, ← Finset.sum_mul]
  have : (∑ i with b i = r, (degree A i : ℝ)) = blockDegree A b r := by
    unfold blockDegree; push_cast; rfl
  rw [this]
  have : (blockDegree A b r : ℝ) ≠ 0 := by positivity
  field_simp

/-- In a group with `e_r = 0` the `θ*` of Eq. (3) is zero, so `θ̂*_r = 0`. -/
private lemma thetaHat_mleTheta_le (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (r : Fin B) :
    0 ≤ thetaHat (mleTheta A b c) b r ∧ thetaHat (mleTheta A b c) b r ≤ c r := by
  rcases Nat.eq_zero_or_pos (blockDegree A b r) with h | h
  · have : thetaHat (mleTheta A b c) b r = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      unfold mleTheta
      rw [(Finset.mem_filter.mp hi).2, h]
      simp
    rw [this]
    exact ⟨le_rfl, (hc r).le⟩
  · rw [thetaHat_mleTheta A b c r h]
    exact ⟨(hc r).le, le_rfl⟩

/-- **Gibbs' inequality**: under `θ̂ = c`, `∏_i θ_i^{k_i}` is largest at
`θ_i = k_i c_{b_i} / e_{b_i}`. -/
private lemma gibbs (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hθc : ∀ r, thetaHat θ b r = c r) :
    ∏ i, θ i ^ degree A i ≤ ∏ i, mleTheta A b c i ^ degree A i := by
  have hpos : ∀ i ∈ (univ : Finset (Fin N)), degree A i = 0 ∨ 0 < mleTheta A b c i := by
    intro i _
    rcases Nat.eq_zero_or_pos (degree A i) with h | h
    · exact Or.inl h
    · exact Or.inr (mleTheta_pos A b c hc i h)
  refine (prod_pow_le_exp univ θ (mleTheta A b c) (degree A) (fun i _ => hθ i) hpos).trans ?_
  have h1 : ∀ i, (degree A i : ℝ) * (θ i / mleTheta A b c i - 1) ≤
      θ i * blockDegree A b (b i) / c (b i) - degree A i := by
    intro i
    rcases Nat.eq_zero_or_pos (degree A i) with h | h
    · simp only [h, CharP.cast_eq_zero, zero_mul, sub_zero]
      have := (hc (b i)).le
      have := hθ i
      positivity
    · have he : (0 : ℝ) < blockDegree A b (b i) := by
        exact_mod_cast h.trans_le (degree_le_blockDegree A b i)
      have hk : (0 : ℝ) < degree A i := by exact_mod_cast h
      have := hc (b i)
      unfold mleTheta
      apply le_of_eq
      field_simp
  have h2 : ∑ i, θ i * blockDegree A b (b i) / c (b i) = ∑ i, (degree A i : ℝ) := by
    rw [← sum_blockDegree A b, ← Finset.sum_fiberwise univ b]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h : ∀ i ∈ univ.filter (fun i => b i = r),
        θ i * blockDegree A b (b i) / c (b i) = θ i * (blockDegree A b r / c r) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← thetaHat, hθc r]
    have := (hc r).ne'
    field_simp
  have hsum : ∑ i, (degree A i : ℝ) * (θ i / mleTheta A b c i - 1) ≤ 0 := by
    calc ∑ i, (degree A i : ℝ) * (θ i / mleTheta A b c i - 1)
        ≤ ∑ i, (θ i * blockDegree A b (b i) / c (b i) - degree A i) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = 0 := by rw [Finset.sum_sub_distrib, h2, sub_self]
  calc (∏ i, mleTheta A b c i ^ degree A i) *
        Real.exp (∑ i, (degree A i : ℝ) * (θ i / mleTheta A b c i - 1))
      ≤ (∏ i, mleTheta A b c i ^ degree A i) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hsum)
          (Finset.prod_nonneg fun i _ => pow_nonneg (mleTheta_nonneg A b c hc i) _)
    _ = _ := mul_one _

private lemma mleRates_symm (A : Fin N → Fin N → ℕ) (hA : ∀ i j, A i j = A j i)
    (b : Fin N → Fin B) (c : Fin B → ℝ) (r s : Fin B) :
    mleRates A b c r s = mleRates A b c s r := by
  unfold mleRates
  rw [blockEdges_comm hA, mul_comm (c r)]

/-- **The rates of Eq. (3)**: under `θ̂ = c`, the factor of the likelihood that depends on the
rates, `∏_{i<j} λ_{b_i b_j}^{A_ij} ∏_i λ_{b_i b_i}^{A_ii/2} e^{-∑_rs λ_rs c_r c_s / 2}`, is largest
at `λ*_rs = e_rs / (c_r c_s)`: each `λ_rs^{e_rs} e^{-λ_rs c_r c_s}` is largest there. -/
private lemma rate_le (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (c : Fin B → ℝ) (hc : ∀ r, 0 < c r) (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (hsymm : ∀ r s, lam r s = lam s r) :
    rateFactor A lam b * Real.exp (-((∑ r, ∑ s, lam r s * c r * c s) / 2)) ≤
      rateFactor A (mleRates A b c) b *
        Real.exp (-((∑ r, ∑ s, (blockEdges A b r s : ℝ)) / 2)) := by
  obtain ⟨hsA, hev⟩ := hA
  have hLs := mleRates_symm A hsA b c
  have hL0 : ∀ r s, 0 ≤ mleRates A b c r s := by
    intro r s
    unfold mleRates
    have := hc r; have := hc s
    positivity
  have hLpos : ∀ i j, A i j = 0 ∨ 0 < mleRates A b c (b i) (b j) := by
    intro i j
    rcases Nat.eq_zero_or_pos (A i j) with h | h
    · exact Or.inl h
    · right
      have : 0 < blockEdges A b (b i) (b j) := h.trans_le (le_blockEdges A b i j)
      have := hc (b i); have := hc (b j)
      unfold mleRates
      positivity
  have hLpos' : ∀ i, A i i / 2 = 0 ∨ 0 < mleRates A b c (b i) (b i) := by
    intro i
    rcases hLpos i i with h | h
    · left; rw [h]
    · exact Or.inr h
  have hoff : ∏ i, ∏ j with i < j, lam (b i) (b j) ^ A i j ≤
      (∏ i, ∏ j with i < j, mleRates A b c (b i) (b j) ^ A i j) *
        Real.exp (∑ i, ∑ j with i < j,
          (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hlam _ _) _)
      fun i _ => prod_pow_le_exp _ _ _ _ (fun j _ => hlam _ _) fun j _ => hLpos i j
  have hdiag : ∏ i, lam (b i) (b i) ^ (A i i / 2) ≤
      (∏ i, mleRates A b c (b i) (b i) ^ (A i i / 2)) *
        Real.exp (∑ i, ((A i i / 2 : ℕ) : ℝ) *
          (lam (b i) (b i) / mleRates A b c (b i) (b i) - 1)) :=
    prod_pow_le_exp univ (fun i => lam (b i) (b i)) (fun i => mleRates A b c (b i) (b i))
      (fun i => A i i / 2) (fun i _ => hlam _ _) (fun i _ => hLpos' i)
  have hexpo : ∑ i, ∑ j with i < j,
        (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1) +
      ∑ i, ((A i i / 2 : ℕ) : ℝ) * (lam (b i) (b i) / mleRates A b c (b i) (b i) - 1) ≤
      (∑ r, ∑ s, lam r s * c r * c s - ∑ r, ∑ s, (blockEdges A b r s : ℝ)) / 2 := by
    have e1 : ∑ i, ∑ j with i < j,
          (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1) +
        ∑ i, ((A i i / 2 : ℕ) : ℝ) * (lam (b i) (b i) / mleRates A b c (b i) (b i) - 1) =
        (∑ i, ∑ j, (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1)) / 2 := by
      rw [Fintype.sum_sum_eq_sum_lt_add, add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsA j i, hsymm (b j) (b i), hLs (b j) (b i)]
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : ((A i i : ℕ) : ℝ) = 2 * ((A i i / 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.two_mul_div_two_of_even (hev i)).symm
        rw [h2]
        ring
    rw [e1, sum_block A b (fun r s => lam r s / mleRates A b c r s - 1)]
    apply div_le_div_of_nonneg_right _ zero_le_two
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rcases Nat.eq_zero_or_pos (blockEdges A b r s) with h | h
    · have := hlam r s; have := hc r; have := hc s
      simp only [h, CharP.cast_eq_zero, zero_mul, sub_zero]
      positivity
    · have : (0 : ℝ) < blockEdges A b r s := by exact_mod_cast h
      have := hc r; have := hc s
      unfold mleRates
      apply le_of_eq
      field_simp
  have hP1 : 0 ≤ ∏ i, lam (b i) (b i) ^ (A i i / 2) :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hlam _ _) _
  have hL1 : 0 ≤ ∏ i, ∏ j with i < j, mleRates A b c (b i) (b j) ^ A i j :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => pow_nonneg (hL0 _ _) _
  have hL2 : 0 ≤ ∏ i, mleRates A b c (b i) (b i) ^ (A i i / 2) :=
    Finset.prod_nonneg fun i _ => pow_nonneg (hL0 _ _) _
  unfold rateFactor
  calc (∏ i, ∏ j with i < j, lam (b i) (b j) ^ A i j) * (∏ i, lam (b i) (b i) ^ (A i i / 2)) *
        Real.exp (-((∑ r, ∑ s, lam r s * c r * c s) / 2))
      ≤ ((∏ i, ∏ j with i < j, mleRates A b c (b i) (b j) ^ A i j) *
          Real.exp (∑ i, ∑ j with i < j,
            (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1))) *
          ((∏ i, mleRates A b c (b i) (b i) ^ (A i i / 2)) *
            Real.exp (∑ i, ((A i i / 2 : ℕ) : ℝ) *
              (lam (b i) (b i) / mleRates A b c (b i) (b i) - 1))) *
          Real.exp (-((∑ r, ∑ s, lam r s * c r * c s) / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul hoff hdiag hP1 (mul_nonneg hL1 (Real.exp_pos _).le)
    _ = ((∏ i, ∏ j with i < j, mleRates A b c (b i) (b j) ^ A i j) *
          ∏ i, mleRates A b c (b i) (b i) ^ (A i i / 2)) *
          Real.exp ((∑ i, ∑ j with i < j,
            (A i j : ℝ) * (lam (b i) (b j) / mleRates A b c (b i) (b j) - 1) +
            ∑ i, ((A i i / 2 : ℕ) : ℝ) *
              (lam (b i) (b i) / mleRates A b c (b i) (b i) - 1)) +
            -((∑ r, ∑ s, lam r s * c r * c s) / 2)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ ((∏ i, ∏ j with i < j, mleRates A b c (b i) (b j) ^ A i j) *
          ∏ i, mleRates A b c (b i) (b i) ^ (A i i / 2)) *
          Real.exp (-((∑ r, ∑ s, (blockEdges A b r s : ℝ)) / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL1 hL2)
        exact Real.exp_le_exp.mpr (by linarith)

/-- **Equation (3)** (`zhang2020:eq3`): for imposed `θ̂ = c > 0`, the parameters
`λ*_rs = e_rs / (θ̂_r θ̂_s)` and `θ*_i = k_i θ̂_{b_i} / e_{b_i}` maximize the likelihood among the
symmetric `λ ≥ 0` and the `θ ≥ 0` with `θ̂ = c`; `θ*` meets the constraint in every group with
`e_r > 0` (for `e_r = 0` the printed `θ*_i` is `0/0`, and every `θ` of the group gives the same
likelihood). -/
theorem eq3 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) :
    (∀ r, 0 < blockDegree A b r → thetaHat (mleTheta A b c) b r = c r) ∧
      ∀ (lam : Fin B → Fin B → ℝ) (θ : Fin N → ℝ), (∀ r s, 0 ≤ lam r s) →
        (∀ r s, lam r s = lam s r) → (∀ i, 0 ≤ θ i) → (∀ r, thetaHat θ b r = c r) →
        dcsbmLikelihood A lam θ b ≤ dcsbmLikelihood A (mleRates A b c) (mleTheta A b c) b := by
  refine ⟨fun r hr => thetaHat_mleTheta A b c r hr, fun lam θ hlam hsymm hθ hθc => ?_⟩
  rw [dcsbmLikelihood_eq_exp_mul_prod_pow A hA, dcsbmLikelihood_eq_exp_mul_prod_pow A hA,
      dcsbm_exponent_eq_sum_thetaHat lam hsymm,
    dcsbm_exponent_eq_sum_thetaHat _ (mleRates_symm A hA.1 b c)]
  have h1 : ∑ r, ∑ s, lam r s * thetaHat θ b r * thetaHat θ b s =
      ∑ r, ∑ s, lam r s * c r * c s := by
    simp only [hθc]
  have h2 : ∑ r, ∑ s, mleRates A b c r s * thetaHat (mleTheta A b c) b r *
      thetaHat (mleTheta A b c) b s = ∑ r, ∑ s, (blockEdges A b r s : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rcases Nat.eq_zero_or_pos (blockEdges A b r s) with h | h
    · simp [mleRates, h]
    · have hs : 0 < blockEdges A b s r := blockEdges_comm hA.1 b r s ▸ h
      rw [thetaHat_mleTheta A b c r (h.trans_le (blockEdges_le_blockDegree A b r s)),
        thetaHat_mleTheta A b c s (hs.trans_le (blockEdges_le_blockDegree A b s r))]
      unfold mleRates
      have := (hc r).ne'
      have := (hc s).ne'
      field_simp
  rw [h1, h2]
  apply div_le_div_of_nonneg_right _ (cast_adjFactorial_pos A).le
  have hg := gibbs A b c hc θ hθ hθc
  have hr := rate_le A hA b c hc lam hlam hsymm
  have hT : 0 ≤ ∏ i, θ i ^ degree A i := Finset.prod_nonneg fun i _ => pow_nonneg (hθ i) _
  have hT' : 0 ≤ ∏ i, mleTheta A b c i ^ degree A i :=
    Finset.prod_nonneg fun i _ => pow_nonneg (mleTheta_nonneg A b c hc i) _
  have hR : 0 ≤ rateFactor A lam b := by
    unfold rateFactor
    exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
      pow_nonneg (hlam _ _) _) (Finset.prod_nonneg fun i _ => pow_nonneg (hlam _ _) _)
  calc Real.exp (-((∑ r, ∑ s, lam r s * c r * c s) / 2)) * (∏ i, θ i ^ degree A i) *
        rateFactor A lam b
      = (∏ i, θ i ^ degree A i) *
          (rateFactor A lam b * Real.exp (-((∑ r, ∑ s, lam r s * c r * c s) / 2))) := by ring
    _ ≤ (∏ i, mleTheta A b c i ^ degree A i) * (rateFactor A (mleRates A b c) b *
          Real.exp (-((∑ r, ∑ s, (blockEdges A b r s : ℝ)) / 2))) :=
        mul_le_mul hg hr (mul_nonneg hR (Real.exp_pos _).le) hT'
    _ = _ := by ring

/-- **The choice of `θ̂` disappears from the fitted means** (`zhang2020:theta-hat-disappears`,
Section II, after Eq. (3)): `λ*_{b_i b_j} θ*_i θ*_j = k_i k_j e_{b_i b_j} / (e_{b_i} e_{b_j})`, whatever
the imposed `θ̂ = c > 0`. -/
theorem mle_mean_eq (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (i j : Fin N) :
    mleRates A b c (b i) (b j) * mleTheta A b c i * mleTheta A b c j =
      degree A i * degree A j * blockEdges A b (b i) (b j) /
        (blockDegree A b (b i) * blockDegree A b (b j)) := by
  unfold mleRates mleTheta
  have h1 := (hc (b i)).ne'
  have h2 := (hc (b j)).ne'
  rcases eq_or_ne (blockDegree A b (b i) : ℝ) 0 with h3 | h3
  · simp [h3]
  rcases eq_or_ne (blockDegree A b (b j) : ℝ) 0 with h4 | h4
  · simp [h4]
  field_simp

/-! ### The planted partition model -/

/-- With the rates of Eq. (4), `∏_{i<j} λ_{b_i b_j}^{A_ij} ∏_i λ_{b_i b_i}^{A_ii/2}
= λ_out^{e_out} λ_in^{e_in}`. -/
private lemma rateFactor_pp (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (lin lout : ℝ)
    (b : Fin N → Fin B) :
    rateFactor A (ppRates lin lout) b = lout ^ edgesOut A b * lin ^ edgesIn A b := by
  have hpt : ∀ i j, ppRates lin lout (b i) (b j) ^ A i j =
      lin ^ (if b i = b j then A i j else 0) * lout ^ (if b i = b j then 0 else A i j) := by
    intro i j
    unfold ppRates
    split_ifs <;> simp
  unfold rateFactor
  simp only [hpt, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [ppRates, ite_true, Finset.prod_pow_eq_pow_sum]
  rw [edgesIn_eq_sum_lt_add_sum_div_two A hA b, pow_add]
  unfold edgesOut
  ring

/-- **Equation (5)** (`zhang2020:eq:pp_likelihood`): with the rates of Eq. (4), the likelihood of
Eq. (1) is that of Eq. (5). -/
theorem eq5 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (lin lout : ℝ) (θ : Fin N → ℝ)
    (b : Fin N → Fin B) :
    dcsbmLikelihood A (ppRates lin lout) θ b = ppLikelihood A lin lout θ b := by
  rw [dcsbmLikelihood_eq_exp_mul_prod_pow A hA,
      dcsbm_exponent_eq_sum_thetaHat _ (ppRates_symm lin lout) θ b, sum_sum_ppRates_mul_thetaHat,
    rateFactor_pp A hA]
  unfold ppLikelihood
  rw [show -((lin * thetaHatSq θ b + 2 * (lout * thetaHatCross θ b)) / 2) =
      -(lout * thetaHatCross θ b) + -(lin * thetaHatSq θ b / 2) by ring, Real.exp_add]
  ring

/-- **Equation (6)** (`zhang2020:eq6`): the edges inside and between groups are all the edges,
`e_in + e_out = E`. -/
theorem eq6 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) :
    edgesIn A b + edgesOut A b = numEdges A := by
  rw [edgesIn_eq_sum_lt_add_sum_div_two A hA b]
  unfold edgesOut numEdges
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **The assortative case** (`zhang2020:assortative`, Section II, after Eq. (4)): under the planted
partition model the mean numbers of edges inside and between groups are `λ_in ∑_r θ̂_r² / 2` and
`λ_out ∑_{r<s} θ̂_r θ̂_s`, the two sides of the paper's condition of assortativity. -/
theorem mean_edgesIn_edgesOut (lin lout : ℝ) (hin : 0 ≤ lin) (hout : 0 ≤ lout) (θ : Fin N → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    dcsbmMean (fun A => (edgesIn A b : ℝ)) (ppRates lin lout) θ b = lin * thetaHatSq θ b / 2 ∧
      dcsbmMean (fun A => (edgesOut A b : ℝ)) (ppRates lin lout) θ b =
        lout * thetaHatCross θ b := by
  have hlam := ppRates_nonneg (B := B) hin hout
  constructor
  · rw [dcsbmMean_linear _ (fun i j => if b i = b j then (1 / 2 : ℝ) else 0)
      (fun A hA => cast_edgesIn_eq_sum_sum A hA b) _ hlam (ppRates_symm lin lout) θ hθ b,
      thetaHatSq_eq_sum_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ppRates
    split_ifs <;> ring
  · rw [dcsbmMean_linear _ (fun i j => if i < j ∧ b i ≠ b j then (1 : ℝ) else 0)
      (fun A _ => cast_edgesOut_eq_sum_sum A b) _ hlam (ppRates_symm lin lout) θ hθ b,
      thetaHatCross_eq_sum_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ppRates
    by_cases h1 : i < j
    · by_cases h2 : b i = b j
      · simp [h1, h2]
      · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ite_true, ite_false, one_mul]
        ring
    · simp [h1]

/-- The fitted rates of Eqs. (7) and (8) for imposed `θ̂ = c`. -/
noncomputable def ppMleIn (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ) : ℝ :=
  2 * edgesIn A b / ∑ r, c r ^ 2

/-- See `ppMleIn`. -/
noncomputable def ppMleOut (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ) : ℝ :=
  edgesOut A b / ∑ r, ∑ s with r < s, c r * c s

/-- The bracket of Eqs. (9), (10) and (14) for imposed `θ̂ = c`:
`2 e_in c_r / ∑_s c_s² + e_out ∑_{s ≠ r} c_s / ∑_{s<t} c_s c_t`. -/
noncomputable def ppBracket (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (r : Fin B) : ℝ :=
  2 * edgesIn A b * c r / (∑ s, c s ^ 2) +
    edgesOut A b * (∑ s with s ≠ r, c s) / ∑ s, ∑ t with s < t, c s * c t

/-! ### The conditions of first order -/

private lemma thetaHat_pos {θ : Fin N → ℝ} (hθ : ∀ i, 0 < θ i) {b : Fin N → Fin B}
    (hb : Function.Surjective b) (r : Fin B) : 0 < thetaHat θ b r := by
  obtain ⟨i, hi⟩ := hb r
  exact Finset.sum_pos (fun j _ => hθ j) ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩⟩

private lemma thetaHatSq_pos {θ : Fin N → ℝ} (hθ : ∀ i, 0 < θ i) {b : Fin N → Fin B}
    (hb : Function.Surjective b) (hB : 2 ≤ B) : 0 < thetaHatSq θ b :=
  Finset.sum_pos (fun r _ => pow_pos (thetaHat_pos hθ hb r) 2) ⟨⟨0, by omega⟩, mem_univ _⟩

private lemma thetaHatCross_pos {θ : Fin N → ℝ} (hθ : ∀ i, 0 < θ i) {b : Fin N → Fin B}
    (hb : Function.Surjective b) (hB : 2 ≤ B) : 0 < thetaHatCross θ b := by
  have hh := thetaHat_pos hθ hb
  refine Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => (mul_pos (hh r) (hh s)).le)
    ⟨⟨0, by omega⟩, mem_univ _, Finset.sum_pos (fun s _ => mul_pos (hh _) (hh s))
      ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by simp [Fin.lt_def]⟩⟩⟩

/-- The logarithm of the likelihood of Eq. (5), for positive parameters. -/
private noncomputable def ppLogLik (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (lin lout : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  -(lout * thetaHatCross θ b) + edgesOut A b * Real.log lout +
    (-(lin * thetaHatSq θ b / 2) + edgesIn A b * Real.log lin) +
    ∑ i, degree A i * Real.log (θ i) - Real.log (adjFactorial A)

private lemma ppLikelihood_eq_exp (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) {lin lout : ℝ}
    {θ : Fin N → ℝ} (hlin : 0 < lin) (hlout : 0 < lout) (hθ : ∀ i, 0 < θ i) :
    ppLikelihood A lin lout θ b = Real.exp (ppLogLik A b lin lout θ) := by
  have e : ∀ (n : ℕ) (x : ℝ), 0 < x → Real.exp (n * Real.log x) = x ^ n := fun n x hx => by
    rw [Real.exp_natCast_mul, Real.exp_log hx]
  unfold ppLikelihood ppLogLik
  simp only [Real.exp_sub, Real.exp_add, Real.exp_sum]
  rw [Real.exp_log (cast_adjFactorial_pos A), e _ _ hlin, e _ _ hlout,
    Finset.prod_congr rfl fun i _ => e _ _ (hθ i)]
  ring

private lemma hasDerivAt_thetaHat_update (θ : Fin N → ℝ) (b : Fin N → Fin B) (i : Fin N)
    (r : Fin B) (t : ℝ) :
    HasDerivAt (fun t => thetaHat (Function.update θ i t) b r) (if b i = r then 1 else 0) t := by
  have h : ∀ j ∈ univ.filter (fun j => b j = r),
      HasDerivAt (fun t => Function.update θ i t j) (if j = i then 1 else 0) t := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using hasDerivAt_id' t
    · simpa [Function.update_of_ne hj, hj] using hasDerivAt_const t (θ j)
  unfold thetaHat
  convert HasDerivAt.fun_sum h using 1
  rw [Finset.sum_ite_eq']
  simp

private lemma hasDerivAt_cross_update (θ : Fin N → ℝ) (b : Fin N → Fin B) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun t => thetaHatCross (Function.update θ i t) b)
      (∑ r, ∑ s with r < s, ((if b i = r then 1 else 0) * thetaHat (Function.update θ i t) b s +
        thetaHat (Function.update θ i t) b r * (if b i = s then 1 else 0))) t := by
  unfold thetaHatCross
  exact HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
    (hasDerivAt_thetaHat_update θ b i r t).fun_mul (hasDerivAt_thetaHat_update θ b i s t)

private lemma hasDerivAt_sq_update (θ : Fin N → ℝ) (b : Fin N → Fin B) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun t => thetaHatSq (Function.update θ i t) b)
      (∑ r, (((2 : ℕ) : ℝ) * thetaHat (Function.update θ i t) b r ^ (2 - 1) *
        (if b i = r then 1 else 0))) t := by
  unfold thetaHatSq
  exact HasDerivAt.fun_sum fun r _ => (hasDerivAt_thetaHat_update θ b i r t).fun_pow 2

private lemma hasDerivAt_logsum_update (A : Fin N → Fin N → ℕ) (θ : Fin N → ℝ) (i : Fin N)
    (hθ : θ i ≠ 0) :
    HasDerivAt (fun t => ∑ j, (degree A j : ℝ) * Real.log (Function.update θ i t j))
      ((degree A i : ℝ) * (θ i)⁻¹) (θ i) := by
  have h : ∀ j ∈ (univ : Finset (Fin N)),
      HasDerivAt (fun t => (degree A j : ℝ) * Real.log (Function.update θ i t j))
        (if j = i then (degree A i : ℝ) * (θ i)⁻¹ else 0) (θ i) := by
    intro j _
    by_cases hj : j = i
    · subst hj
      simpa using (Real.hasDerivAt_log hθ).const_mul (degree A j : ℝ)
    · simpa [Function.update_of_ne hj, hj] using
        hasDerivAt_const (θ i) ((degree A j : ℝ) * Real.log (θ j))
  convert HasDerivAt.fun_sum h using 1
  simp

/-- The derivative of `∑_{r<s} θ̂_r θ̂_s` in `θ_i` is `∑_{s ≠ b_i} θ̂_s`. -/
private lemma cross_deriv_eq (x : Fin B → ℝ) (q : Fin B) :
    ∑ r, ∑ s with r < s, ((if q = r then 1 else 0) * x s + x r * (if q = s then 1 else 0)) =
      ∑ s with s ≠ q, x s := by
  have h := Fintype.sum_sum_eq_sum_lt_add (fun r s => if q = r then x s else 0)
  have h1 : ∑ r, ∑ s, (if q = r then x s else 0) = ∑ s, x s := by
    rw [Finset.sum_comm]
    simp
  rw [Finset.filter_ne' univ q, Finset.sum_erase_eq_sub (mem_univ q), ← h1, h]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- **Equations (7), (8) and (9)** (`zhang2020:eq:mle_lin`, `zhang2020:eq:mle_lout`,
`zhang2020:eq:mle_theta`): every maximizer of the likelihood of Eq. (5) over positive parameters
satisfies `λ*_in = 2 e_in / ∑_r θ̂_r²`, `λ*_out = e_out / ∑_{r<s} θ̂_r θ̂_s` and
`θ*_i = k_i [2 e_in θ̂_{b_i} / ∑_r θ̂_r² + e_out ∑_{r ≠ b_i} θ̂_r / ∑_{r<s} θ̂_r θ̂_s]^{-1}`. The
partition has at least two groups, all nonempty: with one group `λ_out` does not appear in the
likelihood, and the printed `λ*_out` is `0/0`. The paper derives the estimates from the conditions
of first order, which hold at a maximizer with positive parameters: when some `k_i = 0`, or
`e_in = 0`, or `e_out = 0`, the maximum is reached at a parameter `0` and the hypothesis `hmax` does
not hold (`obs1_counterexample` gives a maximizer with positive parameters). -/
theorem eq7_eq8_eq9 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hB : 2 ≤ B) (lin lout : ℝ) (θ : Fin N → ℝ)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × (Fin N → ℝ) => ppLikelihood A p.1 p.2.1 p.2.2 b)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ ∀ i, 0 < p.2.2 i} (lin, lout, θ))
    (hpos : 0 < lin ∧ 0 < lout ∧ ∀ i, 0 < θ i) :
    lin = ppMleIn A b (thetaHat θ b) ∧ lout = ppMleOut A b (thetaHat θ b) ∧
      ∀ i, θ i = degree A i / ppBracket A b (thetaHat θ b) (b i) := by
  obtain ⟨hlin, hlout, hθ⟩ := hpos
  have hY := thetaHatSq_pos hθ hb hB
  have hX := thetaHatCross_pos hθ hb hB
  have hθh := thetaHat_pos hθ hb
  -- the log-likelihood is maximal at `(λ_in, λ_out, θ)` among positive parameters
  have hmaxL : ∀ (lin' lout' : ℝ) (θ' : Fin N → ℝ), 0 < lin' → 0 < lout' → (∀ j, 0 < θ' j) →
      ppLogLik A b lin' lout' θ' ≤ ppLogLik A b lin lout θ := by
    intro lin' lout' θ' h1 h2 h3
    have := isMaxOn_iff.mp hmax (lin', lout', θ') ⟨h1, h2, h3⟩
    simp only at this
    rw [ppLikelihood_eq_exp A b h1 h2 h3, ppLikelihood_eq_exp A b hlin hlout hθ] at this
    exact Real.exp_le_exp.mp this
  -- Eq. (7): the derivative in `λ_in` vanishes
  have h7 : lin = ppMleIn A b (thetaHat θ b) := by
    have hloc : IsLocalMax (fun t => ppLogLik A b t lout θ) lin := by
      filter_upwards [Ioi_mem_nhds hlin] with t ht using hmaxL t lout θ ht hlout hθ
    have h1 := (((hasDerivAt_id' lin).mul_const (thetaHatSq θ b)).div_const 2).neg.add
      ((Real.hasDerivAt_log hlin.ne').const_mul (edgesIn A b : ℝ))
    have hd : HasDerivAt (fun t => ppLogLik A b t lout θ)
        (-(1 * thetaHatSq θ b / 2) + edgesIn A b * lin⁻¹) lin := by
      convert (h1.const_add (-(lout * thetaHatCross θ b) + edgesOut A b * Real.log lout)).add_const
        (∑ j, degree A j * Real.log (θ j) - Real.log (adjFactorial A)) using 1
      funext t
      simp only [ppLogLik, Pi.add_apply, Pi.neg_apply]
      ring
    have h0 := hloc.hasDerivAt_eq_zero hd
    show lin = 2 * edgesIn A b / thetaHatSq θ b
    field_simp at h0 ⊢
    linarith
  -- Eq. (8): the derivative in `λ_out` vanishes
  have h8 : lout = ppMleOut A b (thetaHat θ b) := by
    have hloc : IsLocalMax (fun t => ppLogLik A b lin t θ) lout := by
      filter_upwards [Ioi_mem_nhds hlout] with t ht using hmaxL lin t θ hlin ht hθ
    have h1 := ((hasDerivAt_id' lout).mul_const (thetaHatCross θ b)).neg.add
      ((Real.hasDerivAt_log hlout.ne').const_mul (edgesOut A b : ℝ))
    have hd : HasDerivAt (fun t => ppLogLik A b lin t θ)
        (-(1 * thetaHatCross θ b) + edgesOut A b * lout⁻¹) lout := by
      convert h1.add_const ((-(lin * thetaHatSq θ b / 2) + edgesIn A b * Real.log lin) +
        ∑ j, degree A j * Real.log (θ j) - Real.log (adjFactorial A)) using 1
      funext t
      simp only [ppLogLik, Pi.add_apply, Pi.neg_apply]
      ring
    have h0 := hloc.hasDerivAt_eq_zero hd
    show lout = edgesOut A b / thetaHatCross θ b
    field_simp at h0 ⊢
    linarith
  -- the derivative in `θ_i` vanishes
  have h9 : ∀ i, (degree A i : ℝ) * (θ i)⁻¹ =
      lout * (∑ s with s ≠ b i, thetaHat θ b s) + lin * thetaHat θ b (b i) := by
    intro i
    have hloc : IsLocalMax (fun t => ppLogLik A b lin lout (Function.update θ i t)) (θ i) := by
      filter_upwards [Ioi_mem_nhds (hθ i)] with t ht
      have hpos : ∀ j, 0 < Function.update θ i t j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa using ht
        · simpa [Function.update_of_ne hj] using hθ j
      simpa [Function.update_eq_self] using hmaxL lin lout _ hlin hlout hpos
    have hc := hasDerivAt_cross_update θ b i (θ i)
    have hs := hasDerivAt_sq_update θ b i (θ i)
    have hl := hasDerivAt_logsum_update A θ i (hθ i).ne'
    simp only [Function.update_eq_self] at hc hs
    have hd := ((((hc.const_mul lout).neg.add_const (edgesOut A b * Real.log lout)).add
      (((hs.const_mul lin).div_const 2).neg.add_const (edgesIn A b * Real.log lin))).add
      hl).sub_const (Real.log (adjFactorial A))
    have h0 := hloc.hasDerivAt_eq_zero (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp only [ppLogLik, Pi.add_apply, Pi.neg_apply]))
    rw [cross_deriv_eq] at h0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ite_true] at h0
    norm_num at h0
    linarith
  refine ⟨h7, h8, fun i => ?_⟩
  have hXd : 0 ≤ ∑ s with s ≠ b i, thetaHat θ b s :=
    Finset.sum_nonneg fun s _ => (hθh s).le
  have hbr : ppBracket A b (thetaHat θ b) (b i) =
      lin * thetaHat θ b (b i) + lout * ∑ s with s ≠ b i, thetaHat θ b s := by
    rw [h7, h8]
    unfold ppBracket ppMleIn ppMleOut
    ring
  have hbpos : 0 < lin * thetaHat θ b (b i) + lout * ∑ s with s ≠ b i, thetaHat θ b s := by
    have := mul_pos hlin (hθh (b i))
    have := mul_nonneg hlout.le hXd
    linarith
  rw [hbr, eq_div_iff hbpos.ne']
  have := h9 i
  have hθi := (hθ i).ne'
  field_simp at this
  linarith

/-- **Equation (10)** (`zhang2020:eq10`): at every maximizer, `θ̂*` solves
`θ̂*_r = e_r [2 e_in θ̂*_r / ∑_s θ̂*_s² + e_out ∑_{s ≠ r} θ̂*_s / ∑_{s<t} θ̂*_s θ̂*_t]^{-1}`. -/
theorem eq10 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (hB : 2 ≤ B) (lin lout : ℝ) (θ : Fin N → ℝ)
    (hmax : IsMaxOn (fun p : ℝ × ℝ × (Fin N → ℝ) => ppLikelihood A p.1 p.2.1 p.2.2 b)
      {p | 0 < p.1 ∧ 0 < p.2.1 ∧ ∀ i, 0 < p.2.2 i} (lin, lout, θ))
    (hpos : 0 < lin ∧ 0 < lout ∧ ∀ i, 0 < θ i) (r : Fin B) :
    thetaHat θ b r = blockDegree A b r / ppBracket A b (thetaHat θ b) r := by
  obtain ⟨-, -, h9⟩ := eq7_eq8_eq9 A b hb hB lin lout θ hmax hpos
  have h : ∀ i ∈ univ.filter (fun i => b i = r),
      θ i = degree A i / ppBracket A b (thetaHat θ b) r := by
    intro i hi
    rw [h9 i, (Finset.mem_filter.mp hi).2]
  rw [thetaHat, Finset.sum_congr rfl h, ← Finset.sum_div]
  congr 1
  unfold blockDegree
  push_cast
  rfl

/-- The bracket of Eq. (10) at a constant `θ̂ = c`: `2 E / (B c)`. -/
private lemma ppBracket_const (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (c : ℝ) (hc : c ≠ 0) (r : Fin B) :
    ppBracket A b (fun _ => c) r = 2 * numEdges A / (B * c) := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by linarith
  have hsq : ∑ _s : Fin B, c ^ 2 = B * c ^ 2 := by simp
  have hne : ∑ s with s ≠ r, c = (B - 1) * c := by
    rw [Finset.sum_const, Finset.filter_ne' univ r, Finset.card_erase_of_mem (mem_univ r)]
    simp [Nat.cast_sub (by omega : 1 ≤ B)]
  have hpairs : ∑ s : Fin B, ∑ t with s < t, c * c = B * (B - 1) / 2 * c ^ 2 := by
    rw [Fin.sum_pairs_lt_const, sq]
  have h6 : (edgesIn A b : ℝ) + edgesOut A b = numEdges A := by exact_mod_cast eq6 A hA b
  simp only [ppBracket]
  rw [hsq, hne, hpairs, ← h6]
  field_simp

/-- **Uniform groups leave `θ̂` free up to a constant** (`zhang2020:uniform-freedom`, Section II,
after Eq. (10)): if every group has `e_r = 2E/B`, every constant `θ̂_r = c > 0` solves the system of
Eq. (10). The network has an edge: for `E = 0` the right side of Eq. (10) is `0 ⋅ 0⁻¹`. -/
theorem uniform_solves_eq10 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (hE : 0 < numEdges A) (huni : ∀ r, B * blockDegree A b r = 2 * numEdges A)
    (c : ℝ) (hc : 0 < c) (r : Fin B) :
    c = blockDegree A b r / ppBracket A b (fun _ => c) r := by
  have hE' : (0 : ℝ) < numEdges A := by exact_mod_cast hE
  have hu : (B : ℝ) * blockDegree A b r = 2 * numEdges A := by exact_mod_cast huni r
  have hB0 : (B : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    positivity
  rw [ppBracket_const A hA b hB c hc.ne' r]
  field_simp
  linear_combination -hu

/-- **Equation (11)** (`zhang2020:eq:mle_theta_alt`): for imposed `θ̂ = c > 0` and given rates,
`θ*_i = k_i θ̂_{b_i} / e_{b_i}` maximizes the likelihood of Eq. (5) among the `θ ≥ 0` with
`θ̂ = c`. The paper prints `θ̂_r` for `θ̂_{b_i}`. In a group with `e_r = 0` the printed `θ*_i` is
`0/0`; there `θ*_i = 0`, outside the constraint, and every `θ` of the group gives the same
likelihood.

Departure from the paper: the paper obtains Eq. (11) by putting the imposed `θ̂` into Eq. (9), which
gives `θ_i = k_i` over the bracket of Eq. (9) and meets the constraint only when `θ̂` solves
Eq. (10). The proof shows that `θ*` maximizes the likelihood under the constraint, by Gibbs'
inequality, `∑_{i ∈ r} k_i ln θ_i ≤ ∑_{i ∈ r} k_i ln θ*_i` under `∑_{i ∈ r} θ_i = θ̂_r`. -/
theorem eq11 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ)
    (hc : ∀ r, 0 < c r) (lin lout : ℝ) (hin : 0 ≤ lin) (hout : 0 ≤ lout) (θ : Fin N → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (hθc : ∀ r, thetaHat θ b r = c r) :
    ppLikelihood A lin lout θ b ≤ ppLikelihood A lin lout (mleTheta A b c) b := by
  have hX : thetaHatCross (mleTheta A b c) b ≤ thetaHatCross θ b := by
    unfold thetaHatCross
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
    obtain ⟨h0r, hr⟩ := thetaHat_mleTheta_le A b c hc r
    obtain ⟨h0s, hs⟩ := thetaHat_mleTheta_le A b c hc s
    rw [hθc r, hθc s]
    exact mul_le_mul hr hs h0s (hc r).le
  have hY : thetaHatSq (mleTheta A b c) b ≤ thetaHatSq θ b := by
    unfold thetaHatSq
    refine Finset.sum_le_sum fun r _ => ?_
    obtain ⟨h0r, hr⟩ := thetaHat_mleTheta_le A b c hc r
    rw [hθc r]
    exact pow_le_pow_left₀ h0r hr 2
  have hT := gibbs A b c hc θ hθ hθc
  have hT0 : 0 ≤ ∏ i, θ i ^ degree A i := Finset.prod_nonneg fun i _ => pow_nonneg (hθ i) _
  have e1 : Real.exp (-(lout * thetaHatCross θ b)) ≤
      Real.exp (-(lout * thetaHatCross (mleTheta A b c) b)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hX hout))
  have e2 : Real.exp (-(lin * thetaHatSq θ b / 2)) ≤
      Real.exp (-(lin * thetaHatSq (mleTheta A b c) b / 2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hY hin) zero_le_two))
  unfold ppLikelihood
  apply div_le_div_of_nonneg_right _ (cast_adjFactorial_pos A).le
  gcongr ?_ * _ * ?_ * _ * ?_

/-- **Equations (12) and (13)** (`zhang2020:eq12`, `zhang2020:eq13`): the expected degree of node
`i` under the planted partition model is
`∑_j θ_i θ_j [λ_in δ_{b_i,b_j} + λ_out (1 - δ_{b_i,b_j})] = θ_i [θ̂_{b_i} λ_in + λ_out ∑_{r ≠ b_i} θ̂_r]`. -/
theorem eq12_eq13 (lin lout : ℝ) (hin : 0 ≤ lin) (hout : 0 ≤ lout) (θ : Fin N → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) (i : Fin N) :
    dcsbmMean (fun A => (degree A i : ℝ)) (ppRates lin lout) θ b =
        ∑ j, θ i * θ j * ppRates lin lout (b i) (b j) ∧
      ∑ j, θ i * θ j * ppRates lin lout (b i) (b j) =
        θ i * (thetaHat θ b (b i) * lin + lout * ∑ r with r ≠ b i, thetaHat θ b r) := by
  refine ⟨dcsbmMean_degree _ (ppRates_nonneg hin hout) (ppRates_symm lin lout) θ hθ b i, ?_⟩
  rw [← Finset.sum_fiberwise univ b]
  have h : ∀ s, ∑ j with b j = s, θ i * θ j * ppRates lin lout (b i) (b j) =
      θ i * (ppRates lin lout (b i) s * thetaHat θ b s) := by
    intro s
    rw [thetaHat, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
    ring
  rw [Finset.sum_congr rfl fun s _ => h s, ← Finset.mul_sum, sum_ppRates_mul]
  ring

/-- **Equation (14)** (`zhang2020:eq14`): at the estimates of Eqs. (11), (7) and (8) for imposed
`θ̂ = c`, the expected degree of node `i` is `k_i θ̂_{b_i} / e_{b_i}` times the bracket of Eq. (9).
The paper prints `e_r` for `e_{b_i}`. -/
theorem eq14 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (c : Fin B → ℝ) (hc : ∀ r, 0 < c r)
    (he : ∀ r, 0 < blockDegree A b r) (i : Fin N) :
    dcsbmMean (fun A' => (degree A' i : ℝ)) (ppRates (ppMleIn A b c) (ppMleOut A b c))
        (mleTheta A b c) b =
      degree A i * c (b i) / blockDegree A b (b i) * ppBracket A b c (b i) := by
  have hin : 0 ≤ ppMleIn A b c := by
    unfold ppMleIn
    exact div_nonneg (by positivity) (Finset.sum_nonneg fun r _ => sq_nonneg _)
  have hout : 0 ≤ ppMleOut A b c := by
    unfold ppMleOut
    exact div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun s _ => mul_nonneg (hc r).le (hc s).le)
  have h := eq12_eq13 _ _ hin hout (mleTheta A b c) (mleTheta_nonneg A b c hc) b i
  have hth : ∀ r, thetaHat (mleTheta A b c) b r = c r := fun r => thetaHat_mleTheta A b c r (he r)
  rw [h.1, h.2]
  simp only [hth]
  unfold mleTheta ppBracket ppMleIn ppMleOut
  ring

/-- **The fitted model reproduces the degrees in expectation exactly when `θ̂` solves Eq. (10)**
(`zhang2020:degrees-in-expectation`, Section II, after Eq. (14)): for imposed `θ̂ = c > 0`, at least
two groups and `e_r > 0` in every group, `⟨k_i⟩ = k_i` for all `i` if and only if `c` solves the
system of Eq. (10). -/
theorem degrees_in_expectation_iff (A : Fin N → Fin N → ℕ)
    (b : Fin N → Fin B) (c : Fin B → ℝ) (hc : ∀ r, 0 < c r)
    (he : ∀ r, 0 < blockDegree A b r) :
    (∀ i, dcsbmMean (fun A' => (degree A' i : ℝ)) (ppRates (ppMleIn A b c) (ppMleOut A b c))
        (mleTheta A b c) b = degree A i) ↔
      ∀ r, c r = blockDegree A b r / ppBracket A b c r := by
  simp only [eq14 A b c hc he]
  constructor
  · intro h r
    obtain ⟨i, hi, hk⟩ : ∃ i, b i = r ∧ 0 < degree A i := by
      by_contra hcon
      push Not at hcon
      have : blockDegree A b r = 0 :=
        Finset.sum_eq_zero fun i hi => Nat.le_zero.mp (hcon i (Finset.mem_filter.mp hi).2)
      exact (he r).ne' this
    subst hi
    have hk' : (0 : ℝ) < degree A i := by exact_mod_cast hk
    have he' : (0 : ℝ) < blockDegree A b (b i) := by exact_mod_cast he (b i)
    have h1 := h i
    rw [div_mul_eq_mul_div, div_eq_iff he'.ne'] at h1
    have h2 : c (b i) * ppBracket A b c (b i) = blockDegree A b (b i) :=
      mul_left_cancel₀ hk'.ne' (by linarith)
    have hbr : ppBracket A b c (b i) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h2
      exact he'.ne' h2.symm
    rw [eq_div_iff hbr, h2]
  · intro h i
    have hr := h (b i)
    have hbr : ppBracket A b c (b i) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hr
      exact (hc (b i)).ne' hr
    have he' : (0 : ℝ) < blockDegree A b (b i) := by exact_mod_cast he (b i)
    have h2 : c (b i) * ppBracket A b c (b i) = blockDegree A b (b i) := by
      rw [hr]
      field_simp
    rw [div_mul_eq_mul_div, mul_assoc, h2]
    field_simp

/-- **With a constant imposed `θ̂`, the degrees are reproduced exactly for uniform groups**
(`zhang2020:degrees-in-expectation`, Section II, after Eq. (14)): for `θ̂_r = c` the same for every
group, `⟨k_i⟩ = k_i` for all `i` if and only if `e_r = 2E/B` for every group. -/
theorem degrees_in_expectation_const_iff (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (hB : 2 ≤ B) (c : ℝ) (hc : 0 < c) (he : ∀ r, 0 < blockDegree A b r) :
    (∀ i, dcsbmMean (fun A' => (degree A' i : ℝ))
        (ppRates (ppMleIn A b fun _ => c) (ppMleOut A b fun _ => c)) (mleTheta A b fun _ => c) b =
        degree A i) ↔
      ∀ r, B * blockDegree A b r = 2 * numEdges A := by
  rw [degrees_in_expectation_iff A b (fun _ => c) (fun _ => hc) he]
  simp only [ppBracket_const A hA b hB c hc.ne']
  refine forall_congr' fun r => ?_
  have hB0 : (B : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    positivity
  have he' : (0 : ℝ) < blockDegree A b r := by exact_mod_cast he r
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast
  rcases eq_or_ne (numEdges A : ℝ) 0 with hE | hE
  · rw [hE]
    simp only [mul_zero, zero_div, div_zero]
    constructor
    · intro h0
      exact absurd h0 hc.ne'
    · intro h0
      exact absurd h0 (mul_pos (by positivity) he').ne'
  · rw [eq_div_iff (by positivity)]
    constructor
    · intro h0
      field_simp at h0
      linarith
    · intro h0
      field_simp
      linarith

end Zhang2020
