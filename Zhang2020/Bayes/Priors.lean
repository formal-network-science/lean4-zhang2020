module

public import Zhang2020.PlantedPartition
public import Zhang2020.BlockCounts
public import Zhang2020.Basic.Analysis.SpecialFunctions.PowMulExp
public import Zhang2020.Bayes.SimplexPrior
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Zhang2020.Basic.Combinatorics.Compositions
import NetworkScience.ForMathlib.Probability.PoissonSplitting

/-! # Section III: the priors of the Bayesian planted partition model

The posterior over partitions (Eq. (20)), the prior on partitions (Eq. (22)), and the priors on the
parameters of the planted partition model (Eqs. (23) to (26)), with the meaning that the paper gives
them. -/

@[expose] public section

namespace Zhang2020

open Finset MeasureTheory

variable {N B : ℕ}

/-- A labelled partition of the nodes into `B` nonempty groups, `1 ≤ B ≤ N` (or `B = 0` when
`N = 0`): the space of the posterior of Eq. (20). -/
abbrev LabelledPartition (N : ℕ) : Type :=
  Σ B : Fin (N + 1), {b : Fin N → Fin B // Function.Surjective b}

/-- The prior on partitions, Eq. (22) (`zhang2020:eq:bprior`):
`P(b) = ∏_r n_r! / N! ⋅ C(N-1, B-1)^{-1} ⋅ 1/N`, with `B = B(b)` for a surjective `b`
(Ref. [24], Peixoto 2017). -/
noncomputable def partitionPrior (b : Fin N → Fin B) : ℝ :=
  (∏ r, ((groupSize b r).factorial : ℝ)) / N.factorial / ((N - 1).choose (B - 1) : ℝ) / N

/-- The surjective maps `b : Fin N → Fin B` (`B ≥ 1`), weighted by `∏_r n_r! / N!`, add up to the
number `C(N - 1, B - 1)` of compositions of `N` into `B` positive parts: the maps with group sizes
`n`, all surjective when `n` is positive, number `N! / ∏_r n_r!`. -/
private lemma sum_surjective_prod_factorial_div (hB : 0 < B) (hN : 0 < N) :
    ∑ b : {b : Fin N → Fin B // Function.Surjective b},
        (∏ r, ((groupSize b.1 r).factorial : ℝ)) / N.factorial =
      ((N - 1).choose (B - 1) : ℝ) := by
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  rw [← Finset.sum_subtype (univ.filter fun b : Fin N → Fin B => Function.Surjective b)
    (fun b => by simp) (fun b => (∏ r, ((groupSize b r).factorial : ℝ)) / N.factorial)]
  -- the maps by their group sizes, a composition of `N`
  have hmaps : ∀ b ∈ univ.filter fun b : Fin N → Fin B => Function.Surjective b,
      (fun r => groupSize b r) ∈
        {x ∈ piAntidiag (univ : Finset (Fin B)) N | ∀ r, 0 < x r} := by
    intro b hb
    have hb' : Function.Surjective b := (mem_filter.1 hb).2
    refine mem_filter.2 ⟨mem_piAntidiag.2 ⟨?_, fun r _ => mem_univ r⟩,
      fun r => groupSize_pos_of_surjective hb' r⟩
    have h := (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ) (f := b)
      fun i _ => mem_univ (b i)).symm
    rw [card_univ, Fintype.card_fin] at h
    exact h
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ x ∈ {x ∈ piAntidiag (univ : Finset (Fin B)) N | ∀ r, 0 < x r},
      ∑ b ∈ univ.filter (fun b : Fin N → Fin B => Function.Surjective b) with
          (fun r => groupSize b r) = x,
        (∏ r, ((groupSize b r).factorial : ℝ)) / N.factorial = 1 := by
    intro x hx
    obtain ⟨hxs, hxpos⟩ := mem_filter.1 hx
    have hxsum : ∑ r, x r = N := (mem_piAntidiag.1 hxs).1
    -- the maps with group sizes `x` are surjective
    have hset : (univ.filter fun b : Fin N → Fin B => Function.Surjective b).filter
        (fun b => (fun r => groupSize b r) = x) =
          univ.filter fun b : Fin N → Fin B => ProbabilityTheory.countVec b = x := by
      ext b
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        refine ⟨fun r => ?_, h⟩
        have hpos : 0 < groupSize b r := by
          rw [show groupSize b r = x r from congrFun h r]
          exact hxpos r
        obtain ⟨i, hi⟩ := card_pos.1 hpos
        exact ⟨i, (mem_filter.1 hi).2⟩
    have hconst : ∀ b ∈ univ.filter fun b : Fin N → Fin B => ProbabilityTheory.countVec b = x,
        (∏ r, ((groupSize b r).factorial : ℝ)) / N.factorial =
          (∏ r, ((x r).factorial : ℝ)) / N.factorial := by
      intro b hb
      have h : ProbabilityTheory.countVec b = x := (mem_filter.1 hb).2
      rw [← h]
      rfl
    rw [hset, sum_congr rfl hconst, sum_const, ProbabilityTheory.card_countVec_eq,
      ite_eq_left hxsum, nsmul_eq_mul]
    have hspec := Nat.multinomial_spec univ x
    rw [hxsum] at hspec
    have hN0 : (N.factorial : ℝ) ≠ 0 := by positivity
    rw [← hspec]
    push_cast
    have hp : (∏ r, ((x r).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun r _ => by positivity
    have hm : (Nat.multinomial univ x : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos univ x).ne'
    field_simp
  have hc := card_piAntidiag_univ_filter_pos (ι := Fin B) hN
  rw [Fintype.card_fin] at hc
  rw [sum_congr rfl hfib, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (by convert hc)

/-- **Equation (22)** (`zhang2020:eq:bprior`): the prior on partitions is a probability distribution
on the labelled partitions into nonempty groups (Ref. [24], Peixoto 2017).

Proof: Peixoto (2017)'s argument: the surjective maps `b` into `B` groups with sizes `n` number
`N! / ∏_r n_r!`, the sizes `n` are a composition of `N` into `B` positive parts, of which there are
`C(N - 1, B - 1)`, so that the prior adds up to `1 / N` for each `B`, and `B` runs over `1, …, N`. -/
theorem eq22_sum (hN : 0 < N) :
    ∑ p : LabelledPartition N, partitionPrior p.2.1 = 1 := by
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  -- no partition into `0` groups of `N ≥ 1` nodes
  have h0 : ∑ b : {b : Fin N → Fin ((0 : Fin (N + 1)) : ℕ) // Function.Surjective b},
      partitionPrior b.1 = 0 := by
    have : IsEmpty {b : Fin N → Fin ((0 : Fin (N + 1)) : ℕ) // Function.Surjective b} :=
      ⟨fun b => (b.1 ⟨0, hN⟩).elim0⟩
    exact Finset.sum_of_isEmpty _
  -- each `B = 1, …, N` contributes `1 / N`
  have h1 : ∀ i : Fin N, ∑ b : {b : Fin N → Fin ((i.succ : Fin (N + 1)) : ℕ) //
      Function.Surjective b}, partitionPrior b.1 = 1 / N := by
    intro i
    have hB : 0 < ((i.succ : Fin (N + 1)) : ℕ) := by simp
    have hBN : ((i.succ : Fin (N + 1)) : ℕ) ≤ N := by
      simp only [Fin.val_succ]
      exact i.isLt
    unfold partitionPrior
    rw [← Finset.sum_div, ← Finset.sum_div, sum_surjective_prod_factorial_div hB hN]
    have hC : (((N - 1).choose (((i.succ : Fin (N + 1)) : ℕ) - 1) : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [div_self hC]
  rw [h0, zero_add, sum_congr rfl fun i _ => h1 i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- The posterior of Eq. (20) (`zhang2020:eq:posterior`), `P(b | A) = P(A | b) P(b) / P(A)` with the
evidence `P(A) = ∑_b P(A | b) P(b)`, for a marginal likelihood `lik` on the labelled partitions. -/
noncomputable def posterior (lik : LabelledPartition N → ℝ) (p : LabelledPartition N) : ℝ :=
  lik p * partitionPrior p.2.1 / ∑ q, lik q * partitionPrior q.2.1

/-- **Equation (20)** (`zhang2020:eq:posterior`): the posterior is a probability distribution on the
partitions when the evidence is positive. -/
theorem eq20_sum (lik : LabelledPartition N → ℝ)
    (hev : 0 < ∑ q, lik q * partitionPrior q.2.1) :
    ∑ p, posterior lik p = 1 := by
  unfold posterior
  rw [← Finset.sum_div, div_self hev.ne']

/-- **Equation (24)** (`zhang2020:eq24`): the prior on `θ` is a probability distribution, carried by
the `θ ≥ 0` with `θ̂_r = 1` in every nonempty group. -/
theorem eq24 (b : Fin N → Fin B) :
    IsProbabilityMeasure (thetaPrior b) ∧
      ∀ᵐ θ ∂(thetaPrior b), (∀ i, 0 ≤ θ i) ∧ ∀ r, 0 < groupSize b r → thetaHat θ b r = 1 :=
  ⟨⟨thetaPrior_univ b⟩, ae_thetaPrior b⟩

/-- The exponential density of mean `m` on `(0, ∞)`, `e^{-x/m}/m`. The priors of Eqs. (25) and (26)
are `P(λ_in | λ̄) = expDensity (2 λ̄)` and `P(λ_out | λ̄) = expDensity λ̄`. -/
noncomputable def expDensity (m x : ℝ) : ℝ :=
  Real.exp (-x / m) / m

/-- **Equations (25) and (26)** (`zhang2020:eq25`): the exponential priors are probability densities
on `(0, ∞)`, of means `m`. -/
theorem eq25_eq26 (m : ℝ) (hm : 0 < m) :
    ∫ x in Set.Ioi 0, expDensity m x = 1 ∧ ∫ x in Set.Ioi 0, x * expDensity m x = m :=
  ⟨Real.integral_exp_neg_div_div_Ioi hm, Real.integral_mul_exp_neg_div_div_Ioi hm⟩

/-- **The meaning of the parameters under `θ̂_r = 1`** (`zhang2020:interpretation`, Section III,
after Eq. (23)): `B λ_in` is twice the expected number of edges inside the groups, and
`C(B,2) λ_out` the expected number of edges between them. The paper prints `C(B,2) λ_in` for the
second. -/
theorem interpretation (lin lout : ℝ) (hin : 0 ≤ lin) (hout : 0 ≤ lout) (θ : Fin N → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) (h1 : ∀ r, thetaHat θ b r = 1) :
    B * lin = 2 * dcsbmMean (fun A => (edgesIn A b : ℝ)) (ppRates lin lout) θ b ∧
      (B.choose 2 : ℝ) * lout = dcsbmMean (fun A => (edgesOut A b : ℝ)) (ppRates lin lout) θ b := by
  obtain ⟨h_in, h_out⟩ := mean_edgesIn_edgesOut lin lout hin hout θ hθ b
  rw [h_in, h_out, thetaHatSq_eq_of_thetaHat_eq_one h1, thetaHatCross_eq_of_thetaHat_eq_one h1]
  constructor <;> ring

/-- A function with a nonzero sum is summable. -/
private lemma summable_of_tsum_ne_zero {α : Type*} {f : α → ℝ} (h : ∑' a, f a ≠ 0) :
    Summable f := by
  by_contra hs
  exact h (tsum_eq_zero_of_not_summable hs)

/-- With `θ̂_r = 1`, the mean of `E` under the planted partition model is
`λ_in B / 2 + λ_out C(B, 2)`, the sum of the two means of Eq. (6). -/
private lemma mean_numEdges_of_one {lin lout : ℝ} (hin : 0 < lin) (hout : 0 < lout)
    {θ : Fin N → ℝ} (hθ : ∀ i, 0 ≤ θ i) {b : Fin N → Fin B} (h1 : ∀ r, thetaHat θ b r = 1) :
    dcsbmMean (fun A => (numEdges A : ℝ)) (ppRates lin lout) θ b =
      lin * B / 2 + lout * B.choose 2 := by
  obtain ⟨h_in, h_out⟩ := mean_edgesIn_edgesOut lin lout hin.le hout.le θ hθ b
  rw [thetaHatSq_eq_of_thetaHat_eq_one h1] at h_in
  rw [thetaHatCross_eq_of_thetaHat_eq_one h1] at h_out
  unfold dcsbmMean at *
  have hsplit : ∀ A : {A : Fin N → Fin N → ℕ // IsMultigraph A},
      (numEdges A.1 : ℝ) * dcsbmLikelihood A.1 (ppRates lin lout) θ b =
        (edgesIn A.1 b : ℝ) * dcsbmLikelihood A.1 (ppRates lin lout) θ b +
          (edgesOut A.1 b : ℝ) * dcsbmLikelihood A.1 (ppRates lin lout) θ b := by
    intro A
    rw [← eq6 A.1 A.2 b]
    push_cast
    ring
  simp_rw [hsplit]
  -- With at most one group, no edge is between groups.
  have hout0 : B ≤ 1 → ∀ A : Fin N → Fin N → ℕ, edgesOut A b = 0 := by
    intro hB A
    have : Subsingleton (Fin B) := Fin.subsingleton_iff_le_one.2 hB
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [Subsingleton.elim (b i) (b j)]
  have hs_out : Summable fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} =>
      (edgesOut A.1 b : ℝ) * dcsbmLikelihood A.1 (ppRates lin lout) θ b := by
    rcases le_or_gt B 1 with hB | hB
    · simp [hout0 hB]
    · refine summable_of_tsum_ne_zero ?_
      rw [h_out]
      have : 0 < B.choose 2 := Nat.choose_pos hB
      positivity
  have hs_in : Summable fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} =>
      (edgesIn A.1 b : ℝ) * dcsbmLikelihood A.1 (ppRates lin lout) θ b := by
    rcases Nat.eq_zero_or_pos B with hB | hB
    · -- With no group there is no node, and no edge.
      subst hB
      have : IsEmpty (Fin N) := ⟨fun i => (b i).elim0⟩
      simp [edgesIn]
    · refine summable_of_tsum_ne_zero ?_
      rw [h_in]
      have : (0 : ℝ) < B := by exact_mod_cast hB
      positivity
  rw [hs_in.tsum_add hs_out, h_in, h_out]

/-- **The expected number of edges under the priors** (`zhang2020:lambda-bar-mean`, Section III,
after Eq. (26)): with `θ̂_r = 1`, the mean of `E` under the priors of Eqs. (25) and (26) is
`⟨E⟩ = λ̄ B (B + 1) / 2`, so `λ̄ = 2 ⟨E⟩ / (B (B + 1))`. -/
theorem prior_mean_numEdges (lbar : ℝ) (hl : 0 < lbar) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (b : Fin N → Fin B) (h1 : ∀ r, thetaHat θ b r = 1) :
    ∫ lin in Set.Ioi 0, ∫ lout in Set.Ioi 0,
        dcsbmMean (fun A => (numEdges A : ℝ)) (ppRates lin lout) θ b *
          expDensity (2 * lbar) lin * expDensity lbar lout =
      lbar * B * (B + 1) / 2 := by
  have h2l : 0 < 2 * lbar := by positivity
  have hi0 : ∀ {m : ℝ}, 0 < m → IntegrableOn (expDensity m) (Set.Ioi 0) :=
    fun hm => Real.integrableOn_exp_neg_div_div_Ioi hm
  have hi1 : ∀ {m : ℝ}, 0 < m → IntegrableOn (fun x => x * expDensity m x) (Set.Ioi 0) :=
    fun hm => Real.integrableOn_mul_exp_neg_div_div_Ioi hm
  have hinner : ∀ lin ∈ Set.Ioi (0 : ℝ), ∫ lout in Set.Ioi 0,
      dcsbmMean (fun A => (numEdges A : ℝ)) (ppRates lin lout) θ b * expDensity (2 * lbar) lin *
        expDensity lbar lout =
        B / 2 * (lin * expDensity (2 * lbar) lin) +
          lbar * B.choose 2 * expDensity (2 * lbar) lin := by
    intro lin hlin
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun lout =>
      (lin * B / 2 * expDensity (2 * lbar) lin) * expDensity lbar lout +
        (B.choose 2 * expDensity (2 * lbar) lin) * (lout * expDensity lbar lout))]
    · rw [integral_add ((hi0 hl).const_mul _) ((hi1 hl).const_mul _), integral_const_mul,
        integral_const_mul, (eq25_eq26 lbar hl).1, (eq25_eq26 lbar hl).2]
      ring
    · intro lout hlout
      simp only
      rw [mean_numEdges_of_one hlin hlout hθ h1]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_add ((hi1 h2l).const_mul _) ((hi0 h2l).const_mul _), integral_const_mul,
    integral_const_mul, (eq25_eq26 _ h2l).1, (eq25_eq26 _ h2l).2, Nat.cast_choose_two ℝ B]
  ring

/-- **The relation `λ̄ = 2 ⟨E⟩ / B²` of the paper does not hold** (`zhang2020:lambda-bar-mean`): for
`B ≥ 1` groups and `λ̄ > 0`, `⟨E⟩ = λ̄ B (B + 1) / 2` gives `2 ⟨E⟩ / B² = λ̄ (B + 1)/B ≠ λ̄`. -/
theorem lambda_bar_ne (lbar : ℝ) (hl : 0 < lbar) (hB : 1 ≤ B) :
    2 * (lbar * B * (B + 1) / 2) / (B : ℝ) ^ 2 ≠ lbar := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [Ne, div_eq_iff (by positivity)]
  intro h
  have : lbar * B = 0 := by linear_combination h
  exact (mul_pos hl hB').ne' this

end Zhang2020
