module

public import Zhang2020.PlantedPartition
import Zhang2020.BlockCounts
import Zhang2020.Witnesses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-! # Section II A: statistical inference and modularity maximization

The likelihood of the planted partition model rewritten around the generalized modularity
(Eqs. (15) to (19)), the equivalence of Refs. [20, 21] at fixed rates, and the two observations of
the paper on how far it goes. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- `μ = ln λ_in - ln λ_out`, Eq. (16) (`zhang2020:eq:mu_gamma`). -/
noncomputable def muRes (lin lout : ℝ) : ℝ :=
  Real.log lin - Real.log lout

/-- `γ = (λ_in - λ_out) / (ln λ_in - ln λ_out)`, Eq. (16) (`zhang2020:eq:mu_gamma`). -/
noncomputable def gammaRes (lin lout : ℝ) : ℝ :=
  (lin - lout) / (Real.log lin - Real.log lout)

/-- `θ*_i = k_i / √(2E)`, the estimate of Eq. (11) under the constraint of Eq. (17). -/
noncomputable def thetaStar (A : Fin N → Fin N → ℕ) (i : Fin N) : ℝ :=
  degree A i / Real.sqrt (2 * numEdges A)

/-- The constant of Eq. (18), which depends on the multigraph alone:
`∑_i k_i ln(k_i/√(2E)) - ln(∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def logConst (A : Fin N → Fin N → ℕ) : ℝ :=
  ∑ i, degree A i * Real.log (thetaStar A i) - Real.log (adjFactorial A)

/-- `μ γ = λ_in - λ_out` for positive rates, also when `λ_in = λ_out` (then `μ = γ = 0`). -/
private theorem muRes_mul_gammaRes {lin lout : ℝ} (hin : 0 < lin) (hout : 0 < lout) :
    muRes lin lout * gammaRes lin lout = lin - lout := by
  unfold muRes gammaRes
  by_cases h : Real.log lin - Real.log lout = 0
  · have : lin = lout := Real.log_injOn_pos hin hout (by linarith)
    simp [this]
  · field_simp

private theorem pow_degree_pos (A : Fin N → Fin N → ℕ) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθk : ∀ i, θ i = 0 → degree A i = 0) (i : Fin N) : 0 < θ i ^ degree A i := by
  rcases (hθ i).lt_or_eq with h | h
  · exact pow_pos h _
  · rw [← h, hθk i h.symm, pow_zero]; exact one_pos

private theorem prod_pow_degree_pos (A : Fin N → Fin N → ℕ) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθk : ∀ i, θ i = 0 → degree A i = 0) : 0 < ∏ i, θ i ^ degree A i :=
  Finset.prod_pos fun i _ => pow_degree_pos A θ hθ hθk i

/-- The likelihood of Eq. (5) is positive for positive rates and a `θ ≥ 0` that vanishes only at
nodes of degree zero. -/
private theorem ppLikelihood_pos (A : Fin N → Fin N → ℕ) {lin lout : ℝ} (hin : 0 < lin)
    (hout : 0 < lout) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθk : ∀ i, θ i = 0 → degree A i = 0) (b : Fin N → Fin B) :
    0 < ppLikelihood A lin lout θ b := by
  unfold ppLikelihood
  have := prod_pow_degree_pos A θ hθ hθk
  have := cast_adjFactorial_pos A
  positivity

/-- The logarithm of Eq. (5), term by term. -/
private theorem log_ppLikelihood (A : Fin N → Fin N → ℕ) {lin lout : ℝ} (hin : 0 < lin)
    (hout : 0 < lout) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθk : ∀ i, θ i = 0 → degree A i = 0) (b : Fin N → Fin B) :
    Real.log (ppLikelihood A lin lout θ b) =
      -(lout * thetaHatCross θ b) + edgesOut A b * Real.log lout - lin * thetaHatSq θ b / 2 +
        edgesIn A b * Real.log lin + ∑ i, degree A i * Real.log (θ i) -
        Real.log (adjFactorial A) := by
  have hp := prod_pow_degree_pos A θ hθ hθk
  have hf := cast_adjFactorial_pos A
  have hlogprod : Real.log (∏ i, θ i ^ degree A i) = ∑ i, degree A i * Real.log (θ i) := by
    rw [Real.log_prod (fun i _ => (pow_degree_pos A θ hθ hθk i).ne')]
    simp only [Real.log_pow]
  unfold ppLikelihood
  rw [Real.log_div (by positivity) hf.ne', Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp, Real.log_pow,
    Real.log_pow, hlogprod]
  ring

private theorem thetaHatSq_eq_sum_sum_ite (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    thetaHatSq θ b = ∑ i, ∑ j, if b i = b j then θ i * θ j else 0 :=
  Fin.sum_sq_sum_fiberwise b θ

/-- `∑_{r<s} θ̂_r θ̂_s = ((∑_i θ_i)² - ∑_r θ̂_r²)/2`. -/
private theorem thetaHatCross_eq_sq_sub (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    thetaHatCross θ b = ((∑ i, θ i) ^ 2 - thetaHatSq θ b) / 2 := by
  rw [thetaHatCross, Fin.sum_pairs_lt_mul, thetaHatSq]
  simp only [thetaHat, Finset.sum_fiberwise]

private theorem cast_sum_sum_ite_eq_two_mul_edgesIn (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    (∑ i, ∑ j, if b i = b j then (A i j : ℝ) else 0) = 2 * edgesIn A b := by
  have h := sum_sum_ite_eq_two_mul_edgesIn A hA b
  have : ((∑ i, ∑ j, if b i = b j then A i j else 0 : ℕ) : ℝ) = ((2 * edgesIn A b : ℕ) : ℝ) := by
    rw [h]
  push_cast at this
  exact this

/-- Eq. (15) for a `θ ≥ 0` that vanishes only at nodes of degree zero (with `0 ln 0 = 0`). -/
private theorem eq15_of_nonneg (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (lin lout : ℝ)
    (hin : 0 < lin) (hout : 0 < lout) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθk : ∀ i, θ i = 0 → degree A i = 0) (b : Fin N → Fin B) :
    Real.log (ppLikelihood A lin lout θ b) =
      muRes lin lout / 2 * (∑ i, ∑ j, if b i = b j then
          (A i j - gammaRes lin lout * θ i * θ j) else 0) +
        numEdges A * Real.log lout - lout / 2 * (∑ i, θ i) ^ 2 +
        ∑ i, degree A i * Real.log (θ i) - Real.log (adjFactorial A) := by
  have hsplit : (∑ i, ∑ j, if b i = b j then
      ((A i j : ℝ) - gammaRes lin lout * θ i * θ j) else 0) =
      2 * edgesIn A b - gammaRes lin lout * thetaHatSq θ b := by
    rw [← cast_sum_sum_ite_eq_two_mul_edgesIn A hA b, thetaHatSq_eq_sum_sum_ite, Finset.mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h6 : (edgesIn A b : ℝ) + edgesOut A b = numEdges A := by exact_mod_cast eq6 A hA b
  have hmg := muRes_mul_gammaRes hin hout
  rw [log_ppLikelihood A hin hout θ hθ hθk b, hsplit, thetaHatCross_eq_sq_sub, ← h6]
  have : muRes lin lout / 2 * (2 * edgesIn A b - gammaRes lin lout * thetaHatSq θ b) =
      edgesIn A b * (Real.log lin - Real.log lout) - (lin - lout) * thetaHatSq θ b / 2 := by
    rw [← hmg, muRes]; ring
  rw [this]
  ring

/-- **Equation (15)** (`zhang2020:eq15`): for positive parameters,
`ln P(A | λ_in, λ_out, θ, b) = (μ/2) ∑_ij (A_ij - γ θ_i θ_j) δ_{b_i b_j} + E ln λ_out
  - (λ_out/2) (∑_i θ_i)² + ∑_i k_i ln θ_i`, up to the constant `-ln(∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem eq15 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (lin lout : ℝ) (hin : 0 < lin)
    (hout : 0 < lout) (θ : Fin N → ℝ) (hθ : ∀ i, 0 < θ i) (b : Fin N → Fin B) :
    Real.log (ppLikelihood A lin lout θ b) =
      muRes lin lout / 2 * (∑ i, ∑ j, if b i = b j then
          (A i j - gammaRes lin lout * θ i * θ j) else 0) +
        numEdges A * Real.log lout - lout / 2 * (∑ i, θ i) ^ 2 +
        ∑ i, degree A i * Real.log (θ i) - Real.log (adjFactorial A) :=
  eq15_of_nonneg A hA lin lout hin hout θ (fun i => (hθ i).le) (fun i h => absurd h (hθ i).ne') b

private theorem thetaStar_nonneg (A : Fin N → Fin N → ℕ) (i : Fin N) : 0 ≤ thetaStar A i :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

private theorem sqrt_two_mul_numEdges_pos (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A) :
    0 < Real.sqrt (2 * numEdges A) :=
  Real.sqrt_pos.mpr (by positivity)

private theorem degree_eq_zero_of_thetaStar_eq_zero (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A)
    (i : Fin N)
    (h : thetaStar A i = 0) : degree A i = 0 := by
  rw [thetaStar, div_eq_zero_iff] at h
  rcases h with h | h
  · exact_mod_cast h
  · exact absurd h (sqrt_two_mul_numEdges_pos A hE).ne'

private theorem sum_thetaStar (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) : ∑ i, thetaStar A i = Real.sqrt (2 * numEdges A) := by
  have hs := sqrt_two_mul_numEdges_pos A hE
  have hsq : Real.sqrt (2 * numEdges A) ^ 2 = 2 * numEdges A := Real.sq_sqrt (by positivity)
  have hk : (∑ i, (degree A i : ℝ)) = 2 * numEdges A := by
    exact_mod_cast sum_degree_eq_two_mul_numEdges A hA
  simp only [thetaStar, ← Finset.sum_div, hk]
  field_simp
  linarith

private theorem thetaStar_mul_thetaStar (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A)
    (i j : Fin N) :
    thetaStar A i * thetaStar A j = degree A i * degree A j / (2 * numEdges A) := by
  rw [thetaStar, thetaStar, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]

/-- **Equation (17)** (`zhang2020:eq:q_const`): `θ*_i = k_i / √(2E)` meets the constraint
`θ̂_r = e_r / √(2E)`, and it is the estimate of Eq. (11) under that constraint. -/
theorem eq17 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    (∀ r, thetaHat (thetaStar A) b r = blockDegree A b r / Real.sqrt (2 * numEdges A)) ∧
      mleTheta A b (fun r => blockDegree A b r / Real.sqrt (2 * numEdges A)) = thetaStar A := by
  refine ⟨fun r => ?_, funext fun i => ?_⟩
  · simp only [thetaHat, thetaStar, ← Finset.sum_div, blockDegree, Nat.cast_sum]
  · simp only [mleTheta, thetaStar]
    by_cases he : (blockDegree A b (b i) : ℝ) = 0
    · have hk : degree A i = 0 := by
        have := degree_le_blockDegree A b i
        have : blockDegree A b (b i) = 0 := by exact_mod_cast he
        omega
      simp [hk]
    · field_simp

/-- **Equation (18)** (`zhang2020:eq:pre_Q`): at `θ = θ*`,
`ln P(A | λ_in, λ_out, θ*, b) = (μ/2) ∑_ij (A_ij - γ k_i k_j / 2E) δ_{b_i b_j}
  + E (ln λ_out - λ_out)`, up to a constant that depends on the multigraph alone. -/
theorem eq18 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A) (lin lout : ℝ)
    (hin : 0 < lin) (hout : 0 < lout) (b : Fin N → Fin B) :
    Real.log (ppLikelihood A lin lout (thetaStar A) b) =
      muRes lin lout / 2 * (∑ i, ∑ j, if b i = b j then
          (A i j - gammaRes lin lout * degree A i * degree A j / (2 * numEdges A)) else 0) +
        numEdges A * (Real.log lout - lout) + logConst A := by
  rw [eq15_of_nonneg A hA lin lout hin hout (thetaStar A) (thetaStar_nonneg A)
    (degree_eq_zero_of_thetaStar_eq_zero A hE) b, sum_thetaStar A hA hE,
    Real.sq_sqrt (by positivity), logConst]
  have hsum : (∑ i, ∑ j, if b i = b j then
      ((A i j : ℝ) - gammaRes lin lout * thetaStar A i * thetaStar A j) else 0) =
      ∑ i, ∑ j, if b i = b j then
        ((A i j : ℝ) - gammaRes lin lout * degree A i * degree A j / (2 * numEdges A)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_assoc (gammaRes lin lout), thetaStar_mul_thetaStar A hE]; ring
    · rfl
  rw [hsum]
  ring

/-- **Maximizing the likelihood at fixed rates is maximizing the generalized modularity**
(`zhang2020:modularity-equivalence`, Section II A, after Eq. (18)):
`ln P(A | λ_in, λ_out, θ*, b) = μ E Q_γ(A, b) + E (ln λ_out - λ_out) + const`, for every partition
`b` into any number of groups. -/
theorem logLik_eq_modularity (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) (b : Fin N → Fin B) :
    Real.log (ppLikelihood A lin lout (thetaStar A) b) =
      muRes lin lout * numEdges A * modularity (gammaRes lin lout) A b +
        numEdges A * (Real.log lout - lout) + logConst A := by
  have hE' : (numEdges A : ℝ) ≠ 0 := by positivity
  have key : ∀ S : ℝ, muRes lin lout / 2 * S =
      muRes lin lout * numEdges A * (1 / (2 * numEdges A) * S) := fun S => by
    field_simp
  rw [eq18 A hA hE lin lout hin hout b, modularity, key]

/-- **The equivalence of the two maximizations** (`zhang2020:modularity-equivalence`, Section II A,
after Eq. (18)): when `λ_in > λ_out > 0`, the likelihood at `θ*` and the modularity with
`γ = (λ_in - λ_out)/(ln λ_in - ln λ_out)` order all partitions alike. The paper states it without
the condition `λ_in > λ_out`; `modularity_order_reversed` gives the other case. -/
theorem modularity_equivalence (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hout : 0 < lout) (hlt : lout < lin) {B' : ℕ}
    (b : Fin N → Fin B) (b' : Fin N → Fin B') :
    ppLikelihood A lin lout (thetaStar A) b ≤ ppLikelihood A lin lout (thetaStar A) b' ↔
      modularity (gammaRes lin lout) A b ≤ modularity (gammaRes lin lout) A b' := by
  have hin : 0 < lin := hout.trans hlt
  have hμ : 0 < muRes lin lout := sub_pos.mpr (Real.log_lt_log hout hlt)
  have hμE : 0 < muRes lin lout * numEdges A := mul_pos hμ (by exact_mod_cast hE)
  rw [← Real.log_le_log_iff
      (ppLikelihood_pos A hin hout _ (thetaStar_nonneg A)
          (degree_eq_zero_of_thetaStar_eq_zero A hE) b)
      (ppLikelihood_pos A hin hout _ (thetaStar_nonneg A)
          (degree_eq_zero_of_thetaStar_eq_zero A hE) b'),
    logLik_eq_modularity A hA hE lin lout hin hout b,
    logLik_eq_modularity A hA hE lin lout hin hout b', add_le_add_iff_right,
    add_le_add_iff_right, mul_le_mul_iff_of_pos_left hμE]

/-- **For `λ_in < λ_out` the likelihood orders the partitions as `-Q_γ` does**
(`zhang2020:modularity-equivalence`): maximizing the likelihood at fixed rates is then minimizing
the modularity. -/
theorem modularity_order_reversed (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hin : 0 < lin) (hlt : lin < lout) {B' : ℕ}
    (b : Fin N → Fin B) (b' : Fin N → Fin B') :
    ppLikelihood A lin lout (thetaStar A) b ≤ ppLikelihood A lin lout (thetaStar A) b' ↔
      modularity (gammaRes lin lout) A b' ≤ modularity (gammaRes lin lout) A b := by
  have hout : 0 < lout := hin.trans hlt
  have hμ : muRes lin lout < 0 := sub_neg.mpr (Real.log_lt_log hin hlt)
  have hμE : muRes lin lout * numEdges A < 0 := mul_neg_of_neg_of_pos hμ (by exact_mod_cast hE)
  rw [← Real.log_le_log_iff
      (ppLikelihood_pos A hin hout _ (thetaStar_nonneg A)
          (degree_eq_zero_of_thetaStar_eq_zero A hE) b)
      (ppLikelihood_pos A hin hout _ (thetaStar_nonneg A)
          (degree_eq_zero_of_thetaStar_eq_zero A hE) b'),
    logLik_eq_modularity A hA hE lin lout hin hout b,
    logLik_eq_modularity A hA hE lin lout hin hout b', add_le_add_iff_right,
    add_le_add_iff_right, mul_le_mul_left_of_neg hμE]

/-- **Another constant in place of `E` changes only the resolution** (`zhang2020:footnote-E`,
Section II A, footnote 2): with `θ_i = k_i / √(2E')` for a constant `E' > 0` in place of `E`, the
likelihood at fixed rates is `μ E Q_{γ E / E'}` plus a constant that does not depend on the
partition. -/
theorem footnote_other_constant (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (E' : ℝ) (hE' : 0 < E') (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) :
    ∃ C : ℝ, ∀ {B : ℕ} (b : Fin N → Fin B),
      Real.log (ppLikelihood A lin lout (fun i => degree A i / Real.sqrt (2 * E')) b) =
        muRes lin lout * numEdges A * modularity (gammaRes lin lout * numEdges A / E') A b + C := by
  have hs : 0 < Real.sqrt (2 * E') := Real.sqrt_pos.mpr (by positivity)
  have hE0 : (numEdges A : ℝ) ≠ 0 := by positivity
  set θ : Fin N → ℝ := fun i => degree A i / Real.sqrt (2 * E') with hθdef
  have hθ : ∀ i, 0 ≤ θ i := fun i => div_nonneg (Nat.cast_nonneg _) hs.le
  have hθk : ∀ i, θ i = 0 → degree A i = 0 := fun i h => by
    rw [hθdef, div_eq_zero_iff] at h
    rcases h with h | h
    · exact_mod_cast h
    · exact absurd h hs.ne'
  refine ⟨numEdges A * Real.log lout - lout / 2 * (∑ i, θ i) ^ 2 +
    ∑ i, degree A i * Real.log (θ i) - Real.log (adjFactorial A), fun b => ?_⟩
  rw [eq15_of_nonneg A hA lin lout hin hout θ hθ hθk b, modularity]
  have hsum : (∑ i, ∑ j, if b i = b j then
      ((A i j : ℝ) - gammaRes lin lout * θ i * θ j) else 0) =
      ∑ i, ∑ j, if b i = b j then ((A i j : ℝ) - gammaRes lin lout * numEdges A / E' *
        degree A i * degree A j / (2 * numEdges A)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hθθ : θ i * θ j = degree A i * degree A j / (2 * E') := by
        rw [hθdef, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
      rw [mul_assoc (gammaRes lin lout), hθθ]
      field_simp
    · rfl
  have key : ∀ S : ℝ, muRes lin lout / 2 * S =
      muRes lin lout * numEdges A * (1 / (2 * numEdges A) * S) := fun S => by
    field_simp
  rw [hsum, key]
  ring

/-- **Modularity maximization is the inference of the planted partition model at some parameters**
(`zhang2020:zhang-moore-statement`, Section II A, after point 2): for every resolution `γ > 0` there
are rates `λ_in > λ_out > 0` such that, with `θ = θ*`, the likelihood of the planted partition model
and the modularity with resolution `γ` order the partitions of every multigraph alike. -/
theorem exists_rates_of_gamma (γ : ℝ) (hγ : 0 < γ) :
    ∃ lin lout : ℝ, 0 < lout ∧ lout < lin ∧ gammaRes lin lout = γ ∧
      ∀ (A : Fin N → Fin N → ℕ), IsMultigraph A → 0 < numEdges A →
        ∀ {B B' : ℕ} (b : Fin N → Fin B) (b' : Fin N → Fin B'),
          (ppLikelihood A lin lout (thetaStar A) b ≤ ppLikelihood A lin lout (thetaStar A) b' ↔
            modularity γ A b ≤ modularity γ A b') := by
  -- the logarithmic mean `f y = (2γ - y)/(ln 2γ - ln y)` takes the value `γ` on `(0, 2γ)`
  set f : ℝ → ℝ := fun y => gammaRes (2 * γ) y with hf
  set y₁ : ℝ := 2 * γ * Real.exp (-2) with hy₁
  have he2 : Real.exp (-2) ≤ 1 / 3 := by
    have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hy₁pos : 0 < y₁ := by positivity
  have hy₁γ : y₁ ≤ γ := by rw [hy₁]; nlinarith
  have hpos : ∀ y ∈ Set.Icc y₁ γ, 0 < y ∧ y < 2 * γ := fun y hy =>
    ⟨hy₁pos.trans_le hy.1, by linarith [hy.2]⟩
  have hcont : ContinuousOn f (Set.Icc y₁ γ) := by
    refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
      (continuousOn_const.sub (Real.continuousOn_log.mono fun y hy => ?_)) fun y hy => ?_
    · exact (hpos y hy).1.ne'
    · have := Real.log_lt_log (hpos y hy).1 (hpos y hy).2
      linarith
  have hf₁ : f y₁ ≤ γ := by
    have hlog : Real.log (2 * γ) - Real.log y₁ = 2 := by
      rw [hy₁, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
    simp only [hf, gammaRes, hlog]
    have := Real.exp_pos (-2)
    nlinarith
  have hf₂ : γ ≤ f γ := by
    have hlog : Real.log (2 * γ) - Real.log γ = Real.log 2 := by
      rw [Real.log_mul (by norm_num) hγ.ne']; ring
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    simp only [hf, gammaRes, hlog]
    rw [le_div_iff₀ hl2]
    nlinarith
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hy₁γ hcont ⟨hf₁, hf₂⟩
  obtain ⟨hy0, hy2⟩ := hpos y hy
  refine ⟨2 * γ, y, hy0, hy2, hfy, fun A hA hE {B B'} b b' => ?_⟩
  have h := modularity_equivalence A hA hE (2 * γ) y hy0 hy2 b b'
  simp only [hf] at hfy
  rwa [hfy] at h

/-! ### Point 1: the constraint of Eq. (17) -/

/-- The algebra of `obs1_iff`: for `e_r > 0` in at least two groups with `∑_r e_r = 2E` and
`e_in + e_out = E`, the linear function `2 e_in e / ∑_s e_s² + 2 e_out (2E - e) / (4E² - ∑_s e_s²)`
of `e` equals `1` at every `e_r` if and only if the `e_r` are all equal or
`∑_s e_s² = 4 E e_in`. Its mean with the weights `e_r` is `1`; when its slope vanishes,
`∑_s e_s² = 4 E e_in`, and otherwise it takes the value `1` at one `e` only. -/
private theorem obs1_alg {n : ℕ} (hn : 2 ≤ n) (e : Fin n → ℝ) (he : ∀ r, 0 < e r)
    (E ein eout : ℝ) (hsum : ∑ r, e r = 2 * E) (hio : ein + eout = E)
    (hT : 0 < 4 * E ^ 2 - ∑ r, e r ^ 2) :
    (∀ r, 2 * ein * e r / (∑ s, e s ^ 2) + 2 * eout * (2 * E - e r) / (4 * E ^ 2 - ∑ s, e s ^ 2)
        = 1) ↔ (∀ r, n * e r = 2 * E) ∨ ∑ s, e s ^ 2 = 4 * E * ein := by
  set S := ∑ s, e s ^ 2 with hSdef
  set T := 4 * E ^ 2 - S with hTdef
  have r0 : Fin n := ⟨0, by omega⟩
  have hS : 0 < S := Finset.sum_pos (fun r _ => pow_pos (he r) 2) ⟨r0, Finset.mem_univ _⟩
  have hE : 0 < E := by
    have : 0 < ∑ r, e r := Finset.sum_pos (fun r _ => he r) ⟨r0, Finset.mem_univ _⟩
    linarith
  constructor
  · intro h
    by_cases hα : 2 * ein * T = 2 * eout * S
    · right
      have : 2 * E * (4 * E * ein - S) = 0 := by
        rw [hTdef] at hα
        have : eout = E - ein := by linarith
        rw [this] at hα
        linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith
    · left
      have hall : ∀ r, e r = e r0 := by
        intro r
        have hr := h r
        have h0 := h r0
        rw [div_add_div _ _ hS.ne' hT.ne', div_eq_one_iff_eq (by positivity)] at hr h0
        have : (e r - e r0) * (2 * ein * T - 2 * eout * S) = 0 := by linear_combination hr - h0
        have := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hα)
        linarith
      intro r
      rw [hall r, ← hsum, Finset.sum_congr rfl fun s _ => hall s, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rintro (huni | hq) r
    · have hall : ∀ s, e s = e r := fun s => by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        exact mul_left_cancel₀ hn0.ne' ((huni s).trans (huni r).symm)
      have hS' : S = 2 * E * e r := by
        rw [hSdef, ← hsum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [hall s]; ring
      have hT' : T = 2 * E * (2 * E - e r) := by rw [hTdef, hS']; ring
      have h2E : 0 < 2 * E - e r := by
        have : 0 < 2 * E * (2 * E - e r) := hT' ▸ hT
        exact pos_of_mul_pos_right this (by positivity)
      rw [hS', hT']
      have := he r
      field_simp
      linarith
    · have hT' : T = 4 * E * eout := by rw [hTdef, hq, ← hio]; ring
      have hout' : 0 < eout := by
        have : 0 < 4 * E * eout := hT' ▸ hT
        exact pos_of_mul_pos_right this (by positivity)
      have hin' : 0 < ein := by
        have : 0 < 4 * E * ein := hq ▸ hS
        exact pos_of_mul_pos_right this (by positivity)
      rw [hq, hT']
      field_simp
      ring

/-- **No other imposed `θ̂` gives `θ* = k/√(2E)`** (`zhang2020:obs1-other-theta-hat`, Section II A,
point 1): if Eq. (11) with imposed `θ̂ = c` gives `θ*_i = k_i/√(2E)` at a node of degree `k_i > 0`,
then `c_{b_i} = e_{b_i}/√(2E)`. -/
theorem obs1_theta_hat_eq (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A) (b : Fin N → Fin B)
    (c : Fin B → ℝ) (i : Fin N) (hk : 0 < degree A i) (h : mleTheta A b c i = thetaStar A i) :
    c (b i) = blockDegree A b (b i) / Real.sqrt (2 * numEdges A) := by
  have hs := sqrt_two_mul_numEdges_pos A hE
  have hk : (0 : ℝ) < degree A i := by exact_mod_cast hk
  have he : (0 : ℝ) < blockDegree A b (b i) :=
    hk.trans_le (by exact_mod_cast degree_le_blockDegree A b i)
  rw [mleTheta, thetaStar, div_eq_div_iff he.ne' hs.ne'] at h
  rw [eq_div_iff hs.ne']
  have : (degree A i : ℝ) * (c (b i) * Real.sqrt (2 * numEdges A)) =
      degree A i * blockDegree A b (b i) := by linarith
  exact mul_left_cancel₀ hk.ne' this

/-- The parameters `(λ_in, λ_out, θ)` satisfy Eqs. (7), (8) and (9). -/
def SolvesEq7to9 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (lin lout : ℝ) (θ : Fin N → ℝ) :
    Prop :=
  lin = ppMleIn A b (thetaHat θ b) ∧ lout = ppMleOut A b (thetaHat θ b) ∧
    ∀ i, θ i = degree A i / ppBracket A b (thetaHat θ b) (b i)

/-- The function `θ̂*` of Eq. (17). -/
private theorem thetaHat_thetaStar (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    thetaHat (thetaStar A) b = fun r => blockDegree A b r / Real.sqrt (2 * numEdges A) :=
  funext (eq17 A b).1

/-- `∑_{r<s} c_r c_s > 0` when two of the `c_r ≥ 0` are positive. -/
private theorem cross_pos_of_ne {n : ℕ} (c : Fin n → ℝ) (hc : ∀ r, 0 ≤ c r) (r s : Fin n)
    (hrs : r < s) (hr : 0 < c r) (hs : 0 < c s) : 0 < ∑ r, ∑ s with r < s, c r * c s :=
  Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => mul_nonneg (hc r) (hc s))
    ⟨r, Finset.mem_univ _, Finset.sum_pos' (fun s _ => mul_nonneg (hc r) (hc s))
      ⟨s, by simp [hrs], mul_pos hr hs⟩⟩

/-- The bracket of Eq. (9) at `θ̂_r = e_r/√(2E)`:
`√(2E) [2 e_in e_r / ∑_s e_s² + 2 e_out (2E - e_r) / (4E² - ∑_s e_s²)]`. -/
private theorem ppBracket_thetaStar (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (b : Fin N → Fin B) (hS : 0 < ∑ s, (blockDegree A b s : ℝ) ^ 2)
    (r : Fin B) :
    ppBracket A b (fun r => blockDegree A b r / Real.sqrt (2 * numEdges A)) r =
      Real.sqrt (2 * numEdges A) * (2 * edgesIn A b * blockDegree A b r /
          (∑ s, (blockDegree A b s : ℝ) ^ 2) +
        2 * edgesOut A b * (2 * numEdges A - blockDegree A b r) /
          (4 * (numEdges A : ℝ) ^ 2 - ∑ s, (blockDegree A b s : ℝ) ^ 2)) := by
  have hsumE : ∑ s, (blockDegree A b s : ℝ) = 2 * numEdges A := by
    exact_mod_cast (sum_blockDegree_eq_sum_degree A b).trans (sum_degree_eq_two_mul_numEdges A hA)
  set e : Fin B → ℝ := fun s => (blockDegree A b s : ℝ) with hedef
  set S := ∑ s, e s ^ 2 with hSdef
  set E : ℝ := (numEdges A : ℝ) with hEdef
  have hE' : 0 < E := by rw [hEdef]; exact_mod_cast hE
  set s := Real.sqrt (2 * E) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  have h1 : ∑ t, (e t / s) ^ 2 = S / s ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
    rfl
  have h2 : ∑ t with t ≠ r, e t / s = (2 * E - e r) / s := by
    rw [Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), ← Finset.sum_div, hsumE,
      sub_div]
  have h3 : ∑ t, ∑ u with t < u, e t / s * (e u / s) = (4 * E ^ 2 - S) / (2 * s ^ 2) := by
    rw [Fin.sum_pairs_lt_mul, h1, ← Finset.sum_div, hsumE]
    field_simp
    ring
  unfold ppBracket
  rw [h1, h2, h3]
  have hE2 : E = s ^ 2 / 2 := by linarith
  rw [hE2]
  field_simp
  ring

/-- Condition (9) at `θ = k/√(2E)` with the rates of Eqs. (7) and (8), at a partition with
`e_r > 0` in every group: in each group,
`2 e_in e_r / ∑_s e_s² + 2 e_out (2E - e_r) / (4E² - ∑_s e_s²) = 1`. -/
private theorem solvesEq7to9_iff (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hE : 0 < numEdges A) (he : ∀ r, 0 < blockDegree A b r)
    (hS : 0 < ∑ s, (blockDegree A b s : ℝ) ^ 2) :
    SolvesEq7to9 A b (ppMleIn A b (thetaHat (thetaStar A) b))
        (ppMleOut A b (thetaHat (thetaStar A) b)) (thetaStar A) ↔
      ∀ r, 2 * edgesIn A b * blockDegree A b r / (∑ s, (blockDegree A b s : ℝ) ^ 2) +
        2 * edgesOut A b * (2 * numEdges A - blockDegree A b r) /
          (4 * (numEdges A : ℝ) ^ 2 - ∑ s, (blockDegree A b s : ℝ) ^ 2) = 1 := by
  have hs := sqrt_two_mul_numEdges_pos A hE
  simp only [SolvesEq7to9, true_and, thetaHat_thetaStar, ppBracket_thetaStar A hA hE b hS]
  constructor
  · intro h r
    obtain ⟨i, hi, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he r).ne'
    rw [Finset.mem_filter] at hi
    have hk : (0 : ℝ) < degree A i := by exact_mod_cast Nat.pos_of_ne_zero hki
    have hi' := h i
    rw [hi.2, thetaStar] at hi'
    set F := 2 * (edgesIn A b : ℝ) * blockDegree A b r / (∑ s, (blockDegree A b s : ℝ) ^ 2) +
      2 * edgesOut A b * (2 * numEdges A - blockDegree A b r) /
        (4 * (numEdges A : ℝ) ^ 2 - ∑ s, (blockDegree A b s : ℝ) ^ 2)
    have hF : F ≠ 0 := by
      rintro hF
      rw [hF, mul_zero, div_zero] at hi'
      exact (div_pos hk hs).ne' hi'
    rw [div_eq_div_iff hs.ne' (mul_ne_zero hs.ne' hF)] at hi'
    have : (degree A i : ℝ) * Real.sqrt (2 * numEdges A) * F =
        degree A i * Real.sqrt (2 * numEdges A) * 1 := by linarith
    exact mul_left_cancel₀ (mul_pos hk hs).ne' this
  · intro h i
    rw [h (b i), mul_one, thetaStar]

/-- The statement of `obs1_iff`, which `obs1_uniform` uses. -/
private theorem obs1_iff_aux (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (he : ∀ r, 0 < blockDegree A b r) :
    SolvesEq7to9 A b (ppMleIn A b (thetaHat (thetaStar A) b))
        (ppMleOut A b (thetaHat (thetaStar A) b)) (thetaStar A) ↔
      (∀ r, B * blockDegree A b r = 2 * numEdges A) ∨ modularity 1 A b = 0 := by
  have r0 : Fin B := ⟨0, by omega⟩
  have r1 : Fin B := ⟨1, by omega⟩
  have hsumE : ∑ s, (blockDegree A b s : ℝ) = 2 * numEdges A := by
    exact_mod_cast (sum_blockDegree_eq_sum_degree A b).trans (sum_degree_eq_two_mul_numEdges A hA)
  have he' : ∀ r, (0 : ℝ) < blockDegree A b r := fun r => by exact_mod_cast he r
  have hE : 0 < numEdges A := by
    have : (0 : ℝ) < 2 * numEdges A :=
      hsumE ▸ Finset.sum_pos (fun r _ => he' r) ⟨r0, Finset.mem_univ _⟩
    exact_mod_cast (by linarith : (0 : ℝ) < numEdges A)
  have hS : 0 < ∑ s, (blockDegree A b s : ℝ) ^ 2 :=
    Finset.sum_pos (fun r _ => pow_pos (he' r) 2) ⟨r0, Finset.mem_univ _⟩
  have hT : 0 < 4 * (numEdges A : ℝ) ^ 2 - ∑ s, (blockDegree A b s : ℝ) ^ 2 := by
    have h := Fin.sum_pairs_lt_mul fun s => (blockDegree A b s : ℝ)
    rw [hsumE] at h
    have hpos := cross_pos_of_ne (fun s => (blockDegree A b s : ℝ)) (fun r => (he' r).le)
      ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def]) (he' _) (he' _)
    linarith
  have hio : (edgesIn A b : ℝ) + edgesOut A b = numEdges A := by exact_mod_cast eq6 A hA b
  rw [solvesEq7to9_iff A hA b hE he hS, obs1_alg hB _ he' _ _ _ hsumE hio hT,
    modularity_eq_edgesIn 1 A hA b]
  have hE' : (0 : ℝ) < numEdges A := by exact_mod_cast hE
  apply or_congr
  · refine forall_congr' fun r => ?_
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  · rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, one_mul,
      eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith

/-- **Uniform groups give `θ* = k/√(2E)` through Eq. (9)** (`zhang2020:obs1-unconstrained`,
Section II A, point 1): if `e_r = 2E/B` in every group, `θ = k/√(2E)` with the rates of Eqs. (7)
and (8) solves Eqs. (7) to (9). -/
theorem obs1_uniform (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) (hB : 2 ≤ B) (huni : ∀ r, B * blockDegree A b r = 2 * numEdges A) :
    SolvesEq7to9 A b (ppMleIn A b (thetaHat (thetaStar A) b))
      (ppMleOut A b (thetaHat (thetaStar A) b)) (thetaStar A) := by
  have he : ∀ r, 0 < blockDegree A b r := fun r => by
    have := huni r
    have : 0 < B * blockDegree A b r := by omega
    exact Nat.pos_of_mul_pos_left this
  exact (obs1_iff_aux A hA b hB he).mpr (Or.inl huni)

/-- **Exactly the uniform partitions and the partitions of zero modularity give `θ* = k/√(2E)`
through Eq. (9)** (`zhang2020:obs1-unconstrained`, Section II A, point 1): for a partition into at
least two groups, every group with `e_r > 0`, `θ = k/√(2E)` with
the rates of Eqs. (7) and (8) solves Eqs. (7) to (9) if and only if every group has `e_r = 2E/B`
or the modularity with `γ = 1` is zero. The partitions of the second kind are exactly those whose
fitted rates are `λ_in = λ_out = 1`, which fit no community structure. The paper states "only for a
particular uniform partition"; `obs1_counterexample` is a partition of the second kind. -/
theorem obs1_iff (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) (hB : 2 ≤ B)
    (he : ∀ r, 0 < blockDegree A b r) :
    SolvesEq7to9 A b (ppMleIn A b (thetaHat (thetaStar A) b))
        (ppMleOut A b (thetaHat (thetaStar A) b)) (thetaStar A) ↔
      (∀ r, B * blockDegree A b r = 2 * numEdges A) ∨ modularity 1 A b = 0 :=
  obs1_iff_aux A hA b hB he

/-- The 3-regular multigraph on six nodes of `obs1_counterexample`: the edge `{0,1}` inside the
group `{0,1}`, the cycle `2-3-4-5-2` inside the group `{2,3,4,5}`, and the edges `{0,2}`, `{0,3}`,
`{1,4}`, `{1,5}` between them. -/
def counterexampleGraph : Fin 6 → Fin 6 → ℕ :=
  ![![0, 1, 1, 1, 0, 0],
    ![1, 0, 0, 0, 1, 1],
    ![1, 0, 0, 1, 0, 1],
    ![1, 0, 1, 0, 1, 0],
    ![0, 1, 0, 1, 0, 1],
    ![0, 1, 1, 0, 1, 0]]

/-- The partition `{0,1}, {2,3,4,5}` of `obs1_counterexample`. -/
def counterexamplePartition : Fin 6 → Fin 2 :=
  ![0, 0, 1, 1, 1, 1]

/-- `256 (x² + y²)⁵ ≥ 3125 x² y⁸`, the weighted inequality of the arithmetic and geometric means
of `x²` and four copies of `y²/4`: the difference is
`(4x² - y²)² (16x⁶ + 88x⁴y² + 203x²y⁴ + 256y⁶)`. -/
private theorem amgm_poly (x y : ℝ) : 3125 * x ^ 2 * y ^ 8 ≤ 256 * (x ^ 2 + y ^ 2) ^ 5 := by
  have h : 256 * (x ^ 2 + y ^ 2) ^ 5 - 3125 * x ^ 2 * y ^ 8 = (4 * x ^ 2 - y ^ 2) ^ 2 *
      (16 * x ^ 6 + 88 * x ^ 4 * y ^ 2 + 203 * x ^ 2 * y ^ 4 + 256 * y ^ 6) := by ring
  have : 0 ≤ (4 * x ^ 2 - y ^ 2) ^ 2 *
      (16 * x ^ 6 + 88 * x ^ 4 * y ^ 2 + 203 * x ^ 2 * y ^ 4 + 256 * y ^ 6) := by positivity
  linarith

/-- The multigraph of `obs1_counterexample`. -/
local notation "Gc" => counterexampleGraph

/-- The partition of `obs1_counterexample`. -/
local notation "Pc" => counterexamplePartition

private theorem isMultigraph_counterexampleGraph : IsMultigraph counterexampleGraph := by
  decide +kernel

private theorem degree_counterexampleGraph : ∀ i, degree counterexampleGraph i = 3 := by
  decide +kernel

private theorem numEdges_counterexampleGraph : numEdges counterexampleGraph = 9 := by decide +kernel

private theorem edgesIn_counterexample :
    edgesIn counterexampleGraph counterexamplePartition = 5 := by
  decide +kernel

private theorem edgesOut_counterexample :
    edgesOut counterexampleGraph counterexamplePartition = 4 := by
  decide +kernel

private theorem blockDegree_counterexample :
    blockDegree counterexampleGraph counterexamplePartition 0 = 6 ∧
      blockDegree counterexampleGraph counterexamplePartition 1 = 12 := by
  decide +kernel

private theorem thetaHat_counterexample (θ : Fin 6 → ℝ) :
    thetaHat θ counterexamplePartition 0 = θ 0 + θ 1 ∧
      thetaHat θ counterexamplePartition 1 = θ 2 + θ 3 + θ 4 + θ 5 := by
  simp only [thetaHat]
  rw [Finset.sum_filter, Finset.sum_filter]
  simp [Fin.sum_univ_six, counterexamplePartition]

private theorem thetaHatCross_counterexample (θ : Fin 6 → ℝ) :
    thetaHatCross θ counterexamplePartition =
    thetaHat θ counterexamplePartition 0 * thetaHat θ counterexamplePartition 1 := by
  simp [thetaHatCross, Finset.sum_filter, Fin.sum_univ_two]

private theorem thetaHatSq_counterexample (θ : Fin 6 → ℝ) : thetaHatSq θ counterexamplePartition =
    thetaHat θ counterexamplePartition 0 ^ 2 + thetaHat θ counterexamplePartition 1 ^ 2 := by
  simp [thetaHatSq, Fin.sum_univ_two]

/-- **A non-uniform partition for which maximum likelihood gives `θ* = k/√(2E)`**
(`zhang2020:obs1-unconstrained`, Section II A, point 1): the 3-regular multigraph
`counterexampleGraph` with the partition `{0,1}, {2,3,4,5}` has `e_1 = 6 ≠ e_2 = 12`, and yet
`θ = k/√(2E)` with the rates of Eqs. (7) and (8) maximizes the likelihood of Eq. (5) over all
positive parameters. -/
theorem obs1_counterexample :
    IsMultigraph counterexampleGraph ∧
      blockDegree counterexampleGraph counterexamplePartition 0 = 6 ∧
      blockDegree counterexampleGraph counterexamplePartition 1 = 12 ∧
      SolvesEq7to9 counterexampleGraph counterexamplePartition
        (ppMleIn counterexampleGraph counterexamplePartition
          (thetaHat (thetaStar counterexampleGraph) counterexamplePartition))
        (ppMleOut counterexampleGraph counterexamplePartition
          (thetaHat (thetaStar counterexampleGraph) counterexamplePartition))
        (thetaStar counterexampleGraph) ∧
      IsMaxOn (fun p : ℝ × ℝ × (Fin 6 → ℝ) =>
          ppLikelihood counterexampleGraph p.1 p.2.1 p.2.2 counterexamplePartition)
        {p | 0 < p.1 ∧ 0 < p.2.1 ∧ ∀ i, 0 < p.2.2 i}
        (ppMleIn counterexampleGraph counterexamplePartition
          (thetaHat (thetaStar counterexampleGraph) counterexamplePartition),
         ppMleOut counterexampleGraph counterexamplePartition
          (thetaHat (thetaStar counterexampleGraph) counterexamplePartition),
         thetaStar counterexampleGraph) := by
  have hG := isMultigraph_counterexampleGraph
  have he : ∀ r, 0 < blockDegree Gc Pc r := by
    decide +kernel
  have hE : 0 < numEdges Gc := by rw [numEdges_counterexampleGraph]; norm_num
  -- the partition has modularity zero at `γ = 1`
  have hQ : modularity 1 Gc Pc = 0 := by
    rw [modularity_eq_edgesIn 1 Gc hG Pc, Fin.sum_univ_two, blockDegree_counterexample.1,
      blockDegree_counterexample.2, edgesIn_counterexample, numEdges_counterexampleGraph]
    norm_num
  refine ⟨hG, blockDegree_counterexample.1, blockDegree_counterexample.2,
    (obs1_iff_aux Gc hG Pc le_rfl he).mpr (Or.inr hQ), ?_⟩
  -- the values at the point: `θ*_i = 3/√18`, `θ̂* = (6, 12)/√18`, `λ*_in = λ*_out = 1`
  have h18 : Real.sqrt 18 ^ 2 = 18 := Real.sq_sqrt (by norm_num)
  have hs18 : 0 < Real.sqrt 18 := Real.sqrt_pos.mpr (by norm_num)
  have hθs : ∀ i, thetaStar Gc i = 3 / Real.sqrt 18 := fun i => by
    rw [thetaStar, degree_counterexampleGraph, numEdges_counterexampleGraph]; norm_num
  have hθs' : thetaStar Gc = fun _ => 3 / Real.sqrt 18 := funext hθs
  have hhat := thetaHat_counterexample (thetaStar Gc)
  rw [hθs'] at hhat
  have hx : thetaHat (fun _ => 3 / Real.sqrt 18) Pc 0 = 6 / Real.sqrt 18 := by
    rw [hhat.1]; ring
  have hy : thetaHat (fun _ => 3 / Real.sqrt 18) Pc 1 = 12 / Real.sqrt 18 := by
    rw [hhat.2]; ring
  have hin1 : ppMleIn Gc Pc (thetaHat (thetaStar Gc) Pc) = 1 := by
    rw [hθs', ppMleIn, Fin.sum_univ_two, hx, hy, edgesIn_counterexample, div_pow, div_pow, h18]
    norm_num
  have hout1 : ppMleOut Gc Pc (thetaHat (thetaStar Gc) Pc) = 1 := by
    have := thetaHatCross_counterexample (fun _ => 3 / Real.sqrt 18)
    rw [thetaHatCross, hx, hy] at this
    rw [hθs', ppMleOut, this, edgesOut_counterexample, div_mul_div_comm, ← pow_two, h18]
    norm_num
  rw [hin1, hout1]
  rw [isMaxOn_iff]
  rintro ⟨lin, lout, θ⟩ ⟨hin, hout, hθ⟩
  simp only at hin hout hθ ⊢
  have hθk : ∀ i, θ i = 0 → degree Gc i = 0 := fun i h => absurd h (hθ i).ne'
  have hθsk : ∀ i, thetaStar Gc i = 0 → degree Gc i = 0 := degree_eq_zero_of_thetaStar_eq_zero Gc hE
  rw [← Real.log_le_log_iff
      (ppLikelihood_pos Gc hin hout θ (fun i => (hθ i).le) hθk Pc)
      (ppLikelihood_pos Gc one_pos one_pos _ (thetaStar_nonneg Gc) hθsk Pc),
    log_ppLikelihood Gc hin hout θ (fun i => (hθ i).le) hθk Pc,
    log_ppLikelihood Gc one_pos one_pos _ (thetaStar_nonneg Gc) hθsk Pc,
    thetaHatCross_counterexample, thetaHatCross_counterexample, thetaHatSq_counterexample,
        thetaHatSq_counterexample, hθs', hx, hy, edgesIn_counterexample,
    edgesOut_counterexample, (thetaHat_counterexample θ).1, (thetaHat_counterexample θ).2]
  simp only [degree_counterexampleGraph, Fin.sum_univ_six, Real.log_one]
  -- the value at the point: `-4 - 5 - 9 ln 2`
  have hlog3 : Real.log (3 / Real.sqrt 18) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by norm_num) hs18.ne', Real.log_sqrt (by norm_num),
      show (18 : ℝ) = 2 * 3 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have hval : (6 / Real.sqrt 18) * (12 / Real.sqrt 18) = 4 := by
    rw [div_mul_div_comm, ← pow_two, h18]; norm_num
  have hval' : (6 / Real.sqrt 18) ^ 2 + (12 / Real.sqrt 18) ^ 2 = 10 := by
    rw [div_pow, div_pow, h18]; norm_num
  rw [hlog3, hval, hval']
  -- the bound at any positive parameters
  set x := θ 0 + θ 1 with hxdef
  set y := θ 2 + θ 3 + θ 4 + θ 5 with hydef
  have h0 := hθ 0
  have h1 := hθ 1
  have h2 := hθ 2
  have h3 := hθ 3
  have h4 := hθ 4
  have h5 := hθ 5
  have hxp : 0 < x := by positivity
  have hyp : 0 < y := by positivity
  have hsp : 0 < x ^ 2 + y ^ 2 := by positivity
  have hl2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- (a) the maximum over `λ_out`
  have ha : 4 * Real.log lout - lout * (x * y) ≤
      4 * Real.log 4 - 4 * Real.log x - 4 * Real.log y - 4 := by
    have := Real.log_le_sub_one_of_pos (show 0 < lout * x * y / 4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at this
    nlinarith
  -- (b) the maximum over `λ_in`
  have hb : 5 * Real.log lin - lin * (x ^ 2 + y ^ 2) / 2 ≤
      5 * Real.log 10 - 5 * Real.log (x ^ 2 + y ^ 2) - 5 := by
    have := Real.log_le_sub_one_of_pos (show 0 < lin * (x ^ 2 + y ^ 2) / 10 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hsp.ne'] at this
    nlinarith
  -- (c), (d) the maximum over `θ` at fixed `θ̂`
  have hc : ∀ i, 0 < θ i → ∀ m n : ℝ, 0 < m → 0 < n →
      Real.log (θ i) ≤ Real.log m - Real.log n + n * θ i / m - 1 := by
    intro i hi m n hm hn
    have := Real.log_le_sub_one_of_pos (show 0 < n * θ i / m by positivity)
    rw [Real.log_div (by positivity) hm.ne', Real.log_mul hn.ne' hi.ne'] at this
    linarith
  have hcx : Real.log (θ 0) + Real.log (θ 1) ≤ 2 * Real.log x - 2 * Real.log 2 := by
    have e0 := hc 0 h0 x 2 hxp (by norm_num)
    have e1 := hc 1 h1 x 2 hxp (by norm_num)
    have : 2 * θ 0 / x + 2 * θ 1 / x = 2 := by rw [hxdef]; field_simp
    linarith
  have hcy : Real.log (θ 2) + Real.log (θ 3) + Real.log (θ 4) + Real.log (θ 5) ≤
      4 * Real.log y - 4 * Real.log 4 := by
    have e2 := hc 2 h2 y 4 hyp (by norm_num)
    have e3 := hc 3 h3 y 4 hyp (by norm_num)
    have e4 := hc 4 h4 y 4 hyp (by norm_num)
    have e5 := hc 5 h5 y 4 hyp (by norm_num)
    have : 4 * θ 2 / y + 4 * θ 3 / y + 4 * θ 4 / y + 4 * θ 5 / y = 4 := by
      rw [hydef]; field_simp
    linarith
  -- (e) the maximum over the ratio `θ̂_1/θ̂_2`
  have he' : 2 * Real.log x + 8 * Real.log y - 5 * Real.log (x ^ 2 + y ^ 2) ≤
      8 * Real.log 2 - 5 * Real.log 5 := by
    have h := Real.log_le_log (by positivity) (amgm_poly x y)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      show (3125 : ℝ) = 5 ^ 5 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow,
      Real.log_pow] at h
    push_cast at h
    linarith
  push_cast
  linarith

/-! ### Point 2: rates estimated with the partition -/

/-- The rates of Eqs. (7) and (8) under the constraint of Eq. (17), `θ̂_r = e_r/√(2E)`. -/
noncomputable def fitIn (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  ppMleIn A b (thetaHat (thetaStar A) b)

/-- See `fitIn`. -/
noncomputable def fitOut (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  ppMleOut A b (thetaHat (thetaStar A) b)

/-- `γ_fit(b)`: the resolution of Eq. (16) at the fitted rates. -/
noncomputable def gammaFit (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  gammaRes (fitIn A b) (fitOut A b)

/-- The profile log-likelihood of a partition: Eq. (18) at the fitted rates. -/
noncomputable def profileLogLik (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  Real.log (ppLikelihood A (fitIn A b) (fitOut A b) (thetaStar A) b)

/-- `e^{-ta} t^n ≤ e^{-n} (n/a)^n` for `t ≥ 0`: the maximum over a rate of one factor of the
likelihood is at `t = n/a` (for `n = 0`, at `t = 0`). -/
private theorem exp_mul_pow_le (t a : ℝ) (n : ℕ) (ht : 0 ≤ t) (ha : 0 ≤ a) (hn : 0 < n → 0 < a) :
    Real.exp (-(t * a)) * t ^ n ≤ Real.exp (-(n / a * a)) * (n / a) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [pow_zero, mul_one, CharP.cast_eq_zero, zero_div, zero_mul, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht ha))
  · have ha' := hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rcases ht.lt_or_eq with ht' | rfl
    · rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow, Real.log_div hn'.ne' ha'.ne',
        div_mul_cancel₀ _ ha'.ne']
      have h := Real.log_le_sub_one_of_pos (show 0 < t * a / n by positivity)
      rw [Real.log_div (by positivity) hn'.ne', Real.log_mul ht'.ne' ha'.ne'] at h
      have h' := mul_le_mul_of_nonneg_left h hn'.le
      have e : (n : ℝ) * (t * a / n - 1) = t * a - n := by field_simp
      rw [e] at h'
      linarith
    · rw [zero_pow hn0.ne', mul_zero]
      positivity

/-- `θ̂*_{b_i} > 0` at a node of positive degree. -/
private theorem thetaHat_thetaStar_pos (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) (i : Fin N) (hk : 0 < degree A i) :
    0 < thetaHat (thetaStar A) b (b i) := by
  have hi : 0 < thetaStar A i := div_pos (by exact_mod_cast hk) (sqrt_two_mul_numEdges_pos A hE)
  exact hi.trans_le (Finset.single_le_sum (f := thetaStar A)
    (fun j _ => thetaStar_nonneg A j) (by simp))

/-- `∑_r θ̂*_r² > 0` when the network has an edge. -/
private theorem thetaHatSq_thetaStar_pos (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (b : Fin N → Fin B) : 0 < thetaHatSq (thetaStar A) b := by
  have : ∑ i, degree A i ≠ 0 := by rw [sum_degree_eq_two_mul_numEdges A hA]; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  have h := thetaHat_thetaStar_pos A hE b i (Nat.pos_of_ne_zero hi)
  exact (pow_pos h 2).trans_le (Finset.single_le_sum (f := fun r => thetaHat (thetaStar A) b r ^ 2)
    (fun r _ => sq_nonneg _) (Finset.mem_univ (b i)))

/-- `∑_{r<s} θ̂*_r θ̂*_s > 0` when there is an edge between groups. -/
private theorem thetaHatCross_thetaStar_pos (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (b : Fin N → Fin B) (h : 0 < edgesOut A b) :
    0 < thetaHatCross (thetaStar A) b := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨j, hj, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hbij : b i ≠ b j := fun h' => hij (by simp [h'])
  have hA0 : A i j ≠ 0 := fun h' => hij (by simp [h'])
  have hki : 0 < degree A i := lt_of_lt_of_le (Nat.pos_of_ne_zero hA0)
    (Finset.single_le_sum (f := A i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have hkj : 0 < degree A j := lt_of_lt_of_le (Nat.pos_of_ne_zero (hA.1 i j ▸ hA0))
    (Finset.single_le_sum (f := A j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hnn : ∀ r, 0 ≤ thetaHat (thetaStar A) b r := fun r =>
    Finset.sum_nonneg fun l _ => thetaStar_nonneg A l
  rcases lt_or_gt_of_ne hbij with hlt | hlt
  · exact cross_pos_of_ne _ hnn _ _ hlt (thetaHat_thetaStar_pos A hE b i hki)
      (thetaHat_thetaStar_pos A hE b j hkj)
  · exact cross_pos_of_ne _ hnn _ _ hlt (thetaHat_thetaStar_pos A hE b j hkj)
      (thetaHat_thetaStar_pos A hE b i hki)

/-- The fitted rates maximize the likelihood at `θ*`: `profileLogLik` is the maximum over the rates. -/
theorem logLik_le_profileLogLik (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) :
    Real.log (ppLikelihood A lin lout (thetaStar A) b) ≤ profileLogLik A b := by
  set X := thetaHatCross (thetaStar A) b with hX
  set S := thetaHatSq (thetaStar A) b with hS
  have hXnn : 0 ≤ X := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
    mul_nonneg (Finset.sum_nonneg fun l _ => thetaStar_nonneg A l)
      (Finset.sum_nonneg fun l _ => thetaStar_nonneg A l)
  have hSpos : 0 < S := thetaHatSq_thetaStar_pos A hA hE b
  have hfin : fitIn A b = edgesIn A b / (S / 2) := by
    rw [div_div_eq_mul_div, mul_comm]; rfl
  have hfout : fitOut A b = edgesOut A b / X := rfl
  have hL : ∀ t₁ t₂ : ℝ, ppLikelihood A t₁ t₂ (thetaStar A) b =
      (Real.exp (-(t₂ * X)) * t₂ ^ edgesOut A b) *
        (Real.exp (-(t₁ * (S / 2))) * t₁ ^ edgesIn A b) *
        ((∏ i, thetaStar A i ^ degree A i) / adjFactorial A) := fun t₁ t₂ => by
    rw [ppLikelihood, mul_div_assoc t₁]
    ring
  have hP : 0 ≤ (∏ i, thetaStar A i ^ degree A i) / adjFactorial A :=
    div_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (thetaStar_nonneg A i) _)
      (cast_adjFactorial_pos A).le
  have h1 := exp_mul_pow_le lout X (edgesOut A b) hout.le hXnn
    fun h => thetaHatCross_thetaStar_pos A hA hE b h
  have h2 := exp_mul_pow_le lin (S / 2) (edgesIn A b) hin.le (by positivity)
    fun _ => by positivity
  rw [← hfout] at h1
  rw [← hfin] at h2
  refine Real.log_le_log (ppLikelihood_pos A hin hout _ (thetaStar_nonneg A)
    (degree_eq_zero_of_thetaStar_eq_zero A hE) b) ?_
  rw [hL, hL]
  refine mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) ?_) hP
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (by rw [hfout]; positivity) _)

/-- The fitted rate inside groups, `λ_in = 4 E e_in / ∑_r e_r²`. -/
private theorem fitIn_eq (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A) (b : Fin N → Fin B) :
    fitIn A b = 4 * numEdges A * edgesIn A b / ∑ r, (blockDegree A b r : ℝ) ^ 2 := by
  have hs2 : Real.sqrt (2 * numEdges A) ^ 2 = 2 * numEdges A := Real.sq_sqrt (by positivity)
  rw [fitIn, ppMleIn, thetaHat_thetaStar]
  simp only [div_pow, ← Finset.sum_div, hs2]
  have : (numEdges A : ℝ) ≠ 0 := by positivity
  rw [div_div_eq_mul_div]
  ring

/-- The fitted rate between groups, `λ_out = 4 E e_out / (4E² - ∑_r e_r²)`. -/
private theorem fitOut_eq (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) :
    fitOut A b = 4 * numEdges A * edgesOut A b /
      (4 * (numEdges A : ℝ) ^ 2 - ∑ r, (blockDegree A b r : ℝ) ^ 2) := by
  have hs2 : Real.sqrt (2 * numEdges A) ^ 2 = 2 * numEdges A := Real.sq_sqrt (by positivity)
  have hsumE : ∑ s, (blockDegree A b s : ℝ) = 2 * numEdges A := by
    exact_mod_cast (sum_blockDegree_eq_sum_degree A b).trans (sum_degree_eq_two_mul_numEdges A hA)
  have hE' : (numEdges A : ℝ) ≠ 0 := by positivity
  rw [fitOut, ppMleOut, thetaHat_thetaStar, Fin.sum_pairs_lt_mul]
  simp only [div_pow, ← Finset.sum_div, hs2, hsumE]
  rw [div_div_eq_mul_div]
  field_simp
  ring

/-- The profile log-likelihood at positive fitted rates:
`e_in ln λ_in + e_out ln λ_out - E + const`. -/
private theorem profileLogLik_eq (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) (h1 : 0 < fitIn A b) (h2 : 0 < fitOut A b) :
    profileLogLik A b = edgesIn A b * Real.log (fitIn A b) + edgesOut A b * Real.log (fitOut A b) -
      numEdges A + logConst A := by
  have hX : thetaHatCross (thetaStar A) b ≠ 0 := by
    intro h
    have : fitOut A b = edgesOut A b / thetaHatCross (thetaStar A) b := rfl
    rw [this, h, div_zero] at h2
    exact lt_irrefl _ h2
  have hS := thetaHatSq_thetaStar_pos A hA hE b
  have hout : fitOut A b * thetaHatCross (thetaStar A) b = edgesOut A b := by
    change edgesOut A b / thetaHatCross (thetaStar A) b * thetaHatCross (thetaStar A) b = _
    exact div_mul_cancel₀ _ hX
  have hin : fitIn A b * thetaHatSq (thetaStar A) b / 2 = edgesIn A b := by
    change 2 * edgesIn A b / thetaHatSq (thetaStar A) b * thetaHatSq (thetaStar A) b / 2 = _
    rw [div_mul_cancel₀ _ hS.ne']
    ring
  have h6 : (edgesIn A b : ℝ) + edgesOut A b = numEdges A := by exact_mod_cast eq6 A hA b
  rw [profileLogLik,
      log_ppLikelihood A h1 h2 _ (thetaStar_nonneg A) (degree_eq_zero_of_thetaStar_eq_zero A hE),
    hout, hin, logConst, ← h6]
  ring

/-- **With rates estimated with each partition, the likelihood and the modularity part ways**
(`zhang2020:obs2-breakdown`, Section II A, point 2): there is a multigraph with two partitions, both
with `e_r = 2E/B` in every group and with fitted rates `λ_in > λ_out`, that the maximum likelihood
orders one way and the modularity at each partition's fitted `γ` the other way. -/
theorem obs2_breakdown :
    ∃ (N B₁ B₂ : ℕ) (A : Fin N → Fin N → ℕ) (b₁ : Fin N → Fin B₁) (b₂ : Fin N → Fin B₂),
      IsMultigraph A ∧ Function.Surjective b₁ ∧ Function.Surjective b₂ ∧
      (∀ r, B₁ * blockDegree A b₁ r = 2 * numEdges A) ∧
      (∀ r, B₂ * blockDegree A b₂ r = 2 * numEdges A) ∧
      fitOut A b₁ < fitIn A b₁ ∧ fitOut A b₂ < fitIn A b₂ ∧
      profileLogLik A b₂ < profileLogLik A b₁ ∧
      modularity (gammaFit A b₁) A b₁ < modularity (gammaFit A b₂) A b₂ := by
  -- the multigraph `breakdownGraph` with the partitions `{0,1}, {2,3}, {4,5}` and
  -- `{0,1,2}, {3,4,5}`: fitted rates `(3/2, 3/4)` and `(4/3, 2/3)`
  have hA := isMultigraph_breakdownGraph
  have hE : 0 < numEdges breakdownGraph := by rw [numEdges_breakdownGraph]; norm_num
  have hS1 : ∑ r, (blockDegree breakdownGraph breakdownPartition1 r : ℝ) ^ 2 = 48 := by
    exact_mod_cast sum_sq_blockDegree_breakdownPartition1
  have hS2 : ∑ r, (blockDegree breakdownGraph breakdownPartition2 r : ℝ) ^ 2 = 72 := by
    exact_mod_cast sum_sq_blockDegree_breakdownPartition2
  have hin1 : fitIn breakdownGraph breakdownPartition1 = 3 / 2 := by
    rw [fitIn_eq _ hE, hS1, edgesIn_breakdownPartition1, numEdges_breakdownGraph]; norm_num
  have hout1 : fitOut breakdownGraph breakdownPartition1 = 3 / 4 := by
    rw [fitOut_eq _ hA hE, hS1, edgesOut_breakdownPartition1, numEdges_breakdownGraph]; norm_num
  have hin2 : fitIn breakdownGraph breakdownPartition2 = 4 / 3 := by
    rw [fitIn_eq _ hE, hS2, edgesIn_breakdownPartition2, numEdges_breakdownGraph]; norm_num
  have hout2 : fitOut breakdownGraph breakdownPartition2 = 2 / 3 := by
    rw [fitOut_eq _ hA hE, hS2, edgesOut_breakdownPartition2, numEdges_breakdownGraph]; norm_num
  refine ⟨6, 3, 2, breakdownGraph, breakdownPartition1, breakdownPartition2, hA,
      breakdownPartition1_surjective,
    breakdownPartition2_surjective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [numEdges_breakdownGraph]; exact blockDegree_breakdownPartition1
  · rw [numEdges_breakdownGraph]; exact blockDegree_breakdownPartition2
  · rw [hin1, hout1]; norm_num
  · rw [hin2, hout2]; norm_num
  · -- `4 ln(4/3) + 2 ln(2/3) < 3 ln(3/2) + 3 ln(3/4)`, that is `1024/729 < 729/512`
    rw [profileLogLik_eq _ hA hE breakdownPartition1 (by rw [hin1]; norm_num)
        (by rw [hout1]; norm_num),
      profileLogLik_eq _ hA hE breakdownPartition2 (by rw [hin2]; norm_num)
          (by rw [hout2]; norm_num),
      hin1, hout1, hin2, hout2, edgesIn_breakdownPartition1, edgesOut_breakdownPartition1,
      edgesIn_breakdownPartition2, edgesOut_breakdownPartition2]
    have h := Real.log_lt_log (by norm_num) (show ((4 : ℝ) / 3) ^ 4 * (2 / 3) ^ 2 <
      (3 / 2) ^ 3 * (3 / 4) ^ 3 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h ⊢
    linarith
  · -- `Q = 1/2 - 1/(4 ln 2) < 2/3 - 1/(3 ln 2)`, since `ln 2 > 1/2`
    have hl : Real.log (3 / 2) - Real.log (3 / 4) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hl' : Real.log (4 / 3) - Real.log (2 / 3) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have h2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    rw [modularity_eq_edgesIn _ _ hA, modularity_eq_edgesIn _ _ hA, hS1, hS2, gammaFit, gammaFit,
      hin1, hout1, hin2, hout2, gammaRes, gammaRes, hl, hl', edgesIn_breakdownPartition1,
      edgesIn_breakdownPartition2, numEdges_breakdownGraph]
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    have hl2 : 0 < Real.log 2 := by linarith
    push_cast
    rw [← sub_pos]
    have : (2 * 4 - (4 / 3 - 2 / 3) / Real.log 2 * 72 / (2 * 6)) -
        (2 * 3 - (3 / 2 - 3 / 4) / Real.log 2 * 48 / (2 * 6)) = 2 - 1 / Real.log 2 := by
      field_simp
      ring
    rw [this, sub_pos, div_lt_iff₀ hl2]
    linarith

/-- **The partition of maximum likelihood is a fixed point of the updates of `γ`**
(`zhang2020:obs2-ml-fixed-point`, Section II A, point 2): under the constraint of Eq. (17), if `b⋆`
maximizes the profile likelihood over all partitions and its fitted rates have
`λ_in > λ_out > 0`, then `b⋆` maximizes the modularity with its fitted `γ` over all partitions. At
fixed rates the terms `μ` and `E (ln λ_out - λ_out)` do not change the order of the partitions
(`logLik_eq_modularity`), so the scheme of Ref. [21], which alternates the two maximizations, is a
coordinate ascent of the likelihood; `obs2_newman_insufficient` shows that it can stop at another
partition. -/
theorem obs2_ml_fixed_point (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (bstar : Fin N → Fin B) (hout : 0 < fitOut A bstar) (hlt : fitOut A bstar < fitIn A bstar)
    (hmax : ∀ (B' : ℕ) (b : Fin N → Fin B'), profileLogLik A b ≤ profileLogLik A bstar)
    (B' : ℕ) (b : Fin N → Fin B') :
    modularity (gammaFit A bstar) A b ≤ modularity (gammaFit A bstar) A bstar := by
  have hin : 0 < fitIn A bstar := hout.trans hlt
  have h := (logLik_le_profileLogLik A hA hE b (fitIn A bstar) (fitOut A bstar) hin hout).trans
    (hmax B' b)
  rw [profileLogLik, logLik_eq_modularity A hA hE _ _ hin hout b,
    logLik_eq_modularity A hA hE _ _ hin hout bstar, add_le_add_iff_right,
    add_le_add_iff_right] at h
  have hμ : 0 < muRes (fitIn A bstar) (fitOut A bstar) := sub_pos.mpr (Real.log_lt_log hout hlt)
  exact le_of_mul_le_mul_left h (mul_pos hμ (by exact_mod_cast hE))

/-- **Updating `γ` does not restore consistency** (`zhang2020:obs2-newman-scheme`, Section II A,
point 2): there is a multigraph with a partition `b` whose fitted rates have `λ_in > λ_out > 0` and
which maximizes the modularity with its own fitted `γ` over all partitions, a fixed point of the
scheme of Ref. [21] that updates `γ` by Eq. (16), while another partition has a larger profile
likelihood. -/
theorem obs2_newman_insufficient :
    ∃ (N B B' : ℕ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (b' : Fin N → Fin B'),
      IsMultigraph A ∧ 0 < fitOut A b ∧ fitOut A b < fitIn A b ∧
      (∀ (B'' : ℕ) (c : Fin N → Fin B''),
        modularity (gammaFit A b) A c ≤ modularity (gammaFit A b) A b) ∧
      profileLogLik A b < profileLogLik A b' := by
  -- the multigraph `newmanGraph`, `b = {0,5}, {1,3}, {2,4}` with fitted rates
  -- `(40/23, 80/131)`, and `b' = {0,5}, {1,2,3,4}` with fitted rates `(36/25, 4/15)`
  have hA := isMultigraph_newmanGraph
  have hE : 0 < numEdges newmanGraph := by rw [numEdges_newmanGraph]; norm_num
  have hS : ∑ r, (blockDegree newmanGraph newmanPartition r : ℝ) ^ 2 = 138 := by
    exact_mod_cast sum_sq_blockDegree_newmanPartition
  have hS' : ∑ r, (blockDegree newmanGraph newmanPartition' r : ℝ) ^ 2 = 250 := by
    exact_mod_cast sum_sq_blockDegree_newmanPartition'
  have hin : fitIn newmanGraph newmanPartition = 40 / 23 := by
    rw [fitIn_eq _ hE, hS, edgesIn_newmanPartition, numEdges_newmanGraph]; norm_num
  have hout : fitOut newmanGraph newmanPartition = 80 / 131 := by
    rw [fitOut_eq _ hA hE, hS, edgesOut_newmanPartition, numEdges_newmanGraph]; norm_num
  have hin' : fitIn newmanGraph newmanPartition' = 36 / 25 := by
    rw [fitIn_eq _ hE, hS', edgesIn_newmanPartition', numEdges_newmanGraph]; norm_num
  have hout' : fitOut newmanGraph newmanPartition' = 4 / 15 := by
    rw [fitOut_eq _ hA hE, hS', edgesOut_newmanPartition', numEdges_newmanGraph]; norm_num
  refine ⟨6, 3, 2, newmanGraph, newmanPartition, newmanPartition', hA, by rw [hout]; norm_num,
    by rw [hin, hout]; norm_num, fun B'' c => ?_, ?_⟩
  · -- `γ_fit = (3400/3013) / ln(131/46)` lies in `[15/14, 5/3]`, as `ln 2 < ln(131/46) ≤ 21/20`
    have hl : Real.log (40 / 23) - Real.log (80 / 131) = Real.log (131 / 46) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hup : Real.log (131 / 46) ≤ 21 / 20 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (21 / 20 : ℝ) = 1 + 1 / 20 by norm_num,
        Real.exp_add]
      have h1 := Real.exp_one_gt_d9
      have h2 := Real.add_one_le_exp (1 / 20)
      nlinarith
    have hlow : Real.log 2 < Real.log (131 / 46) := Real.log_lt_log (by norm_num) (by norm_num)
    have hl2 := Real.log_two_gt_d9
    have hpos : 0 < Real.log (131 / 46) := by linarith
    have hγ : gammaFit newmanGraph newmanPartition = (3400 / 3013) / Real.log (131 / 46) := by
      rw [gammaFit, gammaRes, hin, hout, hl]; norm_num
    rw [hγ]
    refine modularity_newmanGraph_le _ ?_ ?_ c
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith
  · -- `6 ln(40/23) + 4 ln(80/131) < 9 ln(36/25) + ln(4/15)`
    rw [profileLogLik_eq _ hA hE newmanPartition (by rw [hin]; norm_num) (by rw [hout]; norm_num),
      profileLogLik_eq _ hA hE newmanPartition' (by rw [hin']; norm_num) (by rw [hout']; norm_num),
      hin, hout, hin', hout', edgesIn_newmanPartition, edgesOut_newmanPartition,
          edgesIn_newmanPartition',
      edgesOut_newmanPartition']
    have h := Real.log_lt_log (by norm_num) (show ((40 : ℝ) / 23) ^ 6 * (80 / 131) ^ 4 <
      (36 / 25) ^ 9 * (4 / 15) by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at h
    push_cast at h ⊢
    linarith

end Zhang2020
