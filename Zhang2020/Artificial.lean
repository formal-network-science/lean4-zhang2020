module

public import Zhang2020.Modularity
public import Zhang2020.Bayes.Priors
import Zhang2020.PoissonModel

/-! # Section IV: artificial networks

The parameters of the planted partition model used to sample the artificial networks, the
distribution of partitions that modularity defines (Eq. (45)), and the two resolutions compared,
`γ_true` and `γ_fit` (Eqs. (46) and (47)). -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- `θ̂_r = n_r x` for a constant `θ_i = x`. -/
private lemma thetaHat_const (b : Fin N → Fin B) (x : ℝ) (r : Fin B) :
    thetaHat (fun _ => x) b r = groupSize b r * x := by
  rw [thetaHat, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma sum_ne_const (hB : 1 ≤ B) (q : Fin B) (x : ℝ) :
    ∑ r with r ≠ q, x = (B - 1) * x := by
  rw [Finset.sum_const, Finset.filter_ne' univ q, Finset.card_erase_of_mem (mem_univ q)]
  simp [Nat.cast_sub hB]

/-- The expected degree of node `i` under the planted partition model with a constant `θ_i = x`
and groups of `N/B` nodes: `x (N/B) (λ_in + (B - 1) λ_out)`. -/
private lemma mean_degree_const (b : Fin N → Fin B) (hB : 2 ≤ B)
    (hsize : ∀ r, B * groupSize b r = N) (lin lout : ℝ) (hin : 0 ≤ lin) (hout : 0 ≤ lout) (x : ℝ)
    (hx : 0 ≤ x) (i : Fin N) :
    dcsbmMean (fun A => (degree A i : ℝ)) (ppRates lin lout) (fun _ => x) b =
      x * (N / B * x) * (lin + (B - 1) * lout) := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hn : ∀ r, (groupSize b r : ℝ) = N / B := by
    intro r
    have : (B : ℝ) * groupSize b r = N := by exact_mod_cast hsize r
    field_simp
    linarith
  have h := eq12_eq13 lin lout hin hout (fun _ => x) (fun _ => hx) b i
  rw [h.1, h.2]
  simp only [thetaHat_const, hn]
  rw [sum_ne_const (by omega)]
  ring

/-- **The parameters of the artificial networks** (`zhang2020:artificial-params`, Section IV): with
`B` equal groups, `θ_i = B/N` (so `θ̂_r = 1`), `λ_in = c⟨k⟩N/B` and
`λ_out = (1-c)⟨k⟩N/(B(B-1))`, every node has expected degree `⟨k⟩`. The paper prints `θ_i = 1/B`,
which gives `θ̂_r = N/B²`. -/
theorem artificial_mean_degree (b : Fin N → Fin B) (hB : 2 ≤ B)
    (hsize : ∀ r, B * groupSize b r = N) (k c : ℝ) (hk : 0 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (i : Fin N) :
    dcsbmMean (fun A => (degree A i : ℝ))
        (ppRates (c * k * N / B) ((1 - c) * k * N / (B * (B - 1)))) (fun _ => (B : ℝ) / N) b = k := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have hc' : 0 ≤ 1 - c := by linarith
  have hB1 : 0 < (B : ℝ) - 1 := by linarith
  rw [mean_degree_const b hB hsize _ _ (by positivity) (by positivity) _ (by positivity) i]
  field_simp
  ring

/-- **The printed `θ_i = 1/B` does not give mean degree `⟨k⟩`** (`zhang2020:artificial-params`): with
`θ_i = 1/B` and the same rates, every node has expected degree `⟨k⟩ N² / B⁴`. -/
theorem artificial_mean_degree_printed (b : Fin N → Fin B) (hB : 2 ≤ B)
    (hsize : ∀ r, B * groupSize b r = N) (k c : ℝ) (hk : 0 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (i : Fin N) :
    dcsbmMean (fun A => (degree A i : ℝ))
        (ppRates (c * k * N / B) ((1 - c) * k * N / (B * (B - 1)))) (fun _ => 1 / (B : ℝ)) b =
      k * (N : ℝ) ^ 2 / (B : ℝ) ^ 4 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hN : (0 : ℝ) < N := by exact_mod_cast i.pos
  have hc' : 0 ≤ 1 - c := by linarith
  have hB1 : 0 < (B : ℝ) - 1 := by linarith
  rw [mean_degree_const b hB hsize _ _ (by positivity) (by positivity) _ (by positivity) i]
  field_simp
  ring

/-- **The two ends of the mixing parameter** (`zhang2020:artificial-params`, Section IV): with
`c = 1/B + (1 - 1/B) ε`, `ε = 0` gives `λ_in = λ_out` (a fully random network) and `ε = 1` gives
`λ_out = 0` (all edges inside the groups). -/
theorem artificial_mixing (hB : 2 ≤ B) (k : ℝ) (N : ℝ) :
    (let c := (1 : ℝ) / B + (1 - 1 / B) * 0
     c * k * N / B = (1 - c) * k * N / (B * (B - 1))) ∧
      (let c := (1 : ℝ) / B + (1 - 1 / B) * 1
       (1 - c) * k * N / (B * (B - 1)) = 0) := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by linarith
  constructor
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

/-- The distribution of partitions of Eq. (45) (`zhang2020:eq45`), `P(b | A) = e^{β Q(b, A)} / Z(A)`,
on the labelled partitions. -/
noncomputable def modularityPosterior (γ β : ℝ) (A : Fin N → Fin N → ℕ)
    (p : LabelledPartition N) : ℝ :=
  Real.exp (β * modularity γ A p.2.1) / ∑ q : LabelledPartition N, Real.exp (β * modularity γ A q.2.1)

/-- The likelihood of Eq. (5) at `θ = θ*` is positive. -/
private lemma ppLikelihood_thetaStar_pos (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A)
    {lin lout : ℝ} (hin : 0 < lin) (hout : 0 < lout) (b : Fin N → Fin B) :
    0 < ppLikelihood A lin lout (thetaStar A) b := by
  have hs : 0 < Real.sqrt (2 * numEdges A) := Real.sqrt_pos.mpr (by positivity)
  have hT : 0 < ∏ i, thetaStar A i ^ degree A i := by
    refine Finset.prod_pos fun i _ => ?_
    rcases Nat.eq_zero_or_pos (degree A i) with h | h
    · simp [h]
    · exact pow_pos (div_pos (by exact_mod_cast h) hs) _
  have hadj : 0 < (adjFactorial A : ℝ) := by
    unfold adjFactorial
    push_cast
    positivity
  unfold ppLikelihood
  positivity

/-- **The inverse temperature that makes Eq. (45) proportional to the likelihood**
(`zhang2020:beta-choice`, Section IV): with `γ = γ_true` of Eq. (46) and `θ = θ*`,
`e^{β Q(b)} ∝ P(A | λ_in, λ_out, θ*, b)` for `β = E μ`, since
`ln P(A | λ_in, λ_out, θ*, b) = μ E Q + const` (`logLik_eq_modularity`). The paper chooses
`β = 2 E μ`; `beta_choice_paper` shows that it gives the square of the likelihood. -/
theorem beta_choice (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) {B' : ℕ} (b : Fin N → Fin B)
    (b' : Fin N → Fin B') :
    Real.exp (numEdges A * muRes lin lout * modularity (gammaRes lin lout) A b) /
        Real.exp (numEdges A * muRes lin lout * modularity (gammaRes lin lout) A b') =
      ppLikelihood A lin lout (thetaStar A) b / ppLikelihood A lin lout (thetaStar A) b' := by
  rw [← Real.exp_log (ppLikelihood_thetaStar_pos A hE hin hout b),
    ← Real.exp_log (ppLikelihood_thetaStar_pos A hE hin hout b'),
    logLik_eq_modularity A hA hE lin lout hin hout b,
    logLik_eq_modularity A hA hE lin lout hin hout b', ← Real.exp_sub, ← Real.exp_sub]
  congr 1
  ring

/-- **With `β = 2 E μ`, Eq. (45) is proportional to the square of the likelihood**
(`zhang2020:beta-choice`): `e^{2 E μ Q(b)} / e^{2 E μ Q(b')} = (P(A | b) / P(A | b'))²` at fixed rates
and `θ = θ*`. -/
theorem beta_choice_paper (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (hE : 0 < numEdges A)
    (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) {B' : ℕ} (b : Fin N → Fin B)
    (b' : Fin N → Fin B') :
    Real.exp (2 * numEdges A * muRes lin lout * modularity (gammaRes lin lout) A b) /
        Real.exp (2 * numEdges A * muRes lin lout * modularity (gammaRes lin lout) A b') =
      (ppLikelihood A lin lout (thetaStar A) b / ppLikelihood A lin lout (thetaStar A) b') ^ 2 := by
  rw [← beta_choice A hA hE lin lout hin hout b b', div_pow, sq, sq, ← Real.exp_add,
    ← Real.exp_add]
  congr 1 <;> ring_nf

/-- **Equation (47)** (`zhang2020:eq47`): under the constraint of Eq. (17) and with `e_r = 2E/B` in
every group, the rates of Eqs. (7) and (8) are `λ*_in = B e_in / E` and
`λ*_out = B e_out / (E (B - 1))`. The paper states it under Eq. (17) alone; for other partitions the
rates of Eqs. (7) and (8) are `λ*_in = 4 E e_in / ∑_r e_r²` and `λ*_out = 2 E e_out / ∑_{r<s} e_r e_s`. -/
theorem eq47 (A : Fin N → Fin N → ℕ) (hE : 0 < numEdges A)
    (b : Fin N → Fin B) (hB : 2 ≤ B) (huni : ∀ r, B * blockDegree A b r = 2 * numEdges A) :
    fitIn A b = B * edgesIn A b / numEdges A ∧
      fitOut A b = B * edgesOut A b / (numEdges A * (B - 1)) := by
  have hE' : (0 : ℝ) < numEdges A := by exact_mod_cast hE
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (B : ℝ) ≠ 0 := by positivity
  have hB1 : (B : ℝ) - 1 ≠ 0 := by linarith
  have hs : Real.sqrt (2 * numEdges A) ^ 2 = 2 * numEdges A := Real.sq_sqrt (by positivity)
  have hth : ∀ r, thetaHat (thetaStar A) b r =
      2 * numEdges A / B / Real.sqrt (2 * numEdges A) := by
    intro r
    have hu : (B : ℝ) * blockDegree A b r = 2 * numEdges A := by exact_mod_cast huni r
    rw [(eq17 A b).1 r]
    congr 1
    field_simp
    linarith
  unfold fitIn fitOut ppMleIn ppMleOut
  simp only [hth]
  rw [Fin.sum_pairs_lt_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · rw [div_pow, hs]
    field_simp
  · rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * numEdges A)]
    field_simp

end Zhang2020
