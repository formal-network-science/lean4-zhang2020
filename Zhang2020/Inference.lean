module

public import Zhang2020.Bayes.NonUniform
public import Zhang2020.External.Hastings1970.MetropolisHastings

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Section III B: the inference algorithm

Sampling the posterior of Eq. (20) by Metropolis–Hastings (Eqs. (42) and (43)), the proposal of a
single move (Eq. (44)), and maximizing by raising the posterior to a power `β → ∞`. -/

@[expose] public section

open Filter Topology Finset

namespace Zhang2020

variable {N B : ℕ}

/-- **The acceptance probability does not need the evidence** (`zhang2020:eq43`, Section III B,
after Eq. (43)): `P(b' | A) / P(b | A) = P(A | b') P(b') / (P(A | b) P(b))`, so the evidence `P(A)`
cancels from the acceptance probability of Eq. (43). -/
theorem eq43_ratio (lik : LabelledPartition N → ℝ) (hev : 0 < ∑ q, lik q * partitionPrior q.2.1)
    (p p' : LabelledPartition N) :
    posterior lik p' / posterior lik p =
      lik p' * partitionPrior p'.2.1 / (lik p * partitionPrior p.2.1) :=
  div_div_div_cancel_right₀ hev.ne' _ _

/-- The posterior of the planted partition model, Eq. (20) with the marginal likelihood of Eq. (37)
(the factor `P(E)` cancels). -/
noncomputable def ppPosterior (A : Fin N → Fin N → ℕ) : LabelledPartition N → ℝ :=
  posterior fun p => ppMarginal A p.2.1

/-- A factor of the likelihood that does not depend on the partition cancels from the posterior. -/
private lemma posterior_mul_const (lik : LabelledPartition N → ℝ) {c : ℝ} (hc : c ≠ 0) :
    posterior (fun p => lik p * c) = posterior lik := by
  funext p
  have hev : ∑ q, lik q * c * partitionPrior q.2.1 = c * ∑ q, lik q * partitionPrior q.2.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [posterior]
  rw [hev, show lik p * c * partitionPrior p.2.1 = c * (lik p * partitionPrior p.2.1) by ring,
    mul_div_mul_left _ _ hc]

/-- **The prior `P(E)` cancels from the posterior** (`zhang2020:PE-cancels`, Section III, after
Eq. (35)): with any prior `P(E)` positive at the number of edges of `A`, the posteriors of the
nonparametric marginal likelihoods of Eqs. (36) and (A6) are those of Eqs. (37) and (41) without
`P(E)`. -/
theorem posterior_PE_cancels (PE : ℕ → ℝ) (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hPE : 0 < PE (numEdges A)) :
    posterior (fun p => nonparametricMarginal PE A p.2.1) = ppPosterior A ∧
      posterior (fun p => nuppNonparametricMarginal PE A p.2.1) =
        posterior fun p => nuppMarginal A p.2.1 := by
  constructor
  · rw [ppPosterior, ← posterior_mul_const (fun p => ppMarginal A p.2.1) hPE.ne']
    exact congrArg posterior (funext fun p => eq36_eq37 PE A hA p.2.1)
  · rw [← posterior_mul_const (fun p => nuppMarginal A p.2.1) hPE.ne']
    exact congrArg posterior (funext fun p => eqA6_eq41 PE A hA p.2.1)

/-- The prior on partitions is positive at every partition into nonempty groups. -/
private lemma partitionPrior_pos (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) :
    0 < partitionPrior b := by
  have hBN : B ≤ N := by simpa using Fintype.card_le_of_surjective b hb
  have hB : 0 < B := (b ⟨0, hN⟩).pos
  unfold partitionPrior
  have hC : (0 : ℝ) < ((N - 1).choose (B - 1) : ℕ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  positivity

/-- The marginal likelihood of Eq. (37) is positive at every partition into nonempty groups. -/
private lemma ppMarginal_pos (A : Fin N → Fin N → ℕ) (hN : 0 < N) (b : Fin N → Fin B)
    (hb : Function.Surjective b) : 0 < ppMarginal A b := by
  have hB : 0 < B := (b ⟨0, hN⟩).pos
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hC : (0 : ℝ) < (B.choose 2 : ℝ) ^ edgesOut A b := by
    rcases Nat.lt_or_ge B 2 with h | h
    · obtain rfl : B = 1 := by omega
      have : edgesOut A b = 0 := by
        simp only [edgesOut]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          ite_eq_left (Subsingleton.elim _ _)
      rw [this, pow_zero]
      exact one_pos
    · exact pow_pos (Nat.cast_pos.2 (Nat.choose_pos h)) _
  have hadj : (0 : ℝ) < adjFactorial A := Nat.cast_pos.2 (Nat.mul_pos
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.factorial_pos _)
    (Finset.prod_pos fun i _ => Nat.doubleFactorial_pos _))
  unfold ppMarginal
  positivity

/-- **The Metropolis–Hastings chain samples the posterior asymptotically** (`zhang2020:mcmc-converges`,
Section III B, after Eq. (43)): for proposals that are irreducible and aperiodic and can propose the
reverse of each move they propose, the law of the chain after `n` steps tends to `P(b | A)`. The paper
asks only for ergodic and aperiodic proposals, which `mh_needs_reverse_moves` shows is not enough;
the condition on the reverse moves is one that suffices. -/
theorem mcmc_converges (A : Fin N → Fin N → ℕ) (hN : 0 < N)
    (q : Matrix (LabelledPartition N) (LabelledPartition N) ℝ)
    (hq : q ∈ Matrix.rowStochastic ℝ (LabelledPartition N)) (hirr : q.IsIrreducible)
    (hap : q.IsAperiodic) (hrev : ∀ p p', 0 < q p p' ↔ 0 < q p' p) (p p' : LabelledPartition N) :
    Tendsto (fun n => (External.Hastings1970.mhKernel (ppPosterior A) q ^ n) p p') atTop
      (𝓝 (ppPosterior A p')) := by
  have hterm : ∀ p : LabelledPartition N, 0 < ppMarginal A p.2.1 * partitionPrior p.2.1 := fun p =>
    mul_pos (ppMarginal_pos A hN p.2.1 p.2.2) (partitionPrior_pos hN p.2.1 p.2.2)
  have hev : 0 < ∑ p : LabelledPartition N, ppMarginal A p.2.1 * partitionPrior p.2.1 :=
    Finset.sum_pos (fun p _ => hterm p) ⟨p, Finset.mem_univ p⟩
  exact External.Hastings1970.tendsto_mhKernel_pow (ppPosterior A) (fun p => div_pos (hterm p) hev)
    (eq20_sum _ hev) q hq hirr hap hrev p p'

/-- **Irreducible aperiodic proposals are not enough** (`zhang2020:mcmc-converges`): on three states
with the uniform target, the proposal that stays or moves to the next state in a cycle, each with
probability `1/2`, is irreducible and aperiodic, but every proposed move is rejected, and the chain
does not leave its starting state. -/
theorem mh_needs_reverse_moves :
    ∃ q : Matrix (Fin 3) (Fin 3) ℝ, q ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ q.IsIrreducible ∧
      q.IsAperiodic ∧ ∀ n, (External.Hastings1970.mhKernel (fun _ => 1 / 3) q ^ n) 0 1 = 0 := by
  let q : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2]
  have hq0 : ∀ i j, 0 ≤ q i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [q]
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · refine Matrix.mem_rowStochastic_iff_sum.2 ⟨hq0, fun i => ?_⟩
    fin_cases i <;> norm_num [q, Fin.sum_univ_three]
  · -- `q ^ 2` has all its entries positive
    refine (Matrix.isIrreducible_iff_exists_pow_pos hq0).2 fun i j => ⟨2, two_pos, ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [q, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · -- `q i i > 0`, a closed path of length `1`
    refine fun i d hd => Nat.dvd_one.1 (hd 1 one_pos ?_)
    fin_cases i <;> norm_num [q]
  · -- every proposed move `i → i + 1` has acceptance `min(1, 0) = 0`, so the chain stays put
    have hmove : ∀ x z, x ≠ z →
        q x z * External.Hastings1970.acceptance (fun _ => 1 / 3) q x z = 0 := by
      intro x z hxz
      fin_cases x <;> fin_cases z <;> simp_all [q, External.Hastings1970.acceptance]
    have hP : External.Hastings1970.mhKernel (fun _ => 1 / 3) q = 1 := by
      ext x y
      rcases eq_or_ne x y with rfl | hxy
      · simp only [External.Hastings1970.mhKernel, ite_true, Matrix.one_apply_eq]
        rw [Finset.sum_eq_zero fun z hz => hmove x z (Finset.mem_filter.1 hz).2.symm, sub_zero]
      · simp only [External.Hastings1970.mhKernel, ite_eq_right hxy, Matrix.one_apply_ne hxy]
        exact hmove x y hxy
    intro n
    rw [hP, one_pow, Matrix.one_apply_ne (by decide)]

/-- The proposal of Eq. (44) (`zhang2020:eq44`): move node `i` to group `r` with probability
`(1 - ε) ∑_j A_ij δ_{b_j,r} / k_i + ε / B`. -/
noncomputable def moveProposal (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N) (ε : ℝ)
    (r : Fin B) : ℝ :=
  (1 - ε) * (∑ j with b j = r, (A i j : ℝ)) / degree A i + ε / B

/-- **Equation (44)** (`zhang2020:eq44`): for a node of positive degree and `0 < ε ≤ 1`, the proposal
is a probability distribution on the groups, and every group has positive probability. -/
theorem eq44 (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (hB : 0 < B) (i : Fin N)
    (hk : 0 < degree A i) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∑ r, moveProposal A b i ε r = 1 ∧ ∀ r, 0 < moveProposal A b i ε r := by
  have hk' : (0 : ℝ) < degree A i := Nat.cast_pos.2 hk
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 hB
  refine ⟨?_, fun r => add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (sub_nonneg.2 hε1)
    (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)) hk'.le) (div_pos hε hB')⟩
  -- the groups of the neighbours of `i` partition its degree, and the `B` groups share `ε`
  have hdeg : ∑ r, ∑ j with b j = r, (A i j : ℝ) = degree A i := by
    rw [Finset.sum_fiberwise, degree, Nat.cast_sum]
  simp only [moveProposal, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hdeg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Maximizing by raising the posterior to a power** (`zhang2020:annealing`, Section III B, end):
for a positive function `f` on a finite set, the normalized `f(x)^β` tends, as `β → ∞`, to the
uniform distribution on the maximizers of `f`. -/
theorem annealing {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (f : S → ℝ)
    (hf : ∀ x, 0 < f x) (x : S) :
    Tendsto (fun β : ℝ => f x ^ β / ∑ y, f y ^ β) atTop
      (𝓝 (if ∀ y, f y ≤ f x then 1 / (#{y | ∀ z, f z ≤ f y} : ℝ) else 0)) := by
  set M := Finset.univ.sup' Finset.univ_nonempty f
  have hfM : ∀ y, f y ≤ M := fun y => Finset.le_sup' f (Finset.mem_univ y)
  have hM : 0 < M := (hf x).trans_le (hfM x)
  -- divide the numerator and the denominator by `M ^ β`
  have hrw : ∀ β : ℝ, f x ^ β / ∑ y, f y ^ β = (f x / M) ^ β / ∑ y, (f y / M) ^ β := fun β => by
    have hd : ∀ y, (f y / M) ^ β = f y ^ β / M ^ β := fun y => Real.div_rpow (hf y).le hM.le β
    simp only [hd, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hM β).ne']
  -- `(f y / M) ^ β` is `1` at a maximizer, and tends to `0` elsewhere
  have hlim : ∀ y, Tendsto (fun β : ℝ => (f y / M) ^ β) atTop
      (𝓝 (if ∀ z, f z ≤ f y then 1 else 0)) := fun y => by
    split_ifs with hy
    · have hyM : f y = M := le_antisymm (hfM y) (Finset.sup'_le _ _ fun z _ => hy z)
      simp [hyM, hM.ne']
    · obtain ⟨z, hz⟩ := not_forall.1 hy
      rw [not_le] at hz
      exact tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_pos (hf y) hM])
        ((div_lt_one hM).2 (hz.trans_le (hfM z)))
  have hsum := tendsto_finsetSum Finset.univ fun y _ => hlim y
  rw [Finset.sum_boole] at hsum
  have hcard : (#{y | ∀ z, f z ≤ f y} : ℝ) ≠ 0 := by
    obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    exact Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨y, by simpa using hy⟩).ne'
  simp_rw [hrw]
  convert (hlim x).div hsum hcard using 2
  split_ifs <;> simp

end Zhang2020
