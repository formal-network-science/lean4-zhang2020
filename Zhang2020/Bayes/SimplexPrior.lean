module

public import Zhang2020.Model
public import NetSciSbm.Prior.Simplex

/-! # The moments of the prior on `θ`

The prior `P(θ | b)` of Eq. (24) is the product over the groups of the uniform laws on the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`, with the last node of each group as base point: the library's
`NetSciSbm.simplexPrior` with `c_r = 1` (`thetaPrior_eq_simplexPrior`). Its moments are then a
product of Dirichlet integrals, one for each group (`integral_prod_pow_thetaPrior`),

`∫ ∏_i θ_i^{k_i} dP(θ | b) = ∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`, `e_r = ∑_{i ∈ r} k_i`,

and it is a probability law carried by the simplices (`thetaPrior_univ`, `ae_thetaPrior`). -/

@[expose] public section

open Finset MeasureTheory NetSciSbm

namespace Zhang2020

variable {N B : ℕ}

/-- The nodes that are not the last of their group are free coordinates of the groups. -/
theorem isFree_not_isLastInGroup (b : Fin N → Fin B) : IsFree b fun i => ¬IsLastInGroup b i :=
  isFree_not_forall_le b

/-- **The prior on `θ` of Eq. (24) is the uniform prior on the simplices of the groups** of the
library, with the last node of each group as base and `c_r = 1`. -/
theorem thetaPrior_eq_simplexPrior (b : Fin N → Fin B) :
    thetaPrior b = simplexPrior b (fun i => ¬IsLastInGroup b i) fun _ => 1 := by
  have h : completeTheta b = completeSimplex b (fun i => ¬IsLastInGroup b i) fun _ => 1 := by
    funext x i
    simp only [completeTheta, completeSimplex, dite_not]
  rw [thetaPrior, simplexPrior, h]
  simp only [one_pow, div_one, ← Nat.cast_prod, ENNReal.ofReal_natCast]
  rfl

/-- **The moments of the prior on `θ`**: `∫ ∏_i θ_i^{k_i} dP(θ | b) =
∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`. -/
theorem integral_prod_pow_thetaPrior (b : Fin N → Fin B) (k : Fin N → ℕ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(thetaPrior b) =
      ∏ r, ((groupSize b r - 1).factorial : ℝ) * (∏ i with b i = r, ((k i).factorial : ℝ)) /
        ((∑ i with b i = r, k i) + groupSize b r - 1).factorial := by
  rw [thetaPrior_eq_simplexPrior, (isFree_not_isLastInGroup b).integral_prod_pow_simplexPrior
    (fun _ => zero_le_one) fun _ => one_pos]
  refine prod_congr rfl fun r _ => ?_
  simp only [one_pow, one_mul]
  rcases Nat.eq_zero_or_pos (groupSize b r) with h0 | hpos
  · have : ({i | b i = r} : Finset (Fin N)) = ∅ := card_eq_zero.1 h0
    simp [this, Nat.factorial_ne_zero]
  · rw [Nat.add_sub_assoc hpos]
    rfl

/-- `∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`, the moment of the prior on `θ` of
`∏_i θ_i^{k_i}`, is `∏_r (n_r-1)!/(e_r+n_r-1)! ⋅ ∏_i k_i!`. -/
theorem prod_moment_degree_eq (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∏ r, ((groupSize b r - 1).factorial : ℝ) * (∏ i with b i = r, ((degree A i).factorial : ℝ)) /
        ((∑ i with b i = r, degree A i) + groupSize b r - 1).factorial =
      (∏ r, ((groupSize b r - 1).factorial : ℝ) /
        (blockDegree A b r + groupSize b r - 1).factorial) * ∏ i, ((degree A i).factorial : ℝ) := by
  rw [← prod_fiberwise univ b (fun i => ((degree A i).factorial : ℝ)), ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [blockDegree]
  ring

/-- The prior on `θ` has total mass `1`. -/
theorem thetaPrior_univ (b : Fin N → Fin B) : thetaPrior b Set.univ = 1 := by
  have := (isFree_not_isLastInGroup b).isProbabilityMeasure_simplexPrior
    (c := fun _ => (1 : ℝ)) (fun _ => zero_le_one) fun _ => one_pos
  rw [thetaPrior_eq_simplexPrior]
  exact measure_univ

/-- On the support of the prior, `θ ≥ 0` and `θ̂_r = 1` in every nonempty group. -/
theorem ae_thetaPrior (b : Fin N → Fin B) :
    ∀ᵐ θ ∂(thetaPrior b), (∀ i, 0 ≤ θ i) ∧ ∀ r, 0 < groupSize b r → thetaHat θ b r = 1 := by
  rw [thetaPrior_eq_simplexPrior]
  filter_upwards [(isFree_not_isLastInGroup b).ae_simplexPrior fun _ => 1] with θ hθ
  exact ⟨hθ.1, fun r hr => hθ.2 r hr.ne'⟩

end Zhang2020
