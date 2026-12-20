module

public import Zhang2020.Modularity
public import Mathlib.Data.Fintype.Perm
import Zhang2020.BlockCounts

/-! # Section V: empirical networks

Model selection by the posterior odds (Eqs. (53) to (55)), the modularity of each community
(Fig. 4), and the normalized maximum overlap distance between partitions (Eq. (56)). The empirical
results of the section are not formalized. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- **Equations (53), (54) and (55)** (`zhang2020:eq53`): the posterior odds of two partitions under
two models, `Λ = P(b₁, M₁ | A) / P(b₂, M₂ | A) = P(A, b₁ | M₁) P(M₁) / (P(A, b₂ | M₂) P(M₂))`, is
`exp(Σ₂ - Σ₁)` when `P(M₁) = P(M₂)`, with `Σ_i = -ln P(A, b_i | M_i)`. The joint probabilities
`P(A, b_i | M_i)` are positive and `P(A)` is the evidence summed over the models. -/
theorem eq53_eq55 (pA pAb₁ pAb₂ pM₁ pM₂ : ℝ) (hA : 0 < pA) (h₁ : 0 < pAb₁) (h₂ : 0 < pAb₂)
    (hM : 0 < pM₁) (hM' : pM₁ = pM₂) :
    (pAb₁ * pM₁ / pA) / (pAb₂ * pM₂ / pA) = pAb₁ * pM₁ / (pAb₂ * pM₂) ∧
      pAb₁ * pM₁ / (pAb₂ * pM₂) = Real.exp (-Real.log pAb₂ - -Real.log pAb₁) := by
  subst hM'
  refine ⟨by field_simp, ?_⟩
  rw [show -Real.log pAb₂ - -Real.log pAb₁ = Real.log pAb₁ - Real.log pAb₂ by ring,
    Real.exp_sub, Real.exp_log h₁, Real.exp_log h₂]
  field_simp

/-- The modularity of group `r` (Fig. 4): `q_r = (e_rr - e_r²/2E)/2E`. -/
noncomputable def groupModularity (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) : ℝ :=
  ((blockEdges A b r r : ℝ) - (blockDegree A b r : ℝ) ^ 2 / (2 * numEdges A)) / (2 * numEdges A)

/-- **The modularity is the sum of the modularities of the groups** (`zhang2020:q_r`, Fig. 4):
`Q = ∑_r q_r`, for `γ = 1`. -/
theorem modularity_eq_sum (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    modularity 1 A b = ∑ r, groupModularity A b r := by
  rw [modularity_eq_sum_blockEdges]
  simp only [groupModularity, ← Finset.sum_div, Finset.sum_sub_distrib, one_mul]

/-- The normalized maximum overlap distance of Eq. (56) (`zhang2020:eq56`, Ref. [44]) between two
partitions with the same number of labels:
`d(b, c) = 1 - (1/N) max_μ ∑_i δ_{b_i, μ(c_i)}`, over the bijections `μ` of the labels. -/
noncomputable def overlapDistance (b c : Fin N → Fin B) : ℝ :=
  1 - (univ.sup fun μ : Equiv.Perm (Fin B) => #{i | b i = μ (c i)} : ℕ) / N

end Zhang2020
