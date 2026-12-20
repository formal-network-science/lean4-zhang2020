module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-! # Appendix B: general equivalences with statistical inference

Any quality function `W(A, b)` defines a model `P(A | b) = e^{W(A,b)} / Z(b)` (Eqs. (B3) and (B4));
with the prior `P(b) = Z(b)/Ω` (Eq. (B6)), maximizing the posterior is maximizing `W` (Eqs. (B7) and
(B8)). The networks form a type `α`, possibly infinite, and the partitions a finite type `β`; the
model needs `Z(b) = ∑_A e^{W(A,b)}` to be finite, which the paper takes for granted. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {α β : Type*}

/-- `Z(b) = ∑_A e^{W(A,b)}`, Eq. (B4) (`zhang2020:eqB4`). -/
noncomputable def partitionFunction (W : α → β → ℝ) (b : β) : ℝ :=
  ∑' A, Real.exp (W A b)

/-- `P(A | b) = e^{W(A,b)} / Z(b)`, Eq. (B3) (`zhang2020:eqB3`). -/
noncomputable def qualityLikelihood (W : α → β → ℝ) (A : α) (b : β) : ℝ :=
  Real.exp (W A b) / partitionFunction W b

/-- `Z(b) > 0` when the series converges. -/
private theorem partitionFunction_pos [Nonempty α] (W : α → β → ℝ) (b : β)
    (hW : Summable fun A => Real.exp (W A b)) : 0 < partitionFunction W b :=
  hW.tsum_pos (fun _ => (Real.exp_pos _).le) (Classical.arbitrary α) (Real.exp_pos _)

/-- **Equations (B3) and (B4)** (`zhang2020:eqB3`): `P(A | b)` is a probability distribution on the
networks when `Z(b)` is finite. -/
theorem eqB3_hasSum [Nonempty α] (W : α → β → ℝ) (b : β) (hW : Summable fun A => Real.exp (W A b)) :
    HasSum (fun A => qualityLikelihood W A b) 1 := by
  have h := hW.hasSum.div_const (partitionFunction W b)
  rwa [← partitionFunction, div_self (partitionFunction_pos W b hW).ne'] at h

/-- **Maximum likelihood of this model is not maximizing `W`** (`zhang2020:ml-not-equivalent`,
Appendix B, after Eq. (B4)): there is a quality function on two networks and two partitions whose
maximizer differs from the maximizer of `P(A | b)`, because of `Z(b)`. Here `W(true, true) = 1`,
`W(false, true) = 2` and `W(·, false) = 0`: on `A = true`, `W` prefers `b = true`, but
`P(true | true) = e/(e + e²) < 1/2 = P(true | false)`. -/
theorem ml_not_equivalent :
    ∃ (W : Bool → Bool → ℝ) (A b b' : Bool), W A b' < W A b ∧
      qualityLikelihood W A b < qualityLikelihood W A b' := by
  refine ⟨fun A b => if b then (if A then 1 else 2) else 0, true, true, false, by norm_num, ?_⟩
  simp only [qualityLikelihood, partitionFunction, tsum_fintype, Fintype.univ_bool]
  simp
  have h1 := Real.exp_pos 1
  have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  linarith

variable [Fintype β]

/-- `Ω = ∑_b Z(b)`. -/
noncomputable def qualityOmega (W : α → β → ℝ) : ℝ :=
  ∑ b, partitionFunction W b

/-- The prior `P(b) = Z(b)/Ω`, Eq. (B6) (`zhang2020:eqB6`). -/
noncomputable def qualityPrior (W : α → β → ℝ) (b : β) : ℝ :=
  partitionFunction W b / qualityOmega W

/-- The posterior `P(b | A) = P(A | b) P(b) / P(A)`, Eq. (B5) (`zhang2020:eqB5`), with
`P(A) = ∑_b P(A | b) P(b)`. -/
noncomputable def qualityPosterior (W : α → β → ℝ) (A : α) (b : β) : ℝ :=
  qualityLikelihood W A b * qualityPrior W b /
    ∑ b', qualityLikelihood W A b' * qualityPrior W b'

/-- **Equations (B5) and (B6)** (`zhang2020:eqB5`): with the prior `Z(b)/Ω`, a probability
distribution on the partitions, the evidence is `P(A) = ∑_b e^{W(A,b)} / Ω` and the posterior is
`P(b | A) = e^{W(A,b)} / ∑_{b'} e^{W(A,b')}`. -/
theorem eqB5_eqB6 [Nonempty β] (W : α → β → ℝ) (hW : ∀ b, Summable fun A => Real.exp (W A b))
    (A : α) :
    ∑ b, qualityPrior W b = 1 ∧
      ∑ b, qualityLikelihood W A b * qualityPrior W b =
        (∑ b, Real.exp (W A b)) / qualityOmega W ∧
      ∀ b, qualityPosterior W A b = Real.exp (W A b) / ∑ b', Real.exp (W A b') := by
  have : Nonempty α := ⟨A⟩
  have hZ : ∀ b, 0 < partitionFunction W b := fun b => partitionFunction_pos W b (hW b)
  have hΩ : 0 < qualityOmega W := Finset.sum_pos (fun b _ => hZ b) univ_nonempty
  have hterm : ∀ b, qualityLikelihood W A b * qualityPrior W b =
      Real.exp (W A b) / qualityOmega W := by
    intro b
    simp only [qualityLikelihood, qualityPrior]
    field_simp [(hZ b).ne']
  have hsum : ∑ b, qualityLikelihood W A b * qualityPrior W b =
      (∑ b, Real.exp (W A b)) / qualityOmega W := by
    simp only [hterm, Finset.sum_div]
  refine ⟨?_, hsum, fun b => ?_⟩
  · simp only [qualityPrior, ← Finset.sum_div]
    exact div_self hΩ.ne'
  · have hS : 0 < ∑ b', Real.exp (W A b') :=
      Finset.sum_pos (fun b _ => Real.exp_pos _) univ_nonempty
    rw [qualityPosterior, hsum, hterm]
    field_simp

/-- **Equations (B7) and (B8)** (`zhang2020:eqB7`): maximizing the posterior is maximizing `W`:
`ln P(b | A)` and `W(A, b)` order the partitions alike. -/
theorem eqB7_eqB8 [Nonempty β] (W : α → β → ℝ) (hW : ∀ b, Summable fun A => Real.exp (W A b))
    (A : α) (b b' : β) :
    Real.log (qualityPosterior W A b) ≤ Real.log (qualityPosterior W A b') ↔ W A b ≤ W A b' := by
  have hpost := (eqB5_eqB6 W hW A).2.2
  have hS : 0 < ∑ b', Real.exp (W A b') :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) univ_nonempty
  rw [hpost, hpost, Real.log_div (Real.exp_pos _).ne' hS.ne',
    Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp, Real.log_exp]
  constructor <;> intro h <;> linarith

end Zhang2020
