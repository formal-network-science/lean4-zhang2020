module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Currying preserves Lebesgue measure

The measurable equivalence `((Σ i, κ i) → ℝ) ≃ᵐ (∀ i, κ i → ℝ)` that curries a function on a sigma
type of finite types sends Lebesgue measure to Lebesgue measure. -/

@[expose] public section

open MeasureTheory

/-- Currying `((Σ i, κ i) → ℝ) ≃ (∀ i, κ i → ℝ)` preserves Lebesgue measure. -/
theorem MeasureTheory.volume_measurePreserving_piCurry {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)) volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)).symm
      volume volume := by
    refine ⟨(MeasurableEquiv.piCurry _).symm.measurable, ?_⟩
    show _ = Measure.pi fun _ => volume
    refine (Measure.pi_eq fun s hs => ?_).symm
    have hpre : (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i, j⟩ := by
      ext y
      simp [MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry, Sigma.forall]
    rw [MeasurableEquiv.map_apply, hpre, volume_pi_pi]
    simp_rw [volume_pi_pi]
    rw [← Finset.univ_sigma_univ, Finset.prod_sigma]
  exact h.symm
