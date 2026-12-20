module

public import NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet

/-! # The Dirichlet integral over any finite index type, with natural exponents

`∫ ∏_j x_j^{k_j} (1 - ∑ x)^{k₀} = ∏_j k_j! k₀! / (∑ k + k₀ + |κ|)!` over the unit simplex
`lowerSimplex κ 1`, with the free coordinates indexed by a finite type `κ`: the integral
`integral_lowerSimplex_pow` over `Fin n`, transported along an enumeration of `κ`. -/

@[expose] public section

open Finset MeasureTheory

/-- **The Dirichlet integral with natural exponents** over the unit simplex, with the free
coordinates indexed by a finite type `κ` and the remaining coordinate `1 - ∑ x`:
`∫ ∏_j x_j^{k_j} (1 - ∑ x)^{k₀} = ∏_j k_j! k₀! / (∑ k + k₀ + |κ|)!`. -/
theorem MeasureTheory.integral_lowerSimplex_pow_of_fintype (κ : Type*) [Fintype κ] (k : κ → ℕ)
    (k0 : ℕ) :
    ∫ x in lowerSimplex κ 1, (∏ j, x j ^ k j) * (1 - ∑ j, x j) ^ k0 =
      (∏ j, ((k j).factorial : ℝ)) * k0.factorial /
        ((∑ j, k j + k0 + Fintype.card κ).factorial : ℝ) := by
  set n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let k' : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun j => k (e.symm j)) k0
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have hfx : ∀ x j, f x j = x (e.symm j) := by
    intro x j
    simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hsumf : ∀ x : κ → ℝ, ∑ j, x (e.symm j) = ∑ i, x i := fun x => e.symm.sum_comp x
  have hpre : f ⁻¹' lowerSimplex (Fin n) 1 = lowerSimplex κ 1 := by
    ext x
    simp only [lowerSimplex, Set.mem_preimage, Set.mem_ofPred_eq, hfx, hsumf]
    rw [e.symm.surjective.forall]
  have hG : ∀ x : κ → ℝ, (∏ j : Fin n, f x j ^ k' j.castSucc) *
      (1 - ∑ j, f x j) ^ k' (Fin.last n) = (∏ j, x j ^ k j) * (1 - ∑ j, x j) ^ k0 := by
    intro x
    simp only [k', Fin.snoc_castSucc, Fin.snoc_last, hfx, hsumf]
    rw [e.symm.prod_comp (fun i => x i ^ k i)]
  have hsum : ∑ i, k' i = ∑ j, k j + k0 := by
    simp only [k', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.sum_comp k]
  have hprod : ∏ i, ((k' i).factorial : ℝ) = (∏ j, ((k j).factorial : ℝ)) * k0.factorial := by
    simp only [k', Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.prod_comp (fun i => ((k i).factorial : ℝ))]
  simp_rw [← hG, ← hpre]
  rw [hf.setIntegral_preimage_emb f.measurableEmbedding
    (fun y : Fin n → ℝ => (∏ j : Fin n, y j ^ k' j.castSucc) * (1 - ∑ j, y j) ^ k' (Fin.last n)),
    integral_lowerSimplex_pow n k' one_pos, hsum, hprod, one_pow, one_mul]
