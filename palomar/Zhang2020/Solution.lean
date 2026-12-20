module

public import Zhang2020.Defs
public import Zhang2020.Bayes.NonUniform
public import Zhang2020.Modularity
public import Zhang2020.Resolution.Bayes
public import Zhang2020.Equivalence
public import Zhang2020.Inference
public import Zhang2020.Artificial
public import Zhang2020.Empirical
public import Zhang2020.Bayes.Moves

/-! # Zhang, Peixoto 2020: the proofs of the statements of record

Restates each theorem of `Zhang2020.Challenge` word for word, in the namespace
`Zhang2020Challenge`, and proves it from the library (formalize-math-paper, Phase 6). It is the
entry point of the library. -/

@[expose] public section

namespace Zhang2020Challenge

open Zhang2020 Finset MeasureTheory Filter Topology

/-- **Eq. (1) is a probability distribution.** -/
theorem eq1_hasSum {N B : ℕ} (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    HasSum (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} => dcsbmLikelihood A.1 lam θ b) 1 := by
  exact Zhang2020.eq1_hasSum lam hlam θ hθ b

/-- **The prior of Eq. (24)**: a probability measure on the product of the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`. -/
theorem eq24_prior {N B : ℕ} (b : Fin N → Fin B) :
    IsProbabilityMeasure (thetaPrior b) ∧
      ∀ᵐ θ ∂(thetaPrior b), (∀ i, 0 ≤ θ i) ∧
        ∀ r, 0 < groupSize b r → ∑ i with b i = r, θ i = 1 := by
  simpa [thetaHat] using Zhang2020.eq24 b

/-- **Eq. (27)**: the marginal likelihood of the planted partition model. -/
theorem eq27 {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    ∫ lin in Set.Ioi 0, ∫ lout in Set.Ioi 0,
        (∫ θ, dcsbmLikelihood A (ppRates lin lout) θ b ∂(thetaPrior b)) *
          (Real.exp (-lin / (2 * lbar)) / (2 * lbar)) * (Real.exp (-lout / lbar) / lbar) =
      (edgesIn A b).factorial * (edgesOut A b).factorial /
          (2 * lbar ^ 2 * ((B : ℝ) / 2 + 1 / (2 * lbar)) ^ (edgesIn A b + 1) *
            ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) *
        (∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) := by
  simpa [canonicalMarginal, canonicalFormula, expDensity] using Zhang2020.eq27 A hA b hb lbar hl

/-- **Eq. (37) is a probability distribution** on the multigraphs with `E` edges. -/
theorem eq37_sum {N B : ℕ} (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, ppMarginal A b = 1 := by
  exact Zhang2020.eq37_sum hN b hb E

/-- **Eq. (41) is a probability distribution** on the multigraphs with `E` edges. -/
theorem eq41_sum {N B : ℕ} (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, nuppMarginal A b = 1 := by
  exact Zhang2020.eq41_sum hN b hb E

/-- **Eqs. (15) to (19)**: at fixed rates and `θ_i = k_i / √(2E)`, the log-likelihood of the planted
partition model is `μ E Q_γ(A, b)` plus a constant that does not depend on the partition. -/
theorem logLik_eq_modularity {N : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) :
    ∃ C : ℝ, ∀ {B : ℕ} (b : Fin N → Fin B),
      Real.log (dcsbmLikelihood A (ppRates lin lout)
          (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b) =
        (Real.log lin - Real.log lout) * numEdges A *
          modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b + C := by
  refine ⟨numEdges A * (Real.log lout - lout) + logConst A, fun b => ?_⟩
  rw [eq5 A hA]
  show Real.log (ppLikelihood A lin lout (thetaStar A) b) = _
  rw [Zhang2020.logLik_eq_modularity A hA hE lin lout hin hout b, muRes, gammaRes]
  ring

/-- **The equivalence with modularity**: for `λ_in > λ_out > 0`, the likelihood at
`θ_i = k_i / √(2E)` and the modularity with `γ = (λ_in - λ_out)/(ln λ_in - ln λ_out)` order all
partitions alike. -/
theorem modularity_equivalence {N B B' : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hout : 0 < lout) (hlt : lout < lin)
    (b : Fin N → Fin B) (b' : Fin N → Fin B') :
    dcsbmLikelihood A (ppRates lin lout) (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b ≤
        dcsbmLikelihood A (ppRates lin lout)
          (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b' ↔
      modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b ≤
        modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b' := by
  rw [eq5 A hA, eq5 A hA]
  exact Zhang2020.modularity_equivalence A hA hE lin lout hout hlt b b'

/-- **Eq. (48)**, corrected: the modularity of the construction of Section IV A. -/
theorem eq48 {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    numEdges A = B * (m + 1) ∧ modularity γ A b = 1 - B / numEdges A - γ / B := by
  exact ⟨(ring_stats A hA b hB m hring).1, Zhang2020.eq48 A hA b hB m hring γ⟩

/-- **Eq. (49)**, corrected: `1 - B/E - γ/B` is largest at `B = √(γE)`, and only there. -/
theorem eq49 (γ E : ℝ) (hγ : 0 < γ) (hE : 0 < E) :
    IsMaxOn (fun x : ℝ => 1 - x / E - γ / x) (Set.Ioi 0) (Real.sqrt (γ * E)) ∧
      ∀ x, 0 < x → 1 - x / E - γ / x = 1 - Real.sqrt (γ * E) / E - γ / Real.sqrt (γ * E) →
        x = Real.sqrt (γ * E) := by
  exact ⟨(Zhang2020.eq49 γ E hγ hE).1, (Zhang2020.eq49 γ E hγ hE).2.1⟩

/-- **The resolution limit**: merging consecutive groups of the construction in pairs raises the
modularity exactly when `B² > 2γE`. -/
theorem merge_iff {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 3 ≤ B) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A b < modularity γ A (mergePairs b) ↔ 2 * γ * numEdges A < (B : ℝ) ^ 2 := by
  exact Zhang2020.merge_iff A hA b hB m hring γ

/-- **Eq. (52)**: the critical points and the maxima of `G` on `(1, N/2)` are at
`B ln N / N → (κ - 2)/2`. -/
theorem eq52 (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (∃ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0) ∧
      (∀ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0 →
        |B * Real.log N / N - (κ - 2) / 2| < ε) ∧
      ∀ B ∈ Set.Icc 1 (N / 2),
        IsMaxOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (N / 2)) B →
        |B * Real.log N / N - (κ - 2) / 2| < ε := by
  exact Zhang2020.eq52 κ hκ ε hε

/-- **No resolution limit**: the exact log-posterior of the construction, under the non-uniform and
the uniform models, is larger for `B ln N / N` within `ε/2` of `(κ - 2)/2` than for `B ln N / N` at
least `ε` from it, for large `N`. -/
theorem exact_maximizer (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) (hεκ : ε ≤ (κ - 2) / 2) :
    ∃ N₀ : ℕ, ∀ N E B B' : ℕ, N₀ ≤ N → E = ⌊κ * N / 2⌋₊ → RingAdmissible N E B →
      RingAdmissible N E B' →
      |(B' : ℝ) * Real.log N / N - (κ - 2) / 2| ≤ ε / 2 →
      ε ≤ |(B : ℝ) * Real.log N / N - (κ - 2) / 2| →
      ringLogPosterior (N / B) (E / B - 1) B < ringLogPosterior (N / B') (E / B' - 1) B' ∧
        ringLogPosteriorUnif (N / B) (E / B - 1) B < ringLogPosteriorUnif (N / B') (E / B' - 1) B' := by
  exact Zhang2020.exact_maximizer κ hκ ε hε hεκ

end Zhang2020Challenge
