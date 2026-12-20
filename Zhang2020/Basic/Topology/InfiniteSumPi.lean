module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Fin

/-! # Sums over the functions to `ℕ` of products of families

For summable families `f i : ℕ → ℝ` of nonnegative terms, indexed by a finite type, the products
`∏ i, f i (g i)` over the functions `g : ι → ℕ` sum to the product of the sums. -/

@[expose] public section

/-- The product of summable nonnegative families over `Fin k` is summable, with the product of the
sums. -/
private theorem hasSum_fin_pi_prod_of_nonneg : ∀ (k : ℕ) (f : Fin k → ℕ → ℝ) (a : Fin k → ℝ),
    (∀ i n, 0 ≤ f i n) → (∀ i, HasSum (f i) (a i)) →
      HasSum (fun g : Fin k → ℕ => ∏ i, f i (g i)) (∏ i, a i)
  | 0, f, a, _, _ => by
    simp
  | k + 1, f, a, hf, h => by
    have ih := hasSum_fin_pi_prod_of_nonneg k (fun i => f i.succ) (fun i => a i.succ)
        (fun i => hf i.succ)
      (fun i => h i.succ)
    have hprod := (h 0).mul ih (Summable.mul_of_nonneg (h 0).summable ih.summable (hf 0)
      (fun g => Finset.prod_nonneg fun i _ => hf i.succ (g i)))
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).hasSum_iff, Fin.prod_univ_succ]
    convert hprod using 1
    funext x
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The product of summable nonnegative families over a finite type is summable, with the product of
the sums. -/
theorem hasSum_pi_prod_of_nonneg {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun g : ι → ℕ => ∏ i, f i (g i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  have H := hasSum_fin_pi_prod_of_nonneg _ (fun j => f (e.symm j)) (fun j => a (e.symm j))
    (fun j => hf (e.symm j)) (fun j => h (e.symm j))
  refine ((e.arrowCongr (Equiv.refl ℕ)).symm.hasSum_iff).mp ?_
  convert H using 1
  · funext g
    simp only [Function.comp_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.symm_symm]
    exact (e.symm.prod_comp fun i => f i (g (e i))).symm.trans (by simp)
  · exact (e.symm.prod_comp a).symm
