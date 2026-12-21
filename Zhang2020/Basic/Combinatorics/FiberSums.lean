module

public import Zhang2020.Basic.Combinatorics.Multinomial
public import Mathlib.Data.Fintype.Pi

/-! # Tuples with given sums over the fibers of a map

The tuples `x : ι → ℕ` whose sum over each fiber `{i | f i = r}` of a map `f : ι → κ` is `m r`
number `∏_r C(|f⁻¹ r| + m r - 1, m r)` (`Finset.card_filter_sum_fiber_eq`): such a tuple is one
tuple with sum `m r` on each fiber, which stars and bars counts (`Finset.card_piAntidiag_nat`). -/

@[expose] public section

open Finset

namespace Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- **Tuples with given sums over the fibers of a map**: the `x : ι → ℕ` (entries at most
`M ≥ m r`) with `∑_{i ∈ f⁻¹ r} x i = m r` for every `r` number `∏_r C(|f⁻¹ r| + m r - 1, m r)`.
Restricting `x` to each fiber is a bijection onto the families of tuples, one supported on each
fiber with sum `m r`, which stars and bars counts. -/
theorem card_filter_sum_fiber_eq [Fintype ι] [Fintype κ] [DecidableEq κ] (f : ι → κ)
    (m : κ → ℕ) {M : ℕ} (hM : ∀ r, m r ≤ M) :
    #{x ∈ Fintype.piFinset fun _ : ι => range (M + 1) | ∀ r, ∑ i with f i = r, x i = m r} =
      ∏ r, (#{i | f i = r} + m r - 1).choose (m r) := by
  set T := Fintype.piFinset fun r => piAntidiag ({i | f i = r} : Finset ι) (m r) with hT
  have hcard : #T = ∏ r, (#{i | f i = r} + m r - 1).choose (m r) := by
    rw [hT, Fintype.card_piFinset]
    exact prod_congr rfl fun r _ => card_piAntidiag_nat _ _
  have hmemT : ∀ F : κ → ι → ℕ, F ∈ T ↔
      ∀ r, (∑ i with f i = r, F r i = m r) ∧ ∀ i, F r i ≠ 0 → f i = r := fun F => by
    simp [hT, Fintype.mem_piFinset, mem_piAntidiag]
  rw [← hcard]
  refine card_nbij' (fun x r i => if f i = r then x i else 0) (fun F i => F (f i) i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    rw [mem_coe, hmemT]
    intro r
    refine ⟨?_, fun i hi => ?_⟩
    · rw [← hx.2 r]
      exact sum_congr rfl fun i hi => ite_eq_left (mem_filter.1 hi).2
    · by_contra h
      exact hi (ite_eq_right h)
  · intro F hF
    rw [mem_coe, hmemT] at hF
    simp only [coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, fun r => ?_⟩
    · have hle : F (f i) i ≤ ∑ j with f j = f i, F (f i) j :=
        single_le_sum (f := F (f i)) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ i, rfl⟩)
      rw [(hF (f i)).1] at hle
      have := hM (f i)
      omega
    · rw [← (hF r).1]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  · intro x _
    funext i
    simp
  · intro F hF
    rw [mem_coe, hmemT] at hF
    funext r i
    by_cases h : f i = r
    · subst h
      simp
    · change (if f i = r then F (f i) i else 0) = F r i
      rw [ite_eq_right h]
      by_contra h0
      exact h ((hF r).2 i (Ne.symm h0))

end Finset
