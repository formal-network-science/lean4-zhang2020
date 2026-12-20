module

public import Zhang2020.Basic.Combinatorics.Multinomial
public import Mathlib.Data.Fintype.Pi

/-! # Compositions, and tuples with given sums over the fibers of a map

The tuples `x` supported on a finite set `s` with sum `n` number `C(#s + n - 1, n)` (stars and
bars, `Finset.card_piAntidiag_nat`). Those on a nonempty finite type `ι` with positive entries,
the compositions of `n ≥ 1` into `|ι|` parts, number `C(n - 1, |ι| - 1)`
(`Finset.card_piAntidiag_univ_filter_pos`). The tuples `x : ι → ℕ` whose sum over each fiber
`{i | f i = r}` of a map `f : ι → κ` is `m r` number `∏_r C(|f⁻¹ r| + m r - 1, m r)`
(`Finset.card_filter_sum_fiber_eq`): such a tuple is one tuple with sum `m r` on each fiber. -/

@[expose] public section

open Finset

namespace Finset

variable {ι κ : Type*} [DecidableEq ι]

/-- **Stars and bars**: the tuples `x` supported on `s` with `∑_{i ∈ s} x i = n` number
`C(#s + n - 1, n)`. -/
theorem card_piAntidiag_nat (s : Finset ι) (n : ℕ) :
    #(piAntidiag s n) = (#s + n - 1).choose n := by
  have h := card_finsuppAntidiag_nat_eq_choose (s := s) n
  rw [finsuppAntidiag, card_map, card_attach] at h
  exact h

/-- **Compositions**: the tuples `x : ι → ℕ` with positive entries and sum `n`, the compositions of
`n ≥ 1` into `|ι| ≥ 1` positive parts, number `C(n - 1, |ι| - 1)`. Subtracting `1` from each entry
maps them bijectively onto the tuples with sum `n - |ι|`, of which there are
`C(n - 1, n - |ι|)` (stars and bars). -/
theorem card_piAntidiag_univ_filter_pos [Fintype ι] [Nonempty ι] {n : ℕ} (hn : 0 < n) :
    #{x ∈ piAntidiag (univ : Finset ι) n | ∀ i, 0 < x i} =
      (n - 1).choose (Fintype.card ι - 1) := by
  set c := Fintype.card ι with hc
  have hc0 : 0 < c := Fintype.card_pos
  -- `∑ x = ∑ (x - 1) + |ι|` for a tuple of positive entries
  have hsum : ∀ x : ι → ℕ, (∀ i, 0 < x i) → ∑ i, x i = ∑ i, (x i - 1) + c := fun x hx => by
    have h1 : ∑ i, (x i - 1 + 1) = ∑ i, (x i - 1) + c := by
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [← h1]
    exact sum_congr rfl fun i _ => by have := hx i; omega
  rcases le_or_gt c n with hcn | hcn
  · rw [card_nbij' (t := piAntidiag (univ : Finset ι) (n - c)) (fun x i => x i - 1)
      (fun y i => y i + 1) ?_ ?_ ?_ ?_, card_piAntidiag_nat, card_univ, ← hc]
    · rw [show c + (n - c) - 1 = n - 1 by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    · intro x hx
      have hx' : ∑ i, x i = n ∧ ∀ i, 0 < x i := by simpa using hx
      have hy : ∑ i, (x i - 1) = n - c := by have := hsum x hx'.2; omega
      simpa using hy
    · intro y hy
      have hy' : ∑ i, y i = n - c := by simpa using hy
      have h2 : ∑ i, (y i + 1) = n := by
        rw [sum_add_distrib, hy', sum_const, card_univ, smul_eq_mul, mul_one, ← hc]
        omega
      simpa using h2
    · intro x hx
      have hx' : ∑ i, x i = n ∧ ∀ i, 0 < x i := by simpa using hx
      funext i
      have := hx'.2 i
      simp only
      omega
    · intro y _
      funext i
      simp
  · rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    intro x hx hpos
    have h1 : ∑ i, x i = n := (mem_piAntidiag.1 hx).1
    have := hsum x hpos
    omega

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
