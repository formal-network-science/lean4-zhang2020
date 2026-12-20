module

public import Zhang2020.BlockCounts
public import Zhang2020.NetworkCore
public import NetworkScience.Multigraph.Configuration

/-! # The multigraphs with given degrees and block counts, counted by their pairings

The normalization of the microcanonical likelihood of Eq. (29) (Ref. [24], Peixoto 2017) over the
multigraphs with degrees `k` and block counts `e`, by Peixoto (2017)'s argument on the half-edges
`Σ i, Fin (k i)`, `k i` of them at node `i`: a multigraph `A` with degrees `k` is made by
`∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` pairings of the half-edges (King 2004:
`NetworkScience.Multigraph.card_isPairing_ofPairing_eq`), and the pairings with block counts `e`
number `∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` (Peixoto 2012, Eq. (39), multiplied out:
`Equiv.Perm.card_isPairing_classPairCount_mul`), so that the first count, summed over the
multigraphs, gives the second (`sum_prod_factorial_div_adjFactorial`). -/

@[expose] public section

namespace Zhang2020

open Finset Equiv.Perm

variable {N B : ℕ}

/-- Among the half-edges `Σ i, Fin (k i)`, node `i` has `k i`. -/
theorem card_sigma_fst_eq (k : Fin N → ℕ) (i : Fin N) :
    #{s : (Σ i : Fin N, Fin (k i)) | s.1 = i} = k i := by
  rw [card_filter, Fintype.sum_sigma]
  simp [apply_ite Finset.card]

/-- The half-edges of the nodes of group `r` number `∑_{i ∈ r} k_i`. -/
private lemma card_halfEdges_group (k : Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    #{s : (Σ i : Fin N, Fin (k i)) | b s.1 = r} = ∑ i with b i = r, k i := by
  rw [card_filter, Fintype.sum_sigma, sum_filter]
  simp [apply_ite Finset.card]

/-- The block counts of a pairing of half-edges are those of the multigraph it makes. -/
private lemma classPairCount_comp_eq_blockEdges {S : Type*} [Fintype S] [DecidableEq S]
    (v : S → Fin N) (b : Fin N → Fin B) (σ : Equiv.Perm S) :
    classPairCount (b ∘ v) σ = blockEdges (classPairCount v σ) b := by
  funext r s
  rw [classPairCount_comp v b σ r s, blockEdges]
  simp only [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : b i = r
  · simp only [hi, true_and, ite_true]
  · simp [hi]

/-- **The multigraphs with degrees `k` and block counts `e`, counted by their pairings**: for `e`
symmetric with even diagonal and `∑_{i ∈ r} k_i = e_r` in every group,
`∑_A ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!) = ∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` over these
multigraphs `A` (a finite set `U` of them).

Proof: Peixoto (2017)'s argument on the pairings of the half-edges `Σ i, Fin (k i)`. The multigraph
`A` is made by `∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` of them (King 2004:
`NetworkScience.Multigraph.card_isPairing_ofPairing_eq`); each
pairing with block counts `e` makes a multigraph of `U`; and these pairings number
`∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` (Peixoto 2012, Eq. (39), multiplied out:
`Equiv.Perm.card_isPairing_classPairCount_mul`). -/
theorem sum_prod_factorial_div_adjFactorial (k : Fin N → ℕ) (b : Fin N → Fin B)
    (e : Fin B → Fin B → ℕ) (he : ∀ r s, e r s = e s r) (hd : ∀ r, Even (e r r))
    (hk : ∀ r, ∑ i with b i = r, k i = ∑ s, e r s) (U : Finset (Fin N → Fin N → ℕ))
    (hU : ∀ A, A ∈ U ↔ IsMultigraph A ∧ (∀ i, degree A i = k i) ∧ blockEdges A b = e) :
    ∑ A ∈ U, (∏ i, ((k i).factorial : ℝ)) / adjFactorial A =
      (∏ r, ((∑ s, e r s).factorial : ℝ)) /
        ((∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) *
          ∏ r, (Nat.doubleFactorial (e r r) : ℝ)) := by
  classical
  set v : (Σ i : Fin N, Fin (k i)) → Fin N := Sigma.fst with hv
  set T : Finset (Equiv.Perm (Σ i : Fin N, Fin (k i))) :=
    univ.filter fun σ => IsPairing σ ∧ classPairCount (b ∘ v) σ = e
    with hT
  have hmemT : ∀ σ, σ ∈ T ↔
      IsPairing σ ∧ classPairCount (b ∘ v) σ = e := fun σ => by
    simp [hT]
  -- each multigraph of `U` is made by `∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` pairings of `T`
  have hfib : ∀ A ∈ U, (∏ i, ((k i).factorial : ℝ)) / adjFactorial A =
      #{σ ∈ T | classPairCount v σ = A} := by
    intro A hA
    obtain ⟨hAm, hdeg, hbe⟩ := (hU A).1 hA
    have hG := NetworkScience.Multigraph.card_isPairing_ofPairing_eq v (NetworkScience.Multigraph.ofAdj A)
      fun i => by rw [← degree_eq_degree_ofAdj A hAm, hdeg i, hv, card_sigma_fst_eq]
    simp only [adj_ofAdj A hAm, hv, card_sigma_fst_eq] at hG
    have hking : Nat.card {σ : Equiv.Perm (Σ i : Fin N, Fin (k i)) //
        IsPairing σ ∧ classPairCount v σ = A} * (∏ i, ∏ j with i < j, (A i j).factorial) *
          ∏ i, (A i i).doubleFactorial = ∏ i, (k i).factorial := by
      rw [← hG, Nat.card_congr (Equiv.subtypeEquivRight fun σ => and_congr_right fun hσ =>
        (NetworkScience.Multigraph.ofPairing_eq_iff v hσ _).trans (by rw [adj_ofAdj A hAm]))]
    have hc : #{σ ∈ T | classPairCount v σ = A} =
        Nat.card {σ : Equiv.Perm (Σ i : Fin N, Fin (k i)) //
          IsPairing σ ∧ classPairCount v σ = A} := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
      rw [mem_filter, hmemT]
      constructor
      · rintro ⟨⟨hσ, -⟩, hM⟩
        exact ⟨hσ, hM⟩
      · rintro ⟨hσ, hM⟩
        exact ⟨⟨hσ, by rw [classPairCount_comp_eq_blockEdges, hM, hbe]⟩, hM⟩
    rw [hc]
    have hadj : (adjFactorial A : ℝ) ≠ 0 := (cast_adjFactorial_pos A).ne'
    rw [div_eq_iff hadj]
    have h' : ∏ i, (k i).factorial = Nat.card {σ : Equiv.Perm (Σ i : Fin N, Fin (k i)) //
        IsPairing σ ∧ classPairCount v σ = A} * adjFactorial A := by
      rw [← hking, adjFactorial, mul_assoc]
    exact_mod_cast h'
  -- each pairing of `T` makes a multigraph of `U`
  have hmaps : ∀ σ ∈ T, classPairCount v σ ∈ U := by
    intro σ hσT
    obtain ⟨hσ, hbe⟩ := (hmemT σ).1 hσT
    refine (hU _).2 ⟨⟨classPairCount_symm v hσ, even_classPairCount_self v hσ⟩,
      fun i => ?_, ?_⟩
    · rw [degree, ← card_sigma_fst_eq k i]
      exact sum_classPairCount v σ i
    · rw [← classPairCount_comp_eq_blockEdges, hbe]
  -- the pairings of `T` number `∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)`
  have hcount := Equiv.Perm.card_isPairing_classPairCount_mul (b ∘ v) he hd fun r => by
    rw [← hk r, ← card_halfEdges_group k b r]
    rfl
  have hTcard : Nat.card {σ : Equiv.Perm (Σ i : Fin N, Fin (k i)) //
      IsPairing σ ∧ classPairCount (b ∘ v) σ = e} = #T := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun σ => (hmemT σ).symm)
  rw [hTcard] at hcount
  have hrow : ∀ r, #{s : (Σ i : Fin N, Fin (k i)) | (b ∘ v) s = r} = ∑ s, e r s := fun r => by
    rw [← hk r, ← card_halfEdges_group k b r]
    rfl
  simp only [hrow] at hcount
  rw [sum_congr rfl hfib]
  have hsum : ∑ A ∈ U, #{σ ∈ T | classPairCount v σ = A} = #T :=
    (card_eq_sum_card_fiberwise hmaps).symm
  have hQ : (∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun r _ => prod_ne_zero_iff.2 fun s _ => by positivity
  have hD : ∏ r, (Nat.doubleFactorial (e r r) : ℝ) ≠ 0 :=
    prod_ne_zero_iff.2 fun r _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  rw [eq_div_iff (mul_ne_zero hQ hD), ← Nat.cast_sum, hsum]
  have hc' : ((#T * (∏ r, ∏ s with r < s, (e r s).factorial) * ∏ r, (e r r).doubleFactorial : ℕ) :
      ℝ) = ((∏ r, (∑ s, e r s).factorial : ℕ) : ℝ) := by
    rw [hcount]
  push_cast at hc'
  rw [← hc']
  ring

end Zhang2020
