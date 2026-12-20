module

public import Zhang2020.Model
public import Zhang2020.Basic.Algebra.BigOperators.FinPairsLt
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas

/-! # The block counts of a multigraph

The identities between the quantities of Section II that count edges: the degrees `k_i`, the number
of edges `E`, the block counts `e_rs`, the sums of degrees `e_r` of the groups and the numbers of
edges `e_in` and `e_out` inside and between groups. A symmetric double sum is its diagonal plus
twice its sum over the pairs `i < j` (`Fin.sum_pairs_symm`), which gives `∑_i k_i = 2E`,
`∑_ij A_ij δ_{b_i,b_j} = 2 e_in`, `∑_ij A_ij (1 - δ_{b_i,b_j}) = 2 e_out`, `e_rs = e_sr`,
`e_rr` even, `∑_s e_rs = e_r`, `∑_r e_rr / 2 = e_in` and `∑_{r<s} e_rs = e_out`; the generalized
modularity of Eq. (19) is written with `e_rr`, `e_in` and `e_r`; and `∑_r θ̂_r² = B`,
`∑_{r<s} θ̂_r θ̂_s = C(B, 2)` when `θ̂_r = 1` in every group. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-! ### The degrees and the number of edges -/

/-- The handshake lemma for multigraphs: `∑_i k_i = 2E`. -/
theorem sum_degree_eq_two_mul_numEdges (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) :
    ∑ i, degree A i = 2 * numEdges A := by
  unfold degree numEdges
  rw [Fin.sum_pairs_symm A hA.1, mul_add, add_comm]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => (Nat.two_mul_div_two_of_even (hA.2 i)).symm

/-- `k_i ≤ 2E` for a multigraph. -/
theorem degree_le_two_mul_numEdges {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (i : Fin N) :
    degree A i ≤ 2 * numEdges A := by
  rw [← sum_degree_eq_two_mul_numEdges A hA]
  exact single_le_sum (f := degree A) (fun i _ => Nat.zero_le _) (mem_univ i)

/-- `k_i ≤ e_{b_i}`: a node has at most the sum of the degrees of its group. -/
theorem degree_le_blockDegree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N) :
    degree A i ≤ blockDegree A b (b i) :=
  Finset.single_le_sum (f := fun j => degree A j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩)

/-- `∏_{i<j} A_ij! ∏_i A_ii!! > 0`, in the reals. -/
theorem cast_adjFactorial_pos (A : Fin N → Fin N → ℕ) : 0 < (adjFactorial A : ℝ) := by
  unfold adjFactorial
  push_cast
  positivity

/-! ### The block counts -/

/-- `e_rs = e_sr` for a symmetric `A`. -/
theorem blockEdges_comm {A : Fin N → Fin N → ℕ} (hA : ∀ i j, A i j = A j i)
    (b : Fin N → Fin B) (r s : Fin B) : blockEdges A b r s = blockEdges A b s r := by
  unfold blockEdges
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [hA i j, and_comm]

/-- `e_rr` is even. -/
theorem even_blockEdges_self {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A) (b : Fin N → Fin B)
    (r : Fin B) : Even (blockEdges A b r r) := by
  unfold blockEdges
  rw [Fin.sum_pairs_symm _ (fun i j => by rw [hA.1 i j]; exact if_congr and_comm rfl rfl)]
  refine (Finset.even_sum _ fun i _ => ?_).add (even_two_mul _)
  split_ifs
  · exact hA.2 i
  · exact Even.zero

/-- `∑_r e_rr = ∑_ij A_ij δ_{b_i,b_j}`. -/
theorem sum_blockEdges_self_eq_sum_sum_ite (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∑ r, blockEdges A b r r = ∑ i, ∑ j, (if b i = b j then A i j else 0) := by
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b i = b j
  · rw [ite_eq_left h, ← h]
    simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun r _ => ite_eq_right fun hr => h (hr.1.trans hr.2.symm)

/-- `∑_s e_rs = e_r`. -/
theorem sum_blockEdges_eq_blockDegree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) :
    ∑ s, blockEdges A b r s = blockDegree A b r := by
  unfold blockEdges blockDegree degree
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  split_ifs with h
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [h]
  · exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j _ => ite_eq_right fun hr => h hr.1

/-- `∑_r e_r = ∑_i k_i`. -/
theorem sum_blockDegree_eq_sum_degree (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∑ r, blockDegree A b r = ∑ i, degree A i :=
  Finset.sum_fiberwise _ _ _

/-- `∑_r ∑_s e_rs = 2E` for a multigraph. -/
theorem sum_sum_blockEdges_eq_two_mul_numEdges {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∑ r, ∑ s, blockEdges A b r s = 2 * numEdges A := by
  simp_rw [sum_blockEdges_eq_blockDegree, sum_blockDegree_eq_sum_degree,
      sum_degree_eq_two_mul_numEdges A hA]

/-- `e_rs ≤ 2E`. -/
theorem blockEdges_le_two_mul_numEdges {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A)
    (b : Fin N → Fin B)
    (r s : Fin B) : blockEdges A b r s ≤ 2 * numEdges A := by
  rw [← sum_degree_eq_two_mul_numEdges A hA, ← sum_blockDegree_eq_sum_degree A b]
  calc blockEdges A b r s ≤ ∑ s, blockEdges A b r s :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    _ = blockDegree A b r := sum_blockEdges_eq_blockDegree A b r
    _ ≤ ∑ r, blockDegree A b r :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)

/-! ### The edges inside and between groups -/

/-- `∑_ij A_ij δ_{b_i,b_j} = 2 e_in`. -/
theorem sum_sum_ite_eq_two_mul_edgesIn (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∑ i, ∑ j, (if b i = b j then A i j else 0) = 2 * edgesIn A b := by
  have hev : Even (∑ i, ∑ j, (if b i = b j then A i j else 0)) := by
    rw [Fin.sum_pairs_symm _ (fun i j => by rw [hA.1 i j]; exact if_congr eq_comm rfl rfl)]
    simp only [ite_true]
    exact (Finset.even_sum _ fun i _ => hA.2 i).add (even_two_mul _)
  rw [edgesIn, Nat.two_mul_div_two_of_even hev]

/-- `∑_ij A_ij (1 - δ_{b_i,b_j}) = 2 e_out`. -/
theorem sum_sum_ite_not_eq_two_mul_edgesOut (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∑ i, ∑ j, (if b i = b j then 0 else A i j) = 2 * edgesOut A b := by
  rw [Fin.sum_pairs_symm _ (fun i j => by rw [hA.1 i j]; exact if_congr eq_comm rfl rfl)]
  simp [edgesOut]

/-- `∑_ij A_ij δ_{b_i,b_j} = 2 (∑_{i<j} A_ij δ_{b_i,b_j} + ∑_i A_ii / 2)` for a multigraph. -/
private theorem sum_sum_ite_eq_two_mul_sum_lt (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∑ i, ∑ j, (if b i = b j then A i j else 0) =
      2 * (∑ i, ∑ j with i < j, (if b i = b j then A i j else 0) + ∑ i, A i i / 2) := by
  obtain ⟨hsymm, heven⟩ := hA
  rw [Fin.sum_pairs_split_lt]
  have h1 : ∀ i j, (if b i = b j then A i j else 0) + (if b j = b i then A j i else 0) =
      2 * (if b i = b j then A i j else 0) := by
    intro i j
    rw [hsymm j i]
    by_cases h : b i = b j
    · simp [h, two_mul]
    · simp [h, Ne.symm h]
  have h2 : ∀ i, (if b i = b i then A i i else 0) = 2 * (A i i / 2) := fun i => by
    simp [Nat.two_mul_div_two_of_even (heven i)]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j,
    Finset.sum_congr rfl fun i _ => h2 i]
  simp_rw [← Finset.mul_sum, ← mul_add]

/-- `e_in = ∑_{i<j} A_ij δ_{b_i b_j} + ∑_i A_ii / 2` for a multigraph. -/
theorem edgesIn_eq_sum_lt_add_sum_div_two (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    edgesIn A b = ∑ i, ∑ j with i < j, (if b i = b j then A i j else 0) + ∑ i, A i i / 2 := by
  unfold edgesIn
  rw [sum_sum_ite_eq_two_mul_sum_lt A hA b]
  exact Nat.mul_div_cancel_left _ two_pos

/-- `e_in = (1/2) ∑_ij A_ij δ_{b_i b_j}` for a multigraph, in the reals. -/
theorem cast_edgesIn_eq_sum_sum (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) :
    (edgesIn A b : ℝ) = ∑ i, ∑ j, (if b i = b j then (1 / 2 : ℝ) else 0) * (A i j : ℝ) := by
  have h : 2 * edgesIn A b = ∑ i, ∑ j, (if b i = b j then A i j else 0) := by
    rw [edgesIn_eq_sum_lt_add_sum_div_two A hA b, sum_sum_ite_eq_two_mul_sum_lt A hA b]
  have h' : (2 : ℝ) * edgesIn A b = ∑ i, ∑ j, (if b i = b j then (A i j : ℝ) else 0) := by
    exact_mod_cast h
  have : (edgesIn A b : ℝ) = (∑ i, ∑ j, (if b i = b j then (A i j : ℝ) else 0)) / 2 := by
    rw [← h']; ring
  rw [this, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- `e_out = ∑_ij [i < j, b_i ≠ b_j] A_ij`, in the reals. -/
theorem cast_edgesOut_eq_sum_sum (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    (edgesOut A b : ℝ) =
      ∑ i, ∑ j, (if i < j ∧ b i ≠ b j then (1 : ℝ) else 0) * (A i j : ℝ) := by
  unfold edgesOut
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : i < j <;> by_cases h2 : b i = b j <;> simp [h1, h2]

/-- `∑_r e_rr / 2 = e_in`. -/
theorem sum_blockEdges_self_div_two_eq_edgesIn {A : Fin N → Fin N → ℕ} (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    ∑ r, blockEdges A b r r / 2 = edgesIn A b := by
  have h := sum_sum_ite_eq_two_mul_edgesIn A hA b
  rw [← sum_blockEdges_self_eq_sum_sum_ite] at h
  have h2 : ∑ r, blockEdges A b r r = 2 * ∑ r, blockEdges A b r r / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ =>
      (Nat.two_mul_div_two_of_even (even_blockEdges_self hA b r)).symm
  omega

/-- `∑_{r<s} e_rs = e_out` for a symmetric `A`. -/
theorem sum_sum_lt_blockEdges_eq_edgesOut {A : Fin N → Fin N → ℕ} (hA : ∀ i j, A i j = A j i)
    (b : Fin N → Fin B) : ∑ r, ∑ s with r < s, blockEdges A b r s = edgesOut A b := by
  -- Both sides are half of `∑_ij A_ij (1 - δ_{b_i,b_j})`.
  set M : Fin N → Fin N → ℕ := fun i j => if b i = b j then 0 else A i j
  have hM : ∀ i j, M i j = M j i := by
    intro i j
    simp only [M, eq_comm (a := b i), hA i j]
  have h1 : ∑ i, ∑ j, M i j = 2 * edgesOut A b := by
    rw [Fin.sum_pairs_symm M hM]
    simp [M, edgesOut]
  have hlt : ∑ r, ∑ s with r < s, blockEdges A b r s =
      ∑ i, ∑ j, if b i < b j then A i j else 0 := by
    unfold blockEdges
    have hr : ∀ r s : Fin B, (if r < s then ∑ i, ∑ j, (if b i = r ∧ b j = s then A i j else 0)
        else 0) = ∑ i, ∑ j, if b i = r ∧ b j = s ∧ r < s then A i j else 0 := by
      intro r s
      split_ifs with h <;> simp [h]
    simp_rw [sum_filter, hr]
    calc ∑ r, ∑ s, ∑ i, ∑ j, (if b i = r ∧ b j = s ∧ r < s then A i j else 0)
        = ∑ r, ∑ i, ∑ j, ∑ s, (if b i = r ∧ b j = s ∧ r < s then A i j else 0) := by
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ = ∑ i, ∑ j, ∑ r, ∑ s, (if b i = r ∧ b j = s ∧ r < s then A i j else 0) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          simp [ite_and]
  have h2 : ∑ i, ∑ j, M i j = 2 * ∑ i, ∑ j, if b i < b j then A i j else 0 := by
    have hsplit : ∀ i j, M i j = (if b i < b j then A i j else 0) +
        (if b j < b i then A i j else 0) := by
      intro i j
      rcases lt_trichotomy (b i) (b j) with h | h | h
      · simp [M, h, h.ne, h.not_gt]
      · simp [M, h]
      · simp [M, h, h.ne', h.not_gt]
    simp_rw [hsplit, sum_add_distrib]
    rw [two_mul]
    congr 1
    rw [sum_comm]
    simp_rw [hA]
  rw [hlt]
  omega

/-- With at most one group, no edge is between groups. -/
theorem edgesOut_eq_zero_of_le_one (hB : B ≤ 1) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    edgesOut A b = 0 := by
  have : Subsingleton (Fin B) := Fin.subsingleton_iff_le_one.2 hB
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  simp [Subsingleton.elim (b i) (b j)]

/-- With no group there is no node, and no edge inside groups. -/
theorem edgesIn_eq_zero_of_eq_zero (hB : B = 0) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    edgesIn A b = 0 := by
  subst hB
  have : IsEmpty (Fin N) := ⟨fun i => (b i).elim0⟩
  simp [edgesIn]

/-- `C(B, 2)^{e_out} ≠ 0`: with at most one group there is no edge between groups. -/
theorem choose_two_pow_edgesOut_ne_zero (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    (B.choose 2 : ℝ) ^ edgesOut A b ≠ 0 := by
  rcases le_or_gt B 1 with h | h
  · rw [edgesOut_eq_zero_of_le_one h, pow_zero]
    exact one_ne_zero
  · exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos h).ne')

/-! ### The groups -/

/-- Every group of a surjective partition is nonempty. -/
theorem groupSize_pos_of_surjective {b : Fin N → Fin B} (hb : Function.Surjective b) (r : Fin B) :
    0 < groupSize b r := by
  obtain ⟨i, hi⟩ := hb r
  exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩

/-- `∑_r θ̂_r² = B` when `θ̂_r = 1` in every group. -/
theorem thetaHatSq_eq_of_thetaHat_eq_one {θ : Fin N → ℝ} {b : Fin N → Fin B}
    (h1 : ∀ r, thetaHat θ b r = 1) :
    thetaHatSq θ b = B := by
  simp [thetaHatSq, h1]

/-- `∑_{r<s} θ̂_r θ̂_s = C(B, 2)` when `θ̂_r = 1` in every group. -/
theorem thetaHatCross_eq_of_thetaHat_eq_one {θ : Fin N → ℝ} {b : Fin N → Fin B}
    (h1 : ∀ r, thetaHat θ b r = 1) : thetaHatCross θ b = B.choose 2 := by
  simp only [thetaHatCross, h1, mul_one, sum_const, nsmul_eq_mul]
  rw [← Fin.sum_card_filter_lt B]
  push_cast
  rfl

/-! ### The modularity in the block counts -/

/-- The modularity of Eq. (19) in the block quantities:
`Q_γ = (∑_r e_rr - γ ∑_r e_r² / 2E) / 2E`. -/
theorem modularity_eq_sum_blockEdges (γ : ℝ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    modularity γ A b = ((∑ r, (blockEdges A b r r : ℝ)) -
      γ * (∑ r, (blockDegree A b r : ℝ) ^ 2) / (2 * numEdges A)) / (2 * numEdges A) := by
  have hin : ∑ r, (blockEdges A b r r : ℝ) =
      ∑ i, ∑ j, if b i = b j then (A i j : ℝ) else 0 := by
    simp only [blockEdges, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
    exact Fin.sum_pairs_same_group b _
  have hsq : ∑ r, (blockDegree A b r : ℝ) ^ 2 =
      ∑ i, ∑ j, if b i = b j then (degree A i : ℝ) * degree A j else 0 := by
    simp only [blockDegree, Nat.cast_sum]
    exact Fin.sum_sq_sum_fiberwise b _
  rw [hin, hsq, modularity, one_div, inv_mul_eq_div]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The modularity of Eq. (19) with `e_in`: `Q_γ = (2 e_in - γ ∑_r e_r² / 2E) / 2E`. -/
theorem modularity_eq_edgesIn (γ : ℝ) (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    modularity γ A b = (2 * (edgesIn A b : ℝ) -
      γ * (∑ r, (blockDegree A b r : ℝ) ^ 2) / (2 * numEdges A)) / (2 * numEdges A) := by
  rw [modularity_eq_sum_blockEdges]
  congr 3
  have h := sum_sum_ite_eq_two_mul_edgesIn A hA b
  have hin : ∑ r, blockEdges A b r r = ∑ i, ∑ j, (if b i = b j then A i j else 0) :=
    Fin.sum_pairs_same_group b A
  exact_mod_cast hin.trans h

end Zhang2020
