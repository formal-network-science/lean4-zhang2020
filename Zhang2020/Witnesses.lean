module

public import Zhang2020.BlockCounts

/-! # The multigraphs that witness Section II A, point 2

The block quantities of the small multigraphs on six nodes that witness the observations of
point 2 of Section II A, and, for the witness of `obs2_newman_insufficient`, the maximality of
one partition for the modularity at every resolution in `[15/14, 5/3]`.

The modularity of a partition depends only on which pairs of nodes share a group. Each partition
of `Fin 6` is the partition of the map that sends a node to the first node of its group, a map
`g` with `g i ≤ i`. For each such map the comparison of modularities reduces to two inequalities
between natural numbers, which the kernel checks. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-! ### The modularity depends only on the pairs of nodes that share a group -/

/-- Partitions with the same pairs of nodes in common groups have the same modularity. -/
private theorem modularity_congr {B' : ℕ} (γ : ℝ) (A : Fin N → Fin N → ℕ) (c : Fin N → Fin B)
    (g : Fin N → Fin B') (h : ∀ i j, c i = c j ↔ g i = g j) :
    modularity γ A c = modularity γ A g := by
  unfold modularity
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => if_congr (h i j) rfl rfl

/-- The first node of the group of `i`. -/
private def firstInGroup {β : Type*} [DecidableEq β] (c : Fin N → β) (i : Fin N) : Fin N :=
  (univ.filter fun j => c j = c i).min' ⟨i, by simp⟩

private theorem firstInGroup_le {β : Type*} [DecidableEq β] (c : Fin N → β) (i : Fin N) :
    firstInGroup c i ≤ i :=
  Finset.min'_le _ _ (by simp)

private theorem firstInGroup_spec {β : Type*} [DecidableEq β] (c : Fin N → β) (i : Fin N) :
    c (firstInGroup c i) = c i :=
  (Finset.mem_filter.mp (Finset.min'_mem (univ.filter fun j => c j = c i) ⟨i, by simp⟩)).2

private theorem eq_iff_firstInGroup_eq {β : Type*} [DecidableEq β] (c : Fin N → β) (i j : Fin N) :
    c i = c j ↔ firstInGroup c i = firstInGroup c j := by
  constructor
  · intro h
    unfold firstInGroup
    congr 2
    ext k
    simp [h]
  · intro h
    rw [← firstInGroup_spec c i, ← firstInGroup_spec c j, h]

/-- The modularity with the sums over the pairs in common groups as natural numbers. -/
private theorem modularity_eq_nat (γ : ℝ) (A : Fin N → Fin N → ℕ) (g : Fin N → Fin B) :
    modularity γ A g =
      (((∑ i, ∑ j, if g i = g j then A i j else 0 : ℕ) : ℝ) -
        γ * ((∑ i, ∑ j, if g i = g j then degree A i * degree A j else 0 : ℕ) : ℝ) /
          (2 * numEdges A)) / (2 * numEdges A) := by
  rw [modularity, one_div, inv_mul_eq_div]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### The witness of `obs2_newman_insufficient` -/

/-- The multigraph on six nodes with `E = 10`: the edges `{0,2}`, `{1,3}`, `{2,4}`, `{3,4}`, two
edges `{0,5}`, two edges `{2,3}`, and a self-loop at `2` and at `3`. -/
def newmanGraph : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 1, 0, 0, 2],
    ![0, 0, 0, 1, 0, 0],
    ![1, 0, 2, 2, 1, 0],
    ![0, 1, 2, 2, 1, 0],
    ![0, 0, 1, 1, 0, 0],
    ![2, 0, 0, 0, 0, 0]]

/-- The partition `{0,5}, {1,3}, {2,4}`. -/
def newmanPartition : Fin 6 → Fin 3 :=
  ![0, 1, 2, 1, 2, 0]

/-- The partition `{0,5}, {1,2,3,4}`. -/
def newmanPartition' : Fin 6 → Fin 2 :=
  ![0, 1, 1, 1, 1, 0]

theorem isMultigraph_newmanGraph : IsMultigraph newmanGraph := by decide +kernel

theorem numEdges_newmanGraph : numEdges newmanGraph = 10 := by decide +kernel

theorem edgesIn_newmanPartition : edgesIn newmanGraph newmanPartition = 6 := by decide +kernel

theorem edgesOut_newmanPartition : edgesOut newmanGraph newmanPartition = 4 := by decide +kernel

theorem sum_sq_blockDegree_newmanPartition :
    ∑ r, blockDegree newmanGraph newmanPartition r ^ 2 = 138 := by
  decide +kernel

theorem edgesIn_newmanPartition' : edgesIn newmanGraph newmanPartition' = 9 := by decide +kernel

theorem edgesOut_newmanPartition' : edgesOut newmanGraph newmanPartition' = 1 := by decide +kernel

theorem sum_sq_blockDegree_newmanPartition' :
    ∑ r, blockDegree newmanGraph newmanPartition' r ^ 2 = 250 := by
  decide +kernel

/-- `∑_ij A_ij δ_{g_i,g_j}` for the multigraph `newmanGraph`. -/
private def newmanSumIn (g : Fin 6 → Fin 6) : ℕ :=
  ∑ i, ∑ j, if g i = g j then newmanGraph i j else 0

/-- `∑_ij k_i k_j δ_{g_i,g_j}` for the multigraph `newmanGraph`. -/
private def newmanSumSq (g : Fin 6 → Fin 6) : ℕ :=
  ∑ i, ∑ j, if g i = g j then degree newmanGraph i * degree newmanGraph j else 0

/-- The map `g` with `g 0 = 0` and `g i = a_i` for `i ≥ 1`, where `a_i ≤ i`. -/
private def mkMap (a1 : Fin 2) (a2 : Fin 3) (a3 : Fin 4) (a4 : Fin 5) (a5 : Fin 6) :
    Fin 6 → Fin 6 :=
  ![0, Fin.castLE (by norm_num) a1, Fin.castLE (by norm_num) a2, Fin.castLE (by norm_num) a3,
    Fin.castLE (by norm_num) a4, a5]

/-- The finite check: for every map `g` with `g i ≤ i`, with `dI` and `dS` the differences of
`∑_ij A_ij δ_{g_i,g_j}` and `∑_ij k_i k_j δ_{g_i,g_j}` from their values `12` and `138` at the
partition `{0,5}, {1,3}, {2,4}`, `280 dI ≤ 15 dS` and `12 dI ≤ dS`. -/
private theorem newman_check : ∀ (a1 : Fin 2) (a2 : Fin 3) (a3 : Fin 4) (a4 : Fin 5) (a5 : Fin 6),
    280 * newmanSumIn (mkMap a1 a2 a3 a4 a5) + 15 * 138 ≤
        280 * 12 + 15 * newmanSumSq (mkMap a1 a2 a3 a4 a5) ∧
      12 * newmanSumIn (mkMap a1 a2 a3 a4 a5) + 138 ≤
        12 * 12 + newmanSumSq (mkMap a1 a2 a3 a4 a5) := by
  decide +kernel

/-- Every map `g : Fin 6 → Fin 6` with `g i ≤ i` is one of the maps `mkMap`. -/
private theorem eq_mkMap (g : Fin 6 → Fin 6) (hg : ∀ i, g i ≤ i) :
    ∃ (a1 : Fin 2) (a2 : Fin 3) (a3 : Fin 4) (a4 : Fin 5) (a5 : Fin 6),
      g = mkMap a1 a2 a3 a4 a5 := by
  have h : ∀ i, (g i).val ≤ i.val := fun i => hg i
  refine ⟨⟨g 1, by have := h 1; simp at this; omega⟩, ⟨g 2, by have := h 2; simp at this; omega⟩,
    ⟨g 3, by have := h 3; simp at this; omega⟩, ⟨g 4, by have := h 4; simp at this; omega⟩,
    g 5, ?_⟩
  funext i
  fin_cases i
  · have := h 0
    simp only [Fin.val_zero, nonpos_iff_eq_zero] at this
    exact Fin.ext this
  all_goals rfl

/-- The comparison of two affine functions of `γ` from their comparison at `γ = 15/14` and at
`γ = 5/3`. -/
private theorem affine_le_of_ends (γ I S : ℝ) (h1 : 15 / 14 ≤ γ) (h2 : γ ≤ 5 / 3)
    (e1 : 280 * I + 15 * 138 ≤ 280 * 12 + 15 * S) (e2 : 12 * I + 138 ≤ 12 * 12 + S) :
    (I - γ * S / 20) / 20 ≤ (12 - γ * 138 / 20) / 20 := by
  rw [div_le_div_iff_of_pos_right (by norm_num)]
  rcases le_or_gt 138 S with hS | hS
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hS)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hS.le)]

/-- **The partition `{0,5}, {1,3}, {2,4}` maximizes the modularity of `newmanGraph` at every
resolution in `[15/14, 5/3]`**, over all partitions into any number of groups. The modularity is
affine in `γ`, so the comparison at the two ends of the interval is the finite check
`newman_check`. -/
theorem modularity_newmanGraph_le (γ : ℝ) (h1 : 15 / 14 ≤ γ) (h2 : γ ≤ 5 / 3) {B'' : ℕ}
    (c : Fin 6 → Fin B'') :
    modularity γ newmanGraph c ≤ modularity γ newmanGraph newmanPartition := by
  rw [modularity_congr γ newmanGraph c (firstInGroup c) (eq_iff_firstInGroup_eq c)]
  obtain ⟨a1, a2, a3, a4, a5, hg⟩ := eq_mkMap (firstInGroup c) (firstInGroup_le c)
  obtain ⟨hc1, hc2⟩ := newman_check a1 a2 a3 a4 a5
  rw [← hg] at hc1 hc2
  have hb1 : (∑ i, ∑ j, if newmanPartition i = newmanPartition j then newmanGraph i j else 0) =
      12 := by
    decide +kernel
  have hb2 : (∑ i, ∑ j, if newmanPartition i = newmanPartition j then
      degree newmanGraph i * degree newmanGraph j else 0) = 138 := by
    decide +kernel
  have hmod : ∀ g : Fin 6 → Fin 6, modularity γ newmanGraph g =
      ((newmanSumIn g : ℝ) - γ * (newmanSumSq g : ℝ) / 20) / 20 := by
    intro g
    rw [modularity_eq_nat, numEdges_newmanGraph]
    unfold newmanSumIn newmanSumSq
    norm_num
  have hmodb : modularity γ newmanGraph newmanPartition = (12 - γ * 138 / 20) / 20 := by
    rw [modularity_eq_nat, numEdges_newmanGraph, hb1, hb2]
    norm_num
  rw [hmod, hmodb]
  exact affine_le_of_ends γ _ _ h1 h2 (by exact_mod_cast hc1) (by exact_mod_cast hc2)

/-! ### The witness of `obs2_breakdown` -/

/-- The multigraph on six nodes with `E = 6`: the edges `{0,2}`, `{0,4}`, `{2,3}`, `{3,4}` and a
self-loop at `0` and at `4`. -/
def breakdownGraph : Fin 6 → Fin 6 → ℕ :=
  ![![2, 0, 1, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 1, 0],
    ![1, 0, 0, 1, 2, 0],
    ![0, 0, 0, 0, 0, 0]]

/-- The partition `{0,1}, {2,3}, {4,5}`. -/
def breakdownPartition1 : Fin 6 → Fin 3 :=
  ![0, 0, 1, 1, 2, 2]

/-- The partition `{0,1,2}, {3,4,5}`. -/
def breakdownPartition2 : Fin 6 → Fin 2 :=
  ![0, 0, 0, 1, 1, 1]

theorem isMultigraph_breakdownGraph : IsMultigraph breakdownGraph := by decide +kernel

theorem numEdges_breakdownGraph : numEdges breakdownGraph = 6 := by decide +kernel

theorem breakdownPartition1_surjective : Function.Surjective breakdownPartition1 := by
  decide +kernel

theorem breakdownPartition2_surjective : Function.Surjective breakdownPartition2 := by
  decide +kernel

theorem blockDegree_breakdownPartition1 :
    ∀ r, 3 * blockDegree breakdownGraph breakdownPartition1 r = 2 * 6 := by
  decide +kernel

theorem blockDegree_breakdownPartition2 :
    ∀ r, 2 * blockDegree breakdownGraph breakdownPartition2 r = 2 * 6 := by
  decide +kernel

theorem edgesIn_breakdownPartition1 : edgesIn breakdownGraph breakdownPartition1 = 3 := by
  decide +kernel

theorem edgesOut_breakdownPartition1 : edgesOut breakdownGraph breakdownPartition1 = 3 := by
  decide +kernel

theorem sum_sq_blockDegree_breakdownPartition1 :
    ∑ r, blockDegree breakdownGraph breakdownPartition1 r ^ 2 = 48 := by
  decide +kernel

theorem edgesIn_breakdownPartition2 : edgesIn breakdownGraph breakdownPartition2 = 4 := by
  decide +kernel

theorem edgesOut_breakdownPartition2 : edgesOut breakdownGraph breakdownPartition2 = 2 := by
  decide +kernel

theorem sum_sq_blockDegree_breakdownPartition2 :
    ∑ r, blockDegree breakdownGraph breakdownPartition2 r ^ 2 = 72 := by
  decide +kernel

end Zhang2020
