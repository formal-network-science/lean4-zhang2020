module

public import Zhang2020.Resolution.Bayes

/-! # Section IV A: the merge of the ring in pairs

Merging consecutive groups of the construction of Section IV A in pairs gives the construction with
half as many groups, at the same `N` and `E` (`isRing_mergePairs`). So the values that the paper
compares at `B` and `B/2` groups, the modularity of Eq. (48) and the log-posterior of the
construction, are those of two partitions of one network: the planted partition and its merge in
pairs (`modularity_mergePairs`, `pairMerge_logPosterior`). -/

@[expose] public section

open Finset

namespace Zhang2020

variable {N B : ℕ}

/-- The block counts of a coarsening `g ∘ b` of a partition `b` are sums of those of `b`. -/
theorem blockEdges_comp {K : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (g : Fin B → Fin K) (R S : Fin K) :
    blockEdges A (fun i => g (b i)) R S =
      ∑ r, ∑ s, if g r = R ∧ g s = S then blockEdges A b r s else 0 := by
  unfold blockEdges
  have hpt : ∀ i j, (if g (b i) = R ∧ g (b j) = S then A i j else 0) =
      ∑ r, ∑ s, (if g r = R ∧ g s = S then (if b i = r ∧ b j = s then A i j else 0) else 0) := by
    intro i j
    rw [Finset.sum_eq_single (b i), Finset.sum_eq_single (b j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
    · simp
  simp_rw [hpt]
  have hin : ∀ r s, (if g r = R ∧ g s = S then
      ∑ i, ∑ j, (if b i = r ∧ b j = s then A i j else 0) else 0) =
      ∑ i, ∑ j, (if g r = R ∧ g s = S then (if b i = r ∧ b j = s then A i j else 0) else 0) := by
    intro r s; split_ifs <;> simp
  simp_rw [hin]
  set F : Fin N → Fin N → Fin B → Fin B → ℕ := fun i j r s =>
    if g r = R ∧ g s = S then (if b i = r ∧ b j = s then A i j else 0) else 0 with hF
  calc ∑ i, ∑ j, ∑ r, ∑ s, F i j r s = ∑ i, ∑ r, ∑ j, ∑ s, F i j r s :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, F i j r s := Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ s, ∑ j, F i j r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ i, ∑ j, F i j r s := Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- A sum over `Fin (2K)` restricted to `r / 2 = R` has the two terms `2R` and `2R + 1`. -/
private theorem sum_fiber_two {K : ℕ} (hB : B = 2 * K) (R : ℕ) (hR : R < K) (h : Fin B → ℕ) :
    ∑ r : Fin B, (if r.val / 2 = R then h r else 0) =
      h ⟨2 * R, by omega⟩ + h ⟨2 * R + 1, by omega⟩ := by
  rw [← Finset.sum_filter]
  have hfil : (Finset.univ.filter fun r : Fin B => r.val / 2 = R) =
      {⟨2 * R, by omega⟩, ⟨2 * R + 1, by omega⟩} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfil, Finset.sum_pair]
  simp [Fin.ext_iff]

private theorem mod_le_eq_ite {x B : ℕ} (h : x ≤ B) (hB : 0 < B) : x % B = if x = B then 0 else x := by
  split_ifs with hx
  · subst hx; exact Nat.mod_self _
  · exact Nat.mod_eq_of_lt (by omega)

/-- **Merging the ring in pairs gives a ring**: on a ring of `B = 2K` groups (`K ≥ 2`) with `m` edges
inside each, merging consecutive groups in pairs gives a ring of `K` groups with `2m + 1` edges
inside each. -/
theorem isRing_mergePairs (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) {K : ℕ} (hBK : B = 2 * K)
    (hK : 2 ≤ K) (m : ℕ) (hring : IsRing A b m) : IsRing A (mergePairs b) (2 * m + 1) := by
  have hK' : (B + 1) / 2 = K := by omega
  let g : Fin B → Fin ((B + 1) / 2) := fun r => ⟨r.val / 2, by omega⟩
  have hmp : mergePairs b = fun i => g (b i) := rfl
  -- the block count of the merged partition as four block counts of `b`
  have key : ∀ R S : Fin ((B + 1) / 2), blockEdges A (mergePairs b) R S =
      blockEdges A b ⟨2 * R.val, by omega⟩ ⟨2 * S.val, by omega⟩ +
        blockEdges A b ⟨2 * R.val, by omega⟩ ⟨2 * S.val + 1, by omega⟩ +
      (blockEdges A b ⟨2 * R.val + 1, by omega⟩ ⟨2 * S.val, by omega⟩ +
        blockEdges A b ⟨2 * R.val + 1, by omega⟩ ⟨2 * S.val + 1, by omega⟩) := by
    intro R S
    rw [hmp, blockEdges_comp]
    have hR := R.isLt
    have hS := S.isLt
    have hc : ∀ r s : Fin B, (if g r = R ∧ g s = S then blockEdges A b r s else 0) =
        if r.val / 2 = R.val then (if s.val / 2 = S.val then blockEdges A b r s else 0) else 0 := by
      intro r s
      simp only [g, Fin.ext_iff]
      split_ifs <;> tauto
    simp_rw [hc]
    have h1 : ∀ r : Fin B, (∑ s : Fin B,
        if r.val / 2 = R.val then (if s.val / 2 = S.val then blockEdges A b r s else 0) else 0) =
        if r.val / 2 = R.val then (∑ s : Fin B,
          if s.val / 2 = S.val then blockEdges A b r s else 0) else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [h1]
    rw [sum_fiber_two hBK R.val (by omega)]
    rw [sum_fiber_two hBK S.val (by omega), sum_fiber_two hBK S.val (by omega)]
  have hring2 := hring.2
  have hmod := fun x (h : x ≤ B) => mod_le_eq_ite (B := B) h (by omega)
  refine ⟨fun R => ?_, fun R S hRS => ?_⟩
  · have hR := R.isLt
    rw [key, hring.1, hring.1]
    rw [hring2 _ _ (by simp [Fin.ext_iff]), hring2 _ _ (by simp [Fin.ext_iff])]
    simp only
    rw [hmod (2 * R.val + 1) (by omega), hmod (2 * R.val + 1 + 1) (by omega)]
    split_ifs <;> omega
  · have hR := R.isLt
    have hS := S.isLt
    have hne : R.val ≠ S.val := fun h => hRS (Fin.ext h)
    rw [key]
    rw [hring2 _ _ (by simp [Fin.ext_iff]; omega), hring2 _ _ (by simp [Fin.ext_iff]; omega),
      hring2 _ _ (by simp [Fin.ext_iff]; omega), hring2 _ _ (by simp [Fin.ext_iff]; omega)]
    simp only
    have a1 : (2 * R.val + 1) % B = 2 * R.val + 1 := Nat.mod_eq_of_lt (by omega)
    have a2 : (2 * S.val + 1) % B = 2 * S.val + 1 := Nat.mod_eq_of_lt (by omega)
    have a3 : (2 * R.val + 1 + 1) % B = 2 * ((R.val + 1) % K) := by
      by_cases h : R.val + 1 = K
      · rw [h, Nat.mod_self, show 2 * R.val + 1 + 1 = B by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show R.val + 1 < K by omega), Nat.mod_eq_of_lt (by omega)]; ring
    have a4 : (2 * S.val + 1 + 1) % B = 2 * ((S.val + 1) % K) := by
      by_cases h : S.val + 1 = K
      · rw [h, Nat.mod_self, show 2 * S.val + 1 + 1 = B by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show S.val + 1 < K by omega), Nat.mod_eq_of_lt (by omega)]; ring
    have e1 : (R.val + 1) % ((B + 1) / 2) = (R.val + 1) % K :=
      congrArg (fun z => (R.val + 1) % z) hK'
    have e2 : (S.val + 1) % ((B + 1) / 2) = (S.val + 1) % K :=
      congrArg (fun z => (S.val + 1) % z) hK'
    rw [a1, a2, a3, a4, e1, e2]
    generalize (R.val + 1) % K = u
    generalize (S.val + 1) % K = v
    rw [ite_eq_right (show ¬ (2 * R.val + 1 = 2 * S.val) by omega),
      ite_eq_right (show ¬ (2 * S.val + 1 = 2 * R.val) by omega),
      ite_eq_right (show ¬ (2 * R.val + 1 = 2 * S.val + 1) by omega),
      ite_eq_right (show ¬ (2 * S.val + 1 = 2 * R.val + 1) by omega),
      ite_eq_right (show ¬ (2 * u = 2 * S.val + 1) by omega),
      ite_eq_right (show ¬ (2 * v = 2 * R.val + 1) by omega)]
    simp only [show (2 * v = 2 * R.val) = (v = R.val) from propext (by omega),
      show (2 * u = 2 * S.val) = (u = S.val) from propext (by omega)]
    split_ifs <;> omega

/-- The merged partition has groups of `2n` nodes. -/
theorem groupSize_mergePairs (b : Fin N → Fin B) {K : ℕ} (hBK : B = 2 * K) (n : ℕ)
    (hn : ∀ r, groupSize b r = n) (R : Fin ((B + 1) / 2)) : groupSize (mergePairs b) R = 2 * n := by
  have hR := R.isLt
  have h0 : (2 * R.val) < B := by omega
  have h1 : (2 * R.val + 1) < B := by omega
  unfold groupSize
  have hfil : (Finset.univ.filter fun i => mergePairs b i = R) =
      (Finset.univ.filter fun i => b i = ⟨2 * R.val, h0⟩) ∪
        (Finset.univ.filter fun i => b i = ⟨2 * R.val + 1, h1⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff,
      mergePairs]
    omega
  rw [hfil, Finset.card_union_of_disjoint]
  · have a := hn ⟨2 * R.val, h0⟩
    have c := hn ⟨2 * R.val + 1, h1⟩
    unfold groupSize at a c
    rw [a, c]; ring
  · rw [Finset.disjoint_filter]
    intro i _ h h'
    rw [h] at h'
    simp [Fin.ext_iff] at h'

/-- Merging a surjective partition with an even number of groups in pairs leaves no group empty. -/
theorem surjective_mergePairs (b : Fin N → Fin B) (hb : Function.Surjective b) {K : ℕ}
    (hBK : B = 2 * K) : Function.Surjective (mergePairs b) := by
  intro R
  have hR := R.isLt
  obtain ⟨i, hi⟩ := hb ⟨2 * R.val, by omega⟩
  refine ⟨i, Fin.ext ?_⟩
  simp only [mergePairs, hi]
  omega

/-- **The construction with `B/2` groups is the merge in pairs of the one with `B`**: on one network
with the structure of Section IV A and an even number `B = 2K ≥ 4` of groups, `ln P(A, b)` at the
planted partition minus `ln P(A, b')` at its merge in pairs `b'` is `ringLogPosterior` at `B` groups
minus `ringLogPosterior` at `K` groups of twice the size, under both models: the term that
`ringLogPosterior` leaves out depends only on the network. -/
theorem pairMerge_logPosterior (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) {K : ℕ} (hBK : B = 2 * K) (hK : 2 ≤ K) (n m : ℕ)
    (hn : ∀ r, groupSize b r = n) (hring : IsRing A b m) :
    Real.log (nuppMarginal A b * partitionPrior b) -
        Real.log (nuppMarginal A (mergePairs b) * partitionPrior (mergePairs b)) =
      ringLogPosterior n m B - ringLogPosterior (2 * n) (2 * m + 1) K ∧
    Real.log (ppMarginal A b * partitionPrior b) -
        Real.log (ppMarginal A (mergePairs b) * partitionPrior (mergePairs b)) =
      ringLogPosteriorUnif n m B - ringLogPosteriorUnif (2 * n) (2 * m + 1) K := by
  have hK' : (B + 1) / 2 = K := by omega
  have h1 := ringLogPosterior_eq A hA b hb (by omega) n m hn hring
  have h2 := ringLogPosterior_eq A hA (mergePairs b) (surjective_mergePairs b hb hBK)
    (by omega) (2 * n) (2 * m + 1) (groupSize_mergePairs b hBK n hn)
    (isRing_mergePairs A b hBK hK m hring)
  have e1 : ringLogPosterior (2 * n) (2 * m + 1) ((B + 1) / 2) =
      ringLogPosterior (2 * n) (2 * m + 1) K := by rw [hK']
  have e2 : ringLogPosteriorUnif (2 * n) (2 * m + 1) ((B + 1) / 2) =
      ringLogPosteriorUnif (2 * n) (2 * m + 1) K := by rw [hK']
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The modularity of the merge in pairs** is that of Eq. (48) at `B/2` groups: on a ring of
`B = 2K ≥ 4` groups, `Q(A, b') = 1 - K/E - γ/K` for the merge in pairs `b'`. -/
theorem modularity_mergePairs (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    {K : ℕ} (hBK : B = 2 * K) (hK : 2 ≤ K) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A (mergePairs b) = 1 - (K : ℝ) / numEdges A - γ / K := by
  have hK' : (B + 1) / 2 = K := by omega
  have h := eq48 A hA (mergePairs b) (by omega) (2 * m + 1) (isRing_mergePairs A b hBK hK m hring) γ
  have hc : (((B + 1) / 2 : ℕ) : ℝ) = K := by rw [hK']
  rw [h, hc]

end Zhang2020
