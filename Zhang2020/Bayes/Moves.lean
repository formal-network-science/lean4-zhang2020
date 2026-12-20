module

public import Zhang2020.Bayes.Microcanonical
public import Zhang2020.BlockCounts

/-! # Section III: the change of the posterior when a node moves

Moving node `i` from group `r` to group `s` changes `ln P(A, b)` by a few terms that depend on
`e_in`, `e_out`, `e_r`, `e_s`, `n_r`, `n_s` and `B`, and on the edges of `i` to `r` and to `s`
(Section III, after Eq. (37)). -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- The number of edges from node `i` to the other nodes of group `t`, `∑_{j ≠ i} A_ij δ_{b_j,t}`. -/
def edgesTo (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N) (t : Fin B) : ℕ :=
  ∑ j with j ≠ i ∧ b j = t, A i j

/-- The factors of `P(A | b) P(b)` (Eqs. (37) and (22)) that a move between groups `r` and `s`
changes:
`e_in! e_out! / ((B/2)^{e_in} C(B,2)^{e_out}) ⋅ ∏_{t ∈ {r,s}} (n_t-1)! n_t! / (e_t+n_t-1)!`. -/
noncomputable def moveTerm (B ein eout er es nr ns : ℕ) : ℝ :=
  (ein.factorial : ℝ) * eout.factorial / (((B : ℝ) / 2) ^ ein * (B.choose 2 : ℝ) ^ eout) *
    ((nr - 1).factorial * nr.factorial / (er + nr - 1).factorial) *
    ((ns - 1).factorial * ns.factorial / (es + ns - 1).factorial)

/-- Moving node `i` to group `s` changes a weighted count of the nodes of group `t` by the weight
of `i`: `W'(t) + [b_i = t] w_i = W(t) + [s = t] w_i`. -/
private lemma sum_fiber_update (b : Fin N → Fin B) (i : Fin N) (s : Fin B) (w : Fin N → ℕ)
    (t : Fin B) :
    ∑ x with Function.update b i s x = t, w x + (if b i = t then w i else 0) =
      ∑ x with b x = t, w x + (if s = t then w i else 0) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase _ _ (mem_univ i), Function.update_self]
  have h : ∑ x ∈ univ.erase i, (if Function.update b i s x = t then w x else 0) =
      ∑ x ∈ univ.erase i, (if b x = t then w x else 0) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h]
  ring

/-- `n'_t + [b_i = t] = n_t + [s = t]`. -/
private lemma groupSize_update (b : Fin N → Fin B) (i : Fin N) (s t : Fin B) :
    groupSize (Function.update b i s) t + (if b i = t then 1 else 0) =
      groupSize b t + (if s = t then 1 else 0) := by
  have h := sum_fiber_update b i s (fun _ => 1) t
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  exact h

/-- `e'_t + [b_i = t] k_i = e_t + [s = t] k_i`. -/
private lemma blockDegree_update (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (s t : Fin B) :
    blockDegree A (Function.update b i s) t + (if b i = t then degree A i else 0) =
      blockDegree A b t + (if s = t then degree A i else 0) :=
  sum_fiber_update b i s (degree A) t

/-- Moving node `i` to group `s`, with `b'` the new partition:
`∑_xy A_xy δ_{b'_x,b'_y} + 2 k_{i→b_i} = ∑_xy A_xy δ_{b_x,b_y} + 2 k_{i→s}`, since only the terms
of row and column `i` change. -/
private lemma sumSame_update (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    ∑ x, ∑ y, (if Function.update b i s x = Function.update b i s y then A x y else 0) +
        2 * edgesTo A b i (b i) =
      ∑ x, ∑ y, (if b x = b y then A x y else 0) + 2 * edgesTo A b i s := by
  -- the edges of `i` to the other nodes of group `t`, from its row and from its column
  have hg : ∀ t, ∑ x, ∑ y, ((if x = i ∧ y ≠ i ∧ b y = t then A x y else 0) +
      (if y = i ∧ x ≠ i ∧ b x = t then A x y else 0)) = 2 * edgesTo A b i t := by
    intro t
    have h1 : ∑ x, ∑ y, (if x = i ∧ y ≠ i ∧ b y = t then A x y else 0) = edgesTo A b i t := by
      rw [Fintype.sum_eq_single i, edgesTo, Finset.sum_filter]
      · simp
      · intro x hx
        exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1
    have h2 : ∑ x, ∑ y, (if y = i ∧ x ≠ i ∧ b x = t then A x y else 0) = edgesTo A b i t := by
      rw [edgesTo, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single i]
      · simp [hA.1 x i]
      · intro y hy
        exact ite_eq_right fun h => hy h.1
    simp only [Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  rw [← hg, ← hg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  clear hg hA
  by_cases hx : x = i <;> by_cases hy : y = i
  · subst hx hy
    simp
  · subst hx
    simp only [Function.update_self, Function.update_of_ne hy, true_and, ne_eq, hy,
      not_false_eq_true, false_and, ite_false, add_zero]
    grind
  · subst hy
    simp only [Function.update_self, Function.update_of_ne hx, true_and, ne_eq, hx,
      not_false_eq_true, false_and, ite_false, zero_add]
    grind
  · simp [hx, hy]

/-- The rearrangement of `P(A | b) P(b)` (Eqs. (37) and (22)) into `moveTerm` at the groups `r` and
`s`, the factors `(n_t-1)! n_t! / (e_t+n_t-1)!` of the other groups, and the factors that do not
depend on the partition: `P(A | b) = X / (Y Z) P1 K` and `P(b) = P2 / F / C / M`, with
`P1 P2 = G_r G_s Q`. -/
private lemma move_alg (X Y Z P1 P2 K F C M Gr Gs Q : ℝ) (h : P1 * P2 = Gr * (Gs * Q)) :
    X / (Y * Z) * P1 * K * (P2 / F / C / M) = X / Y * Gr * Gs * Q * (1 / Z * K / F / C / M) := by
  linear_combination (X / (Y * Z) * K / F / C / M) * h

/-- **The change of the posterior under a move is local** (`zhang2020:local-move`, Section III, after
Eq. (37)): moving node `i` from its group `r` (with `n_r ≥ 2`) to another group `s` multiplies
`P(A | b) P(b)` by `moveTerm` at the new values over `moveTerm` at the old, where
`e_in` changes by `k_{i→s} - k_{i→r}`, `e_out` by the opposite, `e_r` by `-k_i`, `e_s` by `k_i`, `n_r`
by `-1` and `n_s` by `1`: quantities read from `e_in`, `e_out`, `e_r`, `e_s`, `n_r`, `n_s`, `B` and the
edges of `i`. -/
theorem local_move (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (i : Fin N) (s : Fin B) (hs : s ≠ b i)
    (hr : 2 ≤ groupSize b (b i)) :
    ppMarginal A (Function.update b i s) * partitionPrior (Function.update b i s) /
        (ppMarginal A b * partitionPrior b) =
      moveTerm B (edgesIn A b + edgesTo A b i s - edgesTo A b i (b i))
          (edgesOut A b + edgesTo A b i (b i) - edgesTo A b i s)
          (blockDegree A b (b i) - degree A i) (blockDegree A b s + degree A i)
          (groupSize b (b i) - 1) (groupSize b s + 1) /
        moveTerm B (edgesIn A b) (edgesOut A b) (blockDegree A b (b i)) (blockDegree A b s)
          (groupSize b (b i)) (groupSize b s) := by
  -- the factor `(n_t-1)! n_t! / (e_t+n_t-1)!` of group `t`
  let G : (Fin N → Fin B) → Fin B → ℝ := fun c t =>
    ((groupSize c t - 1).factorial : ℝ) * (groupSize c t).factorial /
      (blockDegree A c t + groupSize c t - 1).factorial
  -- the factors that do not depend on the partition
  set Z : ℝ := 1 / ((numEdges A : ℝ) + 1) ^ (if B = 1 then 0 else 1) *
    ((∏ j, ((degree A j).factorial : ℝ)) / adjFactorial A) / N.factorial /
    ((N - 1).choose (B - 1) : ℝ) / N with hZ
  have key : ∀ c : Fin N → Fin B, ppMarginal A c * partitionPrior c =
      moveTerm B (edgesIn A c) (edgesOut A c) (blockDegree A c (b i)) (blockDegree A c s)
          (groupSize c (b i)) (groupSize c s) *
        (∏ t ∈ (univ.erase (b i)).erase s, G c t) * Z := by
    intro c
    have hprod : (∏ t, ((groupSize c t - 1).factorial : ℝ) /
          (blockDegree A c t + groupSize c t - 1).factorial) *
        ∏ t, ((groupSize c t).factorial : ℝ) =
        G c (b i) * (G c s * ∏ t ∈ (univ.erase (b i)).erase s, G c t) := by
      rw [Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hs, mem_univ s⟩),
        Finset.mul_prod_erase _ _ (mem_univ _), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun t _ => by simp only [G]; ring
    rw [ppMarginal, partitionPrior, moveTerm, hZ]
    exact move_alg _ _ _ _ _ _ _ _ _ _ _ _ hprod
  -- the groups and the degrees of the groups after the move
  have hnr : groupSize (Function.update b i s) (b i) = groupSize b (b i) - 1 := by
    have h := groupSize_update b i s (b i)
    rw [ite_eq_left rfl, ite_eq_right hs] at h
    omega
  have hns : groupSize (Function.update b i s) s = groupSize b s + 1 := by
    have h := groupSize_update b i s s
    rw [ite_eq_right (Ne.symm hs), ite_eq_left rfl] at h
    omega
  have hnt : ∀ t, t ≠ b i → t ≠ s → groupSize (Function.update b i s) t = groupSize b t :=
      fun t h1 h2 => by
    have h := groupSize_update b i s t
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)] at h
    omega
  have her :
      blockDegree A (Function.update b i s) (b i) = blockDegree A b (b i) - degree A i := by
    have h := blockDegree_update A b i s (b i)
    rw [ite_eq_left rfl, ite_eq_right hs] at h
    omega
  have hes : blockDegree A (Function.update b i s) s = blockDegree A b s + degree A i := by
    have h := blockDegree_update A b i s s
    rw [ite_eq_right (Ne.symm hs), ite_eq_left rfl] at h
    omega
  have het : ∀ t, t ≠ b i → t ≠ s →
      blockDegree A (Function.update b i s) t = blockDegree A b t := fun t h1 h2 => by
    have h := blockDegree_update A b i s t
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)] at h
    omega
  -- `e_in` and `e_out` after the move, with `e_in + e_out = E` (Eq. (6))
  have hsame := sumSame_update A hA b i s
  rw [sum_sum_ite_eq_two_mul_edgesIn A hA (Function.update b i s),
      sum_sum_ite_eq_two_mul_edgesIn A hA b] at hsame
  have hin : edgesIn A (Function.update b i s) =
      edgesIn A b + edgesTo A b i s - edgesTo A b i (b i) := by
    omega
  have hout : edgesOut A (Function.update b i s) =
      edgesOut A b + edgesTo A b i (b i) - edgesTo A b i s := by
    have h6 := eq6 A hA (Function.update b i s)
    have h6' := eq6 A hA b
    omega
  -- the other groups keep their factors
  have hQ : ∏ t ∈ (univ.erase (b i)).erase s, G (Function.update b i s) t =
      ∏ t ∈ (univ.erase (b i)).erase s, G b t :=
    Finset.prod_congr rfl fun t ht => by
      have h1 : t ≠ s := Finset.ne_of_mem_erase ht
      have h2 : t ≠ b i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp only [G, hnt t h2 h1, het t h2 h1]
  have hQ0 : ∏ t ∈ (univ.erase (b i)).erase s, G b t ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t _ => by simp only [G]; positivity
  have hBN : B ≤ N := by simpa using Fintype.card_le_of_surjective b hb
  have hB1 : 1 ≤ B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (b i).elim0
  have hN : 0 < N := i.pos
  have hZ0 : Z ≠ 0 := by
    have h1 : (0 : ℝ) < ((N - 1).choose (B - 1) : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h2 : (0 : ℝ) < adjFactorial A := by
      unfold adjFactorial
      exact_mod_cast Nat.mul_pos
        (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.factorial_pos _)
        (Finset.prod_pos fun i _ => Nat.doubleFactorial_pos _)
    have h3 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [hZ]
    have h4 : (0 : ℝ) < ∏ j, ((degree A j).factorial : ℝ) :=
      Finset.prod_pos fun j _ => by positivity
    positivity
  rw [key (Function.update b i s), key b, hin, hout, her, hes, hnr, hns, hQ,
    mul_div_mul_right _ _ hZ0, mul_div_mul_right _ _ hQ0]

end Zhang2020
