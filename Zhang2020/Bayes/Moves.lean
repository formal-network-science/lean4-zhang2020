module

public import Zhang2020.Bayes.Microcanonical
public import Zhang2020.BlockCounts
public import NetSciSbm.Blocks.Move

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

/-- `n'_t + [b_i = t] = n_t + [s = t]`. -/
private lemma groupSize_update (b : Fin N → Fin B) (i : Fin N) (s t : Fin B) :
    groupSize (Function.update b i s) t + (if b i = t then 1 else 0) =
      groupSize b t + (if s = t then 1 else 0) :=
  NetworkScience.blockSize_update_add b i s t

/-- `e'_t + [b_i = t] k_i = e_t + [s = t] k_i`. -/
private lemma blockDegree_update (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (i : Fin N)
    (s t : Fin B) :
    blockDegree A (Function.update b i s) t + (if b i = t then degree A i else 0) =
      blockDegree A b t + (if s = t then degree A i else 0) :=
  NetworkScience.sum_filter_update_add b i s t (degree A)

/-- Moving node `i` to group `s`, with `b'` the new partition:
`∑_r e'_rr + 2 k_{i→b_i} = ∑_r e_rr + 2 k_{i→s}`, since only the edges of `i` change groups. -/
private lemma sum_blockEdges_self_update (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (i : Fin N) (s : Fin B) :
    ∑ r, blockEdges A (Function.update b i s) r r + 2 * edgesTo A b i (b i) =
      ∑ r, blockEdges A b r r + 2 * edgesTo A b i s := by
  have h := NetworkScience.Multigraph.Directed.sum_blockEdges_self_update_add ⟨A⟩ b i s
  rw [NetworkScience.Multigraph.Directed.edgesFromBlock_eq_edgesToBlock hA.1, ← two_mul,
    ← two_mul] at h
  simp only [blockEdges_eq_blockEdges_directed]
  exact h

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
  have hsame := sum_blockEdges_self_update A hA b i s
  rw [sum_blockEdges_self_eq_sum_sum_ite, sum_blockEdges_self_eq_sum_sum_ite,
      sum_sum_ite_eq_two_mul_edgesIn A hA (Function.update b i s),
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
