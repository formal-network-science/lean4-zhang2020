module

public import Zhang2020.Bayes.Canonical
public import Zhang2020.BlockCounts
public import Zhang2020.NetworkCore
public import NetSciSbm.Likelihood.Microcanonical
public import Zhang2020.Basic.Combinatorics.Multinomial
public import Mathlib.Data.Nat.Choose.Multinomial
import Zhang2020.Basic.Combinatorics.FiberSums

/-! # Section III: the microcanonical formulation and the nonparametric marginal

The marginal likelihood of Eq. (27) as a microcanonical model (Eqs. (28) to (33)), the nonparametric
prior on `e_in` and `e_out` (Eqs. (34) and (35)), the marginal likelihood that results (Eqs. (36)
and (37)), and the description length (Eqs. (38) and (39)).

The microcanonical likelihood of Eq. (29) is that of Ref. [24] (Peixoto 2017), whose normalization
over the multigraphs with given degrees and block counts is a result of that paper. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

/-- `e_r = ∑_s e_rs` for a matrix `e` of edge counts between groups. -/
def rowSum (e : Fin B → Fin B → ℕ) (r : Fin B) : ℕ :=
  ∑ s, e r s

/-- `P(A | e, k, b)`, the likelihood of the microcanonical degree-corrected stochastic block model,
Eq. (29) (`zhang2020:eq29`, Ref. [24]): for a multigraph with degrees `k` and block counts `e`,
`∏_{r<s} e_rs! ∏_r e_rr!! ∏_i k_i! / (∏_r e_r! ∏_{i<j} A_ij! ∏_i A_ii!!)`, and `0` otherwise. The paper
prints `e_r!!` for `e_r!` and `A_ii!` for `A_ii!!`; with the printed form, Eq. (28) does not give
Eq. (27). -/
noncomputable def microLikelihood (A : Fin N → Fin N → ℕ) (e : Fin B → Fin B → ℕ) (k : Fin N → ℕ)
    (b : Fin N → Fin B) : ℝ :=
  if (∀ i, degree A i = k i) ∧ ∀ r s, blockEdges A b r s = e r s then
    (∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) * (∏ r, (Nat.doubleFactorial (e r r) : ℝ)) *
        (∏ i, ((k i).factorial : ℝ)) /
      ((∏ r, ((rowSum e r).factorial : ℝ)) * adjFactorial A)
  else 0

/-- `P(e | e_in, e_out, b)`, Eq. (30) (`zhang2020:eq30`): uniform multinomials of the `e_in` edges
over the `B` groups and of the `e_out` edges over the `C(B,2)` pairs of groups,
`e_in! / (B^{e_in} ∏_r (e_rr/2)!) ⋅ e_out! / (C(B,2)^{e_out} ∏_{r<s} e_rs!)`, on the symmetric matrices
with even diagonal and these totals. -/
noncomputable def blockPrior (e : Fin B → Fin B → ℕ) (ein eout : ℕ) : ℝ :=
  if (∀ r s, e r s = e s r) ∧ (∀ r, Even (e r r)) ∧ ∑ r, e r r / 2 = ein ∧
      ∑ r, ∑ s with r < s, e r s = eout then
    (ein.factorial : ℝ) / ((B : ℝ) ^ ein * ∏ r, ((e r r / 2).factorial : ℝ)) *
      ((eout.factorial : ℝ) / ((B.choose 2 : ℝ) ^ eout * ∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)))
  else 0

/-- The geometric distribution of mean `μ` on `ℕ`, `μ^n / (μ + 1)^{n+1}`: the priors of Eqs. (31)
and (32) are `P(e_in | λ̄, b) = geomPrior (B λ̄)` and `P(e_out | λ̄, b) = geomPrior (C(B,2) λ̄)`. -/
noncomputable def geomPrior (μ : ℝ) (n : ℕ) : ℝ :=
  μ ^ n / (μ + 1) ^ (n + 1)

/-- `P(k | e, b)`, Eq. (33) (`zhang2020:eq33`, Ref. [24]): uniform in each group over the degree
sequences with sum `e_r`, `∏_r e_r! (n_r-1)! / (e_r+n_r-1)!`. -/
noncomputable def degreePrior (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) : ℝ :=
  if ∀ r, ∑ i with b i = r, k i = rowSum e r then
    ∏ r, ((rowSum e r).factorial : ℝ) * (groupSize b r - 1).factorial /
      (rowSum e r + groupSize b r - 1).factorial
  else 0

/-- `P(e_in, e_out | E, b)`, Eq. (35) (`zhang2020:eq35`): uniform over the `E + 1` splits
`e_in + e_out = E` when `B > 1`, and `e_in = E` when `B = 1`. -/
noncomputable def edgeSplitPrior (B : ℕ) (ein eout E : ℕ) : ℝ :=
  if ein + eout = E then (if B = 1 then (if eout = 0 then 1 else 0) else 1 / ((E : ℝ) + 1)) else 0

/-- `∏_{i<j} A_ij! ∏_i A_ii!! > 0`. -/
private lemma adjFactorial_pos (A : Fin N → Fin N → ℕ) : 0 < adjFactorial A := by
  unfold adjFactorial
  exact Nat.mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.factorial_pos _)
    (Finset.prod_pos fun i _ => Nat.doubleFactorial_pos _)

/-- `B^{e_in} ≠ 0`: without groups there are no nodes, and no edges. -/
private lemma pow_edgesIn_ne_zero (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    (B : ℝ) ^ edgesIn A b ≠ 0 := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    obtain rfl : N = 0 := by
      rcases N with _ | n
      · rfl
      · exact (b 0).elim0
    simp [edgesIn]
  · exact pow_ne_zero _ (by exact_mod_cast hB.ne')

/-- An edge between groups needs two groups. -/
private lemma two_le_of_edgesOut_ne_zero (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (h : edgesOut A b ≠ 0) : 2 ≤ B := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hne : b i ≠ b j := fun e => hj (ite_eq_left e)
  have := (b i).isLt
  have := (b j).isLt
  have : (b i).val ≠ (b j).val := Fin.val_ne_of_ne hne
  omega

/-- The factors of Eqs. (29), (33) and (30) at the `e`, `k`, `e_in` and `e_out` of `A`:
`∏_{r<s} e_rs!` cancels between Eqs. (29) and (30), `∏_r e_r!` between Eqs. (29) and (33), and
`∏_r e_rr!! / ∏_r (e_rr/2)! = 2^{e_in}`. -/
private lemma micro_product (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) :
    microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
        blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) =
      (edgesIn A b).factorial * (edgesOut A b).factorial * 2 ^ edgesIn A b /
          ((B : ℝ) ^ edgesIn A b * (B.choose 2 : ℝ) ^ edgesOut A b) *
        (∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) := by
  have hrow : ∀ r,
      rowSum (blockEdges A b) r = blockDegree A b r := sum_blockEdges_eq_blockDegree A b
  have c1 : (∀ i, degree A i = degree A i) ∧ ∀ r s, blockEdges A b r s = blockEdges A b r s :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  have c2 : ∀ r, ∑ i with b i = r, degree A i = rowSum (blockEdges A b) r := fun r => by
    rw [hrow]
    rfl
  have c3 : (∀ r s, blockEdges A b r s = blockEdges A b s r) ∧
      (∀ r, Even (blockEdges A b r r)) ∧ ∑ r, blockEdges A b r r / 2 = edgesIn A b ∧
      ∑ r, ∑ s with r < s, blockEdges A b r s = edgesOut A b :=
    ⟨blockEdges_comm hA.1 b, even_blockEdges_self hA b,
        sum_blockEdges_self_div_two_eq_edgesIn hA b, sum_sum_lt_blockEdges_eq_edgesOut hA.1 b⟩
  rw [microLikelihood, ite_eq_left c1, degreePrior, ite_eq_left c2, blockPrior, ite_eq_left c3]
  simp only [hrow]
  have hdf : ∏ r, (Nat.doubleFactorial (blockEdges A b r r) : ℝ) =
      2 ^ edgesIn A b * ∏ r, ((blockEdges A b r r / 2).factorial : ℝ) := by
    rw [← sum_blockEdges_self_div_two_eq_edgesIn hA b, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨m, hm⟩ := even_blockEdges_self hA b r
    rw [hm, ← two_mul, Nat.doubleFactorial_two_mul, Nat.mul_div_cancel_left m two_pos]
    push_cast
    ring
  have hdeg : ∏ r, ((blockDegree A b r).factorial : ℝ) * (groupSize b r - 1).factorial /
      (blockDegree A b r + groupSize b r - 1).factorial =
      (∏ r, ((blockDegree A b r).factorial : ℝ)) * ∏ r, ((groupSize b r - 1).factorial : ℝ) /
        (blockDegree A b r + groupSize b r - 1).factorial := by
    rw [← Finset.prod_mul_distrib]
    simp only [mul_div_assoc]
  rw [hdf, hdeg]
  have h1 : (∏ r, ∏ s with r < s, ((blockEdges A b r s).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => Finset.prod_ne_zero_iff.2 fun s _ => by positivity
  have h2 : ∏ r, ((blockEdges A b r r / 2).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => by positivity
  have h3 : ∏ r, ((blockDegree A b r).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ => by positivity
  have h4 : (adjFactorial A : ℝ) ≠ 0 := by exact_mod_cast (adjFactorial_pos A).ne'
  have h5 := pow_edgesIn_ne_zero A b
  have h6 := choose_two_pow_edgesOut_ne_zero A b
  field_simp

/-- **Equations (28) to (33)** (`zhang2020:eq:pp_micro`): the marginal likelihood of Eq. (27) is the
microcanonical model `P(A | e, k, b) P(k | e, b) P(e | e_in, e_out, b) P(e_in | λ̄) P(e_out | λ̄)`,
with `e`, `k`, `e_in` and `e_out` those of `A`. -/
theorem eq28 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    canonicalMarginal A b lbar =
      microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
        blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
        geomPrior (B * lbar) (edgesIn A b) * geomPrior ((B.choose 2 : ℝ) * lbar) (edgesOut A b) := by
  rw [eq27 A hA b hb lbar hl, canonicalFormula, micro_product A hA b, geomPrior, geomPrior]
  have h5 := pow_edgesIn_ne_zero A b
  have h6 := choose_two_pow_edgesOut_ne_zero A b
  have hl0 : lbar ≠ 0 := hl.ne'
  -- `B/2 + 1/(2λ̄) = (Bλ̄+1)/(2λ̄)` and `C(B,2) + 1/λ̄ = (C(B,2)λ̄+1)/λ̄`
  have e1 : (B : ℝ) / 2 + 1 / (2 * lbar) = (B * lbar + 1) / (2 * lbar) := by
    field_simp
  have e2 : (B.choose 2 : ℝ) + 1 / lbar = ((B.choose 2 : ℝ) * lbar + 1) / lbar := by
    field_simp
  rw [e1, e2, div_pow, div_pow, mul_pow, mul_pow]
  have h7 : (B : ℝ) * lbar + 1 ≠ 0 := by positivity
  have h8 : (B.choose 2 : ℝ) * lbar + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The multigraphs with degrees `k`: those with `(∑_i k_i)/2` edges and degree `k_i` at each `i`. -/
def multigraphsWithDegrees (k : Fin N → ℕ) : Finset (Fin N → Fin N → ℕ) :=
  (multigraphsWithEdges N ((∑ i, k i) / 2)).filter fun A => ∀ i, degree A i = k i

/-- A matrix is a multigraph with the degrees `k` exactly when it is in `multigraphsWithDegrees k`:
its entries are at most `2E`, `E = ∑_i k_i / 2`. -/
theorem mem_multigraphsWithDegrees (k : Fin N → ℕ) (A : Fin N → Fin N → ℕ) :
    A ∈ multigraphsWithDegrees k ↔ IsMultigraph A ∧ ∀ i, degree A i = k i := by
  simp only [multigraphsWithDegrees, multigraphsWithEdges, mem_filter, Fintype.mem_piFinset,
    mem_range]
  constructor
  · rintro ⟨⟨-, hA, -⟩, hdeg⟩
    exact ⟨hA, hdeg⟩
  · rintro ⟨hA, hdeg⟩
    have hE : (∑ i, k i) / 2 = numEdges A := by
      rw [← Finset.sum_congr rfl fun i _ => hdeg i, sum_degree_eq_two_mul_numEdges A hA,
        Nat.mul_div_cancel_left _ two_pos]
    refine ⟨⟨fun i j => ?_, hA, hE.symm⟩, hdeg⟩
    have h1 : A i j ≤ degree A i :=
      single_le_sum (f := A i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 := degree_le_two_mul_numEdges hA i
    rw [hE]
    omega

/-- On a multigraph, `P(A | e, k, b)` of Eq. (29) is the likelihood of the microcanonical
degree-corrected block model of the library, `NetSciSbm.microLikelihood`. -/
theorem microLikelihood_eq_netSciSbm (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (e : Fin B → Fin B → ℕ) (k : Fin N → ℕ) (b : Fin N → Fin B) :
    microLikelihood A e k b = NetSciSbm.microLikelihood k b e (NetworkScience.Multigraph.ofAdj A) := by
  have hcond : ((∀ i, degree A i = k i) ∧ ∀ r s, blockEdges A b r s = e r s) ↔
      ((∀ i, (NetworkScience.Multigraph.ofAdj A).degree i = k i) ∧
        ∀ r s, (NetworkScience.Multigraph.ofAdj A).blockEdges b r s = e r s) := by
    simp only [← degree_eq_degree_ofAdj A hA, ← blockEdges_eq_blockEdges_ofAdj A hA]
  rw [microLikelihood, NetSciSbm.microLikelihood, adj_ofAdj A hA]
  by_cases h : (∀ i, degree A i = k i) ∧ ∀ r s, blockEdges A b r s = e r s
  · simp only [h, hcond.1 h, adjFactorial]
    have hQ : (∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun r _ => prod_ne_zero_iff.2 fun s _ => by positivity
    have hD : ∏ r, ((e r r).doubleFactorial : ℝ) ≠ 0 :=
      prod_ne_zero_iff.2 fun r _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have hR : ∏ r, ((rowSum e r).factorial : ℝ) ≠ 0 :=
      prod_ne_zero_iff.2 fun r _ => by positivity
    have hP : (∏ i, ∏ j with i < j, ((A i j).factorial : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j _ => by positivity
    have hS : ∏ i, ((A i i).doubleFactorial : ℝ) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    simp only [rowSum] at hR ⊢
    push_cast
    field_simp
  · simp only [h, mt hcond.2 h, ↓reduceIte]

/-- **Equation (29) is a likelihood** (`zhang2020:eq29`, Ref. [24]): for a symmetric `e` with even
diagonal and degrees `k` with `∑_{i ∈ r} k_i = e_r` in every group, `P(A | e, k, b)` sums to `1` over
the multigraphs.

Proof: Peixoto (2017)'s argument, the fibers of the uniform pairing of the half-edges, in the
library of the family (`NetSciSbm.hasSum_microLikelihood`): a multigraph `A` with degrees `k` is made
by `∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)` pairings of the half-edges (King 2004:
`NetworkScience.Multigraph.card_isPairing_ofPairing_eq`), and the pairings with block counts `e`
number `∏_r e_r! / (∏_{r<s} e_rs! ∏_r e_rr!!)` (Peixoto 2012, Eq. (39)); splitting these pairings
by the multigraph they make gives the sum `1`. On a multigraph, Eq. (29) is the library's likelihood
(`microLikelihood_eq_netSciSbm`), which vanishes outside the multigraphs with degrees `k`. -/
theorem eq29_sum (e : Fin B → Fin B → ℕ) (he : ∀ r s, e r s = e s r) (hd : ∀ r, Even (e r r))
    (k : Fin N → ℕ) (b : Fin N → Fin B) (hk : ∀ r, ∑ i with b i = r, k i = rowSum e r) :
    ∑ A ∈ multigraphsWithDegrees k, microLikelihood A e k b = 1 := by
  set M := multigraphsWithDegrees k
  set P : (Fin N → Fin N → ℕ) → ℝ := fun A => if A ∈ M then microLikelihood A e k b else 0
    with hPdef
  -- `P` on the multigraphs is the library's likelihood
  have hPG : ∀ G : NetworkScience.Multigraph (Fin N),
      P G.adj = NetSciSbm.microLikelihood k b e G := by
    intro G
    have hG : IsMultigraph G.adj := ⟨G.adj_comm, G.even_adj_self⟩
    by_cases hM : G.adj ∈ M
    · simp only [hPdef, hM, ↓reduceIte]
      rw [microLikelihood_eq_netSciSbm _ hG, NetworkScience.Multigraph.ofAdj_adj]
    · simp only [hPdef, hM, ↓reduceIte]
      rw [NetSciSbm.microLikelihood]
      split_ifs with hc
      · obtain ⟨hdeg, -⟩ := hc
        refine absurd ((mem_multigraphsWithDegrees k _).2 ⟨hG, fun i => ?_⟩) hM
        rw [degree_eq_degree_ofAdj _ hG, NetworkScience.Multigraph.ofAdj_adj, hdeg i]
      · rfl
  -- `P` vanishes off the multigraphs
  have hP0 : ∀ A ∉ Set.range (NetworkScience.Multigraph.adj (V := Fin N)), P A = 0 := by
    intro A hA
    simp only [hPdef, ite_eq_right_iff]
    intro hM
    exfalso
    obtain ⟨hAm, -⟩ := (mem_multigraphsWithDegrees k A).1 hM
    exact hA ⟨NetworkScience.Multigraph.ofAdj A, adj_ofAdj A hAm⟩
  have hsum : HasSum P 1 :=
    (NetworkScience.Multigraph.adj_injective.hasSum_iff hP0).1 (by
      simpa only [Function.comp_def, hPG] using
        NetSciSbm.hasSum_microLikelihood (k := k) he hd fun r => hk r)
  have hfin : HasSum P (∑ A ∈ M, P A) :=
    hasSum_sum_of_ne_finset_zero fun A hA => by simp only [hPdef, hA, ↓reduceIte]
  rw [hsum.unique hfin]
  refine sum_congr rfl fun A hA => ?_
  simp only [hPdef, hA, ↓reduceIte]

/-- **The microcanonical model generates the observed degrees exactly**
(`zhang2020:micro-exact-degrees`, Section III, after Eq. (33)): `P(A | e, k, b) > 0` only for the
multigraphs with degrees `k`. -/
theorem micro_exact_degrees (A : Fin N → Fin N → ℕ) (e : Fin B → Fin B → ℕ) (k : Fin N → ℕ)
    (b : Fin N → Fin B) (h : microLikelihood A e k b ≠ 0) : ∀ i, degree A i = k i := by
  unfold microLikelihood at h
  split_ifs at h with hc
  · exact hc.1
  · exact absurd rfl h

/-- **The model accommodates arbitrary degree sequences** (`zhang2020:arbitrary-degrees`, Section III,
after Eq. (33)): `P(k | e, b) > 0` for every degree sequence with sum `e_r` in each group. -/
theorem degreePrior_pos (k : Fin N → ℕ) (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B)
    (hk : ∀ r, ∑ i with b i = r, k i = rowSum e r) : 0 < degreePrior k e b := by
  rw [degreePrior, ite_eq_left hk]
  exact Finset.prod_pos fun r _ => by positivity

/-- The block matrices with `e_in` edges inside and `e_out` edges between groups (entries at most
`2 (e_in + e_out)`). -/
def blockMatrices (B ein eout : ℕ) : Finset (Fin B → Fin B → ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (2 * (ein + eout) + 1)).filter
    fun e => (∀ r s, e r s = e s r) ∧ (∀ r, Even (e r r)) ∧ ∑ r, e r r / 2 = ein ∧
      ∑ r, ∑ s with r < s, e r s = eout

/-- A product over the pairs of groups `r < s`, as a product over the set of the pairs `p` with
`p.1 < p.2`. -/
private lemma prod_lt_eq_prod_filter {M : Type*} [CommMonoid M] (f : Fin B → Fin B → M) :
    ∏ r, ∏ s with r < s, f r s =
      ∏ p ∈ (univ.filter fun p : Fin B × Fin B => p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp only [Finset.prod_filter]

/-- A sum over the pairs of groups `r < s`, as a sum over the set of the pairs `p` with
`p.1 < p.2`. -/
private lemma sum_lt_eq_sum_filter (f : Fin B → Fin B → ℕ) :
    ∑ r, ∑ s with r < s, f r s =
      ∑ p ∈ (univ.filter fun p : Fin B × Fin B => p.1 < p.2), f p.1 p.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

/-- **Equation (30)** (`zhang2020:eq30`): `P(e | e_in, e_out, b)` is a probability distribution on the
block matrices with these totals; for `B = 1` there are no pairs of groups, and `e_out = 0`. -/
theorem eq30_sum (hB : 1 ≤ B) (ein eout : ℕ) (hout : B = 1 → eout = 0) :
    ∑ e ∈ blockMatrices B ein eout, blockPrior e ein eout = 1 := by
  set U : Finset (Fin B × Fin B) := univ.filter fun p => p.1 < p.2 with hU
  have hUcard : #U = B.choose 2 := by
    rw [hU]
    simpa using Fintype.card_product_filter_lt (α := Fin B)
  have hmemU : ∀ p : Fin B × Fin B, p ∈ U ↔ p.1 < p.2 := fun p => by simp [hU]
  -- the block matrices are the pairs (halves of the diagonal, entries above the diagonal)
  have key : ∑ e ∈ blockMatrices B ein eout, blockPrior e ein eout =
      ∑ x ∈ piAntidiag (univ : Finset (Fin B)) ein ×ˢ piAntidiag U eout,
        (ein.factorial : ℝ) / ((#(univ : Finset (Fin B)) : ℝ) ^ ein *
            ∏ r, ((x.1 r).factorial : ℝ)) *
          ((eout.factorial : ℝ) / ((#U : ℝ) ^ eout * ∏ p ∈ U, ((x.2 p).factorial : ℝ))) := by
    refine Finset.sum_nbij'
      (fun e => ((fun r => e r r / 2), fun p => if p.1 < p.2 then e p.1 p.2 else 0))
      (fun x r s => if r = s then 2 * x.1 r else if r < s then x.2 (r, s) else x.2 (s, r))
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [blockMatrices, mem_filter] at he
      obtain ⟨-, -, -, hin, hout'⟩ := he
      simp only [mem_product, mem_piAntidiag]
      refine ⟨⟨hin, fun r _ => mem_univ r⟩, ?_, fun p hp => (hmemU p).2 ?_⟩
      · rw [← hout', sum_lt_eq_sum_filter]
        exact Finset.sum_congr rfl fun p hp => ite_eq_left ((hmemU p).1 hp)
      · by_contra h
        exact hp (ite_eq_right h)
    · intro x hx
      simp only [mem_product, mem_piAntidiag] at hx
      obtain ⟨⟨hd, -⟩, ho, hsupp⟩ := hx
      have hdle : ∀ r, x.1 r ≤ ein := fun r => by
        rw [← hd]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)
      have hole : ∀ p, x.2 p ≤ eout := fun p => by
        by_cases hp : p ∈ U
        · rw [← ho]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
        · have : x.2 p = 0 := by
            by_contra h
            exact hp (hsupp p h)
          omega
      simp only [blockMatrices, mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun r s => ?_, fun r s => ?_, fun r => ?_, ?_, ?_⟩
      · split_ifs
        · have := hdle r
          omega
        · have := hole (r, s)
          omega
        · have := hole (s, r)
          omega
      · rcases lt_trichotomy r s with h | rfl | h
        · simp [h, h.ne, h.ne', not_lt.2 h.le]
        · simp
        · simp [h, h.ne, h.ne', not_lt.2 h.le]
      · simp
      · simp [hd]
      · rw [← ho, sum_lt_eq_sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h := (hmemU p).1 hp
        simp [h.ne, h]
    · intro e he
      simp only [blockMatrices, mem_filter] at he
      obtain ⟨-, hsym, hev, -, -⟩ := he
      funext r s
      rcases lt_trichotomy r s with h | rfl | h
      · simp [h, h.ne]
      · simp [Nat.two_mul_div_two_of_even (hev r)]
      · simp [h.ne', not_lt.2 h.le, h, hsym r s]
    · intro x hx
      simp only [mem_product, mem_piAntidiag] at hx
      obtain ⟨-, -, hsupp⟩ := hx
      refine Prod.ext (funext fun r => by simp) (funext fun p => ?_)
      by_cases h : p.1 < p.2
      · simp [h.ne, h]
      · simp only [h, ite_false]
        by_contra hne
        exact h ((hmemU p).1 (hsupp p (Ne.symm hne)))
    · intro e he
      simp only [blockMatrices, mem_filter] at he
      obtain ⟨-, hsym, hev, hin, hout'⟩ := he
      rw [blockPrior, ite_eq_left ⟨hsym, hev, hin, hout'⟩, hUcard, card_univ, Fintype.card_fin,
        prod_lt_eq_prod_filter]
      congr 3
      exact Finset.prod_congr rfl fun p hp => by simp [(hmemU p).1 hp]
  rw [key, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, Finset.sum_piAntidiag_factorial_div_eq_one,
      Finset.sum_piAntidiag_factorial_div_eq_one, mul_one]
  · rw [hUcard]
    rcases Nat.lt_or_ge B 2 with h | h
    · rw [hout (by omega), pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos h).ne')
  · rw [card_univ, Fintype.card_fin]
    exact pow_ne_zero _ (by exact_mod_cast (show 0 < B by omega).ne')

/-- **Equations (31) and (32)** (`zhang2020:eq31`): the geometric priors are probability
distributions on `ℕ`, of mean `μ`. -/
theorem eq31_eq32 (μ : ℝ) (hμ : 0 ≤ μ) :
    HasSum (geomPrior μ) 1 ∧ HasSum (fun n : ℕ => (n : ℝ) * geomPrior μ n) μ := by
  have h1 : 0 < μ + 1 := by linarith
  set q := μ / (μ + 1) with hq
  have hq0 : 0 ≤ q := div_nonneg hμ h1.le
  have hq1 : q < 1 := (div_lt_one h1).2 (by linarith)
  have h1q : 1 - q = (μ + 1)⁻¹ := by rw [hq]; field_simp; ring
  have hg : ∀ n, geomPrior μ n = (μ + 1)⁻¹ * q ^ n := by
    intro n
    rw [geomPrior, hq, div_pow, pow_succ]
    field_simp
  constructor
  · have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (μ + 1)⁻¹
    rw [h1q, inv_inv, inv_mul_cancel₀ h1.ne'] at h
    convert h using 1
    exact funext hg
  · have h := (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])).mul_left (μ + 1)⁻¹
    rw [h1q, inv_pow, div_inv_eq_mul, hq] at h
    convert h using 1
    · funext n
      rw [hg, hq]
      ring
    · field_simp

/-- The degree sequences with sum `e_r` in each group (entries at most `∑_r e_r`). -/
def degreeSequences (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ => range (∑ r, rowSum e r + 1)).filter
    fun k => ∀ r, ∑ i with b i = r, k i = rowSum e r

/-- **Equation (33)** (`zhang2020:eq33`, Ref. [24]): `P(k | e, b)` is a probability distribution on
the degree sequences with sum `e_r` in each group, for a partition into nonempty groups.

Proof: Peixoto (2017)'s argument: the degree sequences split into one sequence `(k_i)_{i ∈ r}` with
sum `e_r` in each group, and those of group `r` number `C(e_r + n_r - 1, n_r - 1)` (stars and bars,
`Finset.card_filter_sum_fiber_eq`), the inverse of the uniform prior
`e_r! (n_r - 1)! / (e_r + n_r - 1)!` in that group. -/
theorem eq33_sum (e : Fin B → Fin B → ℕ) (b : Fin N → Fin B) (hb : Function.Surjective b) :
    ∑ k ∈ degreeSequences e b, degreePrior k e b = 1 := by
  -- the prior is uniform over the degree sequences
  have hterm : ∀ k ∈ degreeSequences e b, degreePrior k e b =
      ∏ r, ((rowSum e r).factorial : ℝ) * (groupSize b r - 1).factorial /
        (rowSum e r + groupSize b r - 1).factorial := fun k hk => by
    rw [degreePrior, ite_eq_left (mem_filter.1 hk).2]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  -- stars and bars in each group
  have hcard : #(degreeSequences e b) =
      ∏ r, (#{i | b i = r} + rowSum e r - 1).choose (rowSum e r) := by
    unfold degreeSequences
    convert card_filter_sum_fiber_eq b (rowSum e)
      fun r => single_le_sum (f := rowSum e) (fun _ _ => Nat.zero_le _) (mem_univ r)
  rw [hcard, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_eq_one fun r _ => ?_
  have hn : 0 < groupSize b r := groupSize_pos_of_surjective hb r
  have h := Nat.add_choose_mul_factorial_mul_factorial (groupSize b r - 1) (rowSum e r)
  rw [show groupSize b r - 1 + rowSum e r = groupSize b r + rowSum e r - 1 by omega] at h
  rw [show rowSum e r + groupSize b r - 1 = groupSize b r + rowSum e r - 1 by omega, ← h]
  change ((((groupSize b r + rowSum e r - 1).choose (rowSum e r) : ℕ) : ℝ)) * _ = 1
  have h1 : ((groupSize b r + rowSum e r - 1).choose (rowSum e r) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h2 : ((rowSum e r).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((groupSize b r - 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Equations (34) and (35)** (`zhang2020:eq34`): `P(e_in, e_out | E, b)` is a probability
distribution on the splits of the `E` edges. -/
theorem eq35_sum (E : ℕ) :
    ∑ p ∈ antidiagonal E, edgeSplitPrior B p.1 p.2 E = 1 := by
  have h : ∀ p ∈ antidiagonal E, edgeSplitPrior B p.1 p.2 E =
      if B = 1 then (if p.2 = 0 then 1 else 0) else 1 / ((E : ℝ) + 1) := by
    intro p hp
    rw [mem_antidiagonal] at hp
    rw [edgeSplitPrior, ite_eq_left hp]
  rw [Finset.sum_congr rfl h]
  split_ifs with hB1
  · rw [Finset.sum_eq_single (E, 0)]
    · simp
    · intro p hp hne
      rw [mem_antidiagonal] at hp
      refine ite_eq_right fun h0 => hne ?_
      ext <;> simp <;> omega
    · simp
  · rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    push_cast
    field_simp

/-- The fully nonparametric marginal likelihood, Eq. (36) (`zhang2020:eq36`):
`P(A | e, k, b) P(k | e, b) P(e | e_in, e_out, b) P(e_in, e_out | E, b) P(E)`, for a prior `P(E)`. -/
noncomputable def nonparametricMarginal (PE : ℕ → ℝ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ℝ :=
  microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
    blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
    edgeSplitPrior B (edgesIn A b) (edgesOut A b) (numEdges A) * PE (numEdges A)

/-- **Equations (36) and (37)** (`zhang2020:eq37`): the fully nonparametric marginal likelihood is
`P(E)` times
`e_in! e_out! / ((B/2)^{e_in} C(B,2)^{e_out} (E+1)^{1-δ_{B,1}}) ∏_r (n_r-1)!/(e_r+n_r-1)!
  ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem eq36_eq37 (PE : ℕ → ℝ) (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    :
    nonparametricMarginal PE A b = ppMarginal A b * PE (numEdges A) := by
  unfold nonparametricMarginal
  rw [micro_product A hA b, edgeSplitPrior, ite_eq_left (eq6 A hA b), ppMarginal, div_pow]
  have h5 := pow_edgesIn_ne_zero A b
  have h6 := choose_two_pow_edgesOut_ne_zero A b
  by_cases hB1 : B = 1
  · have hout : edgesOut A b = 0 := by
      by_contra h
      have := two_le_of_edgesOut_ne_zero A b h
      omega
    rw [ite_eq_left hB1, ite_eq_left hout, ite_eq_left hB1, pow_zero]
    field_simp
  · rw [ite_eq_right hB1, ite_eq_right hB1, pow_one]
    have : (numEdges A : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- **The nonparametric marginal likelihood is a probability distribution**
(`zhang2020:eq37`): `P(A | b) / P(E)` sums to `1` over the multigraphs with `E` edges, for a
partition into nonempty groups, on at least one node. -/
theorem eq37_sum (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, ppMarginal A b = 1 := by
  have hB : 1 ≤ B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (b ⟨0, hN⟩).elim0
  have hmem : ∀ A ∈ multigraphsWithEdges N E, IsMultigraph A ∧ numEdges A = E :=
    fun A hA => (mem_filter.1 hA).2
  -- `P(A | b) = P(A | e, k, b) P(k | e, b) P(e | e_in, e_out, b) P(e_in, e_out | E, b)`,
  -- Eqs. (36) and (37) with `P(E) = 1`
  have step1 : ∀ A ∈ multigraphsWithEdges N E, ppMarginal A b =
      microLikelihood A (blockEdges A b) (degree A) b * degreePrior (degree A) (blockEdges A b) b *
        blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
        edgeSplitPrior B (edgesIn A b) (edgesOut A b) E := by
    intro A hA
    have h := eq36_eq37 (fun _ => 1) A (hmem A hA).1 b
    rw [mul_one, nonparametricMarginal, mul_one, (hmem A hA).2] at h
    exact h.symm
  rw [Finset.sum_congr rfl step1]
  -- the multigraphs by their `(e_in, e_out)`
  have maps1 : ∀ A ∈ multigraphsWithEdges N E, (edgesIn A b, edgesOut A b) ∈ antidiagonal E :=
    fun A hA => by rw [mem_antidiagonal, eq6 A (hmem A hA).1 b, (hmem A hA).2]
  rw [← Finset.sum_fiberwise_of_maps_to maps1, ← eq35_sum E]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  set S := (multigraphsWithEdges N E).filter fun A => (edgesIn A b, edgesOut A b) = p with hS
  have hSmem : ∀ A ∈ S, IsMultigraph A ∧ numEdges A = E ∧ edgesIn A b = p.1 ∧
      edgesOut A b = p.2 := by
    intro A hA
    rw [hS, mem_filter] at hA
    obtain ⟨hA, rfl⟩ := hA
    exact ⟨(hmem A hA).1, (hmem A hA).2, rfl, rfl⟩
  -- then by their `e`
  have maps2 : ∀ A ∈ S, blockEdges A b ∈ blockMatrices B p.1 p.2 := by
    intro A hA
    obtain ⟨hA, hE, hin, hout⟩ := hSmem A hA
    simp only [blockMatrices, mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun r s => ?_, blockEdges_comm hA.1 b, even_blockEdges_self hA b,
      (sum_blockEdges_self_div_two_eq_edgesIn hA b).trans hin,
          (sum_sum_lt_blockEdges_eq_edgesOut hA.1 b).trans hout⟩
    have := blockEdges_le_two_mul_numEdges hA b r s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to maps2]
  have inner2 : ∀ e ∈ blockMatrices B p.1 p.2,
      ∑ A ∈ S with blockEdges A b = e,
          microLikelihood A (blockEdges A b) (degree A) b *
            degreePrior (degree A) (blockEdges A b) b *
            blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
            edgeSplitPrior B (edgesIn A b) (edgesOut A b) E =
        edgeSplitPrior B p.1 p.2 E * blockPrior e p.1 p.2 := by
    intro e he
    have he' := (mem_filter.1 he).2
    set T := S.filter fun A => blockEdges A b = e with hT
    have hTmem : ∀ A ∈ T, A ∈ S ∧ blockEdges A b = e := fun A hA => by
      rw [hT, mem_filter] at hA
      exact hA
    -- then by their `k`
    have maps3 : ∀ A ∈ T, degree A ∈ degreeSequences e b := by
      intro A hA
      obtain ⟨hAS, rfl⟩ := hTmem A hA
      obtain ⟨hA, -, -, -⟩ := hSmem A hAS
      simp only [degreeSequences, mem_filter, Fintype.mem_piFinset, mem_range]
      refine ⟨fun i => ?_, fun r => (sum_blockEdges_eq_blockDegree A b r).symm⟩
      have h1 : ∑ r, rowSum (blockEdges A b) r = ∑ j, degree A j := by
        simp only [rowSum, sum_blockEdges_eq_blockDegree]
        exact sum_blockDegree_eq_sum_degree A b
      have h2 : degree A i ≤ ∑ j, degree A j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to maps3]
    have inner3 : ∀ k ∈ degreeSequences e b,
        ∑ A ∈ T with degree A = k,
            microLikelihood A (blockEdges A b) (degree A) b *
              degreePrior (degree A) (blockEdges A b) b *
              blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
              edgeSplitPrior B (edgesIn A b) (edgesOut A b) E =
          edgeSplitPrior B p.1 p.2 E * blockPrior e p.1 p.2 * degreePrior k e b := by
      intro k hk
      have hk' := (mem_filter.1 hk).2
      have hU : ∀ A ∈ T.filter (fun A => degree A = k), A ∈ S ∧ blockEdges A b = e ∧
          degree A = k := fun A hA => by
        rw [mem_filter] at hA
        exact ⟨(hTmem A hA.1).1, (hTmem A hA.1).2, hA.2⟩
      -- on the fiber, the summand is the constant times `P(A | e, k, b)`
      have hfib : ∀ A ∈ T.filter (fun A => degree A = k),
          microLikelihood A (blockEdges A b) (degree A) b *
              degreePrior (degree A) (blockEdges A b) b *
              blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
              edgeSplitPrior B (edgesIn A b) (edgesOut A b) E =
            edgeSplitPrior B p.1 p.2 E * blockPrior e p.1 p.2 * degreePrior k e b *
              microLikelihood A e k b := by
        intro A hA
        obtain ⟨hAS, rfl, rfl⟩ := hU A hA
        obtain ⟨-, -, hin, hout⟩ := hSmem A hAS
        rw [hin, hout]
        ring
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
      -- the fiber holds the multigraphs with degrees `k` on which `P(A | e, k, b) ≠ 0`
      have hsub : T.filter (fun A => degree A = k) ⊆ multigraphsWithDegrees k := by
        intro A hA
        obtain ⟨hAS, -, rfl⟩ := hU A hA
        obtain ⟨hA, hE, -, -⟩ := hSmem A hAS
        have hAE : A ∈ multigraphsWithEdges N E := (mem_filter.1 ((hS ▸ hAS : A ∈ _))).1
        rw [multigraphsWithDegrees, mem_filter, sum_degree_eq_two_mul_numEdges A hA,
          Nat.mul_div_cancel_left _ two_pos, hE]
        exact ⟨hAE, fun _ => rfl⟩
      have hzero : ∀ A ∈ multigraphsWithDegrees k, A ∉ T.filter (fun A => degree A = k) →
          microLikelihood A e k b = 0 := by
        intro A hA hnot
        by_contra h0
        apply hnot
        have hdeg := micro_exact_degrees A e k b h0
        have hblk : ∀ r s, blockEdges A b r s = e r s := by
          unfold microLikelihood at h0
          split_ifs at h0 with hc
          · exact hc.2
          · exact absurd rfl h0
        have hblk' : blockEdges A b = e := funext fun r => funext fun s => hblk r s
        have hdeg' : degree A = k := funext hdeg
        rw [multigraphsWithDegrees, mem_filter] at hA
        obtain ⟨hA, -⟩ := hA
        have hAmg := (mem_filter.1 hA).2.1
        have hin : edgesIn A b = p.1 := by
          rw [← sum_blockEdges_self_div_two_eq_edgesIn hAmg b, hblk', he'.2.2.1]
        have hout : edgesOut A b = p.2 := by
          rw [← sum_sum_lt_blockEdges_eq_edgesOut hAmg.1 b, hblk', he'.2.2.2]
        have hE : numEdges A = E := by rw [← eq6 A hAmg b, hin, hout, hp]
        have hAE : A ∈ multigraphsWithEdges N E := by
          have hkE : (∑ i, k i) / 2 = E := (mem_filter.1 hA).2.2.symm.trans hE
          rwa [hkE] at hA
        rw [mem_filter, hT, mem_filter, hS, mem_filter]
        exact ⟨⟨⟨hAE, Prod.ext hin hout⟩, hblk'⟩, hdeg'⟩
      rw [Finset.sum_subset hsub hzero, eq29_sum e he'.1 he'.2.1 k b hk', mul_one]
    rw [Finset.sum_congr rfl inner3, ← Finset.mul_sum, eq33_sum e b hb, mul_one]
  rw [Finset.sum_congr rfl inner2, ← Finset.mul_sum]
  by_cases hp2 : B = 1 → p.2 = 0
  · rw [eq30_sum hB p.1 p.2 hp2, mul_one]
  · rw [not_imp] at hp2
    rw [edgeSplitPrior, ite_eq_left hp, ite_eq_left hp2.1, ite_eq_right hp2.2, zero_mul]

/-- **Equations (38) and (39)** (`zhang2020:eq38`): the description length
`Σ = -ln P(A, b) = -ln P(A, k, e, b) = -ln P(A | e, k, b) - ln P(e, k, b)`, with `P(A, b) = P(A | b) P(b)`
and `P(e, k, b) = P(k | e, b) P(e | e_in, e_out, b) P(e_in, e_out | E, b) P(E) P(b)`, for a positive
prior `P(E)`. -/
theorem eq38_eq39 (PE : ℕ → ℝ) (hPE : ∀ n, 0 < PE n) (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (b : Fin N → Fin B) (hb : Function.Surjective b) :
    -Real.log (nonparametricMarginal PE A b * partitionPrior b) =
      -Real.log (microLikelihood A (blockEdges A b) (degree A) b) -
        Real.log (degreePrior (degree A) (blockEdges A b) b *
          blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
          edgeSplitPrior B (edgesIn A b) (edgesOut A b) (numEdges A) * PE (numEdges A) *
          partitionPrior b) := by
  have hsplit : nonparametricMarginal PE A b * partitionPrior b =
      microLikelihood A (blockEdges A b) (degree A) b *
        (degreePrior (degree A) (blockEdges A b) b *
          blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
          edgeSplitPrior B (edgesIn A b) (edgesOut A b) (numEdges A) * PE (numEdges A) *
          partitionPrior b) := by
    unfold nonparametricMarginal
    ring
  rw [hsplit]
  have c1 : (∀ i, degree A i = degree A i) ∧ ∀ r s, blockEdges A b r s = blockEdges A b r s :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- no nodes: `P(A | e, k, b) = 1`
    subst hN
    obtain rfl : B = 0 := by simpa using Fintype.card_le_of_surjective b hb
    have hm : microLikelihood A (blockEdges A b) (degree A) b = 1 := by
      rw [microLikelihood, ite_eq_left c1]
      simp [adjFactorial]
    rw [hm, one_mul, Real.log_one]
    ring
  · have hBN : B ≤ N := by simpa using Fintype.card_le_of_surjective b hb
    have hB1 : 1 ≤ B := Nat.pos_of_ne_zero fun h => by
      subst h
      exact (b ⟨0, hN⟩).elim0
    have c2 : ∀ r, ∑ i with b i = r, degree A i = rowSum (blockEdges A b) r := fun r =>
      (sum_blockEdges_eq_blockDegree A b r).symm
    have c3 : (∀ r s, blockEdges A b r s = blockEdges A b s r) ∧
        (∀ r, Even (blockEdges A b r r)) ∧ ∑ r, blockEdges A b r r / 2 = edgesIn A b ∧
        ∑ r, ∑ s with r < s, blockEdges A b r s = edgesOut A b :=
      ⟨blockEdges_comm hA.1 b, even_blockEdges_self hA b,
          sum_blockEdges_self_div_two_eq_edgesIn hA b,
        sum_sum_lt_blockEdges_eq_edgesOut hA.1 b⟩
    have hm : 0 < microLikelihood A (blockEdges A b) (degree A) b := by
      rw [microLikelihood, ite_eq_left c1]
      have h4 : (0 : ℝ) < adjFactorial A := by exact_mod_cast adjFactorial_pos A
      refine div_pos (mul_pos (mul_pos ?_ ?_) ?_) (mul_pos ?_ h4)
      · exact Finset.prod_pos fun r _ => Finset.prod_pos fun s _ => by positivity
      · exact Finset.prod_pos fun r _ => by exact_mod_cast Nat.doubleFactorial_pos _
      · exact Finset.prod_pos fun i _ => by positivity
      · exact Finset.prod_pos fun r _ => by positivity
    have hdeg : 0 < degreePrior (degree A) (blockEdges A b) b := degreePrior_pos _ _ _ c2
    have hblock : 0 < blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) := by
      rw [blockPrior, ite_eq_left c3]
      have hBpos : (0 : ℝ) < (B : ℝ) ^ edgesIn A b :=
        lt_of_le_of_ne (by positivity) (pow_edgesIn_ne_zero A b).symm
      have hCpos : (0 : ℝ) < (B.choose 2 : ℝ) ^ edgesOut A b :=
        lt_of_le_of_ne (by positivity) (choose_two_pow_edgesOut_ne_zero A b).symm
      refine mul_pos (div_pos (by positivity) (mul_pos hBpos ?_))
        (div_pos (by positivity) (mul_pos hCpos ?_))
      · exact Finset.prod_pos fun r _ => by positivity
      · exact Finset.prod_pos fun r _ => Finset.prod_pos fun s _ => by positivity
    have hsplitpos : 0 < edgeSplitPrior B (edgesIn A b) (edgesOut A b) (numEdges A) := by
      rw [edgeSplitPrior, ite_eq_left (eq6 A hA b)]
      split_ifs with h1 h2
      · exact one_pos
      · exact absurd (by
          by_contra h
          have := two_le_of_edgesOut_ne_zero A b h
          omega) h2
      · positivity
    have hpb : 0 < partitionPrior b := by
      unfold partitionPrior
      have h1 : (0 : ℝ) < ((N - 1).choose (B - 1) : ℕ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h2 : (0 : ℝ) < N := by exact_mod_cast hN
      exact div_pos (div_pos (div_pos (Finset.prod_pos fun r _ => by positivity) (by positivity))
        h1) h2
    have hX : 0 < degreePrior (degree A) (blockEdges A b) b *
        blockPrior (blockEdges A b) (edgesIn A b) (edgesOut A b) *
        edgeSplitPrior B (edgesIn A b) (edgesOut A b) (numEdges A) * PE (numEdges A) *
        partitionPrior b :=
      mul_pos (mul_pos (mul_pos (mul_pos hdeg hblock) hsplitpos) (hPE _)) hpb
    rw [Real.log_mul hm.ne' hX.ne']
    ring

end Zhang2020
