module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set


/-! # Zhang, Peixoto 2020: the statements of record

Lizhi Zhang and Tiago P. Peixoto, *Statistical inference of assortative community structures*,
Phys. Rev. Research 2, 043271 (2020), <https://doi.org/10.1103/PhysRevResearch.2.043271>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Zhang2020Challenge`. This module imports only Lean and Mathlib.

## Conventions

The nodes are `Fin N` and the groups `Fin B` (the paper numbers both from 1). A partition is
`b : Fin N → Fin B`; the paper's number of groups `B(b)` is `B` when `b` is surjective. A multigraph
is its adjacency matrix `A : Fin N → Fin N → ℕ`: symmetric, `A i j` edges between `i ≠ j`, and
`A i i` twice the number of self-loops at `i` (`IsMultigraph`). `k_i` is `degree A i`, `E` is
`numEdges A`, `n_r` is `groupSize b r`, `e_rs` is `blockEdges A b r s` (twice the edges inside `r`
for `r = s`), `e_r` is `blockDegree A b r`, `e_in` and `e_out` are `edgesIn A b` and `edgesOut A b`.
Logarithms are natural.

## The statements

* `eq1_hasSum`: the Poisson degree-corrected stochastic block model of Eq. (1) is a probability
  distribution on the multigraphs. The paper prints `(A_ii/2)!!` in its denominator; the Poisson
  law of the self-loops has `(A_ii/2)!`.
* `eq24_prior`: the prior of Eq. (24) on `θ` is a probability measure, carried by the `θ ≥ 0` with
  `∑_{i ∈ r} θ_i = 1` in every nonempty group.
* `eq27`: the marginal likelihood of the planted partition model, Eq. (21), integrated over `θ`
  against that prior and over `λ_in`, `λ_out` against exponential priors of means `2λ̄` and `λ̄`, is
  the closed form of Eq. (27).
* `eq37_sum`, `eq41_sum`: the nonparametric marginal likelihoods of the uniform (Eq. (37)) and the
  non-uniform (Eq. (41)) planted partition models, without their factor `P(E)`, sum to `1` over the
  multigraphs with `E` edges, on `N ≥ 1` nodes.
* `logLik_eq_modularity`, `modularity_equivalence`: at fixed rates and `θ_i = k_i / √(2E)`, the
  log-likelihood of the planted partition model is `μ E Q_γ(A, b)` plus a constant, with
  `μ = ln λ_in - ln λ_out` and `γ = (λ_in - λ_out)/μ` (Eqs. (16) to (19)); so for `λ_in > λ_out`
  the likelihood and the generalized modularity order the partitions alike. The paper states the
  equivalence without the condition `λ_in > λ_out`, and prints Eq. (19) without `δ_{b_i b_j}`.
* `eq48`, `eq49`, `merge_iff`: the construction of Section IV A (`B ≥ 3` groups with `m` edges
  inside each, joined in a ring) has modularity `1 - B/E - γ/B`, which as a function of `B > 0`
  is largest at `√(γE)`; merging consecutive groups in pairs raises it exactly when
  `B² > 2γE`. The paper prints `1 - B/(2E) - γ/B` and `B* = √(2γE)`.
* `eq52`: the Stirling form `G(B)` of Eq. (50) of the log-posterior of the construction, with
  `E = κN/2` and `κ > 2`, has its critical points and maxima on `(1, N/2)` at
  `B ln N / N → (κ - 2)/2`.
* `exact_maximizer`: the exact log-posterior of the construction (`ringLogPosterior`, and
  `ringLogPosteriorUnif` for the uniform model), with `E = ⌊κN/2⌋`, is larger for
  `B ln N / N` within `ε/2` of `(κ - 2)/2` than at least `ε` from it, for every
  `0 < ε ≤ (κ - 2)/2` and large `N`. It leaves out the term
  `ln(∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!))`, which depends on how the edges of the construction are
  placed (the paper drops it as a constant). -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Zhang2020

open Finset MeasureTheory

/-- The adjacency matrix of a multigraph (Section II): `A` is symmetric and each diagonal entry
`A i i`, twice the number of self-loops at `i`, is even. -/
def IsMultigraph {N : ℕ} (A : Fin N → Fin N → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ i, Even (A i i)

instance {N : ℕ} : DecidablePred (IsMultigraph (N := N)) :=
  fun _ => inferInstanceAs (Decidable ((∀ _ _, _) ∧ ∀ _, _))

/-- `k_i = ∑_j A_ij`, the degree of node `i`; a self-loop counts twice. -/
def degree {N : ℕ} (A : Fin N → Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ j, A i j

/-- `E`, the number of edges: `A i j` edges between each pair `i < j`, and `A i i / 2` self-loops
at each `i`. -/
def numEdges {N : ℕ} (A : Fin N → Fin N → ℕ) : ℕ :=
  (∑ i, ∑ j with i < j, A i j) + ∑ i, A i i / 2

/-- `n_r`, the number of nodes in group `r`. -/
def groupSize {N B : ℕ} (b : Fin N → Fin B) (r : Fin B) : ℕ :=
  #{i | b i = r}

/-- `e_rs = ∑_ij A_ij δ_{b_i,r} δ_{b_j,s}`: the number of edges between groups `r` and `s`, or twice
that number if `r = s`. -/
def blockEdges {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r s : Fin B) : ℕ :=
  ∑ i, ∑ j, if b i = r ∧ b j = s then A i j else 0

/-- `e_r = ∑_i k_i δ_{b_i,r}`, the sum of the degrees in group `r`. -/
def blockDegree {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (r : Fin B) : ℕ :=
  ∑ i with b i = r, degree A i

/-- `e_in = (1/2) ∑_ij A_ij δ_{b_i,b_j}`, Eq. (6): the number of edges inside groups. -/
def edgesIn {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℕ :=
  (∑ i, ∑ j, if b i = b j then A i j else 0) / 2

/-- `e_out = ∑_{i<j} A_ij (1 - δ_{b_i,b_j})`, Eq. (6): the number of edges between groups. -/
def edgesOut {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℕ :=
  ∑ i, ∑ j with i < j, if b i = b j then 0 else A i j

/-- `∏_{i<j} A_ij! ∏_i A_ii!!`, the factor of the denominators of Eqs. (5), (27), (37) and (41)
that depends on the multigraph alone. -/
def adjFactorial {N : ℕ} (A : Fin N → Fin N → ℕ) : ℕ :=
  (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, Nat.doubleFactorial (A i i)

/-- `P(A | λ, θ, b)`, the likelihood of the Poisson degree-corrected stochastic block model,
Eq. (1) (`zhang2020:eq:sbm`): independent Poisson numbers of edges, of mean `θ_i θ_j λ_{b_i b_j}`
between `i < j`, and of mean `θ_i² λ_{b_i b_i} / 2` of self-loops at `i`. The paper prints the
denominator of the self-loop factor as `(A_ii/2)!!`; the Poisson law of the `A_ii/2` self-loops
has `(A_ii/2)!`, which Eq. (5) uses. -/
noncomputable def dcsbmLikelihood {N B : ℕ} (A : Fin N → Fin N → ℕ) (lam : Fin B → Fin B → ℝ)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) : ℝ :=
  (∏ i, ∏ j with i < j, Real.exp (-(θ i * θ j * lam (b i) (b j))) *
      (θ i * θ j * lam (b i) (b j)) ^ A i j / (A i j).factorial) *
    ∏ i, Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) *
      (θ i ^ 2 * lam (b i) (b i) / 2) ^ (A i i / 2) / (A i i / 2).factorial

/-- The rates of the planted partition model, Eq. (4) (`zhang2020:eq4`):
`λ_rs = λ_in δ_rs + λ_out (1 - δ_rs)`. -/
def ppRates {B : ℕ} (lin lout : ℝ) (r s : Fin B) : ℝ :=
  if r = s then lin else lout

/-- The rates of the non-uniform planted partition model, Eq. (40) (`zhang2020:eq40`):
`λ_rs = λ_r δ_rs + ω (1 - δ_rs)`. -/
def nuppRates {B : ℕ} (lam : Fin B → ℝ) (ω : ℝ) (r s : Fin B) : ℝ :=
  if r = s then lam r else ω

/-- The generalized modularity `Q(A, b)` with resolution `γ`, Eq. (19) (`zhang2020:eq:Q`):
`(1/2E) ∑_ij (A_ij - γ k_i k_j / 2E) δ_{b_i,b_j}`. The paper prints it without the factor
`δ_{b_i,b_j}`, which the modularity of Eq. (18) and of Ref. [26] has. -/
noncomputable def modularity {N B : ℕ} (γ : ℝ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  1 / (2 * numEdges A) * ∑ i, ∑ j,
    if b i = b j then ((A i j : ℝ) - γ * degree A i * degree A j / (2 * numEdges A)) else 0

/-- A node is the last of its group when it has the largest label in it. -/
def IsLastInGroup {N B : ℕ} (b : Fin N → Fin B) (i : Fin N) : Prop :=
  ∀ j, b j = b i → j ≤ i

instance {N B : ℕ} (b : Fin N → Fin B) : DecidablePred (IsLastInGroup b) :=
  fun _ => Fintype.decidableForallFintype

/-- The free coordinates of `θ` under the prior of Eq. (24): every node but the last of its group,
whose `θ` the constraint `∑_{i ∈ r} θ_i = 1` determines. -/
abbrev FreeNode {N B : ℕ} (b : Fin N → Fin B) : Type :=
  {i : Fin N // ¬ IsLastInGroup b i}

/-- The `θ` with the free coordinates `x`: the last node of each group gets `1` minus the sum of the
others in its group. -/
def completeTheta {N B : ℕ} (b : Fin N → Fin B) (x : FreeNode b → ℝ) (i : Fin N) : ℝ :=
  if h : IsLastInGroup b i then 1 - ∑ j : FreeNode b with b j.1 = b i, x j else x ⟨i, h⟩

/-- The free coordinates of a point of the product of the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`: nonnegative, with a sum at most `1` in each group. -/
def freeSimplex {N B : ℕ} (b : Fin N → Fin B) : Set (FreeNode b → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ r, ∑ j : FreeNode b with b j.1 = r, x j ≤ 1}

/-- The prior `P(θ | b) = ∏_r (n_r - 1)! δ(∑_i θ_i δ_{b_i,r} - 1)` of Eq. (24) (`zhang2020:eq24`):
in each group, the uniform law on the simplex `{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`. The delta function is
read in the coordinates other than the last node of each group: `(n_r - 1)!` times Lebesgue
measure on the free coordinates, the last one being `1` minus their sum. -/
noncomputable def thetaPrior {N B : ℕ} (b : Fin N → Fin B) : Measure (Fin N → ℝ) :=
  (∏ r, ((groupSize b r - 1).factorial : ENNReal)) •
    (volume.restrict (freeSimplex b)).map (completeTheta b)

/-- The marginal likelihood of the planted partition model, Eq. (37) (`zhang2020:eq37`), without
its factor `P(E)`:
`e_in! e_out! / ((B/2)^e_in C(B,2)^e_out (E+1)^(1-δ_{B,1})) ∏_r (n_r-1)!/(e_r+n_r-1)!
  ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def ppMarginal {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  (edgesIn A b).factorial * (edgesOut A b).factorial /
      (((B : ℝ) / 2) ^ edgesIn A b * (B.choose 2 : ℝ) ^ edgesOut A b *
        ((numEdges A : ℝ) + 1) ^ (if B = 1 then 0 else 1)) *
    (∏ r, ((groupSize b r - 1).factorial : ℝ) /
      (blockDegree A b r + groupSize b r - 1).factorial) *
    ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)

/-- The marginal likelihood of the non-uniform planted partition model, Eq. (41)
(`zhang2020:eq:nupp`), without its factor `P(E)`:
`e_out! ∏_r e_rr!! / (C(B,2)^e_out (E+1)^(1-δ_{B,1})) C(B+e_in-1, e_in)^(-1)
  ∏_r (n_r-1)!/(e_r+n_r-1)! ∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
noncomputable def nuppMarginal {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) : ℝ :=
  (edgesOut A b).factorial * (∏ r, (Nat.doubleFactorial (blockEdges A b r r) : ℝ)) /
      ((B.choose 2 : ℝ) ^ edgesOut A b * ((numEdges A : ℝ) + 1) ^ (if B = 1 then 0 else 1)) /
      ((B + edgesIn A b - 1).choose (edgesIn A b) : ℝ) *
    (∏ r, ((groupSize b r - 1).factorial : ℝ) /
      (blockDegree A b r + groupSize b r - 1).factorial) *
    ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A)

/-- The multigraphs on `Fin N` with `E` edges (each entry of their adjacency matrices is at most
`2 E`). -/
def multigraphsWithEdges (N E : ℕ) : Finset (Fin N → Fin N → ℕ) :=
  (Fintype.piFinset fun _ => Fintype.piFinset fun _ => range (2 * E + 1)).filter
    fun A => IsMultigraph A ∧ numEdges A = E

/-- `G(B)`, the Stirling form of `ln P(A, b)` for the construction of Section IV A, Eq. (50)
(`zhang2020:eq50`), as a function of a real `B`:
`(E - N) ln B + 2(E - B) ln(E - B) + 2B ln B + 2(N - B) ln(N - B) + B - (2E + N - B) ln(2E + N - B)`.
-/
noncomputable def stirlingLogPosterior (N E B : ℝ) : ℝ :=
  (E - N) * Real.log B + 2 * (E - B) * Real.log (E - B) + 2 * B * Real.log B +
    2 * (N - B) * Real.log (N - B) + B - (2 * E + N - B) * Real.log (2 * E + N - B)

/-- The construction of Section IV A (`zhang2020:ring`) on `B` groups: `m` edges inside each group
(`e_rr = 2m`), and one edge between consecutive groups around a ring (for `B = 2`, the two edges of
the ring join the two groups). -/
def IsRing {N B : ℕ} (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (m : ℕ) : Prop :=
  (∀ r, blockEdges A b r r = 2 * m) ∧
    ∀ r s, r ≠ s → blockEdges A b r s =
      (if (r.val + 1) % B = s.val then 1 else 0) + (if (s.val + 1) % B = r.val then 1 else 0)

/-- The partition that merges consecutive groups of the ring in pairs, `{0,1}, {2,3}, …` (the last
group alone when `B` is odd). -/
def mergePairs {N B : ℕ} (b : Fin N → Fin B) (i : Fin N) : Fin ((B + 1) / 2) :=
  ⟨(b i).val / 2, lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.add_div_right (b i).val Nat.zero_lt_two).symm.le.trans
      (Nat.div_le_div_right (Nat.succ_le_succ (b i).isLt)))⟩

/-- `ln P(A, b)` for the construction of Section IV A with `B` groups of `n` nodes and `m` edges
inside each (`N = nB`, `E = B(m + 1)`), under the non-uniform model of Eq. (41) and the prior of
Eq. (22), without the term `ln(∏_i k_i! / (∏_{i<j} A_ij! ∏_i A_ii!!))`, which the construction does not
fix: `ln B! + B ln(2m)!! - B ln C(B,2) - ln(E+1) - ln C(B+Bm-1, Bm)
  + B (ln(n-1)! - ln(2(m+1)+n-1)!) + B ln n! - ln N! - ln C(N-1, B-1) - ln N`. -/
noncomputable def ringLogPosterior (n m B : ℕ) : ℝ :=
  Real.log B.factorial + B * Real.log (Nat.doubleFactorial (2 * m)) - B * Real.log (B.choose 2) -
    Real.log (B * (m + 1) + 1 : ℕ) - Real.log ((B + B * m - 1).choose (B * m)) +
    B * (Real.log (n - 1).factorial - Real.log (2 * (m + 1) + n - 1).factorial) +
    B * Real.log n.factorial - Real.log (n * B).factorial - Real.log ((n * B - 1).choose (B - 1)) -
    Real.log (n * B : ℕ)

/-- The same under the uniform model of Eq. (37):
`ln e_in! + ln e_out! - e_in ln(B/2) - e_out ln C(B,2) - ln(E+1) + …`, with `e_in = Bm`,
`e_out = B`. -/
noncomputable def ringLogPosteriorUnif (n m B : ℕ) : ℝ :=
  Real.log (B * m).factorial + Real.log B.factorial - (B * m) * Real.log ((B : ℝ) / 2) -
    B * Real.log (B.choose 2) - Real.log (B * (m + 1) + 1 : ℕ) +
    B * (Real.log (n - 1).factorial - Real.log (2 * (m + 1) + n - 1).factorial) +
    B * Real.log n.factorial - Real.log (n * B).factorial - Real.log ((n * B - 1).choose (B - 1)) -
    Real.log (n * B : ℕ)

/-- The numbers of groups for which the construction exists with `N` nodes and `E` edges: `B ≥ 2`
equal groups of `N/B` nodes, with `E/B - 1 ≥ 1` edges inside each. -/
def RingAdmissible (N E B : ℕ) : Prop :=
  2 ≤ B ∧ B ∣ N ∧ B ∣ E ∧ 2 * B ≤ E

end Zhang2020

-- END SHARED DEFINITIONS

namespace Zhang2020Challenge

open Zhang2020 Finset MeasureTheory Filter Topology

/-- **Eq. (1) is a probability distribution.** -/
theorem eq1_hasSum {N B : ℕ} (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    HasSum (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} => dcsbmLikelihood A.1 lam θ b) 1 := by
  sorry

/-- **The prior of Eq. (24)**: a probability measure on the product of the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`. -/
theorem eq24_prior {N B : ℕ} (b : Fin N → Fin B) :
    IsProbabilityMeasure (thetaPrior b) ∧
      ∀ᵐ θ ∂(thetaPrior b), (∀ i, 0 ≤ θ i) ∧
        ∀ r, 0 < groupSize b r → ∑ i with b i = r, θ i = 1 := by
  sorry

/-- **Eq. (27)**: the marginal likelihood of the planted partition model. -/
theorem eq27 {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hb : Function.Surjective b) (lbar : ℝ) (hl : 0 < lbar) :
    ∫ lin in Set.Ioi 0, ∫ lout in Set.Ioi 0,
        (∫ θ, dcsbmLikelihood A (ppRates lin lout) θ b ∂(thetaPrior b)) *
          (Real.exp (-lin / (2 * lbar)) / (2 * lbar)) * (Real.exp (-lout / lbar) / lbar) =
      (edgesIn A b).factorial * (edgesOut A b).factorial /
          (2 * lbar ^ 2 * ((B : ℝ) / 2 + 1 / (2 * lbar)) ^ (edgesIn A b + 1) *
            ((B.choose 2 : ℝ) + 1 / lbar) ^ (edgesOut A b + 1)) *
        (∏ r, ((groupSize b r - 1).factorial : ℝ) /
          (blockDegree A b r + groupSize b r - 1).factorial) *
        ((∏ i, ((degree A i).factorial : ℝ)) / adjFactorial A) := by
  sorry

/-- **Eq. (37) is a probability distribution** on the multigraphs with `E` edges. -/
theorem eq37_sum {N B : ℕ} (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, ppMarginal A b = 1 := by
  sorry

/-- **Eq. (41) is a probability distribution** on the multigraphs with `E` edges. -/
theorem eq41_sum {N B : ℕ} (hN : 0 < N) (b : Fin N → Fin B) (hb : Function.Surjective b) (E : ℕ) :
    ∑ A ∈ multigraphsWithEdges N E, nuppMarginal A b = 1 := by
  sorry

/-- **Eqs. (15) to (19)**: at fixed rates and `θ_i = k_i / √(2E)`, the log-likelihood of the planted
partition model is `μ E Q_γ(A, b)` plus a constant that does not depend on the partition. -/
theorem logLik_eq_modularity {N : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hin : 0 < lin) (hout : 0 < lout) :
    ∃ C : ℝ, ∀ {B : ℕ} (b : Fin N → Fin B),
      Real.log (dcsbmLikelihood A (ppRates lin lout)
          (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b) =
        (Real.log lin - Real.log lout) * numEdges A *
          modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b + C := by
  sorry

/-- **The equivalence with modularity**: for `λ_in > λ_out > 0`, the likelihood at
`θ_i = k_i / √(2E)` and the modularity with `γ = (λ_in - λ_out)/(ln λ_in - ln λ_out)` order all
partitions alike. -/
theorem modularity_equivalence {N B B' : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (hE : 0 < numEdges A) (lin lout : ℝ) (hout : 0 < lout) (hlt : lout < lin)
    (b : Fin N → Fin B) (b' : Fin N → Fin B') :
    dcsbmLikelihood A (ppRates lin lout) (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b ≤
        dcsbmLikelihood A (ppRates lin lout)
          (fun i => (degree A i : ℝ) / Real.sqrt (2 * numEdges A)) b' ↔
      modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b ≤
        modularity ((lin - lout) / (Real.log lin - Real.log lout)) A b' := by
  sorry

/-- **Eq. (48)**, corrected: the modularity of the construction of Section IV A. -/
theorem eq48 {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    numEdges A = B * (m + 1) ∧ modularity γ A b = 1 - B / numEdges A - γ / B := by
  sorry

/-- **Eq. (49)**, corrected: `1 - B/E - γ/B` is largest at `B = √(γE)`, and only there. -/
theorem eq49 (γ E : ℝ) (hγ : 0 < γ) (hE : 0 < E) :
    IsMaxOn (fun x : ℝ => 1 - x / E - γ / x) (Set.Ioi 0) (Real.sqrt (γ * E)) ∧
      ∀ x, 0 < x → 1 - x / E - γ / x = 1 - Real.sqrt (γ * E) / E - γ / Real.sqrt (γ * E) →
        x = Real.sqrt (γ * E) := by
  sorry

/-- **The resolution limit**: merging consecutive groups of the construction in pairs raises the
modularity exactly when `B² > 2γE`. -/
theorem merge_iff {N B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 3 ≤ B) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A b < modularity γ A (mergePairs b) ↔ 2 * γ * numEdges A < (B : ℝ) ^ 2 := by
  sorry

/-- **Eq. (52)**: the critical points and the maxima of `G` on `(1, N/2)` are at
`B ln N / N → (κ - 2)/2`. -/
theorem eq52 (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      (∃ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0) ∧
      (∀ B ∈ Set.Ioo 1 (N / 2), deriv (stirlingLogPosterior N (κ * N / 2)) B = 0 →
        |B * Real.log N / N - (κ - 2) / 2| < ε) ∧
      ∀ B ∈ Set.Icc 1 (N / 2),
        IsMaxOn (stirlingLogPosterior N (κ * N / 2)) (Set.Icc 1 (N / 2)) B →
        |B * Real.log N / N - (κ - 2) / 2| < ε := by
  sorry

/-- **No resolution limit**: the exact log-posterior of the construction, under the non-uniform and
the uniform models, is larger for `B ln N / N` within `ε/2` of `(κ - 2)/2` than for `B ln N / N` at
least `ε` from it, for large `N`. -/
theorem exact_maximizer (κ : ℝ) (hκ : 2 < κ) (ε : ℝ) (hε : 0 < ε) (hεκ : ε ≤ (κ - 2) / 2) :
    ∃ N₀ : ℕ, ∀ N E B B' : ℕ, N₀ ≤ N → E = ⌊κ * N / 2⌋₊ → RingAdmissible N E B →
      RingAdmissible N E B' →
      |(B' : ℝ) * Real.log N / N - (κ - 2) / 2| ≤ ε / 2 →
      ε ≤ |(B : ℝ) * Real.log N / N - (κ - 2) / 2| →
      ringLogPosterior (N / B) (E / B - 1) B < ringLogPosterior (N / B') (E / B' - 1) B' ∧
        ringLogPosteriorUnif (N / B) (E / B - 1) B < ringLogPosteriorUnif (N / B') (E / B' - 1) B' := by
  sorry

end Zhang2020Challenge
