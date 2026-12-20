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

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Zhang2020/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.

## Conventions

The nodes are `Fin N`, the groups `Fin B` (the paper numbers both from 1), and a partition is
`b : Fin N → Fin B`; the paper's `B(b)`, the number of nonempty groups, is `B` when `b` is
surjective. A multigraph is given by its adjacency matrix `A : Fin N → Fin N → ℕ`, symmetric, with
`A i j` the number of edges between `i ≠ j` and `A i i` twice the number of self-loops at `i`
(Section II). Logarithms are natural. `Nat.doubleFactorial x` is `x!!`; for even `x = 2m`,
`x!! = 2^m m!`. -/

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
