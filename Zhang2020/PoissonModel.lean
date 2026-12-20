module

public import Zhang2020.Model
public import Zhang2020.Basic.Algebra.BigOperators.FinPairsLt
public import Zhang2020.Basic.Probability.PoissonPMFReal
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Products of Poisson laws

The likelihood of Eq. (1) as a product of Poisson mass functions over the pairs `i < j` and the
nodes `i`, its normalization, and the means of the statistics that are linear in the adjacency
matrix. -/

@[expose] public section

namespace Zhang2020

open Finset
open ProbabilityTheory (poissonPMFReal hasSum_prod_poissonPMFReal hasSum_mul_prod_poissonPMFReal)

/-! ### The pairs of nodes -/

variable {N : ℕ}

/-- The coordinates of a multigraph: the pairs `i < j` of nodes, and the nodes. -/
abbrev MultigraphIndex (N : ℕ) : Type :=
  {p : Fin N × Fin N // p.1 < p.2} ⊕ Fin N

/-- A product over the coordinates of a multigraph. -/
@[to_additive /-- A sum over the coordinates of a multigraph. -/]
theorem prod_multigraphIndex {M : Type*} [CommMonoid M] (G : Fin N → Fin N → M) (H : Fin N → M) :
    ∏ p : MultigraphIndex N, Sum.elim (fun p => G p.1.1 p.1.2) H p =
      (∏ i, ∏ j with i < j, G i j) * ∏ i, H i := by
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← Fin.prod_pairs_lt_eq_prod_subtype G]

/-- The coordinates of a multigraph: `A i j` for the pair `i < j`, and the number `A i i / 2` of
self-loops at `i`. -/
def multigraphCoord (A : Fin N → Fin N → ℕ) : MultigraphIndex N → ℕ :=
  Sum.elim (fun p => A p.1.1 p.1.2) fun i => A i i / 2

/-- The multigraph with the coordinates `g`. -/
def multigraphOfCoord (g : MultigraphIndex N → ℕ) (i j : Fin N) : ℕ :=
  if h : i < j then g (.inl ⟨(i, j), h⟩) else if h' : j < i then g (.inl ⟨(j, i), h'⟩)
  else 2 * g (.inr i)

theorem isMultigraph_multigraphOfCoord (g : MultigraphIndex N → ℕ) :
    IsMultigraph (multigraphOfCoord g) := by
  constructor
  · intro i j
    unfold multigraphOfCoord
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp
    · simp [h, not_lt_of_gt h]
  · intro i
    simp [multigraphOfCoord]

/-- The multigraphs are their coordinates. -/
def multigraphEquivCoord : {A : Fin N → Fin N → ℕ // IsMultigraph A} ≃ (MultigraphIndex N → ℕ) where
  toFun A := multigraphCoord A.1
  invFun g := ⟨multigraphOfCoord g, isMultigraph_multigraphOfCoord g⟩
  left_inv A := by
    obtain ⟨A, hsymm, heven⟩ := A
    refine Subtype.ext (funext fun i => funext fun j => ?_)
    simp only [multigraphOfCoord, multigraphCoord, Sum.elim_inl, Sum.elim_inr]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [Nat.two_mul_div_two_of_even (heven i)]
    · simp [h, not_lt_of_gt h, hsymm i j]
  right_inv g := by
    funext p
    rcases p with ⟨⟨i, j⟩, h⟩ | i
    · simp [multigraphCoord, multigraphOfCoord, h]
    · simp [multigraphCoord, multigraphOfCoord]

/-- The Poisson mean of each coordinate under Eq. (1). -/
noncomputable def coordMean {B : ℕ} (lam : Fin B → Fin B → ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    MultigraphIndex N → ℝ :=
  Sum.elim (fun p => θ p.1.1 * θ p.1.2 * lam (b p.1.1) (b p.1.2))
    fun i => θ i ^ 2 * lam (b i) (b i) / 2

theorem coordMean_nonneg {B : ℕ} {lam : Fin B → Fin B → ℝ} (hlam : ∀ r s, 0 ≤ lam r s)
    {θ : Fin N → ℝ} (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) (p : MultigraphIndex N) :
    0 ≤ coordMean lam θ b p := by
  rcases p with p | i
  · exact mul_nonneg (mul_nonneg (hθ _) (hθ _)) (hlam _ _)
  · simp only [coordMean, Sum.elim_inr]
    have := hlam (b i) (b i)
    positivity

/-- The likelihood of Eq. (1) is the product of the Poisson mass functions of the coordinates. -/
theorem dcsbmLikelihood_eq_prod_poisson {B : ℕ} (A : Fin N → Fin N → ℕ) (lam : Fin B → Fin B → ℝ)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    dcsbmLikelihood A lam θ b = ∏ p,
        poissonPMFReal (coordMean lam θ b p) (multigraphCoord A p) := by
  have : (fun p => poissonPMFReal (coordMean lam θ b p) (multigraphCoord A p)) =
      Sum.elim (fun p : {p : Fin N × Fin N // p.1 < p.2} =>
        poissonPMFReal (θ p.1.1 * θ p.1.2 * lam (b p.1.1) (b p.1.2)) (A p.1.1 p.1.2))
        fun i => poissonPMFReal (θ i ^ 2 * lam (b i) (b i) / 2) (A i i / 2) := by
    funext p; rcases p with p | i <;> rfl
  rw [this]
  exact (prod_multigraphIndex (fun i j => poissonPMFReal (θ i * θ j * lam (b i) (b j)) (A i j))
    fun i => poissonPMFReal (θ i ^ 2 * lam (b i) (b i) / 2) (A i i / 2)).symm

/-! ### Normalization and means -/

/-- The likelihood of Eq. (1) is a probability distribution on the multigraphs. -/
theorem hasSum_dcsbmLikelihood {B : ℕ} (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    HasSum (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} => dcsbmLikelihood A.1 lam θ b)
      1 := by
  have : (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} => dcsbmLikelihood A.1 lam θ b) =
      (fun g => ∏ p, poissonPMFReal (coordMean lam θ b p) (g p)) ∘ multigraphEquivCoord := by
    funext A
    simp [dcsbmLikelihood_eq_prod_poisson, multigraphEquivCoord]
  rw [this, multigraphEquivCoord.hasSum_iff]
  exact hasSum_prod_poissonPMFReal _ (coordMean_nonneg hlam hθ b)

/-- The mean of a statistic that is linear in the coordinates. -/
theorem hasSum_linear_mul_dcsbmLikelihood {B : ℕ} (lam : Fin B → Fin B → ℝ)
    (hlam : ∀ r s, 0 ≤ lam r s)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) (w : MultigraphIndex N → ℝ) :
    HasSum (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} =>
        (∑ p, w p * (multigraphCoord A.1 p : ℝ)) * dcsbmLikelihood A.1 lam θ b)
      (∑ p, w p * coordMean lam θ b p) := by
  have : (fun A : {A : Fin N → Fin N → ℕ // IsMultigraph A} =>
        (∑ p, w p * (multigraphCoord A.1 p : ℝ)) * dcsbmLikelihood A.1 lam θ b) =
      (fun g => (∑ p, w p * (g p : ℝ)) * ∏ p, poissonPMFReal (coordMean lam θ b p) (g p)) ∘
          multigraphEquivCoord := by
    funext A
    simp [dcsbmLikelihood_eq_prod_poisson, multigraphEquivCoord]
  rw [this, multigraphEquivCoord.hasSum_iff]
  simp_rw [Finset.sum_mul, mul_assoc]
  exact hasSum_sum fun p _ =>
    (hasSum_mul_prod_poissonPMFReal _ (coordMean_nonneg hlam hθ b) p).mul_left (w p)

/-- **The mean of a statistic linear in the adjacency matrix**: under Eq. (1) with symmetric rates,
the mean of `∑_ij W_ij A_ij` is `∑_ij W_ij θ_i θ_j λ_{b_i b_j}`. -/
theorem dcsbmMean_linear {B : ℕ} (f : (Fin N → Fin N → ℕ) → ℝ) (W : Fin N → Fin N → ℝ)
    (hf : ∀ A, IsMultigraph A → f A = ∑ i, ∑ j, W i j * (A i j : ℝ))
    (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s) (hsymm : ∀ r s, lam r s = lam s r)
    (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B) :
    dcsbmMean f lam θ b = ∑ i, ∑ j, W i j * (θ i * θ j * lam (b i) (b j)) := by
  let w : MultigraphIndex N → ℝ :=
    Sum.elim (fun p => W p.1.1 p.1.2 + W p.1.2 p.1.1) fun i => 2 * W i i
  have hA : ∀ A : {A : Fin N → Fin N → ℕ // IsMultigraph A},
      f A.1 = ∑ p, w p * (multigraphCoord A.1 p : ℝ) := by
    rintro ⟨A, hsym, hev⟩
    rw [hf A ⟨hsym, hev⟩, Fin.sum_pairs_split_lt]
    have : ∑ p, w p * (multigraphCoord A p : ℝ) =
        (∑ i, ∑ j with i < j, (W i j + W j i) * (A i j : ℝ)) +
          ∑ i, 2 * W i i * ((A i i / 2 : ℕ) : ℝ) := by
      refine Eq.trans ?_ (sum_multigraphIndex (fun i j => (W i j + W j i) * (A i j : ℝ))
        fun i => 2 * W i i * ((A i i / 2 : ℕ) : ℝ))
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases p with p | i <;> rfl
    simp only
    rw [this]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ((A i i : ℕ) : ℝ) = 2 * ((A i i / 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.two_mul_div_two_of_even (hev i)).symm
      rw [h2]
      ring
  unfold dcsbmMean
  simp_rw [hA]
  rw [(hasSum_linear_mul_dcsbmLikelihood lam hlam θ hθ b w).tsum_eq,
    Fin.sum_pairs_split_lt (fun i j => W i j * (θ i * θ j * lam (b i) (b j)))]
  have : ∑ p, w p * coordMean lam θ b p =
      (∑ i, ∑ j with i < j, (W i j + W j i) * (θ i * θ j * lam (b i) (b j))) +
        ∑ i, 2 * W i i * (θ i ^ 2 * lam (b i) (b i) / 2) := by
    refine Eq.trans ?_
        (sum_multigraphIndex (fun i j => (W i j + W j i) * (θ i * θ j * lam (b i) (b j)))
      fun i => 2 * W i i * (θ i ^ 2 * lam (b i) (b i) / 2))
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with p | i <;> rfl
  rw [this]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm (b j) (b i)]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-! ### The factors of the likelihood -/

/-- The sum over the pairs of nodes of a function of their groups, in terms of `θ̂`:
`∑_ij θ_i θ_j F_{b_i b_j} = ∑_rs F_rs θ̂_r θ̂_s`. -/
theorem sum_sum_theta_mul_eq_sum_sum_thetaHat {B : ℕ} (θ : Fin N → ℝ) (b : Fin N → Fin B)
    (F : Fin B → Fin B → ℝ) :
    ∑ i, ∑ j, θ i * θ j * F (b i) (b j) = ∑ r, ∑ s, F r s * thetaHat θ b r * thetaHat θ b s := by
  rw [← Finset.sum_fiberwise univ b]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_fiberwise univ b]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [thetaHat, thetaHat, mul_assoc, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  ring

/-- The exponent of the likelihood of Eq. (1), for symmetric rates:
`∑_{i<j} θ_i θ_j λ_{b_i b_j} + ∑_i θ_i² λ_{b_i b_i} / 2 = ∑_rs λ_rs θ̂_r θ̂_s / 2`. -/
theorem dcsbm_exponent_eq_sum_thetaHat {B : ℕ} (lam : Fin B → Fin B → ℝ)
    (hsymm : ∀ r s, lam r s = lam s r)
    (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    ∑ i, ∑ j with i < j, θ i * θ j * lam (b i) (b j) + ∑ i, θ i ^ 2 * lam (b i) (b i) / 2 =
      (∑ r, ∑ s, lam r s * thetaHat θ b r * thetaHat θ b s) / 2 := by
  rw [← sum_sum_theta_mul_eq_sum_sum_thetaHat, Fin.sum_pairs_split_lt, add_div, Finset.sum_div,
      Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm (b j) (b i)]
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The factor `∏_{i<j} λ_{b_i b_j}^{A_ij} ∏_i λ_{b_i b_i}^{A_ii/2}` of the likelihood of Eq. (1),
which carries its dependence on the rates. -/
noncomputable def rateFactor {B : ℕ} (A : Fin N → Fin N → ℕ) (lam : Fin B → Fin B → ℝ)
    (b : Fin N → Fin B) : ℝ :=
  (∏ i, ∏ j with i < j, lam (b i) (b j) ^ A i j) * ∏ i, lam (b i) (b i) ^ (A i i / 2)

/-- `∏_{i<j} θ_i^{A_ij} θ_j^{A_ij} ∏_i θ_i^{A_ii} = ∏_i θ_i^{k_i}` for a symmetric `A`. -/
theorem prod_theta_pow_eq_prod_pow_degree (A : Fin N → Fin N → ℕ) (hsymm : ∀ i j, A i j = A j i)
    (θ : Fin N → ℝ) :
    (∏ i, ∏ j with i < j, (θ i ^ A i j * θ j ^ A i j)) * ∏ i, θ i ^ A i i =
      ∏ i, θ i ^ degree A i := by
  have h := Fin.prod_pairs_split_lt (fun i j => θ i ^ A i j)
  simp only [Finset.prod_pow_eq_pow_sum] at h
  rw [show (∏ i, θ i ^ degree A i) = ∏ i, θ i ^ ∑ j, A i j from rfl, h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [hsymm j i]

/-- **The factorization of the likelihood of Eq. (1)**: for a multigraph,
`P(A | λ, θ, b) = e^{-(∑_{i<j} θ_i θ_j λ_{b_i b_j} + ∑_i θ_i² λ_{b_i b_i}/2)} ∏_i θ_i^{k_i}
  ∏_{i<j} λ_{b_i b_j}^{A_ij} ∏_i λ_{b_i b_i}^{A_ii/2} / (∏_{i<j} A_ij! ∏_i A_ii!!)`. -/
theorem dcsbmLikelihood_eq_exp_mul_prod_pow {B : ℕ} (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A)
    (lam : Fin B → Fin B → ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    dcsbmLikelihood A lam θ b =
      Real.exp (-(∑ i, ∑ j with i < j, θ i * θ j * lam (b i) (b j) +
          ∑ i, θ i ^ 2 * lam (b i) (b i) / 2)) *
        (∏ i, θ i ^ degree A i) * rateFactor A lam b / adjFactorial A := by
  obtain ⟨hsymm, heven⟩ := hA
  have hoff : ∀ i j, Real.exp (-(θ i * θ j * lam (b i) (b j))) *
      (θ i * θ j * lam (b i) (b j)) ^ A i j / ((A i j).factorial : ℝ) =
      Real.exp (-(θ i * θ j * lam (b i) (b j))) * (θ i ^ A i j * θ j ^ A i j) *
        lam (b i) (b j) ^ A i j / ((A i j).factorial : ℝ) := by
    intro i j
    rw [mul_pow, mul_pow]
    ring
  have hdiag : ∀ i, Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) *
      (θ i ^ 2 * lam (b i) (b i) / 2) ^ (A i i / 2) / ((A i i / 2).factorial : ℝ) =
      Real.exp (-(θ i ^ 2 * lam (b i) (b i) / 2)) * θ i ^ A i i *
        lam (b i) (b i) ^ (A i i / 2) / ((A i i).doubleFactorial : ℝ) := by
    intro i
    have h2 := Nat.two_mul_div_two_of_even (heven i)
    have hd : ((A i i).doubleFactorial : ℝ) = 2 ^ (A i i / 2) * ((A i i / 2).factorial : ℝ) := by
      have := Nat.doubleFactorial_two_mul (A i i / 2)
      rw [h2] at this
      exact_mod_cast this
    have ht : θ i ^ A i i = (θ i ^ 2) ^ (A i i / 2) := by rw [← pow_mul, h2]
    rw [hd, ht, div_pow, mul_pow]
    have : (2 : ℝ) ^ (A i i / 2) ≠ 0 := by positivity
    have : ((A i i / 2).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hexp : Real.exp (-(∑ i, ∑ j with i < j, θ i * θ j * lam (b i) (b j) +
      ∑ i, θ i ^ 2 * lam (b i) (b i) / 2)) =
      Real.exp (∑ i, ∑ j with i < j, -(θ i * θ j * lam (b i) (b j))) *
        Real.exp (∑ i, -(θ i ^ 2 * lam (b i) (b i) / 2)) := by
    rw [← Real.exp_add]
    simp only [Finset.sum_neg_distrib]
    ring_nf
  unfold dcsbmLikelihood rateFactor adjFactorial
  rw [← prod_theta_pow_eq_prod_pow_degree A hsymm θ, hexp]
  simp_rw [hoff, hdiag]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Nat.cast_prod,
    Nat.cast_mul]
  ring

/-! ### The sums of `θ̂` and the rates of Eq. (4) -/

variable {B : ℕ}

/-- `∑_r θ̂_r² = ∑_ij δ_{b_i b_j} θ_i θ_j`. -/
theorem thetaHatSq_eq_sum_sum (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    thetaHatSq θ b = ∑ i, ∑ j, θ i * θ j * (if b i = b j then 1 else 0) := by
  rw [sum_sum_theta_mul_eq_sum_sum_thetaHat θ b fun r s => if r = s then 1 else 0, thetaHatSq]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [sq]

/-- `∑_s λ_{q s} x_s = λ_in x_q + λ_out ∑_{s ≠ q} x_s` for the rates of Eq. (4). -/
theorem sum_ppRates_mul (lin lout : ℝ) (q : Fin B) (x : Fin B → ℝ) :
    ∑ s, ppRates lin lout q s * x s = lin * x q + lout * ∑ s with s ≠ q, x s := by
  rw [← Finset.add_sum_erase _ _ (mem_univ q), Finset.filter_ne', Finset.mul_sum]
  congr 1
  · simp [ppRates]
  · refine Finset.sum_congr rfl fun s hs => ?_
    simp [ppRates, Ne.symm (Finset.ne_of_mem_erase hs)]

/-- `∑_rs λ_rs θ̂_r θ̂_s = λ_in ∑_r θ̂_r² + 2 λ_out ∑_{r<s} θ̂_r θ̂_s` for the rates of Eq. (4). -/
theorem sum_sum_ppRates_mul_thetaHat (lin lout : ℝ) (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    ∑ r, ∑ s, ppRates lin lout r s * thetaHat θ b r * thetaHat θ b s =
      lin * thetaHatSq θ b + 2 * (lout * thetaHatCross θ b) := by
  rw [Fin.sum_pairs_split_lt, thetaHatSq, thetaHatCross, add_comm, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp [ppRates, sq, mul_assoc]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h := (Finset.mem_filter.mp hs).2
    simp [ppRates, h.ne, h.ne']
    ring

/-- `∑_{i<j} (1 - δ_{b_i b_j}) θ_i θ_j = ∑_{r<s} θ̂_r θ̂_s`. -/
theorem thetaHatCross_eq_sum_sum (θ : Fin N → ℝ) (b : Fin N → Fin B) :
    thetaHatCross θ b = ∑ i, ∑ j with i < j, (if b i = b j then 0 else θ i * θ j) := by
  have h1 := sum_sum_ppRates_mul_thetaHat 0 1 θ b
  rw [← sum_sum_theta_mul_eq_sum_sum_thetaHat] at h1
  rw [Fin.sum_pairs_split_lt] at h1
  simp only [ppRates, zero_mul, zero_add, one_mul] at h1
  have h2 : ∀ i j, θ i * θ j * (if b i = b j then (0 : ℝ) else 1) +
      θ j * θ i * (if b j = b i then 0 else 1) = 2 * (if b i = b j then 0 else θ i * θ j) := by
    intro i j
    by_cases h : b i = b j
    · simp [h]
    · simp [h, Ne.symm h]; ring
  simp only [h2, ite_true, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.mul_sum] at h1
  linarith

/-! ### The means of the degrees -/

/-- The mean degree of node `i` under Eq. (1) with symmetric rates: `∑_j θ_i θ_j λ_{b_i b_j}`. -/
theorem dcsbmMean_degree (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (hsymm : ∀ r s, lam r s = lam s r) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B)
    (i : Fin N) :
    dcsbmMean (fun A => (degree A i : ℝ)) lam θ b = ∑ j, θ i * θ j * lam (b i) (b j) := by
  rw [dcsbmMean_linear _ (fun a _ => if a = i then 1 else 0) _ lam hlam hsymm θ hθ b]
  · simp
  · intro A _
    simp [degree]

/-- The mean of the sum of the degrees of group `r` under Eq. (1) with symmetric rates:
`θ̂_r ∑_j θ_j λ_{r b_j}`. -/
theorem dcsbmMean_blockDegree (lam : Fin B → Fin B → ℝ) (hlam : ∀ r s, 0 ≤ lam r s)
    (hsymm : ∀ r s, lam r s = lam s r) (θ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) (b : Fin N → Fin B)
    (r : Fin B) :
    dcsbmMean (fun A => (blockDegree A b r : ℝ)) lam θ b =
      thetaHat θ b r * ∑ j, θ j * lam r (b j) := by
  rw [dcsbmMean_linear _ (fun a _ => if b a = r then 1 else 0) _ lam hlam hsymm θ hθ b]
  · rw [thetaHat, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h]; ring
    · simp
  · intro A _
    unfold blockDegree degree
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp

end Zhang2020
