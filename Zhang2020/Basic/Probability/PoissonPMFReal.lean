module

public import NetworkScience.ForMathlib.Probability.Poisson
public import NetSciSbm.ForMathlib.Topology.HasSumPi

/-! # Products of Poisson mass functions

The Poisson mass function `e^{-r} r^n / n!` as a real function, and the products of Poisson laws
over a finite type as families summed over the functions `g : ι → ℕ`: they sum to `1`, and the
coordinate `g q` has mean `m q`. One Poisson law sums to `1` by `hasSum_one_poissonMeasure`, and
has mean `r` by `hasSum_mul_natCast_poissonMeasure`. -/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-- The Poisson mass function `e^{-r} r^n / n!`, as a real function of a real parameter `r`; for
`r ≥ 0` it is the mass of `n` under `poissonMeasure r`. -/
noncomputable def poissonPMFReal (r : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-r) * r ^ n / n.factorial

/-- The Poisson mass function is nonnegative for `r ≥ 0`. -/
theorem poissonPMFReal_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 0 ≤ poissonPMFReal r n := by
  unfold poissonPMFReal; positivity

/-- A product of Poisson laws is a probability distribution. -/
theorem hasSum_prod_poissonPMFReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (hm : ∀ i, 0 ≤ m i) :
    HasSum (fun g : ι → ℕ => ∏ i, poissonPMFReal (m i) (g i)) 1 := by
  simpa using hasSum_pi_prod_of_nonneg (fun i => poissonPMFReal (m i)) (fun _ => 1)
    (fun i n => poissonPMFReal_nonneg (hm i) n) (fun i => hasSum_one_poissonMeasure ⟨m i, hm i⟩)

/-- The mean of a coordinate under a product of Poisson laws is its parameter. -/
theorem hasSum_mul_prod_poissonPMFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (hm : ∀ i, 0 ≤ m i) (q : ι) :
    HasSum (fun g : ι → ℕ => (g q : ℝ) * ∏ i, poissonPMFReal (m i) (g i)) (m q) := by
  have H := hasSum_pi_prod_of_nonneg (X := fun _ => ℕ)
    (fun i n => if i = q then (n : ℝ) * poissonPMFReal (m i) n else poissonPMFReal (m i) n)
    (fun i => if i = q then m i else 1)
    (fun i n => by
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (poissonPMFReal_nonneg (hm i) n)
      · exact poissonPMFReal_nonneg (hm i) n)
    (fun i => by
      split_ifs
      · have h : HasSum (fun n : ℕ => poissonPMFReal (m i) n * n) (m i) :=
          hasSum_mul_natCast_poissonMeasure ⟨m i, hm i⟩
        simpa only [mul_comm] using h
      · exact hasSum_one_poissonMeasure ⟨m i, hm i⟩)
  convert H using 1
  · funext g
    rw [← Finset.mul_prod_erase univ (fun i => poissonPMFReal (m i) (g i)) (mem_univ q),
      ← Finset.mul_prod_erase univ
        (fun i => if i = q then (g i : ℝ) * poissonPMFReal (m i) (g i)
          else poissonPMFReal (m i) (g i))
        (mem_univ q)]
    rw [ite_eq_left rfl, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  · simp [Finset.prod_ite_eq']

end ProbabilityTheory
