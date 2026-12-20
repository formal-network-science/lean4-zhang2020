module

public import Zhang2020.Model
public import Zhang2020.Basic.MeasureTheory.Integral.DirichletFintype
public import Zhang2020.Basic.MeasureTheory.PiCurry
public import Zhang2020.Basic.Combinatorics.Multinomial
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The moments of the prior on `θ`

The prior `P(θ | b)` of Eq. (24) is the product over the groups of the uniform laws on the simplices
`{θ ≥ 0, ∑_{i ∈ r} θ_i = 1}`. Its free coordinates split by group, `(FreeNode b → ℝ) ≃ ∏_r (G_r → ℝ)`
with `G_r` the free nodes of group `r`, and Lebesgue measure splits with them; the integral of
`∏_i θ_i^{k_i}` is then a product of Dirichlet integrals, one for each group, with the last node of
the group as base point:

`∫ ∏_i θ_i^{k_i} dP(θ | b) = ∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`, `e_r = ∑_{i ∈ r} k_i`.

For `k = 0` this is the total mass `1`. -/

@[expose] public section

open Finset MeasureTheory

namespace Zhang2020

variable {N B : ℕ}

/-! ### The last node of a group -/

/-- A group has at most one last node. -/
theorem isLastInGroup_unique {b : Fin N → Fin B} {i j : Fin N} (hi : IsLastInGroup b i)
    (hj : IsLastInGroup b j) (h : b i = b j) : i = j :=
  le_antisymm (hj i h) (hi j h.symm)

/-- A nonempty group has a last node. -/
theorem exists_isLastInGroup {b : Fin N → Fin B} {r : Fin B} (hr : 0 < groupSize b r) :
    ∃ i, b i = r ∧ IsLastInGroup b i := by
  have hne : ({i | b i = r} : Finset (Fin N)).Nonempty := card_pos.1 hr
  have hmem := (mem_filter.1 (max'_mem _ hne)).2
  exact ⟨_, hmem, fun j hj => le_max' _ j (mem_filter.2 ⟨mem_univ _, hj.trans hmem⟩)⟩

/-- The last nodes of group `r`: none if it is empty, one otherwise. -/
theorem card_isLastInGroup_le_one (b : Fin N → Fin B) (r : Fin B) :
    #{i | b i = r ∧ IsLastInGroup b i} ≤ 1 :=
  card_le_one.2 fun _ hi _ hj => isLastInGroup_unique (mem_filter.1 hi).2.2 (mem_filter.1 hj).2.2
    ((mem_filter.1 hi).2.1.trans (mem_filter.1 hj).2.1.symm)

/-- A nonempty group has exactly one last node. -/
theorem card_isLastInGroup_eq_one {b : Fin N → Fin B} {r : Fin B} (hr : 0 < groupSize b r) :
    #{i | b i = r ∧ IsLastInGroup b i} = 1 := by
  obtain ⟨i, hi, hl⟩ := exists_isLastInGroup hr
  exact le_antisymm (card_isLastInGroup_le_one b r)
      (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi, hl⟩⟩)

/-! ### The free nodes of a group -/

/-- `G_r`, the free nodes of group `r`: all its nodes but the last. -/
abbrev GroupFreeNode (b : Fin N → Fin B) (r : Fin B) : Type :=
  {x : FreeNode b // b x.1 = r}

/-- A product over the free nodes of group `r`. -/
theorem prod_groupFreeNode {M : Type*} [CommMonoid M] (b : Fin N → Fin B) (r : Fin B)
    (f : Fin N → M) :
    ∏ j : GroupFreeNode b r, f j.1.1 = ∏ i with b i = r ∧ ¬IsLastInGroup b i, f i := by
  refine prod_bij (fun j _ => j.1.1) (fun j _ => mem_filter.2 ⟨mem_univ _, j.2, j.1.2⟩)
    (fun j _ j' _ h => Subtype.ext (Subtype.ext h)) (fun i hi => ?_) (fun _ _ => rfl)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
  exact ⟨⟨⟨i, h2⟩, h1⟩, mem_univ _, rfl⟩

/-- A sum over the free nodes of group `r`. -/
theorem sum_groupFreeNode {M : Type*} [AddCommMonoid M] (b : Fin N → Fin B) (r : Fin B)
    (f : Fin N → M) :
    ∑ j : GroupFreeNode b r, f j.1.1 = ∑ i with b i = r ∧ ¬IsLastInGroup b i, f i := by
  refine sum_bij (fun j _ => j.1.1) (fun j _ => mem_filter.2 ⟨mem_univ _, j.2, j.1.2⟩)
    (fun j _ j' _ h => Subtype.ext (Subtype.ext h)) (fun i hi => ?_) (fun _ _ => rfl)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
  exact ⟨⟨⟨i, h2⟩, h1⟩, mem_univ _, rfl⟩

/-- A sum of free coordinates over group `r`. -/
theorem sum_groupFreeNode_coord (b : Fin N → Fin B) (r : Fin B) (x : FreeNode b → ℝ) :
    ∑ j : GroupFreeNode b r, x j.1 = ∑ j : FreeNode b with b j.1 = r, x j :=
  (sum_subtype _ (fun j => by simp) x).symm

/-- `|G_r| = n_r - 1`. -/
theorem card_groupFreeNode (b : Fin N → Fin B) (r : Fin B) :
    Fintype.card (GroupFreeNode b r) = groupSize b r - 1 := by
  have h1 : Fintype.card (GroupFreeNode b r) = #{i | b i = r ∧ ¬IsLastInGroup b i} := by
    rw [Fintype.card_eq_sum_ones, card_eq_sum_ones]
    exact sum_groupFreeNode b r (fun _ => 1)
  have h2 : groupSize b r = #{i | b i = r ∧ IsLastInGroup b i} +
      #{i | b i = r ∧ ¬IsLastInGroup b i} := by
    rw [groupSize, ← card_filter_add_card_filter_not (IsLastInGroup b), filter_filter,
      filter_filter]
  rcases Nat.eq_zero_or_pos (groupSize b r) with h0 | hpos
  · omega
  · have := card_isLastInGroup_eq_one hpos
    omega

/-! ### Splitting the free coordinates by group -/

/-- The free coordinates, grouped: `(FreeNode b → ℝ) ≃ᵐ ∀ r, (G_r → ℝ)`. -/
noncomputable def splitByGroup (b : Fin N → Fin B) :
    (FreeNode b → ℝ) ≃ᵐ ((r : Fin B) → GroupFreeNode b r → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
      (Equiv.sigmaFiberEquiv fun x : FreeNode b => b x.1)).symm.trans
    (MeasurableEquiv.piCurry fun (r : Fin B) (_ : GroupFreeNode b r) => ℝ)

theorem splitByGroup_apply (b : Fin N → Fin B) (x : FreeNode b → ℝ) (r : Fin B)
    (j : GroupFreeNode b r) : splitByGroup b x r j = x j.1 := by
  simp [splitByGroup, Sigma.curry, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft_symm_apply]

/-- Splitting the free coordinates by group preserves Lebesgue measure. -/
theorem measurePreserving_splitByGroup (b : Fin N → Fin B) :
    MeasurePreserving (splitByGroup b) volume volume :=
  MeasureTheory.volume_measurePreserving_piCurry.comp
    (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _))

/-- The product of the simplices is the product over the groups of their unit simplices. -/
theorem freeSimplex_eq_preimage (b : Fin N → Fin B) :
    freeSimplex b = splitByGroup b ⁻¹' Set.univ.pi fun r => lowerSimplex (GroupFreeNode b r) 1 := by
  ext x
  simp only [freeSimplex, lowerSimplex, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq,
    splitByGroup_apply, sum_groupFreeNode_coord]
  constructor
  · rintro ⟨h0, h1⟩ r
    exact ⟨fun j => h0 _, h1 r⟩
  · intro h
    exact ⟨fun j => (h (b j.1)).1 ⟨j, rfl⟩, fun r => (h r).2⟩

/-- `completeTheta` is measurable. -/
theorem measurable_completeTheta (b : Fin N → Fin B) : Measurable (completeTheta b) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : IsLastInGroup b i
  · simp only [completeTheta, dite_eq_left h]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)
  · simp only [completeTheta, dite_eq_right h]
    exact measurable_pi_apply _

/-- The product of the simplices is measurable. -/
theorem measurableSet_freeSimplex (b : Fin N → Fin B) : MeasurableSet (freeSimplex b) := by
  rw [freeSimplex_eq_preimage]
  exact (splitByGroup b).measurable (MeasurableSet.univ_pi fun r => measurableSet_lowerSimplex _ _)

/-- `k_ℓ` for the last node `ℓ` of group `r`, and `0` for an empty group. -/
noncomputable def lastExp (b : Fin N → Fin B) (k : Fin N → ℕ) (r : Fin B) : ℕ :=
  ∑ i with b i = r ∧ IsLastInGroup b i, k i

/-- In the free coordinates, `∏_i θ_i^{k_i}` is the product over the groups of
`∏_{j ∈ G_r} x_j^{k_j} (1 - ∑_{j ∈ G_r} x_j)^{k_ℓ}`. -/
theorem prod_completeTheta_pow (b : Fin N → Fin B) (k : Fin N → ℕ) (x : FreeNode b → ℝ) :
    ∏ i, completeTheta b x i ^ k i = ∏ r,
        (∏ j : GroupFreeNode b r, splitByGroup b x r j ^ k j.1.1) *
      (1 - ∑ j : GroupFreeNode b r, splitByGroup b x r j) ^ lastExp b k r := by
  rw [← prod_fiberwise univ b]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_filter_mul_prod_filter_not _ (IsLastInGroup b), filter_filter, filter_filter,
    mul_comm]
  simp only [splitByGroup_apply]
  congr 1
  · rw [← prod_groupFreeNode b r (fun i => completeTheta b x i ^ k i)]
    refine prod_congr rfl fun j _ => ?_
    simp [completeTheta, dite_eq_right j.1.2]
  · rw [lastExp, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
    rw [completeTheta, dite_eq_left h2, h1, sum_groupFreeNode_coord]

/-- **The integral over the free coordinates splits by group.** -/
theorem setIntegral_freeSimplex (b : Fin N → Fin B) (k : Fin N → ℕ) :
    ∫ x in freeSimplex b, ∏ i, completeTheta b x i ^ k i =
      ∏ r, ∫ y in lowerSimplex (GroupFreeNode b r) 1,
        (∏ j, y j ^ k j.1.1) * (1 - ∑ j, y j) ^ lastExp b k r := by
  simp_rw [prod_completeTheta_pow b k]
  rw [freeSimplex_eq_preimage, (measurePreserving_splitByGroup b).setIntegral_preimage_emb
    (splitByGroup b).measurableEmbedding (fun z => ∏ r, (∏ j : GroupFreeNode b r, z r j ^ k j.1.1) *
      (1 - ∑ j : GroupFreeNode b r, z r j) ^ lastExp b k r),
    show (volume : Measure ((r : Fin B) → GroupFreeNode b r → ℝ)) = Measure.pi fun _ => volume
      from volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun r (z : GroupFreeNode b r → ℝ) =>
    (∏ j, z j ^ k j.1.1) * (1 - ∑ j, z j) ^ lastExp b k r)

/-- The integral over group `r`: `∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`. -/
theorem integral_groupSimplex (b : Fin N → Fin B) (k : Fin N → ℕ) (r : Fin B) :
    ∫ y in lowerSimplex (GroupFreeNode b r) 1,
        (∏ j, y j ^ k j.1.1) * (1 - ∑ j, y j) ^ lastExp b k r =
      (∏ i with b i = r, ((k i).factorial : ℝ)) /
        ((∑ i with b i = r, k i) + groupSize b r - 1).factorial := by
  rw [MeasureTheory.integral_lowerSimplex_pow_of_fintype, card_groupFreeNode, lastExp,
    ← Finset.prod_factorial_of_card_le_one (card_isLastInGroup_le_one b r),
    prod_groupFreeNode b r (fun i => ((k i).factorial : ℝ)), sum_groupFreeNode b r k]
  have hfilter : ∀ p : Fin N → Prop, [DecidablePred p] →
      ({i | b i = r ∧ p i} : Finset (Fin N)) = ({i | b i = r} : Finset (Fin N)).filter p := by
    intro p _
    rw [filter_filter]
  rw [hfilter (fun i => ¬IsLastInGroup b i), hfilter (IsLastInGroup b), mul_comm,
    prod_filter_mul_prod_filter_not, add_comm (∑ i ∈ _ with ¬_, k i),
    sum_filter_add_sum_filter_not]
  congr 3
  rcases Nat.eq_zero_or_pos (groupSize b r) with h0 | hpos
  · have : ({i | b i = r} : Finset (Fin N)) = ∅ := card_eq_zero.1 h0
    simp [this, h0]
  · omega

/-- **The moments of the prior on `θ`**: `∫ ∏_i θ_i^{k_i} dP(θ | b) =
∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`, `e_r = ∑_{i ∈ r} k_i`. -/
theorem integral_prod_pow_thetaPrior (b : Fin N → Fin B) (k : Fin N → ℕ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(thetaPrior b) =
      ∏ r, ((groupSize b r - 1).factorial : ℝ) * (∏ i with b i = r, ((k i).factorial : ℝ)) /
        ((∑ i with b i = r, k i) + groupSize b r - 1).factorial := by
  unfold thetaPrior
  rw [integral_smul_measure, integral_map (measurable_completeTheta b).aemeasurable
    (by fun_prop : Continuous fun θ : Fin N → ℝ => ∏ i, θ i ^ k i).aestronglyMeasurable,
    setIntegral_freeSimplex, ENNReal.toReal_prod, smul_eq_mul, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [integral_groupSimplex, ENNReal.toReal_natCast, mul_div_assoc]

/-- `∏_r (n_r - 1)! ∏_{i ∈ r} k_i! / (e_r + n_r - 1)!`, the moment of the prior on `θ` of
`∏_i θ_i^{k_i}`, is `∏_r (n_r-1)!/(e_r+n_r-1)! ⋅ ∏_i k_i!`. -/
theorem prod_moment_degree_eq (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) :
    ∏ r, ((groupSize b r - 1).factorial : ℝ) * (∏ i with b i = r, ((degree A i).factorial : ℝ)) /
        ((∑ i with b i = r, degree A i) + groupSize b r - 1).factorial =
      (∏ r, ((groupSize b r - 1).factorial : ℝ) /
        (blockDegree A b r + groupSize b r - 1).factorial) * ∏ i, ((degree A i).factorial : ℝ) := by
  rw [← prod_fiberwise univ b (fun i => ((degree A i).factorial : ℝ)), ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [blockDegree]
  ring

/-- The product of the simplices has volume at most `1`. -/
theorem volume_freeSimplex_le_one (b : Fin N → Fin B) : volume (freeSimplex b) ≤ 1 := by
  calc volume (freeSimplex b)
      ≤ volume (Set.univ.pi fun _ : FreeNode b => Set.Icc (0 : ℝ) 1) := by
        refine measure_mono fun x hx => Set.mem_univ_pi.2 fun j => ⟨hx.1 j, ?_⟩
        calc x j ≤ ∑ j' : FreeNode b with b j'.1 = b j.1, x j' :=
              single_le_sum (fun j' _ => hx.1 j') (mem_filter.2 ⟨mem_univ _, rfl⟩)
          _ ≤ 1 := hx.2 (b j.1)
    _ = 1 := by
        rw [volume_pi_pi]
        simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, prod_const_one]

/-- The prior on `θ` is a finite measure. -/
theorem isFiniteMeasure_thetaPrior (b : Fin N → Fin B) : IsFiniteMeasure (thetaPrior b) := by
  refine ⟨?_⟩
  rw [thetaPrior, smul_apply, Measure.map_apply (measurable_completeTheta b)
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.prod_lt_top fun r _ => ENNReal.natCast_lt_top _)
    ((volume_freeSimplex_le_one b).trans_lt ENNReal.one_lt_top)

/-- The prior on `θ` has total mass `1`. -/
theorem thetaPrior_univ (b : Fin N → Fin B) : thetaPrior b Set.univ = 1 := by
  have := isFiniteMeasure_thetaPrior b
  have h := integral_prod_pow_thetaPrior b 0
  simp only [Pi.zero_apply, pow_zero, prod_const_one, integral_const, smul_eq_mul, mul_one,
    Nat.factorial_zero, Nat.cast_one, sum_const_zero, zero_add] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, h,
    prod_eq_one fun r _ => div_self (by positivity), ENNReal.ofReal_one]

/-- On the support of the prior, `θ ≥ 0` and `θ̂_r = 1` in every nonempty group. -/
theorem ae_thetaPrior (b : Fin N → Fin B) :
    ∀ᵐ θ ∂(thetaPrior b), (∀ i, 0 ≤ θ i) ∧ ∀ r, 0 < groupSize b r → thetaHat θ b r = 1 := by
  have hmeas : MeasurableSet {θ : Fin N → ℝ |
      (∀ i, 0 ≤ θ i) ∧ ∀ r, 0 < groupSize b r → thetaHat θ b r = 1} := by
    have hset : {θ : Fin N → ℝ | (∀ i, 0 ≤ θ i) ∧ ∀ r, 0 < groupSize b r → thetaHat θ b r = 1} =
        (⋂ i, {θ | 0 ≤ θ i}) ∩ ⋂ r, {θ | 0 < groupSize b r → thetaHat θ b r = 1} := by
      ext θ
      simp
    rw [hset]
    refine (MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (MeasurableSet.iInter fun r => ?_)
    by_cases h : 0 < groupSize b r
    · simp only [h, true_implies]
      exact measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
        measurable_const
    · simp [h]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_completeTheta b).aemeasurable hmeas]
  filter_upwards [ae_restrict_mem (measurableSet_freeSimplex b)] with x hx
  refine ⟨fun i => ?_, fun r hr => ?_⟩
  · by_cases h : IsLastInGroup b i
    · rw [completeTheta, dite_eq_left h]
      exact sub_nonneg.2 (hx.2 (b i))
    · rw [completeTheta, dite_eq_right h]
      exact hx.1 _
  · obtain ⟨ℓ, hℓ, hl⟩ := exists_isLastInGroup hr
    have hL : ({i | b i = r ∧ IsLastInGroup b i} : Finset (Fin N)) = {ℓ} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hℓ, hl⟩, fun i hi => ?_⟩
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
      exact isLastInGroup_unique h2 hl (h1.trans hℓ.symm)
    rw [thetaHat, ← sum_filter_add_sum_filter_not _ (IsLastInGroup b), filter_filter,
      filter_filter, hL, sum_singleton, completeTheta, dite_eq_left hl, hℓ,
      ← sum_groupFreeNode b r (completeTheta b x), ← sum_groupFreeNode_coord]
    have : ∀ j : GroupFreeNode b r, completeTheta b x j.1.1 = x j.1 := fun j => by
      rw [completeTheta, dite_eq_right j.1.2]
    simp only [this]
    ring

end Zhang2020
