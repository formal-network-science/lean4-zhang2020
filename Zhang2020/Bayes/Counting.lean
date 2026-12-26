module

public import Zhang2020.Bayes.Microcanonical
public import Zhang2020.Basic.Combinatorics.Multinomial
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Multinomial

/-! # Counting the block matrices of the non-uniform model

The normalizations of Appendix A: the diagonals `{e_rr}` with `e_in` edges inside the groups are
`C(B + e_in - 1, e_in)` (stars and bars), the uniform multinomial of the `e_out` edges over the
`C(B, 2)` pairs of groups sums to `1` (the multinomial theorem), and a block matrix is its diagonal
and its upper triangle, chosen independently. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {B : ℕ}

/-- The even diagonals with `∑_r e_rr / 2 = e_in` are the doubles of the tuples summing to `e_in`. -/
theorem diagonals_eq_map (B n : ℕ) :
    (Fintype.piFinset fun _ : Fin B => range (2 * n + 1)).filter
        (fun d => (∀ r, Even (d r)) ∧ ∑ r, d r / 2 = n) =
      (piAntidiag (univ : Finset (Fin B)) n).map ⟨(2 • ·), nsmul_right_injective two_ne_zero⟩ := by
  rw [map_nsmul_piAntidiag_univ n two_ne_zero]
  ext d
  simp only [mem_filter, Fintype.mem_piFinset, mem_range, mem_piAntidiag, mem_univ,
    implies_true, and_true]
  constructor
  · rintro ⟨-, he, hs⟩
    refine ⟨?_, fun r => even_iff_two_dvd.1 (he r)⟩
    rw [Finset.sum_eq_two_mul_sum_div_two_of_even he, hs]
  · rintro ⟨hs, hd⟩
    have hs' : ∑ r, d r = 2 * n := hs
    have he : ∀ r, Even (d r) := fun r => even_iff_two_dvd.2 (hd r)
    refine ⟨fun r => ?_, he, ?_⟩
    · have := single_le_sum (f := d) (fun r _ => Nat.zero_le _) (mem_univ r)
      omega
    · have := Finset.sum_eq_two_mul_sum_div_two_of_even he
      omega

/-- The diagonals with `e_in` edges inside the groups are `C(B + e_in - 1, e_in)`. -/
theorem card_diagonals (B n : ℕ) :
    #((Fintype.piFinset fun _ : Fin B => range (2 * n + 1)).filter
        (fun d => (∀ r, Even (d r)) ∧ ∑ r, d r / 2 = n)) = (B + n - 1).choose n := by
  rw [diagonals_eq_map, card_map, Finset.card_piAntidiag_nat, card_univ, Fintype.card_fin]

/-- The pairs `r < s` of groups. -/
abbrev GroupPairs (B : ℕ) : Type :=
  {p : Fin B × Fin B // p.1 < p.2}

/-- The symmetric matrix with diagonal `2 h` and upper triangle `x`. -/
def assembleBlockMatrix (h : Fin B → ℕ) (x : GroupPairs B → ℕ) (r s : Fin B) : ℕ :=
  if hrs : r = s then 2 * h r
  else if hlt : r < s then x ⟨(r, s), hlt⟩
  else x ⟨(s, r), lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hrs)⟩

/-- **A block matrix is its diagonal and its upper triangle**: the sum over the block matrices of a
function of the upper triangle is `C(B + e_in - 1, e_in)` times its sum over the tuples of the
`C(B, 2)` pairs that sum to `e_out`. -/
theorem sum_blockMatrices_eq (B ein eout : ℕ) (g : (GroupPairs B → ℕ) → ℝ) :
    ∑ e ∈ blockMatrices B ein eout, g (fun p => e p.1.1 p.1.2) =
      (B + ein - 1).choose ein * ∑ x ∈ piAntidiag (univ : Finset (GroupPairs B)) eout, g x := by
  rw [show (B + ein - 1).choose ein = #(piAntidiag (univ : Finset (Fin B)) ein) by
      rw [Finset.card_piAntidiag_nat, card_univ, Fintype.card_fin],
    ← nsmul_eq_mul, ← sum_const, ← sum_product']
  refine sum_nbij' (fun e => ((fun r => e r r / 2), fun p => e p.1.1 p.1.2))
    (fun hx => assembleBlockMatrix hx.1 hx.2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    obtain ⟨-, hsym, heven, hin, hout⟩ := mem_filter.1 he
    simp only [mem_product, mem_piAntidiag, mem_univ, implies_true, and_true]
    refine ⟨hin, ?_⟩
    rw [← hout, Fintype.sum_lt_eq_sum_subtype (fun r s => e r s)]
  · rintro ⟨h, x⟩ hx
    simp only [mem_product, mem_piAntidiag, mem_univ, implies_true, and_true] at hx
    obtain ⟨hh, hx⟩ := hx
    have hh' : ∑ r, h r = ein := hh
    have hx' : ∑ p, x p = eout := hx
    simp only [blockMatrices, mem_filter, Fintype.mem_piFinset, mem_range]
    have hdiag : ∀ r,
        assembleBlockMatrix h x r r = 2 * h r := fun r => by simp [assembleBlockMatrix]
    have hup : ∀ p : GroupPairs B, assembleBlockMatrix h x p.1.1 p.1.2 = x p := fun p => by
      simp [assembleBlockMatrix, p.2.ne, p.2]
    refine ⟨fun r s => ?_, fun r s => ?_, fun r => ?_, ?_, ?_⟩
    · unfold assembleBlockMatrix
      split_ifs with h1 h2
      · have := single_le_sum (f := h) (fun r _ => Nat.zero_le _) (mem_univ r)
        omega
      · have := single_le_sum (f := x) (fun r _ => Nat.zero_le _) (mem_univ ⟨(r, s), h2⟩)
        omega
      · have := single_le_sum (f := x) (fun r _ => Nat.zero_le _)
          (mem_univ ⟨(s, r), lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)⟩)
        omega
    · unfold assembleBlockMatrix
      rcases lt_trichotomy r s with hrs | rfl | hrs
      · simp [hrs.ne, hrs.ne', hrs, hrs.not_gt]
      · rfl
      · simp [hrs.ne, hrs.ne', hrs, hrs.not_gt]
    · rw [hdiag]
      exact even_two_mul _
    · simp_rw [hdiag, Nat.mul_div_cancel_left _ two_pos]
      exact hh
    · rw [Fintype.sum_lt_eq_sum_subtype (fun r s => assembleBlockMatrix h x r s)]
      simp_rw [hup]
      exact hx
  · intro e he
    obtain ⟨-, hsym, heven, -, -⟩ := mem_filter.1 he
    funext r s
    unfold assembleBlockMatrix
    split_ifs with h1 h2
    · subst h1
      exact Nat.two_mul_div_two_of_even (heven r)
    · rfl
    · exact hsym s r
  · rintro ⟨h, x⟩ -
    ext1
    · funext r
      simp [assembleBlockMatrix]
    · funext p
      simp [assembleBlockMatrix, p.2.ne, p.2]

/-- **The off-diagonal prior and the diagonal prior of Appendix A are normalized together**:
`∑_e e_out! / (C(B,2)^{e_out} ∏_{r<s} e_rs!) ⋅ C(B + e_in - 1, e_in)^{-1} = 1` over the block
matrices with `e_in` edges inside and `e_out` edges between groups, for `B ≥ 1` and with
`e_out = 0` when `B = 1`. -/
theorem sum_blockMatrices_prior (hB : 1 ≤ B) (ein eout : ℕ) (hout : B = 1 → eout = 0) :
    ∑ e ∈ blockMatrices B ein eout,
      (eout.factorial : ℝ) / ((B.choose 2 : ℝ) ^ eout *
        ∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) *
        (1 / ((B + ein - 1).choose ein : ℝ)) = 1 := by
  have hch : ((B + ein - 1).choose ein : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hc : (Fintype.card (GroupPairs B) : ℝ) ^ eout ≠ 0 := by
    rw [Fintype.card_subtype_fst_lt_snd, Fintype.card_fin]
    rcases (show B = 1 ∨ 2 ≤ B by omega) with h | h
    · rw [hout h, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos h).ne')
  set g : (GroupPairs B → ℕ) → ℝ := fun x => (eout.factorial : ℝ) /
    ((Fintype.card (GroupPairs B) : ℝ) ^ eout * ∏ p, ((x p).factorial : ℝ)) with hg
  have hterm : ∀ e ∈ blockMatrices B ein eout,
      (eout.factorial : ℝ) / ((B.choose 2 : ℝ) ^ eout *
        ∏ r, ∏ s with r < s, ((e r s).factorial : ℝ)) * (1 / ((B + ein - 1).choose ein : ℝ)) =
      g (fun p => e p.1.1 p.1.2) * (1 / ((B + ein - 1).choose ein : ℝ)) := by
    intro e _
    rw [hg, Fintype.prod_lt_eq_prod_subtype (fun r s => ((e r s).factorial : ℝ)),
        Fintype.card_subtype_fst_lt_snd, Fintype.card_fin]
  rw [sum_congr rfl hterm, ← sum_mul, sum_blockMatrices_eq B ein eout g, hg,
    Fintype.sum_piAntidiag_factorial_div_eq_one eout hc, mul_one, mul_one_div_cancel hch]

end Zhang2020
