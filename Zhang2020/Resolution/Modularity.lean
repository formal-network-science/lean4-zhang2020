module

public import Zhang2020.Modularity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Section IV A: the resolution limit of modularity

The construction of Ref. [19] (Fortunato and Barthélemy): `B` equal groups with `(E - B)/B` edges
inside each, joined in a ring by one edge between consecutive groups, so that `e_r = 2E/B`,
`e_in = E - B` and `e_out = B`. Its modularity (Eq. (48)), the number of groups that maximizes it
(Eq. (49)), and the number above which merging groups raises it.

The paper prints `Q = 1 - B/(2E) - γ/B` and `B* = √(2γE)`. The construction has
`Q = 1 - B/E - γ/B`, as in Ref. [19], whose maximum is at `B* = √(γE)`; and `√(2γE)` is the number of
groups above which merging consecutive groups in pairs raises the modularity, which is the claim
that the paper draws from `B*`. -/

@[expose] public section

namespace Zhang2020

open Finset

variable {N B : ℕ}

-- Sums of the adjacency matrix over the groups

/-- Sums over the pairs of nodes in the same group of a coarsened partition `g ∘ b` are sums over
the pairs of groups of `b` that `g` merges. -/
private theorem sum_sum_coarsen {M : Type*} [AddCommMonoid M] {K : ℕ} (b : Fin N → Fin B)
    (g : Fin B → Fin K)
    (X : Fin N → Fin N → M) :
    ∑ i, ∑ j, (if g (b i) = g (b j) then X i j else 0) =
      ∑ r, ∑ s, ∑ i, ∑ j, (if g r = g s ∧ b i = r ∧ b j = s then X i j else 0) := by
  have hpt : ∀ i j, (if g (b i) = g (b j) then X i j else 0) =
      ∑ r, ∑ s, (if g r = g s ∧ b i = r ∧ b j = s then X i j else 0) := by
    intro i j
    rw [Finset.sum_eq_single (b i), Finset.sum_eq_single (b j)]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · simp
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hr]
    · simp
  simp_rw [hpt]
  set F : Fin N → Fin N → Fin B → Fin B → M := fun i j r s =>
    if g r = g s ∧ b i = r ∧ b j = s then X i j else 0 with hF
  calc ∑ i, ∑ j, ∑ r, ∑ s, F i j r s = ∑ i, ∑ r, ∑ j, ∑ s, F i j r s :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, F i j r s := Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ s, ∑ j, F i j r s :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ i, ∑ j, F i j r s := Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- The modularity of a coarsened partition `g ∘ b` from the block statistics of `b`:
`Q = (1/2E) ∑_{rs} δ_{g r, g s} (e_rs - γ e_r e_s / 2E)`. -/
private theorem modularity_coarsen {K : ℕ} (γ : ℝ) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B)
    (g : Fin B → Fin K) :
    modularity γ A (fun i => g (b i)) = 1 / (2 * numEdges A) * ∑ r, ∑ s,
      if g r = g s then ((blockEdges A b r s : ℝ) -
        γ * blockDegree A b r * blockDegree A b s / (2 * numEdges A)) else 0 := by
  unfold modularity
  congr 1
  rw [sum_sum_coarsen]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hg : g r = g s
  · simp only [hg, true_and, ite_true]
    have hsplit : ∀ i j, (if b i = r ∧ b j = s then
        ((A i j : ℝ) - γ * degree A i * degree A j / (2 * numEdges A)) else 0) =
        (if b i = r ∧ b j = s then (A i j : ℝ) else 0) -
          γ / (2 * numEdges A) * ((if b i = r then (degree A i : ℝ) else 0) *
            (if b j = s then (degree A j : ℝ) else 0)) := by
      intro i j
      by_cases hi : b i = r <;> by_cases hj : b j = s <;> simp [hi, hj]
      ring
    have hdr : ∀ t, (blockDegree A b t : ℝ) = ∑ i, if b i = t then (degree A i : ℝ) else 0 := by
      intro t; simp [blockDegree, Finset.sum_filter]
    have hes : (blockEdges A b r s : ℝ) = ∑ i, ∑ j, if b i = r ∧ b j = s then (A i j : ℝ) else 0 := by
      simp [blockEdges]
    rw [hdr r, hdr s, hes]
    rw [show ∀ x y z : ℝ, x - γ * y * z / (2 * (numEdges A : ℝ)) =
      x - γ / (2 * numEdges A) * (y * z) from fun x y z => by ring]
    rw [Fintype.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hsplit i j
  · simp [hg]

/-- `(s + 1) mod B` for `s < B`. -/
private theorem succ_mod_eq {s B : ℕ} (h : s < B) :
    (s + 1) % B = if s + 1 = B then 0 else s + 1 := by
  split_ifs with h'
  · rw [h', Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- On a ring of `B ≥ 2` groups, no group follows itself. -/
private theorem ring_succ_ne_self (hB : 2 ≤ B) (r : Fin B) : ¬ (r.val + 1) % B = r.val := by
  have := r.isLt
  rw [succ_mod_eq r.isLt]; split_ifs <;> omega

/-- Each group of the ring has one successor. -/
private theorem ring_count_left (r : Fin B) :
    ∑ s : Fin B, (if (r.val + 1) % B = s.val then 1 else 0 : ℕ) = 1 := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  rw [Finset.sum_eq_single ⟨(r.val + 1) % B, Nat.mod_lt _ hB⟩]
  · simp
  · intro s _ hs; rw [ite_eq_right]; intro h; exact hs (Fin.ext h.symm)
  · simp

/-- Each group of the ring has one predecessor. -/
private theorem ring_count_right (r : Fin B) :
    ∑ s : Fin B, (if (s.val + 1) % B = r.val then 1 else 0 : ℕ) = 1 := by
  have hr := r.isLt
  have hpred : (if r.val = 0 then B - 1 else r.val - 1) < B := by split_ifs <;> omega
  rw [Finset.sum_eq_single ⟨if r.val = 0 then B - 1 else r.val - 1, hpred⟩]
  · rw [ite_eq_left]; rw [succ_mod_eq hpred]; split_ifs <;> omega
  · intro s _ hs
    rw [ite_eq_right]
    intro h
    apply hs
    have hs' := s.isLt
    rw [succ_mod_eq hs'] at h
    ext
    simp only
    split_ifs at h ⊢ <;> omega
  · simp

/-- The block edge counts of the construction, on and off the diagonal. -/
private theorem ring_blockEdges (hB : 2 ≤ B) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (m : ℕ)
    (hring : IsRing A b m) (r s : Fin B) :
    blockEdges A b r s = (if r = s then 2 * m else 0) +
      ((if (r.val + 1) % B = s.val then 1 else 0) + (if (s.val + 1) % B = r.val then 1 else 0)) := by
  by_cases h : r = s
  · subst h; simp [hring.1 r, ring_succ_ne_self hB r]
  · rw [hring.2 r s h, ite_eq_right h, zero_add]

/-- `e_r = 2m + 2` in the construction. -/
theorem blockDegree_of_isRing (hB : 2 ≤ B) (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (m : ℕ)
    (hring : IsRing A b m) (r : Fin B) : blockDegree A b r = 2 * m + 2 := by
  rw [← sum_blockEdges_eq_blockDegree]
  simp only [ring_blockEdges hB A b m hring r, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ring_count_left, ring_count_right]

/-- Two consecutive groups `2k, 2k + 1` of a ring of `B ≥ 3` groups are joined by one edge. -/
private theorem ring_pair (hB : 3 ≤ B) (r s : Fin B) (hrs : r ≠ s) (h : r.val / 2 = s.val / 2) :
    (if (r.val + 1) % B = s.val then 1 else 0) + (if (s.val + 1) % B = r.val then 1 else 0) = 1 := by
  have hr := r.isLt
  have hs := s.isLt
  have hne : r.val ≠ s.val := fun h' => hrs (Fin.ext h')
  rw [succ_mod_eq hr, succ_mod_eq hs]
  split_ifs <;> omega

/-- **The construction exists** (`zhang2020:ring`, Section IV A): for `B ≥ 2` groups of `n ≥ 1`
nodes and `m` edges inside each, there is a multigraph with that structure. -/
theorem ring_exists (B n m : ℕ) (hn : 1 ≤ n) :
    ∃ (A : Fin (n * B) → Fin (n * B) → ℕ) (b : Fin (n * B) → Fin B), IsMultigraph A ∧
      Function.Surjective b ∧ (∀ r, groupSize b r = n) ∧ IsRing A b m := by
  classical
  let e : Fin n × Fin B ≃ Fin (n * B) := finProdFinEquiv
  let b : Fin (n * B) → Fin B := fun i => (e.symm i).2
  let f : Fin B → Fin (n * B) := fun r => e (⟨0, hn⟩, r)
  let w : Fin B → Fin B → ℕ := fun r s => if r = s then 2 * m else
    (if (r.val + 1) % B = s.val then 1 else 0) + (if (s.val + 1) % B = r.val then 1 else 0)
  let A : Fin (n * B) → Fin (n * B) → ℕ := fun i j =>
    if i = f (b i) ∧ j = f (b j) then w (b i) (b j) else 0
  have hbf : ∀ r, b (f r) = r := fun r => by simp [b, f]
  have hw : ∀ r s, w r s = w s r := by
    intro r s
    by_cases h : r = s
    · subst h; rfl
    · simp only [w, ite_eq_right h, ite_eq_right (Ne.symm h)]; ring
  have hblock : ∀ r s, blockEdges A b r s = w r s := by
    intro r s
    unfold blockEdges
    rw [Finset.sum_eq_single (f r), Finset.sum_eq_single (f s)]
    · simp [A, hbf]
    · intro j _ hj
      by_cases hbj : b j = s
      · simp [A, hbf, hbj, hj]
      · simp [hbj]
    · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hbi : b i = r
      · simp [A, hbi, hi]
      · simp [hbi]
    · simp
  refine ⟨A, b, ⟨fun i j => ?_, fun i => ?_⟩, fun r => ⟨f r, hbf r⟩, fun r => ?_, ?_, ?_⟩
  · simp only [A]
    rw [hw (b i) (b j)]
    split_ifs <;> first | rfl | (exfalso; tauto)
  · simp only [A, and_self]
    split_ifs
    · simp [w]
    · exact ⟨0, rfl⟩
  · unfold groupSize
    rw [Finset.card_equiv e.symm (t := (Finset.univ : Finset (Fin n × Fin B)).filter
      (fun p => p.2 = r))]
    · rw [show (Finset.univ : Finset (Fin n × Fin B)).filter (fun p => p.2 = r) =
        Finset.univ ×ˢ {r} by ext ⟨a, c⟩; simp [eq_comm]]
      simp
    · intro i; simp [b]
  · intro r; rw [hblock]; simp [w]
  · intro r s h; rw [hblock]; simp [w, h]

/-- **The statistics of the construction** (`zhang2020:ring`, Section IV A): `E = B(m + 1)`,
`e_r = 2E/B`, `e_in = E - B` and `e_out = B`. -/
theorem ring_stats (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) (hB : 2 ≤ B)
    (m : ℕ) (hring : IsRing A b m) :
    numEdges A = B * (m + 1) ∧ (∀ r, B * blockDegree A b r = 2 * numEdges A) ∧
      edgesIn A b = numEdges A - B ∧ edgesOut A b = B := by
  have hdeg := blockDegree_of_isRing hB A b m hring
  have hsum : ∑ r, blockDegree A b r = 2 * numEdges A := by
    rw [← sum_degree_eq_two_mul_numEdges A hA]
    simp only [blockDegree, degree]
    exact Finset.sum_fiberwise Finset.univ b _
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hE : numEdges A = B * (m + 1) := by linarith
  have hin : edgesIn A b = B * m := by
    unfold edgesIn
    rw [← sum_blockEdges_self_eq_sum_sum_ite]
    simp only [hring.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show B * (2 * m) = 2 * (B * m) by ring]
    exact Nat.mul_div_cancel_left _ two_pos
  have hBm : B * (m + 1) = B * m + B := by ring
  refine ⟨hE, fun r => by rw [hdeg r, hE]; ring, by rw [hin, hE, hBm]; omega, ?_⟩
  have h6 := eq6 A hA b
  omega

/-- The modularity of the construction, in the form `(1/2E) ∑_r (e_rr - γ e_r² / 2E)`. -/
private theorem ring_modularity (A : Fin N → Fin N → ℕ) (b : Fin N → Fin B) (γ : ℝ) :
    modularity γ A b = 1 / (2 * numEdges A) * ∑ r, ((blockEdges A b r r : ℝ) -
        γ * blockDegree A b r * blockDegree A b r / (2 * numEdges A)) := by
  have h : modularity γ A b = _ := modularity_coarsen γ A b id
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp

/-- **Equation (48)** (`zhang2020:eq48`), corrected: the construction has modularity
`Q = 1 - B/E - γ/B`. The paper prints `1 - B/(2E) - γ/B`. -/
theorem eq48 (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) (hB : 2 ≤ B)
    (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A b = 1 - B / numEdges A - γ / B := by
  obtain ⟨hE, -, -, -⟩ := ring_stats A hA b hB m hring
  rw [ring_modularity]
  simp only [hring.1, blockDegree_of_isRing hB A b m hring, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hE]
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  push_cast
  field_simp
  ring

/-- **The printed Eq. (48) does not hold** (`zhang2020:eq48`): the construction does not have
modularity `1 - B/(2E) - γ/B`. -/
theorem eq48_printed_ne (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B)
    (hB : 2 ≤ B) (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A b ≠ 1 - B / (2 * numEdges A) - γ / B := by
  rw [eq48 A hA b hB m hring γ]
  obtain ⟨hE, -, -, -⟩ := ring_stats A hA b hB m hring
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hE0 : (0 : ℝ) < numEdges A := by
    rw [hE]; push_cast; positivity
  intro h
  have : (B : ℝ) / numEdges A = B / (2 * numEdges A) := by linarith
  field_simp at this
  linarith

/-- **Equation (49)** (`zhang2020:eq49`), corrected: for `γ, E > 0`, the modularity
`1 - B/E - γ/B` of Eq. (48), as a function of a real `B > 0`, has its unique maximum at
`B* = √(γE)`; the printed `√(2γE)` gives a smaller value. -/
theorem eq49 (γ E : ℝ) (hγ : 0 < γ) (hE : 0 < E) :
    IsMaxOn (fun x : ℝ => 1 - x / E - γ / x) (Set.Ioi 0) (Real.sqrt (γ * E)) ∧
      (∀ x, 0 < x → 1 - x / E - γ / x = 1 - Real.sqrt (γ * E) / E - γ / Real.sqrt (γ * E) →
        x = Real.sqrt (γ * E)) ∧
      1 - Real.sqrt (2 * γ * E) / E - γ / Real.sqrt (2 * γ * E) <
        1 - Real.sqrt (γ * E) / E - γ / Real.sqrt (γ * E) := by
  set f : ℝ → ℝ := fun x => 1 - x / E - γ / x with hf
  set s := Real.sqrt (γ * E) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (mul_pos hγ hE)
  have hss : s ^ 2 = γ * E := Real.sq_sqrt (by positivity)
  -- `dQ/dB = -1/E + γ/B²`
  have hderiv : ∀ x, x ≠ 0 → HasDerivAt f ((γ * E - x ^ 2) / (E * x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x / E) (1 / E) x := (hasDerivAt_id x).div_const E
    have h2 : HasDerivAt (fun x : ℝ => γ * x⁻¹) (γ * -(x ^ 2)⁻¹) x :=
      (hasDerivAt_inv hx).const_mul γ
    have h3 := ((hasDerivAt_const x (1 : ℝ)).sub h1).sub h2
    convert h3 using 1
    · ext y; simp [f, div_eq_mul_inv]
    · field_simp; ring
  have hcont : ContinuousOn f (Set.Ioi 0) := fun x hx =>
    (hderiv x (ne_of_gt hx)).continuousAt.continuousWithinAt
  -- `dQ/dB > 0` below `√(γE)` and `< 0` above it
  have hmono : StrictMonoOn f (Set.Ioc 0 s) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 s) (hcont.mono Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1.ne').deriv]
    have hx2 : x ^ 2 < γ * E := by rw [← hss]; nlinarith [hx.1, hx.2]
    have : 0 < E * x ^ 2 := by have := hx.1; positivity
    exact div_pos (by linarith) this
  have hanti : StrictAntiOn f (Set.Ici s) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici s)
      (hcont.mono fun x hx => lt_of_lt_of_le hs0 hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hs0 hx
    rw [(hderiv x hx0.ne').deriv]
    have hx' : s < x := hx
    have hx2 : γ * E < x ^ 2 := by rw [← hss]; nlinarith [hx']
    have : 0 < E * x ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by linarith) this
  have hsI : s ∈ Set.Ioc 0 s := ⟨hs0, le_rfl⟩
  have hsJ : s ∈ Set.Ici s := Set.mem_Ici.2 le_rfl
  refine ⟨isMaxOn_iff.2 fun x hx => ?_, fun x hx heq => ?_, ?_⟩
  · rcases le_or_gt x s with h | h
    · exact hmono.monotoneOn ⟨hx, h⟩ hsI h
    · exact hanti.antitoneOn hsJ (Set.mem_Ici.2 h.le) h.le
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd heq (hmono ⟨hx, h.le⟩ hsI h).ne
    · exact absurd heq (hanti hsJ (Set.mem_Ici.2 h.le) h).ne
  · have h2 : s < Real.sqrt (2 * γ * E) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    exact hanti hsJ (Set.mem_Ici.2 h2.le) h2

/-- **The scale of modularity's resolution** (`zhang2020:scale-sqrt-N`, Section IV A, after Eq. (52)):
with `E = κN/2`, the maximizing number of groups `√(γE)` of Eq. (49) gives groups of
`N/√(γE) = √(2N/(γκ))` nodes, of order `√N`. -/
theorem modularity_scale (γ κ N : ℝ) (hγ : 0 < γ) (hκ : 0 < κ) (hN : 0 < N) :
    N / Real.sqrt (γ * (κ * N / 2)) = Real.sqrt (2 * N / (γ * κ)) := by
  have h : Real.sqrt (2 * N / (γ * κ)) * Real.sqrt (γ * (κ * N / 2)) = N := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 * N / (γ * κ) * (γ * (κ * N / 2)) = N ^ 2 by field_simp]
    exact Real.sqrt_sq hN.le
  rw [div_eq_iff (Real.sqrt_pos.2 (by positivity)).ne']
  exact h.symm

/-- **Communities of the construction are merged above `√(2γE)` groups** (`zhang2020:merge`,
Section IV A, after Eq. (49)): merging consecutive groups in pairs raises the modularity exactly
when `B > √(2γE)`, that is `B² > 2γE`.

Departure from the paper: the paper infers the merging from the maximum of `Q(B)` of Eq. (49), at
`√(γE)`. For `B` even, `Q(B/2)` is the modularity of the construction merged in pairs
(`modularity_mergePairs`): that maximum locates the best merge of a construction into runs of
consecutive groups, not the number of groups above which merging raises `Q`, which is `√(2γE)`. The
proof compares, on one network, the planted partition with the partition that merges consecutive
groups in pairs. -/
theorem merge_iff (A : Fin N → Fin N → ℕ) (hA : IsMultigraph A) (b : Fin N → Fin B) (hB : 3 ≤ B)
    (m : ℕ) (hring : IsRing A b m) (γ : ℝ) :
    modularity γ A b < modularity γ A (mergePairs b) ↔ 2 * γ * numEdges A < (B : ℝ) ^ 2 := by
  have hB2 : 2 ≤ B := by omega
  obtain ⟨hE, -, -, -⟩ := ring_stats A hA b hB2 m hring
  have hdeg := blockDegree_of_isRing hB2 A b m hring
  let g : Fin B → Fin ((B + 1) / 2) := fun r => ⟨r.val / 2, by have := r.isLt; omega⟩
  have hg : ∀ r s, g r = g s ↔ r.val / 2 = s.val / 2 := fun r s => by simp [g, Fin.ext_iff]
  -- `c = γ e_r e_s / 2E`, the same for every pair of groups
  set c : ℝ := γ * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) / (2 * (numEdges A : ℝ)) with hc
  have hQ : modularity γ A b = 1 / (2 * numEdges A) * ∑ r : Fin B, ((2 * m : ℕ) - c) := by
    rw [ring_modularity]
    simp only [hring.1, hdeg, hc]
  have hQ' : modularity γ A (mergePairs b) = 1 / (2 * numEdges A) *
      (∑ r : Fin B, ((2 * m : ℕ) - c) +
        ∑ r : Fin B, ∑ s : Fin B, if r ≠ s ∧ g r = g s then (1 - c) else 0) := by
    have h : modularity γ A (mergePairs b) = _ := modularity_coarsen γ A b g
    rw [h]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpt : ∀ s, (if g r = g s then ((blockEdges A b r s : ℝ) -
        γ * blockDegree A b r * blockDegree A b s / (2 * numEdges A)) else 0) =
        (if r = s then ((2 * m : ℕ) - c) else 0) + (if r ≠ s ∧ g r = g s then (1 - c) else 0) := by
      intro s
      by_cases hrs : r = s
      · subst hrs; simp [hring.1, hdeg, hc]
      · by_cases hgs : g r = g s
        · simp only [hgs, ite_true, hrs, ite_false, ne_eq, not_false_eq_true, and_self, zero_add,
            hdeg, hc]
          rw [hring.2 r s hrs, ring_pair hB r s hrs ((hg r s).1 hgs)]
          simp
        · simp [hgs, hrs]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- the number of ordered pairs of distinct groups that are merged is positive
  set P : ℝ := ∑ r : Fin B, ∑ s : Fin B, if r ≠ s ∧ g r = g s then (1 : ℝ) else 0 with hP
  have hP0 : 0 < P := by
    have h01 : g ⟨0, by omega⟩ = g ⟨1, by omega⟩ := (hg _ _).2 (by simp)
    have hne : (⟨0, by omega⟩ : Fin B) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hnn : ∀ r s : Fin B, 0 ≤ (if r ≠ s ∧ g r = g s then (1 : ℝ) else 0) := fun r s => by
      split_ifs <;> norm_num
    calc (0 : ℝ) < 1 := one_pos
      _ = if (⟨0, by omega⟩ : Fin B) ≠ ⟨1, by omega⟩ ∧ g ⟨0, by omega⟩ = g ⟨1, by omega⟩
          then 1 else 0 := by rw [ite_eq_left ⟨hne, h01⟩]
      _ ≤ ∑ s : Fin B, if (⟨0, by omega⟩ : Fin B) ≠ s ∧ g ⟨0, by omega⟩ = g s then (1 : ℝ) else 0 :=
          Finset.single_le_sum (fun s _ => hnn _ s) (Finset.mem_univ _)
      _ ≤ P := Finset.single_le_sum (f := fun r => ∑ s : Fin B,
          if r ≠ s ∧ g r = g s then (1 : ℝ) else 0)
          (fun r _ => Finset.sum_nonneg fun s _ => hnn r s) (Finset.mem_univ _)
  have hpair : ∑ r : Fin B, ∑ s : Fin B, (if r ≠ s ∧ g r = g s then (1 - c) else 0) =
      P * (1 - c) := by
    rw [hP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have hE0 : (0 : ℝ) < numEdges A := by rw [hE]; push_cast; positivity
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hdiff : modularity γ A (mergePairs b) - modularity γ A b =
      1 / (2 * numEdges A) * (P * (1 - c)) := by
    rw [hQ', hQ, hpair]; ring
  -- `1 - c > 0` exactly when `B² > 2γE`
  have hc' : 1 - c = ((B : ℝ) ^ 2 - 2 * γ * numEdges A) / (B : ℝ) ^ 2 := by
    rw [hc, hE]; push_cast; field_simp
  constructor
  · intro h
    have h1 : 0 < 1 / (2 * numEdges A) * (P * (1 - c)) := by rw [← hdiff]; linarith
    have h2 : 0 < 1 - c := by
      by_contra hneg
      push Not at hneg
      have : 1 / (2 * (numEdges A : ℝ)) * (P * (1 - c)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hP0.le hneg)
      linarith
    rw [hc'] at h2
    have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (B : ℝ) ^ 2)).1 h2
    linarith
  · intro h
    have h2 : 0 < 1 - c := by
      rw [hc']; exact div_pos (by linarith) (by positivity)
    have : 0 < 1 / (2 * (numEdges A : ℝ)) * (P * (1 - c)) := by positivity
    linarith

end Zhang2020
