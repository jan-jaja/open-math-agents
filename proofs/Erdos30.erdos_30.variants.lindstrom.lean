import FormalConjectures.ErdosProblems.«30»

/-! Shorter proof of Lindström's Sidon set bound (Erdős Problem 30). -/

open Finset

private lemma qT (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction hn : D.card generalizing D with
  | zero => simp
  | succ m ih =>
    have hne : D.Nonempty := card_pos.mp (by omega)
    let M := D.max' hne
    have hM : M ∈ D := max'_mem D hne
    have hle : D.card ≤ M :=
      (card_le_card (t := Icc 1 M) fun x hx => mem_Icc.mpr ⟨hD x hx, le_max' D x hx⟩).trans (by simp)
    have hih := ih (D.erase M) (fun x hx => hD x (mem_of_mem_erase hx)) (by rw [card_erase_of_mem hM, hn]; omega)
    rw [← add_sum_erase _ _ hM]
    nlinarith

private lemma qL (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0; simp [subset_empty.mp (by simpa using hA)]
  let n : ℝ := N
  have z3 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := n ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have za : 0 ≤ u := by positivity
  have zb : u < r := by exact_mod_cast Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by have := Nat.floor_le za; push_cast [r]; linarith
  by_cases z0 : k ≤ r
  · have : (k : ℝ) ≤ r := Nat.cast_le.mpr z0; linarith [Real.sqrt_nonneg N]
  let e := A.orderIsoOfFin rfl
  let a (i : ℕ) : ℕ := if h : i < k then (e ⟨i, h⟩ : ℕ) else 0
  have z2 {i j} (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos (lt_trans hij hj), dif_pos hj]; exact e.strictMono hij
  have z1 {i} (hi : i < k) : a i ∈ A := by simp only [a, dif_pos hi]; exact (e ⟨i, hi⟩).2
  have z9 (i : ℕ) : a i ≤ N := by
    by_cases hi : i < k
    · exact (mem_Icc.mp (hA (z1 hi))).2
    · simp [a, hi]
  let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 r).sigma fun d => range (k - d)
  let p := P.card
  let df (p : Σ _ : ℕ, ℕ) : ℕ := a (p.2 + p.1) - a p.2
  have hmem {p} (hp : p ∈ P) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    simp only [P, mem_sigma, mem_Icc, mem_range] at hp; omega
  have hinj : Set.InjOn df (P : Set _) := fun p1 h1 p2 h2 heq => by
    have hm1 := hmem (mem_coe.mp h1); have hm2 := hmem (mem_coe.mp h2)
    have hpair := Finset.IsSidon.eq_of_tsub hS (z1 hm1.2.2) (z1 (by omega))
      (z1 hm2.2.2) (z1 (by omega)) (z2 (by omega) hm1.2.2) (z2 (by omega) hm2.2.2) heq
    have h1' : p1.2 + p1.1 = p2.2 + p2.1 := by
      have := hpair.1; simp only [a, dif_pos hm1.2.2, dif_pos hm2.2.2] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    have h2' : p1.2 = p2.2 := by
      have := hpair.2; simp only [a, dif_pos (show p1.2 < k by omega), dif_pos (show p2.2 < k by omega)] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    cases p1; cases p2; simp only at h1' h2'; congr 1; omega
  have zc : ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 := by
    suffices 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) by omega
    induction r with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have hP_card : p = r * k - r * (r + 1) / 2 := by
    dsimp only [p]
    rw [card_sigma]; simp only [card_range]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib]
      refine (sum_congr rfl fun d hd => Nat.sub_add_cancel ?_).trans (by simp [Nat.card_Icc])
      have := (mem_Icc.mp hd).2; omega
    rw [zc] at h1; exact eq_tsub_of_add_eq h1
  have h_upper : ∑ p ∈ P, df p ≤ (r * (r + 1) / 2) * N := by
    rw [sum_sigma, ← zc, sum_mul]
    refine sum_le_sum fun d hd => ?_
    have hd1 := (mem_Icc.mp hd).1; have hdr := (mem_Icc.mp hd).2
    have hadd : ∑ j ∈ range (k - d), df ⟨d, j⟩ + ∑ j ∈ range (k - d), a j =
        ∑ j ∈ range (k - d), a (j + d) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => by
        dsimp only [df]
        exact Nat.sub_add_cancel (le_of_lt (z2 (by omega) (by rw [mem_range] at hj; omega)))
    have h1 : ∑ j ∈ range (k - d), a (j + d) + ∑ j ∈ range d, a j = ∑ i ∈ range k, a i := by
      have := sum_range_add a d (k - d)
      rw [Nat.add_sub_of_le (by omega)] at this
      rw [this, add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring_nf
    have h2 : ∑ j ∈ range (k - d), a j + ∑ j ∈ range d, a (k - d + j) = ∑ i ∈ range k, a i := by
      have := sum_range_add a (k - d) d; rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    have htail : ∑ j ∈ range d, a (k - d + j) ≤ d * N :=
      (sum_le_sum fun j _ => z9 _).trans_eq (by simp)
    omega
  have h_lower := qT (P.image df) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; have hm := hmem hp
    have := z2 (i := p.2) (j := p.2 + p.1) (by omega) hm.2.2; dsimp [df]; omega
  rw [card_image_of_injOn hinj, sum_image fun _ hx _ hy h => hinj hx hy h] at h_lower
  have zd : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have z6 : (p : ℝ) ^ 2 ≤ r * (r + 1) * N := by
    have hn : p * (p + 1) ≤ r * (r + 1) * N := by
      have : 2 * (r * (r + 1) / 2 * N) = r * (r + 1) * N := by rw [← mul_assoc, Nat.mul_div_cancel' zd]
      linarith
    have : (p : ℝ) * (p + 1) ≤ r * (r + 1) * N := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have z4 : (p : ℝ) = r * (k : ℝ) - r * (r + 1) / 2 := by
    have hle : r * (r + 1) / 2 ≤ r * k := Nat.div_le_of_le_mul (by nlinarith)
    rw [hP_card, Nat.cast_sub hle, Nat.cast_div zd (by norm_num)]; push_cast; ring
  by_contra! hgt
  have hu2 : u ^ 2 = √n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_mul z3.le]; norm_num
  have z7 : √n ^ 2 = N := Real.sq_sqrt z3.le
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have z5 : (r : ℝ) * (√n + u / 2) < p := by rw [z4]; nlinarith
  have h1 : ((r : ℝ) * (√n + u / 2)) ^ 2 < (p : ℝ) ^ 2 := by
    nlinarith [show 0 ≤ (r : ℝ) * (√n + u / 2) by positivity]
  have z8 : n < r * u * √n := by
    have : n = u * u * √n := by linear_combination -z7 + √n * hu2.symm
    nlinarith [Real.rpow_pos_of_pos z3 (4⁻¹ : ℝ), Real.sqrt_pos.mpr z3]
  nlinarith [show ((r : ℝ) * (√n + u / 2)) ^ 2 = r ^ 2 * (N + u * √n + u ^ 2 / 4) by
    linear_combination (r : ℝ) ^ 2 * z7, show 0 ≤ (r : ℝ) ^ 2 * (u ^ 2 / 4) by positivity]

theorem OMA.solution : type_of% @Erdos30.erdos_30.variants.lindstrom := by
  intro N
  dsimp [Erdos30.h, Finset.maxSidonSubsetCard]
  exact (Nat.cast_le (α := ℝ).mpr (Finset.sup_le fun B hB => by
    rw [mem_filter, mem_powerset] at hB
    exact Nat.le_floor (qL N B hB.1 hB.2))).trans (Nat.floor_le (by positivity))
