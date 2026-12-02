import FormalConjectures.ErdosProblems.«4»

-- Problem: Erdős Problem 4
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/4.lean:43 (declaration Erdos4.erdos_4)
-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Erdős 4 via short translates. -/

namespace OMAErdos4

open Real Finset

alias mL := mul_le_mul_of_nonneg_left
alias mR := mul_le_mul_of_nonneg_right
alias lL := log_le_log
alias sC := sum_congr
alias sL := sum_le_sum
alias mS := mul_sum
alias mN := mul_nonneg
alias sN := sum_nonneg
alias lN := log_nonneg
alias eP := exp_pos
alias mP := mul_pos
alias aN := abs_nonneg
alias cN := Nat.cast_nonneg
alias sD := sum_sub_distrib
alias pN := prod_nonneg
alias dN := div_nonneg

/-- Short translates (Proposition 1.2 of "Improved long gaps between primes"): for some
`δ > 0` and all large `x`, any set `S ⊆ [1, H]` (`x < H ≤ x (log x)^2`) with `|S| ≤ δ x` and any
residue `b < Q(x)` admit `1 ≤ t ≤ e^x` such that every `b + Q(x) t + s`, `s ∈ S`, is not prime. -/
def A0 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ H : ℕ, x < H → (H : ℝ) ≤ x * log x ^ 2 →
    ∀ S : Finset ℕ, S ⊆ Icc 1 H → (S.card : ℝ) ≤ δ * x →
    ∀ b : ℕ, b < primorial ⌊x⌋₊ →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ exp x ∧ ∀ s ∈ S, ¬ (b + primorial ⌊x⌋₊ * t + s).Prime

/-- Positions sharing a prime factor with `Q` are covered for every translate. -/
lemma A1 {Q t s : ℕ} (hQ : 0 < Q) (hs : ¬ Nat.Coprime s Q) (ht : 1 ≤ t) (hs1 : 1 ≤ s) :
    ¬ (Q * t + s).Prime := by
  obtain ⟨p, hp, hps, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.1 hs
  intro hpr
  have hdvd : p ∣ Q * t + s := Nat.dvd_add (Dvd.dvd.mul_right hpQ t) hps
  rcases (Nat.dvd_prime hpr).1 hdvd with h | h
  · exact hp.one_lt.ne' h
  · have : p ≤ s := Nat.le_of_dvd hs1 hps
    have : Q * t ≥ 1 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hQ.ne' (by omega))
    omega

/-- Survivors of the trivial covering (`b = 0`, all primes `≤ k`) are `1` and primes. -/
lemma A6 (k H : ℕ) (hH : H < (k + 1) ^ 2) :
    ((Icc 1 H).filter (fun s => Nat.Coprime s (primorial k))).card ≤ 1 + Nat.primeCounting H := by
  have hsub : (Icc 1 H).filter (fun s => Nat.Coprime s (primorial k)) ⊆
      insert 1 ((range (H + 1)).filter Nat.Prime) := by
    intro s hs
    rw [mem_filter, mem_Icc] at hs
    rw [mem_insert, mem_filter, mem_range]
    by_cases h1 : s = 1
    · exact Or.inl h1
    right
    refine ⟨by omega, ?_⟩
    by_contra hnp
    have hs2 : 2 ≤ s := by omega
    set p := s.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpk : k < p := by
      by_contra hle
      push Not at hle
      have : p ∣ primorial k := hp.dvd_primorial_iff.2 hle
      exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, Nat.minFac_dvd s, this⟩) hs.2
    have hsq : p ^ 2 ≤ s := Nat.minFac_sq_le_self (by omega) hnp
    have : (k + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpk 2
    omega
  calc _ ≤ (insert 1 ((range (H + 1)).filter Nat.Prime)).card := card_le_card hsub
    _ ≤ ((range (H + 1)).filter Nat.Prime).card + 1 := card_insert_le _ _
    _ = 1 + Nat.primeCounting H := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]; ring

/-- From a run of composites after `N` and a prime `r ≤ N`, extract a long prime gap. -/
lemma A2 {N H r : ℕ} (hr : r.Prime) (hrN : r ≤ N)
    (hcomp : ∀ s, 1 ≤ s → s ≤ H → ¬ (N + s).Prime) :
    ∃ n : ℕ, Nat.count Nat.Prime r ≤ n ∧ n ≤ N ∧
      H < (n + 1).nth Nat.Prime - n.nth Nat.Prime ∧ n.nth Nat.Prime ≤ (n + 1).nth Nat.Prime := by
  have hex : ∃ q, q ≤ N ∧ q.Prime := ⟨r, hrN, hr⟩
  set q := Nat.findGreatest Nat.Prime N
  have hq : q.Prime := Nat.findGreatest_spec (P := Nat.Prime) hrN hr
  have hqN : q ≤ N := Nat.findGreatest_le N
  have hrq : r ≤ q := Nat.le_findGreatest hrN hr
  have hgreat : ∀ i, q < i → i ≤ N → ¬ i.Prime := fun i hi hiN => Nat.findGreatest_is_greatest hi hiN
  refine ⟨Nat.count Nat.Prime q, Nat.count_monotone _ hrq, ?_, ?_⟩
  · exact le_trans (Nat.count_le _) hqN
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have h2 : Nat.count Nat.Prime q + 1 = Nat.count Nat.Prime (q + 1) := by
    rw [Nat.count_succ]; simp [hq]
  have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) = sInf {i : ℕ | i.Prime ∧ q + 1 ≤ i} := by
    rw [h2, Nat.nth_count_eq_sInf]
  have hne : {i : ℕ | i.Prime ∧ q + 1 ≤ i}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (q + 1)
    exact ⟨p, hp2, hp1⟩
  have hmem := Nat.sInf_mem hne
  set m := sInf {i : ℕ | i.Prime ∧ q + 1 ≤ i}
  have hm : N + H < m := by
    by_contra hle
    push Not at hle
    by_cases hmN : m ≤ N
    · exact hgreat m (by have := hmem.2; omega) hmN hmem.1
    · exact hcomp (m - N) (by omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hmem.1)
  rw [h1, h3]
  constructor <;> omega

/-- The target scale is at most `C · log A · A / T` once `log₃ y ≥ T ≥ 1` and `log y ≤ A`. -/
lemma A5 {C T A : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T) {y : ℝ}
    (hy : exp (exp (exp T)) ≤ y) (hyA : log y ≤ A) :
    C * log (log y) * log (log (log (log y))) /
      (log (log (log y))) ^ 2 * log y ≤ C * log A * A / T := by
  have ey : 0 < exp (exp (exp T)) := eP _
  have hy0 : 0 < y := lt_of_lt_of_le ey hy
  have ha : exp (exp T) ≤ log y := by
    rw [← log_exp (exp (exp T))]; exact lL ey hy
  have ha0 : 0 < log y := lt_of_lt_of_le (eP _) ha
  have hb : exp T ≤ log (log y) := by
    rw [← log_exp (exp T)]; exact lL (eP _) ha
  have hb0 : 0 < log (log y) := lt_of_lt_of_le (eP _) hb
  have hc : T ≤ log (log (log y)) := by
    rw [← log_exp T]; exact lL (eP _) hb
  set a := log y
  set b := log a
  set c := log b
  have hc0 : 0 < c := by linarith
  have hd : log c ≤ c := log_le_self hc0.le
  have hd0 : 0 ≤ log c := lN (by linarith)
  have hbA : b ≤ log A := lL ha0 hyA
  have h1 : b * log c / c ^ 2 ≤ b / T := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h5 : log c * T ≤ c * c := mul_le_mul hd hc (by linarith) hc0.le
    have h6 := mL h5 hb0.le
    nlinarith
  have h2 : b / T ≤ log A / T := div_le_div_of_nonneg_right hbA (by linarith)
  calc C * b * log c / c ^ 2 * a = C * (b * log c / c ^ 2) * a := by ring
    _ ≤ C * (log A / T) * A := by
        apply mul_le_mul (mL (h1.trans h2) hC) hyA ha0.le
        have : 0 ≤ log A := le_trans hb0.le hbA
        have : 0 < T := by linarith
        positivity
    _ = C * log A * A / T := by ring

set_option maxHeartbeats 1000000 in
theorem A3 (h : A0) : ∀ C > 0, Erdos4.Erdos4For C := by
  intro C hC
  obtain ⟨δ0, hδ0, x0, hP⟩ := h
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min δ0 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := hδdef ▸ min_le_right _ _
  have hδδ0 : δ ≤ δ0 := hδdef ▸ min_le_left _ _
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (ε := 1 / 10) (by norm_num))
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 40 * C / δ + 1 := ⟨_, rfl⟩
  have hCδ : 0 ≤ 40 * C / δ := by positivity
  have hT1 : 1 ≤ T := by linarith
  have hlog4 : log 4 < 1.39 := by
    have : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9; linarith
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n0, hn0def⟩ : ∃ n0 : ℕ, n0 = max M ⌈exp (exp (exp T))⌉₊ := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, K0 = max (max ⌈x0⌉₊ ⌈X1⌉₊)
    (max ⌈exp (8 / δ + 1)⌉₊ (2 * (Nat.nth Nat.Prime n0 + 1) + 2)) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = K0 + 3 := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (k : ℝ) := ⟨_, rfl⟩
  have hkK : K0 ≤ k := by omega
  have hxK : (K0 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hkK
  have hx3 : (3 : ℝ) ≤ x := by
    rw [hxdef, hk]; push_cast; linarith [(cN K0 : (0:ℝ) ≤ K0)]
  have hx0 : x0 ≤ x := le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast
      (hK0 ▸ le_trans (le_max_left _ _) (le_max_left _ _) : ⌈x0⌉₊ ≤ K0)) hxK)
  have hxX1 : X1 ≤ x := le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast
      (hK0 ▸ le_trans (le_max_right _ _) (le_max_left _ _) : ⌈X1⌉₊ ≤ K0)) hxK)
  have hxE : exp (8 / δ + 1) ≤ x := le_trans (Nat.le_ceil _) (le_trans (by exact_mod_cast
      (hK0 ▸ le_trans (le_max_left _ _) (le_max_right _ _) : ⌈exp (8 / δ + 1)⌉₊ ≤ K0)) hxK)
  have hkN : 2 * (Nat.nth Nat.Prime n0 + 1) + 2 ≤ k :=
    le_trans (hK0 ▸ le_trans (le_max_right _ _) (le_max_right _ _)) hkK
  have hxpos : 0 < x := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = log x := ⟨_, rfl⟩
  have hL : 8 / δ + 1 ≤ L := by
    rw [hLdef, ← log_exp (8 / δ + 1)]; exact lL (eP _) hxE
  have hL8 : 8 / δ ≤ L := by linarith
  have h8δ : 0 ≤ 8 / δ := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hδL : 8 ≤ δ * L := by
    have := mL hL8 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hfloor : ⌊x⌋₊ = k := by rw [hxdef]; simp
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊δ * x * L / 4⌋₊ := ⟨_, rfl⟩
  have hH1 : (H : ℝ) ≤ δ * x * L / 4 := hHdef ▸ Nat.floor_le (by positivity)
  have hH2 : δ * x * L / 4 < H + 1 := hHdef ▸ Nat.lt_floor_add_one _
  have hδxL : 8 * x ≤ δ * x * L := by nlinarith
  have hxH : x < H := by nlinarith
  have hHle : (H : ℝ) ≤ x * L ^ 2 := by
    have : δ * x * L ≤ x * L * L := by
      have := mL (le_trans hδ1 hL1) (by positivity : 0 ≤ x * L)
      nlinarith
    nlinarith
  have hLx : L ≤ x - 1 := hLdef ▸ log_le_sub_one_of_pos hxpos
  have hHsq : H < (k + 1) ^ 2 := by
    have : (H : ℝ) < ((k : ℝ) + 1) ^ 2 := by
      have : δ * x * L ≤ x * L := by nlinarith
      rw [← hxdef]; nlinarith
    exact_mod_cast this
  -- the survivor set
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = primorial k := ⟨_, rfl⟩
  have hQpos : 0 < Q := hQdef ▸ primorial_pos k
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = (Icc 1 H).filter (fun s => Nat.Coprime s Q) :=
    ⟨_, rfl⟩
  have hSsub : S ⊆ Icc 1 H := hSdef ▸ filter_subset _ _
  have hScard : (S.card : ℝ) ≤ δ0 * x := by
    have h1 : S.card ≤ 1 + Nat.primeCounting H := hSdef ▸ hQdef ▸ A6 k H hHsq
    have hHX1 : X1 ≤ (H : ℝ) := by linarith
    have h2 := hX1 (H : ℝ) hHX1
    rw [Nat.floor_natCast] at h2
    have hlogH : L ≤ log H := hLdef ▸ lL hxpos hxH.le
    have h3 : (log 4 + 1 / 10) * (H : ℝ) / log H ≤ 3 / 8 * δ * x := by
      rw [div_le_iff₀ (by linarith)]
      have h6 : (log 4 + 1 / 10) * (H : ℝ) ≤ 3 / 2 * (δ * x * L / 4) := by
        have := mul_le_mul (by linarith : log 4 + 1 / 10 ≤ 3 / 2) hH1 (cN _)
          (by norm_num)
        linarith
      have h7 : 3 / 2 * (δ * x * L / 4) ≤ 3 / 8 * δ * x * log H := by
        have := mL hlogH (by positivity : 0 ≤ 3 / 8 * δ * x)
        nlinarith
      linarith
    have h4 : (S.card : ℝ) ≤ 1 + 3 / 8 * δ * x := by
      have : (S.card : ℝ) ≤ 1 + (Nat.primeCounting H : ℝ) := by exact_mod_cast h1
      linarith only [this, h2, h3]
    have h5 : 2 ≤ δ * x := by
      have := mL hLx hδ.le
      linarith
    have h6 : δ * x ≤ δ0 * x := mR hδδ0 hxpos.le
    linarith only [h4, h5, h6]
  obtain ⟨t, ht1, htx, htS⟩ := hP x hx0 H hxH (hLdef ▸ hHle) S hSsub hScard 0
    (by rw [hfloor, ← hQdef]; exact hQpos)
  rw [hfloor, ← hQdef] at htS
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = Q * t := ⟨_, rfl⟩
  have hcomp : ∀ s, 1 ≤ s → s ≤ H → ¬ (N + s).Prime := by
    intro s hs1 hsH
    by_cases hcop : Nat.Coprime s Q
    · have := htS s (by rw [hSdef, mem_filter, mem_Icc]; exact ⟨⟨hs1, hsH⟩, hcop⟩)
      simpa [hNdef] using this
    · rw [hNdef]; exact A1 hQpos hcop ht1 hs1
  -- a prime r between nth n0 and k
  obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hrk : r ≤ k := by omega
  have hrQ : r ≤ Q := Nat.le_of_dvd hQpos (hQdef ▸ hr.dvd_primorial_iff.2 hrk)
  have hQN : Q ≤ N := hNdef ▸ Nat.le_mul_of_pos_right Q ht1
  have hrN : r ≤ N := le_trans hrQ hQN
  have hnr : Nat.nth Nat.Prime n0 < r := by omega
  obtain ⟨n, hn1, hnN, hgap, hmono⟩ := A2 hr hrN hcomp
  have hn0 : n0 < n := by
    have := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 hnr
    exact lt_of_lt_of_le this hn1
  refine ⟨n, ?_, lt_of_le_of_lt (hn0def ▸ le_max_left _ _) hn0⟩
  -- size of `n`
  have hnE : exp (exp (exp T)) ≤ (n : ℝ) := by
    have h1 : exp (exp (exp T)) ≤ (⌈exp (exp (exp T))⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ⌈exp (exp (exp T))⌉₊ ≤ n := by
      have := hn0def ▸ (le_max_right M ⌈exp (exp (exp T))⌉₊); omega
    exact le_trans h1 (by exact_mod_cast h2)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (eP _) hnE
  have hNle : (N : ℝ) ≤ 4 ^ k * exp x := by
    have hk0 : k ≠ 0 := hk ▸ Nat.succ_ne_zero _
    have hQ4 : (Q : ℝ) ≤ 4 ^ k := by
      have h1 : Q ≤ 4 ^ k := hQdef ▸ (primorial_lt_four_pow k hk0).le
      have h2 : ((Q : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := Nat.cast_le.2 h1
      rw [Nat.cast_pow] at h2
      exact le_trans h2 (le_of_eq (by norm_num))
    have hN' : (N : ℝ) = (Q : ℝ) * (t : ℝ) := by rw [hNdef, Nat.cast_mul]
    rw [hN']
    have h4 : (0 : ℝ) ≤ 4 ^ k := by positivity
    have h5 : (0 : ℝ) ≤ (t : ℝ) := cN t
    exact mul_le_mul hQ4 htx h5 h4
  have hlogn : log n ≤ 2.4 * x := by
    have h1 : log n ≤ log (4 ^ k * exp x) :=
      lL hnpos (le_trans (by exact_mod_cast hnN) hNle)
    rw [log_mul (by positivity) (exp_ne_zero _), log_pow, log_exp,
      ← hxdef] at h1
    nlinarith
  have hscale := A5 hC.le hT1 hnE hlogn
  have hlog24 : log (2.4 * x) ≤ 2 * L := by
    rw [log_mul (by norm_num) hxpos.ne', ← hLdef]
    have : log 2.4 ≤ 2.4 - 1 := log_le_sub_one_of_pos (by norm_num)
    have h8 : 8 ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  have hCT : C / T ≤ δ / 40 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : 40 * C / δ * δ = 40 * C := div_mul_cancel₀ _ hδ.ne'
    nlinarith
  have hbound : C * log (2.4 * x) * (2.4 * x) / T ≤ 0.12 * δ * x * L := by
    have e : C * log (2.4 * x) * (2.4 * x) / T = (C / T) * (log (2.4 * x) * (2.4 * x)) := by
      ring
    rw [e]
    have h0 : 0 ≤ log (2.4 * x) := lN (by linarith)
    have h1 : log (2.4 * x) * (2.4 * x) ≤ 2 * L * (2.4 * x) :=
      mR hlog24 (by linarith)
    have h2 : (C / T) * (log (2.4 * x) * (2.4 * x)) ≤ (δ / 40) * (2 * L * (2.4 * x)) :=
      mul_le_mul hCT h1 (by positivity) (by positivity)
    nlinarith
  have hgapR : (H : ℝ) + 1 ≤ ((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) := by
    exact_mod_cast hgap
  have hfin : 0.12 * δ * x * L < (H : ℝ) + 1 := by nlinarith
  rw [Set.mem_ofPred_eq]
  rw [Nat.cast_sub hmono] at hgapR
  linarith

/-! ## Proposition 1.2 (short translates) -/

section Translates


/-! ## Basic sum manipulations -/

theorem P5 (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, f p =
      ∑ p ∈ (range (n + 1)).filter Nat.Prime, f p +
        (if (n + 1).Prime then f (n + 1) else 0) := by
  rw [range_add_one (n := n + 1), filter_insert]
  split_ifs with h
  · rw [sum_insert (by simp)]
    ring
  · simp

/-- log n! as a sum over primes. -/
theorem E9 (n : ℕ) :
    log ((n.factorial : ℕ) : ℝ) =
      ∑ p ∈ (range (n + 1)).filter Nat.Prime,
        ((n.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset]
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le ((hp.1.dvd_factorial).1 hp.2.1), hp.1⟩
  · intro i _
    simp

/-- θ(n) ≤ n log 4. -/
theorem P9 (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p ≤ n * log 4 := by
  have h1 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p =
      log ((primorial n : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, log_prod]
    intro p hp
    have := (mem_filter.1 hp).2.pos
    positivity
  rw [h1, ← log_pow]
  apply lL
  · exact_mod_cast primorial_pos n
  · exact_mod_cast primorial_le_four_pow n

theorem F1 (n : ℕ) :
    log ((n.factorial : ℕ) : ℝ) ≤ n * log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← log_pow]
  apply lL
  · exact_mod_cast Nat.factorial_pos n
  · exact_mod_cast Nat.factorial_le_pow n

theorem F0 (n : ℕ) (hn : 1 ≤ n) :
    n * log n - n ≤ log ((n.factorial : ℕ) : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have h1 : 0 ≤ log n := lN (by exact_mod_cast hn)
  have h2 : 0 ≤ log (2 * π) := lN (by linarith [pi_gt_three])
  linarith

/-! ## Legendre bounds -/

theorem E6 (p n : ℕ) (hp : p.Prime) :
    (n : ℝ) / p ≤ ((n.factorial.factorization p : ℕ) : ℝ) + 1 := by
  have h1 : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p n))]
    rcases Nat.eq_zero_or_pos (n / p) with h | h
    · rw [h]; exact Nat.zero_le _
    · have hpn : p ≤ n := (Nat.div_pos_iff.1 h).2
      have hl : 0 < Nat.log p n := Nat.log_pos hp.one_lt hpn
      have hmem : 1 ∈ Ico 1 (Nat.log p n + 1) := by
        simp only [mem_Ico]; omega
      have := single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem
      simpa using this
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h2 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n p).symm
  have h4 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hp.pos
  rw [div_le_iff₀ hp0]
  nlinarith

theorem E7 (p n : ℕ) (hp : p.Prime) :
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
  have h1 := Nat.factorization_factorial_le_div_pred hp n
  have h2 : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
  have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le]; simp
  rw [h3] at h2
  calc ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2

/-! ## Mertens' first theorem, upper bound -/

theorem F4 (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p ≤ log n + log 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (range (0 + 1)).filter Nat.Prime = ∅ := by decide
    rw [this]
    simp only [sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact lN (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p ≤
      log ((n.factorial : ℕ) : ℝ) +
        ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p := by
    rw [E9, mS, ← sum_add_distrib]
    apply sL
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have h := E6 p n hpp
    have hl : 0 ≤ log p := lN (by exact_mod_cast hpp.one_le)
    have : (n : ℝ) * (log p / p) = (n / p) * log p := by ring
    rw [this]
    nlinarith
  have h1 := F1 n
  have h2 := P9 n
  have : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p ≤
      n * (log n + log 4) := by linarith
  exact le_of_mul_le_mul_left this hn'

/-! ## The tail sum ∑ log p / (p (p-1)) is bounded -/

theorem P7 (x : ℝ) (hx : 1 ≤ x) :
    log (x + 1) / ((x + 1) * (x + 1 - 1)) ≤
      (2 + log x) / x - (2 + log (x + 1)) / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hd : log (x + 1) - log x ≤ 1 / x := by
    rw [← log_div (by positivity) (by positivity)]
    have := log_le_sub_one_of_pos (x := (x + 1) / x) (by positivity)
    have e : (x + 1) / x - 1 = 1 / x := by field_simp; ring
    linarith
  have hd' : (x + 1) * (log (x + 1) - log x) ≤ 2 := by
    have : (x + 1) * (1 / x) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hx0]; linarith
    have h0 : 0 ≤ x + 1 := by linarith
    nlinarith [mL hd h0]
  have e1 : x + 1 - 1 = x := by ring
  rw [e1, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mP hx0 hx0]

theorem H1 (a g : ℕ → ℝ)
    (ha : ∀ m : ℕ, 1 ≤ m → 0 ≤ a (m + 1) ∧ a (m + 1) ≤ g m - g (m + 1)) :
    ∀ n : ℕ, 1 ≤ n → ∑ p ∈ (range (n + 1)).filter Nat.Prime, a p ≤ g 1 - g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have : (range (1 + 1)).filter Nat.Prime = ∅ := by decide
    rw [this]; simp
  | succ m hm ih =>
    rw [P5]
    obtain ⟨h1, h2⟩ := ha m hm
    split_ifs <;> linarith

theorem P6 (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / (p * ((p : ℝ) - 1)) ≤ 2 := by
  have h := H1 (fun m => log m / (m * ((m : ℝ) - 1)))
    (fun m => (2 + log m) / m) ?_ n hn
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hl : 0 ≤ log n := lN (by exact_mod_cast hn)
    have : 0 ≤ (2 + log n) / n := by positivity
    simp only [Nat.cast_one, log_one, add_zero, div_one] at h
    linarith
  · intro m hm
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine ⟨?_, ?_⟩
    · push_cast
      have : 0 ≤ log ((m : ℝ) + 1) := lN (by linarith)
      have : 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) := by nlinarith
      positivity
    · push_cast
      exact P7 m hm'

/-! ## Mertens' first theorem, lower bound -/

theorem F3 (n : ℕ) (hn : 1 ≤ n) :
    log n - 3 ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : log ((n.factorial : ℕ) : ℝ) ≤
      (n : ℝ) * (∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p +
        ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / (p * ((p : ℝ) - 1))) := by
    rw [E9, ← sum_add_distrib, mS]
    apply sL
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have h := E7 p n hpp
    have hl : 0 ≤ log p := lN (by exact_mod_cast hpp.one_le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have e : (n : ℝ) * (log p / p + log p / (p * ((p : ℝ) - 1))) =
        (n / ((p : ℝ) - 1)) * log p := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    exact mR h hl
  have h1 := F0 n hn
  have h2 := P6 n hn
  have : (n : ℝ) * (log n - 1) ≤ n * (∑ p ∈ (range (n + 1)).filter Nat.Prime,
      log p / p + 2) := by nlinarith
  have := le_of_mul_le_mul_left this hn'
  linarith

/-! ## Mertens' second theorem -/

theorem E8 : log 4 ≤ 3 := by
  have := log_le_sub_one_of_pos (x := 4) (by norm_num)
  linarith

theorem A8 (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p - log n| ≤ 3 := by
  have h1 := F4 n
  have h2 := F3 n hn
  have h3 := E8
  rw [abs_le]; constructor <;> linarith

theorem P3 (l l' E K D : ℝ) (hl : 0 < l) (hll : l ≤ l') (hd : l' - l ≤ 1)
    (hE : |E| ≤ K) (h1 : D ≤ l' / l - 1) (h2 : 1 - l / l' ≤ D) :
    |(l + E) * (1 / l - 1 / l') - D| ≤ (K + 1) * (1 / l - 1 / l') := by
  have hl' : 0 < l' := by linarith
  have ha : 0 ≤ 1 / l - 1 / l' := by
    have := one_div_le_one_div_of_le hl hll
    linarith
  have key : l' / l - 1 - (1 - l / l') ≤ 1 / l - 1 / l' := by
    have e1 : l' / l - 1 - (1 - l / l') = (l' - l) * (l' - l) / (l * l') := by
      field_simp
    have e2 : 1 / l - 1 / l' = (l' - l) / (l * l') := by
      field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have heq : (l + E) * (1 / l - 1 / l') = (1 - l / l') + E * (1 / l - 1 / l') := by
    field_simp
  have hEa : |E * (1 / l - 1 / l')| ≤ K * (1 / l - 1 / l') := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mR hE ha
  rw [abs_le] at hEa ⊢
  rw [heq]
  constructor <;> nlinarith [hEa.1, hEa.2]

theorem P8 (Q g : ℕ → ℝ)
    (h : ∀ n : ℕ, 2 ≤ n → |Q (n + 1) - Q n| ≤ g n - g (n + 1)) :
    ∀ n : ℕ, 2 ≤ n → |Q n - Q 2| ≤ g 2 - g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 := h m hm
    have h2 := abs_sub_le (Q (m + 1)) (Q m) (Q 2)
    linarith

theorem B2 (n : ℕ) (hn : 2 ≤ n) :
    |(∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, log p / p) /
          log ((n + 1 : ℕ) : ℝ) - log (log ((n + 1 : ℕ) : ℝ))) -
      (∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p -
        (∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p) / log n -
          log (log n))| ≤
      4 / log n - 4 / log ((n + 1 : ℕ) : ℝ) := by
  set P := ∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p with hP
  set S := ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p with hS
  set l := log n with hl
  set l' := log ((n + 1 : ℕ) : ℝ) with hl'
  set x : ℝ := if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0 with hx
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlpos : 0 < l := log_pos hn1
  have hn1' : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hll : l ≤ l' := by
    rw [hl, hl', hn1']; exact lL (by linarith) (by linarith)
  have hl'pos : 0 < l' := lt_of_lt_of_le hlpos hll
  have hP1 : ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, (1 : ℝ) / p = P + x := by
    rw [P5]
  have hS1 : ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, log p / p = S + x * l' := by
    rw [P5, hx]
    split_ifs
    · ring
    · ring
  rw [hP1, hS1]
  have e : P + x - (S + x * l') / l' - log l' - (P - S / l - log l) =
      (l + (S - l)) * (1 / l - 1 / l') - (log l' - log l) := by
    field_simp
    ring
  rw [e]
  have hd : l' - l ≤ 1 := by
    rw [hl, hl', ← log_div (by positivity) (by positivity)]
    have := log_le_sub_one_of_pos (x := ((n + 1 : ℕ) : ℝ) / n) (by positivity)
    have e2 : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by rw [hn1']; field_simp; ring
    have e3 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have h1 : log l' - log l ≤ l' / l - 1 := by
    rw [← log_div hl'pos.ne' hlpos.ne']
    exact log_le_sub_one_of_pos (by positivity)
  have h2 : 1 - l / l' ≤ log l' - log l := by
    have := log_le_sub_one_of_pos (x := l / l') (by positivity)
    rw [log_div hlpos.ne' hl'pos.ne'] at this
    linarith
  have hE : |S - l| ≤ 3 := A8 n (by omega)
  have := P3 l l' (S - l) 3 (log l' - log l) hlpos hll hd hE h1 h2
  have e4 : 4 / l - 4 / l' = (3 + 1) * (1 / l - 1 / l') := by ring
  rw [e4]
  exact this

theorem F5 : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log n)| ≤ C := by
  set Q : ℕ → ℝ := fun n =>
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p -
      (∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p) / log n -
        log (log n) with hQ
  have hT := P8 Q (fun n => 4 / log n) (fun n hn => by
    simp only [hQ]
    exact B2 n hn)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨|Q 2| + 4 / log 2 + (1 + 3 / log 2), fun n hn => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : log 2 ≤ log n := lL (by norm_num) hn'
  have hlpos : 0 < log n := lt_of_lt_of_le hlog2 hln
  have h1 := hT n hn
  have h4 : 0 ≤ 4 / log n := by positivity
  have hQn : |Q n| ≤ |Q 2| + 4 / log 2 := by
    have := abs_sub_abs_le_abs_sub (Q n) (Q 2)
    linarith
  set S := ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p with hS
  have hS0 : 0 ≤ S := by
    apply sN
    intro p hp
    have hpp := (mem_filter.1 hp).2
    have : 0 ≤ log p := lN (by exact_mod_cast hpp.one_le)
    positivity
  have hSu : S ≤ log n + 3 := by
    have := F4 n
    have := E8
    linarith
  have hSl : |S / log n| ≤ 1 + 3 / log 2 := by
    rw [abs_of_nonneg (by positivity)]
    have e : S / log n ≤ 1 + 3 / log n := by
      rw [div_le_iff₀ hlpos, add_mul, div_mul_cancel₀ _ hlpos.ne']
      linarith
    have : 3 / log n ≤ 3 / log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hlog2 hln
    linarith
  have e : ∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log n) =
      Q n + S / log n := by
    simp only [hQ, hS]; ring
  rw [e]
  calc |Q n + S / log n| ≤ |Q n| + |S / log n| := abs_add_le _ _
    _ ≤ _ := by linarith


/-! ## Definitions (verbatim from defs.lean) -/

/-- product of the primes indexed by `T` -/
noncomputable def H3 {ι : Type*} (p : ι → ℕ) (T : Finset ι) : ℝ := ∏ i ∈ T, (p i : ℝ)

/-- `1 / φ(∏ T)` -/
noncomputable def H0 {ι : Type*} (p : ι → ℕ) (T : Finset ι) : ℝ :=
  ∏ i ∈ T, 1 / ((p i : ℝ) - 1)

/-- `B = ∑_{d | P, d > 1} 1 / (φ(d) log d)` -/
noncomputable def A7 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
    H0 p T / log (H3 p T)

/-- the sieve coefficients `a(1) = 1`, `a(d) = -1/(B log d)` -/
noncomputable def B4 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (T : Finset ι) : ℝ :=
  if T = ∅ then 1 else -1 / (A7 p * log (H3 p T))

/-- the prime set used for the sieve at scale `n` -/
noncomputable def H2 (n : ℕ) : Finset ℕ :=
  (Ioc (n ^ 4) ⌊exp (√n)⌋₊).filter Nat.Prime


/-! ## Coefficient bounds: elementary real inequalities -/

theorem C1 (t : ℝ) (ht : 0 ≤ t) : exp (t - t ^ 2) ≤ 1 + t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 := one_sub_inv_le_log_of_pos h1
  have h3 : t - t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
    have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
    rw [e, le_div_iff₀ h1]
    nlinarith [mN ht (sq_nonneg t)]
  calc exp (t - t ^ 2) ≤ exp (log (1 + t)) := exp_le_exp.2 (by linarith)
    _ = 1 + t := exp_log h1

theorem C7 : 1 < log 4 ∧ log 4 = 2 * log 2 := by
  have e : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have := log_two_gt_d9
  exact ⟨by rw [e]; linarith, e⟩

theorem C4 (d h : ℝ) (hd : 1 < d) (hh : 0 < h) (J : ℕ) :
    ∑ j ∈ range J, h * d ^ (-(((j : ℝ) + 1) * h)) ≤ 1 / log d := by
  have hl : 0 < log d := log_pos hd
  set v := h * log d with hv
  have hv0 : 0 < v := mP hh hl
  set q := exp (-v) with hq
  have hq0 : 0 < q := eP _
  have hq1 : q < 1 := by
    rw [hq, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hterm : ∀ j : ℕ, d ^ (-(((j : ℝ) + 1) * h)) = q * q ^ j := by
    intro j
    rw [rpow_def_of_pos (by linarith), ← pow_succ', hq, ← exp_nat_mul]
    congr 1
    push_cast
    rw [hv]; ring
  have hsum : ∑ j ∈ range J, q ^ j ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    have : 0 ≤ q ^ J := by positivity
    linarith
  have hqe : q * exp v = 1 := by rw [hq, ← exp_add]; simp
  have hev := add_one_le_exp v
  calc ∑ j ∈ range J, h * d ^ (-(((j : ℝ) + 1) * h))
      = h * q * ∑ j ∈ range J, q ^ j := by
        rw [mS]; exact sC rfl fun j _ => by rw [hterm]; ring
    _ ≤ h * q * (1 / (1 - q)) := by
        apply mL hsum; positivity
    _ ≤ 1 / log d := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hl]
        have : q * (v + 1) ≤ 1 := by nlinarith
        rw [hv] at this
        nlinarith

theorem C6 (S : Finset ℕ) : ∑ q ∈ S, 1 / (q : ℝ) ^ 2 ≤ 2 := by
  have hs := (summable_one_div_nat_pow (p := 2)).2 one_lt_two
  have h1 := hs.sum_le_tsum S (fun _ _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq] at h1
  have := pi_lt_d2
  have hp := pi_pos
  nlinarith

theorem D3 (g : ℕ → ℝ) (Z w : ℕ) (h : Z ≤ w) :
    ∑ q ∈ (Ioc Z w).filter Nat.Prime, g q =
      ∑ q ∈ (range (w + 1)).filter Nat.Prime, g q -
        ∑ q ∈ (range (Z + 1)).filter Nat.Prime, g q := by
  rw [eq_sub_iff_add_eq, sum_filter, sum_filter, sum_filter, add_comm,
    ← Ico_add_one_add_one_eq_Ioc]
  exact sum_range_add_sum_Ico _ (by omega)

/-! ## Products over subsets -/

theorem D2 {ι : Type*} [Fintype ι] (p : ι → ℕ) (x : ℝ) :
    ∑ T : Finset ι, H0 p T * H3 p T ^ x =
      ∏ i, (1 + (p i : ℝ) ^ x * (1 / ((p i : ℝ) - 1))) := by
  rw [prod_one_add, powerset_univ]
  refine sC rfl fun T _ => ?_
  unfold H0 H3
  rw [← finsetProd_rpow _ _ (fun i _ => cN _), ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by ring

theorem D5 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Finset ι → ℝ) :
    ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅), f T =
      ∑ T : Finset ι, f T - f ∅ := by
  rw [filter_ne', sum_erase_eq_sub (mem_univ _)]

theorem D1 {ι : Type*} (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) (T : Finset ι) (hT : T ≠ ∅) :
    2 ≤ H3 p T := by
  classical
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 hT
  unfold H3
  rw [← mul_prod_erase T _ ha]
  have h1 : (1 : ℝ) ≤ ∏ i ∈ T.erase a, (p i : ℝ) := by
    calc (1 : ℝ) = ∏ i ∈ T.erase a, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by
          have := hp i
          exact_mod_cast (by omega : 1 ≤ p i))
  have h2 : (2 : ℝ) ≤ p a := by exact_mod_cast hp a
  nlinarith

theorem C9 {ι : Type*} (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i) (T : Finset ι) :
    0 ≤ H0 p T := by
  unfold H0
  refine pN fun i _ => ?_
  have : (2 : ℝ) ≤ p i := by exact_mod_cast hp i
  have : 0 < (p i : ℝ) - 1 := by linarith
  positivity

theorem B7 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (h : ℝ) (hh : 0 < h) (J : ℕ) :
    ∑ j ∈ range J, h * (∏ i, (1 + (p i : ℝ) ^ (-(((j : ℝ) + 1) * h)) *
        (1 / ((p i : ℝ) - 1))) - 1) ≤ A7 p := by
  unfold A7
  calc ∑ j ∈ range J, h * (∏ i, (1 + (p i : ℝ) ^ (-(((j : ℝ) + 1) * h)) *
        (1 / ((p i : ℝ) - 1))) - 1)
      = ∑ j ∈ range J, h * ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
          H0 p T * H3 p T ^ (-(((j : ℝ) + 1) * h)) := by
        refine sC rfl fun j _ => ?_
        rw [D5, D2]
        simp [H0, H3]
    _ = ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
          H0 p T * ∑ j ∈ range J, h * H3 p T ^ (-(((j : ℝ) + 1) * h)) := by
        simp_rw [mS]
        rw [sum_comm]
        exact sC rfl fun T _ => sC rfl fun j _ => by ring
    _ ≤ ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
          H0 p T / log (H3 p T) := by
        refine sL fun T hT => ?_
        have hT' : T ≠ ∅ := (mem_filter.1 hT).2
        have hd := D1 p hp T hT'
        rw [div_eq_mul_one_div]
        exact mL (C4 _ h (by linarith) hh J)
          (C9 p hp T)

/-! ## Lower bound for the Euler product `E(s)` -/

theorem D6 (q a r : ℝ) (hq : 2 ≤ q) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 - a ≤ r) :
    0 ≤ (1 - a) / q ∧ ((1 - a) / q) ^ 2 ≤ 1 / q ^ 2 ∧ (1 - a) / q ≤ r * (1 / (q - 1)) := by
  refine ⟨dN (by linarith) (by linarith), ?_, ?_⟩
  · rw [div_pow]
    gcongr
    nlinarith
  · rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem B9 (C : ℝ)
    (hC : ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log n)| ≤ C)
    (Z Y : ℕ) (hZ : 4 ≤ Z) (hZY : Z ≤ Y) (s : ℝ) (hs1 : 1 / log Y ≤ s)
    (hs2 : s ≤ 1 / log Z) :
    exp (-(2 * C + 3 + log 4)) / 2 / (s * log Z) ≤
      ∏ q ∈ (Ioc Z Y).filter Nat.Prime, (1 + (q : ℝ) ^ (-s) * (1 / ((q : ℝ) - 1))) := by
  have hZr : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hYr : (Z : ℝ) ≤ Y := by exact_mod_cast hZY
  obtain ⟨hlog4, hlog4e⟩ := C7
  have hL4 : log 4 ≤ log Z := lL (by norm_num) hZr
  have hL : 0 < log Z := by linarith
  have hLY : log Z ≤ log Y := lL (by linarith) hYr
  have hLY0 : 0 < log Y := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hsL : s * log Z ≤ 1 := by rwa [le_div_iff₀ hL] at hs2
  have hs1' : s ≤ 1 := by nlinarith
  have hinv : log Z ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
  have hinvY : 1 / s ≤ log Y := by
    rw [div_le_iff₀ hs0]; rw [div_le_iff₀ (by linarith)] at hs1; linarith
  set w := ⌊exp (1 / s)⌋₊ with hw
  have hexp0 := eP (1 / s)
  have hZexp : (Z : ℝ) ≤ exp (1 / s) := by
    calc (Z : ℝ) = exp (log Z) := (exp_log (by linarith)).symm
      _ ≤ _ := exp_le_exp.2 hinv
  have hexpY : exp (1 / s) ≤ Y := by
    calc exp (1 / s) ≤ exp (log Y) := exp_le_exp.2 hinvY
      _ = Y := exp_log (by linarith)
  have hZw : Z ≤ w := Nat.le_floor hZexp
  have hwY : w ≤ Y := by
    have := Nat.floor_le_floor hexpY
    rw [Nat.floor_natCast] at this
    exact this
  have hwle : (w : ℝ) ≤ exp (1 / s) := Nat.floor_le hexp0.le
  have hwgt : exp (1 / s) < w + 1 := Nat.lt_floor_add_one _
  have hwr : (Z : ℝ) ≤ w := by exact_mod_cast hZw
  have hw0 : (0 : ℝ) < w := by linarith
  have hlogw_le : log w ≤ 1 / s := by
    calc log w ≤ log (exp (1 / s)) := lL hw0 hwle
      _ = 1 / s := log_exp _
  have hlogw_ge : 1 / (2 * s) ≤ log w := by
    set u := exp (1 / (2 * s)) with hu
    have hu2 : 2 ≤ u := by
      have h2 : log 2 ≤ 1 / (2 * s) := by
        rw [show 1 / (2 * s) = (1 / s) / 2 by ring]
        linarith
      calc (2 : ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
        _ ≤ u := exp_le_exp.2 h2
    have hsq : exp (1 / s) = u * u := by
      rw [hu, ← exp_add]; congr 1; field_simp; ring
    have : u ≤ w := by nlinarith
    calc 1 / (2 * s) = log u := (log_exp _).symm
      _ ≤ log w := lL (by positivity) this
  set P := (Ioc Z Y).filter Nat.Prime with hP
  set t : ℕ → ℝ := fun q => if q ≤ w then (1 - s * log q) / q else 0 with ht
  have hpt : ∀ q ∈ P, 0 ≤ t q ∧ t q ^ 2 ≤ 1 / (q : ℝ) ^ 2 ∧
      1 + t q ≤ 1 + (q : ℝ) ^ (-s) * (1 / ((q : ℝ) - 1)) := by
    intro q hq
    have hqp := (mem_filter.1 hq).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
    have hlq : 0 ≤ log q := lN (by linarith)
    have hpow : 0 ≤ (q : ℝ) ^ (-s) * (1 / ((q : ℝ) - 1)) := by
      have : 0 < (q : ℝ) - 1 := by linarith
      positivity
    simp only [ht]
    split_ifs with hqw
    · have hqw' : (q : ℝ) ≤ w := by exact_mod_cast hqw
      have hlqw : log q ≤ log w := lL (by linarith) hqw'
      have hslq : s * log q ≤ 1 := by
        calc s * log q ≤ s * (1 / s) :=
              mL (by linarith) hs0.le
          _ = 1 := by field_simp
      have hslq0 : 0 ≤ s * log q := mN hs0.le hlq
      have hr : 1 - s * log q ≤ (q : ℝ) ^ (-s) := by
        rw [rpow_def_of_pos (by linarith)]
        have := add_one_le_exp (log q * -s)
        linarith
      obtain ⟨a1, a2, a3⟩ := D6 q (s * log q) _ hq2 hslq0 hslq hr
      exact ⟨a1, a2, by linarith⟩
    · refine ⟨le_refl _, by simp, by linarith⟩
  have hprod : exp (∑ q ∈ P, (t q - t q ^ 2)) ≤
      ∏ q ∈ P, (1 + (q : ℝ) ^ (-s) * (1 / ((q : ℝ) - 1))) := by
    rw [exp_sum]
    apply prod_le_prod (fun q _ => (eP _).le)
    intro q hq
    obtain ⟨h0, -, h3⟩ := hpt q hq
    exact (C1 _ h0).trans h3
  have hsq : ∑ q ∈ P, t q ^ 2 ≤ 2 :=
    (sL fun q hq => (hpt q hq).2.1).trans (C6 P)
  have hfilt : P.filter (fun q => q ≤ w) = (Ioc Z w).filter Nat.Prime := by
    ext q
    simp only [hP, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
  have hsumt : ∑ q ∈ P, t q = ∑ q ∈ (Ioc Z w).filter Nat.Prime, (1 : ℝ) / q -
      s * ∑ q ∈ (Ioc Z w).filter Nat.Prime, log q / q := by
    have e1 : ∑ q ∈ P, t q = ∑ q ∈ P.filter (fun q => q ≤ w), (1 - s * log q) / q := by
      exact (sum_filter _ _).symm
    rw [e1, hfilt, mS, ← sD]
    exact sC rfl fun q _ => by ring
  have hsplit := D3 (fun q : ℕ => (1 : ℝ) / q) Z w hZw
  have hCw := hC w (by omega)
  have hCZ := hC Z (by omega)
  rw [abs_le] at hCw hCZ
  have hlogsum : ∑ q ∈ (Ioc Z w).filter Nat.Prime, log q / q ≤ log w + log 4 := by
    refine le_trans ?_ (F4 w)
    apply sum_le_sum_of_subset_of_nonneg
    · apply filter_subset_filter
      intro x hx
      simp only [mem_Ioc] at hx
      simp only [mem_range]; omega
    · intro q hq _
      have h2 := (mem_filter.1 hq).2.two_le
      have : 0 ≤ log q := lN (by exact_mod_cast (by omega : 1 ≤ q))
      positivity
  have hslw : s * (log w + log 4) ≤ 1 + log 4 := by
    have : s * log w ≤ 1 := by
      calc s * log w ≤ s * (1 / s) := mL hlogw_le hs0.le
        _ = 1 := by field_simp
    nlinarith
  have hll : log (1 / (2 * s)) ≤ log (log w) :=
    lL (by positivity) hlogw_ge
  have hkey : log (1 / (2 * s)) - log (log Z) + -(2 * C + 3 + log 4) ≤
      ∑ q ∈ P, (t q - t q ^ 2) := by
    rw [sD, hsumt]
    have := mL hlogsum hs0.le
    linarith
  calc exp (-(2 * C + 3 + log 4)) / 2 / (s * log Z)
      = exp (log (1 / (2 * s)) - log (log Z) + -(2 * C + 3 + log 4)) := by
        rw [exp_add, exp_sub, exp_log (by positivity), exp_log hL]
        field_simp
    _ ≤ exp (∑ q ∈ P, (t q - t q ^ 2)) := exp_le_exp.2 hkey
    _ ≤ _ := hprod

/-! ## Lower bound for `B` -/

theorem C5 (J : ℕ) :
    log ((J : ℝ) + 1) ≤ ∑ j ∈ range J, 1 / ((j : ℝ) + 1) := by
  have h := log_add_one_le_harmonic J
  have e : ((harmonic J : ℚ) : ℝ) = ∑ j ∈ range J, 1 / ((j : ℝ) + 1) := by
    simp [harmonic]
  rw [e] at h
  exact_mod_cast h

theorem B8 (C : ℝ)
    (hC : ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log n)| ≤ C)
    (Z Y : ℕ) (hZ : 4 ≤ Z) (hZY : Z ≤ Y) :
    (exp (-(2 * C + 3 + log 4)) / 2 *
        log ((⌊log Y / log Z⌋₊ : ℝ) + 1) - 1) / log Z ≤
      A7 (fun i : ((Ioc Z Y).filter Nat.Prime) => (i : ℕ)) := by
  set c := exp (-(2 * C + 3 + log 4)) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hZr : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hYr : (Z : ℝ) ≤ Y := by exact_mod_cast hZY
  obtain ⟨hlog4, -⟩ := C7
  have hL4 : log 4 ≤ log Z := lL (by norm_num) hZr
  set L := log Z with hLdef
  have hL : 0 < L := by linarith
  set LY := log Y with hLYdef
  have hLY : L ≤ LY := lL (by linarith) hYr
  have hLY0 : 0 < LY := by linarith
  set J := ⌊LY / L⌋₊ with hJ
  have hJle : (J : ℝ) ≤ LY / L := Nat.floor_le (by positivity)
  set h := 1 / LY with hh
  have hh0 : 0 < h := by positivity
  have hp : ∀ i : ((Ioc Z Y).filter Nat.Prime), 2 ≤ (i : ℕ) :=
    fun i => (mem_filter.1 i.2).2.two_le
  have hB := B7 (fun i : ((Ioc Z Y).filter Nat.Prime) => (i : ℕ)) hp h hh0 J
  have hterm : ∀ j ∈ range J, c / L * (1 / ((j : ℝ) + 1)) - h ≤
      h * (∏ i : ((Ioc Z Y).filter Nat.Prime), (1 + ((i : ℕ) : ℝ) ^ (-(((j : ℝ) + 1) * h)) *
        (1 / (((i : ℕ) : ℝ) - 1))) - 1) := by
    intro j hj
    have hjJ : (j : ℝ) + 1 ≤ J := by
      have := mem_range.1 hj
      exact_mod_cast (by omega : j + 1 ≤ J)
    have hj0 : (0 : ℝ) ≤ j := cN j
    set s := ((j : ℝ) + 1) * h with hs
    have hs1 : 1 / LY ≤ s := by rw [hs, ← hh]; nlinarith
    have hs2 : s ≤ 1 / L := by
      rw [hs, hh, le_div_iff₀ hL]
      have : ((j : ℝ) + 1) ≤ LY / L := hjJ.trans hJle
      rw [le_div_iff₀ hL] at this
      calc (j + 1) * (1 / LY) * L = ((j + 1) * L) / LY := by ring
        _ ≤ LY / LY := by gcongr
        _ = 1 := div_self hLY0.ne'
    have hE := B9 C hC Z Y hZ hZY s hs1 hs2
    rw [prod_coe_sort ((Ioc Z Y).filter Nat.Prime)
      (fun q : ℕ => 1 + (q : ℝ) ^ (-s) * (1 / ((q : ℝ) - 1)))]
    have e : c / L * (1 / ((j : ℝ) + 1)) = h * (c / (s * L)) := by
      rw [hs]; field_simp
    rw [e, ← hc] at *
    rw [mul_sub, mul_one]
    have := mL hE hh0.le
    linarith
  have hsum := sL hterm
  rw [sD, ← mS, sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hharm := C5 J
  have hJh : (J : ℝ) * h ≤ 1 / L := by
    rw [hh, mul_one_div, div_le_div_iff₀ hLY0 hL]
    rw [le_div_iff₀ hL] at hJle
    linarith
  have h1 : c * log ((J : ℝ) + 1) / L ≤ c / L * ∑ j ∈ range J, 1 / ((j : ℝ) + 1) := by
    rw [mul_comm c, mul_div_assoc, mul_comm]
    exact mL hharm (by positivity)
  calc (c * log ((J : ℝ) + 1) - 1) / L = c * log ((J : ℝ) + 1) / L - 1 / L := by ring
    _ ≤ _ := by linarith

/-! ## Upper bound for the twisted Euler product -/

theorem D0 (q x lq ly : ℝ) (hq : 2 ≤ q) (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (hly : 0 < ly)
    (hxl : x * ly ≤ 2 * lq) :
    exp x * (1 / (q - 1)) ≤ 1 / q + 2 * (1 / q ^ 2) + 4 * exp 2 / ly * (lq / q) := by
  set u := exp x with hu
  set E := exp 2 with hE
  have hE0 : 0 < E := eP 2
  have hu1 : 1 ≤ u := by rw [hu]; exact one_le_exp hx0
  have huE : u ≤ E := exp_le_exp.2 hx2
  have hA : u - 1 ≤ x * E := by
    have h1 := add_one_le_exp (-x)
    have h2 : exp (-x) * u = 1 := by rw [hu, ← exp_add]; simp
    have h3 : (1 - x) * u ≤ 1 := by nlinarith [eP x]
    nlinarith
  have hxlq : x ≤ 2 * lq / ly := by rw [le_div_iff₀ hly]; exact hxl
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 1 / (q - 1) ≤ 1 / q + 2 * (1 / q ^ 2) := by
    have e : 1 / q + 2 * (1 / q ^ 2) = (q + 2) / q ^ 2 := by field_simp
    rw [e, div_le_div_iff₀ hq1 (by positivity)]
    nlinarith
  have hb : (u - 1) * (1 / (q - 1)) ≤ 2 * (u - 1) / q := by
    rw [mul_one_div, div_le_div_iff₀ hq1 hq0]
    nlinarith
  have hc : 2 * (u - 1) / q ≤ 4 * E / ly * (lq / q) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq0]
    have : x * E ≤ 2 * lq / ly * E := mR hxlq hE0.le
    calc 2 * (u - 1) ≤ 2 * (2 * lq / ly * E) := by linarith
      _ = 4 * E / ly * lq := by ring
  calc u * (1 / (q - 1)) = 1 / (q - 1) + (u - 1) * (1 / (q - 1)) := by ring
    _ ≤ _ := by linarith

theorem C0 (C : ℝ)
    (hC : ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ (range (n + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log n)| ≤ C)
    (Z Y : ℕ) (hZ : 4 ≤ Z) (hZY : Z ≤ Y) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / log Y) :
    ∏ i : ((Ioc Z Y).filter Nat.Prime), (1 + ((i : ℕ) : ℝ) ^ γ * (1 / (((i : ℕ) : ℝ) - 1))) ≤
      exp (2 * C + 4 + 8 * exp 2) * (log Y / log Z) := by
  have hZr : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hYr : (Z : ℝ) ≤ Y := by exact_mod_cast hZY
  obtain ⟨hlog4, -⟩ := C7
  have hL4 : log 4 ≤ log Z := lL (by norm_num) hZr
  set L := log Z with hLdef
  have hL : 0 < L := by linarith
  set LY := log Y with hLYdef
  have hLY : L ≤ LY := lL (by linarith) hYr
  have hLY0 : 0 < LY := by linarith
  set P := (Ioc Z Y).filter Nat.Prime with hP
  set E := exp 2 with hE
  have hnn : ∀ i : P, 0 ≤ ((i : ℕ) : ℝ) ^ γ * (1 / (((i : ℕ) : ℝ) - 1)) := by
    intro i
    have : (2 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast (mem_filter.1 i.2).2.two_le
    have : 0 < ((i : ℕ) : ℝ) - 1 := by linarith
    positivity
  refine (prod_one_add_le_exp_sum _ hnn).trans ?_
  rw [sum_coe_sort P (fun q : ℕ => (q : ℝ) ^ γ * (1 / ((q : ℝ) - 1)))]
  have hpt : ∀ q ∈ P, (q : ℝ) ^ γ * (1 / ((q : ℝ) - 1)) ≤
      1 / (q : ℝ) + 2 * (1 / (q : ℝ) ^ 2) + 4 * E / LY * (log q / q) := by
    intro q hq
    have hmem := mem_filter.1 hq
    have hqY : (q : ℝ) ≤ Y := by exact_mod_cast (mem_Ioc.1 hmem.1).2
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hmem.2.two_le
    have hlq : 0 ≤ log q := lN (by linarith)
    have hlqY : log q ≤ LY := lL (by linarith) hqY
    rw [rpow_def_of_pos (by linarith)]
    have hγl : γ * LY ≤ 2 := by rwa [le_div_iff₀ hLY0] at hγ
    apply D0 q _ (log q) LY hq2 (mN hlq hγ0) _ hLY0
    · nlinarith
    · nlinarith
  refine exp_le_exp.2 (sL hpt) |>.trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mS, ← mS]
  have hsplit := D3 (fun q : ℕ => (1 : ℝ) / q) Z Y hZY
  have hCY := hC Y (by omega)
  have hCZ := hC Z (by omega)
  rw [abs_le] at hCY hCZ
  have hsq := C6 P
  have hlogsum : ∑ q ∈ P, log q / q ≤ 2 * LY := by
    refine le_trans ?_ ((F4 Y).trans (by linarith))
    apply sum_le_sum_of_subset_of_nonneg
    · apply filter_subset_filter
      intro x hx
      simp only [mem_Ioc] at hx
      simp only [mem_range]; omega
    · intro q hq _
      have h2 := (mem_filter.1 hq).2.two_le
      have : 0 ≤ log q := lN (by exact_mod_cast (by omega : 1 ≤ q))
      positivity
  have hE0 : 0 < E := eP 2
  have h3 : 4 * E / LY * ∑ q ∈ P, log q / q ≤ 8 * E := by
    calc 4 * E / LY * ∑ q ∈ P, log q / q ≤ 4 * E / LY * (2 * LY) :=
          mL hlogsum (by positivity)
      _ = 8 * E := by field_simp; ring
  calc exp (∑ q ∈ P, 1 / (q : ℝ) + 2 * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 +
        4 * E / LY * ∑ q ∈ P, log q / q)
      ≤ exp (log LY - log L + (2 * C + 4 + 8 * E)) := by
        apply exp_le_exp.2
        rw [hP, hsplit]
        rw [hP] at hsq h3
        linarith
    _ = exp (2 * C + 4 + 8 * E) * (LY / L) := by
        rw [exp_add, exp_sub, exp_log hLY0, exp_log hL]; ring

/-! ## The twisted absolute coefficient sum -/

theorem D7 (B ld D φ LY E2 : ℝ) (hB : 0 < B) (hld : 0 < ld) (hD : 0 ≤ D) (hφ : 0 ≤ φ)
    (hLY : 0 < LY) (hE2 : 0 ≤ E2) (h : D ≤ E2 ∨ LY ≤ ld) :
    1 / (B * ld) * D * φ ≤ E2 / B * (φ / ld) + 1 / (B * LY) * (φ * D) := by
  have hBld : 0 < B * ld := mP hB hld
  have h2 : 0 ≤ 1 / (B * LY) * (φ * D) := by positivity
  have h3 : 0 ≤ E2 / B * (φ / ld) := by positivity
  rcases h with h | h
  · have h1 : 1 / (B * ld) * D * φ ≤ E2 / B * (φ / ld) := by
      calc 1 / (B * ld) * D * φ ≤ 1 / (B * ld) * E2 * φ := by gcongr
        _ = E2 / B * (φ / ld) := by field_simp
    linarith
  · have h1 : 1 / (B * ld) * D * φ ≤ 1 / (B * LY) * (φ * D) := by
      rw [mul_assoc, mul_comm D φ]
      gcongr
    linarith

theorem D4 {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (LY : ℝ) (hLY : 0 < LY) (hB : 0 < A7 p) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / LY) :
    ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ γ * H0 p T ≤
      exp 2 + (∏ i, (1 + (p i : ℝ) ^ γ * (1 / ((p i : ℝ) - 1)))) / (A7 p * LY) := by
  set B := A7 p with hBdef
  have hγ' : γ * LY ≤ 2 := by rwa [le_div_iff₀ hLY] at hγ
  have hterm : ∀ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
      |B4 p T| * H3 p T ^ γ * H0 p T ≤
        exp 2 / B * (H0 p T / log (H3 p T)) +
          1 / (B * LY) * (H0 p T * H3 p T ^ γ) := by
    intro T hT
    have hT' : T ≠ ∅ := (mem_filter.1 hT).2
    have hd := D1 p hp T hT'
    have hld : 0 < log (H3 p T) := log_pos (by linarith)
    have ha : |B4 p T| = 1 / (B * log (H3 p T)) := by
      rw [B4, if_neg hT', abs_div, abs_neg, abs_one, abs_of_pos (mP hB hld)]
    rw [ha]
    have hD : 0 ≤ H3 p T ^ γ := rpow_nonneg (by linarith) _
    apply D7 _ _ _ _ _ _ hB hld hD (C9 p hp T) hLY (eP 2).le
    by_cases hc : log (H3 p T) ≤ LY
    · left
      rw [rpow_def_of_pos (by linarith)]
      apply exp_le_exp.2
      nlinarith
    · right; linarith
  refine (sL hterm).trans ?_
  rw [sum_add_distrib, ← mS, ← mS,
    D5 (fun T => H0 p T * H3 p T ^ γ), D2]
  have hBsum : ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
      H0 p T / log (H3 p T) = B := rfl
  have he : H0 p ∅ * H3 p ∅ ^ γ = 1 := by simp [H0, H3]
  rw [hBsum, he, div_mul_cancel₀ _ hB.ne', mul_sub, mul_one, one_div_mul_eq_div]
  have : 0 < 1 / (B * LY) := by positivity
  linarith

/-! ## Final asymptotic bookkeeping -/

theorem C8 (y : ℝ) (hy : 256 ≤ y) : log y ≤ y / 8 := by
  have hy0 : 0 < y := by linarith
  have hs := sqrt_pos.2 hy0
  have h1 := log_le_sub_one_of_pos hs
  rw [log_sqrt hy0.le] at h1
  have h16 : 16 ≤ √y := by
    rw [show (16 : ℝ) = √256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hy
  have hsq := mul_self_sqrt hy0.le
  nlinarith

theorem C3 (c l X : ℝ) (hc : 0 < c) (hl : 256 ≤ l) (hl8c : 8 / c ≤ l)
    (hX : l / 2 - 3 - l / 8 ≤ X) : c / 32 ≤ (c * X - 1) / (4 * l) := by
  have hcl : 8 ≤ c * l := by rwa [div_le_iff₀ hc, mul_comm] at hl8c
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem C2 (F K B b0 LY L : ℝ) (hb0 : 0 < b0) (hB : b0 ≤ B) (hLY : 0 < LY) (hL : 0 < L)
    (hF : F ≤ K * (LY / L)) (hK : K / b0 ≤ L) : F / (B * LY) ≤ 1 := by
  have hB0 : 0 < B := by linarith
  rw [div_le_iff₀ hb0] at hK
  have hK' : K ≤ B * L := by nlinarith
  rw [div_le_one (mP hB0 hLY)]
  calc F ≤ K * (LY / L) := hF
    _ ≤ B * L * (LY / L) := mR hK' (by positivity)
    _ = B * LY := by field_simp

/-- the analytic input: `B ≍ 1` and the twisted absolute coefficient sum is bounded -/
theorem D8 : ∃ b0 K1 : ℝ, 0 < b0 ∧ 0 ≤ K1 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    b0 ≤ A7 (fun i : H2 n => (i : ℕ)) ∧
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 / log (⌊exp (√n)⌋₊ : ℕ) →
      ∑ T ∈ (univ : Finset (Finset (H2 n))).filter (fun T => T ≠ ∅),
        |B4 (fun i : H2 n => (i : ℕ)) T| *
          H3 (fun i : H2 n => (i : ℕ)) T ^ γ *
          H0 (fun i : H2 n => (i : ℕ)) T ≤ K1 := by
  obtain ⟨C, hC⟩ := F5
  set c := exp (-(2 * C + 3 + log 4)) / 2 with hc
  have hc0 : 0 < c := by positivity
  set K := exp (2 * C + 4 + 8 * exp 2) with hK
  set b0 := c / 32 with hb0
  have hb00 : 0 < b0 := by positivity
  refine ⟨b0, exp 2 + 1, hb00, by positivity, ?_⟩
  set A := max (max 256 (8 / c)) (K / b0) with hA
  refine ⟨⌈exp A⌉₊ + 2, fun n hn => ?_⟩
  have hnA : exp A ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈exp A⌉₊ ≤ n))
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (eP _) hnA
  set l := log n with hl
  have hlA : A ≤ l := by
    rw [← log_exp A]; exact lL (eP _) hnA
  have hl256 : 256 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlA
  have hl8c : 8 / c ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlA
  have hlK : K / b0 ≤ l := le_trans (le_max_right _ _) hlA
  set x := √n with hx
  have hxpos : 0 < x := sqrt_pos.2 hn0
  have hxl : log x = l / 2 := by rw [hx, log_sqrt hn0.le]
  have hxexp : x = exp (l / 2) := by rw [← hxl, exp_log hxpos]
  have hquad := quadratic_le_exp_of_nonneg (x := l / 2) (by linarith)
  rw [← hxexp] at hquad
  have hx4l : 4 * l ≤ x := by nlinarith
  have hx2 : 2 ≤ x := by linarith
  set Y := ⌊exp x⌋₊ with hY
  have hex2 : 2 ≤ exp x := by have := add_one_le_exp x; linarith
  have hYgt : exp x < Y + 1 := Nat.lt_floor_add_one _
  have hY1 : exp x / 2 ≤ Y := by linarith
  have hlog2 := log_two_lt_d9
  have hlogY : x / 2 ≤ log Y := by
    have h := lL (by positivity) hY1
    rw [log_div (eP x).ne' (by norm_num), log_exp] at h
    linarith
  have hZ4 : 4 ≤ n ^ 4 := by
    have : 2 ≤ n := by omega
    calc 4 ≤ 2 ^ 4 := by norm_num
      _ ≤ n ^ 4 := Nat.pow_le_pow_left this 4
  have hnexp : (n : ℝ) = exp l := (exp_log hn0).symm
  have hZY : n ^ 4 ≤ Y := by
    apply Nat.le_floor
    push_cast
    rw [hnexp, ← exp_nat_mul]
    exact exp_le_exp.2 (by push_cast; linarith)
  have hLZ : log ((n ^ 4 : ℕ) : ℝ) = 4 * l := by
    have e : log ((n : ℝ) ^ 4) = 4 * log n := by rw [log_pow]; norm_num
    push_cast; rw [e]
  have hLYpos : 0 < log Y := by linarith
  -- part 1
  have hBl := B8 C hC (n ^ 4) Y hZ4 hZY
  rw [hLZ] at hBl
  have hJ : log (Y : ℝ) / (4 * l) <
      (⌊log (Y : ℝ) / (4 * l)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogJ : l / 2 - 3 - l / 8 ≤
      log ((⌊log (Y : ℝ) / (4 * l)⌋₊ : ℝ) + 1) := by
    have h1 : x / (8 * l) ≤ log (Y : ℝ) / (4 * l) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 := lL (by positivity) (h1.trans hJ.le)
    rw [log_div hxpos.ne' (by positivity), log_mul (by norm_num) (by positivity),
      hxl] at h2
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have h3 := C8 l hl256
    linarith
  have hB : b0 ≤ A7 (fun i : ((Ioc (n ^ 4) Y).filter Nat.Prime) => (i : ℕ)) :=
    (C3 c l _ hc0 hl256 hl8c hlogJ).trans hBl
  refine ⟨hB, fun γ hγ0 hγ => ?_⟩
  -- part 2
  have hp : ∀ i : ((Ioc (n ^ 4) Y).filter Nat.Prime), 2 ≤ (i : ℕ) :=
    fun i => (mem_filter.1 i.2).2.two_le
  have hS := D4 (fun i : ((Ioc (n ^ 4) Y).filter Nat.Prime) => (i : ℕ)) hp
    (log (Y : ℝ)) hLYpos (lt_of_lt_of_le hb00 hB) γ hγ0 hγ
  have hF := C0 C hC (n ^ 4) Y hZ4 hZY γ hγ0 hγ
  rw [hLZ] at hF
  have h2 := C2 _ K _ b0 (log (Y : ℝ)) (4 * l) hb00 hB hLYpos (by positivity) hF
    (by linarith)
  exact hS.trans (by linarith)

theorem E3 (a b : ℕ) (hab : Nat.Coprime a b) (A B : ℕ → ℝ) :
    ∑ t ∈ range (a * b), A (t % a) * B (t % b)
      = (∑ x ∈ range a, A x) * (∑ y ∈ range b, B y) := by
  rw [sum_mul_sum, ← sum_product']
  have hinj : Set.InjOn (fun t => (t % a, t % b)) (range (a * b) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hxy.1, hxy.2⟩
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
  have himg : (range (a * b)).image (fun t => (t % a, t % b))
      = range a ×ˢ range b := by
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_image, mem_range] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
      simp only [mem_product, mem_range]
      exact ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩
    · rw [card_image_of_injOn hinj, card_product]
      simp
  rw [← himg, sum_image hinj]

theorem E1 {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (g : ι → ℕ → ℝ) (U : Finset ι) :
    ∑ t ∈ range (∏ i ∈ U, p i), ∏ i ∈ U, g i (t % p i)
      = ∏ i ∈ U, ∑ j ∈ range (p i), g i j := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcop : Nat.Coprime (p a) (∏ i ∈ s, p i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      rw [Nat.coprime_primes (hp a) (hp i)]
      intro h
      exact ha (hinj h ▸ hi)
    have key : ∀ t, ∏ i ∈ insert a s, g i (t % p i)
        = g a (t % p a) * (fun y => ∏ i ∈ s, g i (y % p i)) (t % ∏ i ∈ s, p i) := by
      intro t
      rw [prod_insert ha]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [Nat.mod_mod_of_dvd _ (dvd_prod_of_mem p hi)]
    rw [sC rfl (fun t _ => key t), prod_insert ha, prod_insert ha,
      E3 _ _ hcop (g a) (fun y => ∏ i ∈ s, g i (y % p i)), ih]

theorem E4 (F : ℕ → ℝ) (m : ℕ) (hper : ∀ t, F (t + m) = F t) (c : ℕ) :
    ∑ t ∈ range m, F (t + c) = ∑ t ∈ range m, F t := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := sum_range_succ (fun t => F (t + c)) m
    have h2 := sum_range_succ' (fun t => F (t + c)) m
    have h3 : F (m + c) = F (0 + c) := by rw [add_comm m c, hper, zero_add]
    have h4 : ∑ t ∈ range m, F (t + (c + 1))
        = ∑ t ∈ range m, F (t + 1 + c) := by
      apply sC rfl
      intro t _
      congr 1
      omega
    rw [h4]
    linarith

theorem E0 (F : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (C : ℝ)
    (hper : ∀ t, F (t + m) = F t) (hF : ∀ t, |F t| ≤ 1) (hC : |C| ≤ 1)
    (hS : ∑ t ∈ range m, F t = m * C) (T : ℕ) :
    |∑ t ∈ range T, F (t + 1) - T * C| ≤ 2 * m := by
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases hT : T < m
    · have h1 : |∑ t ∈ range T, F (t + 1)| ≤ T := by
        calc |∑ t ∈ range T, F (t + 1)|
            ≤ ∑ t ∈ range T, |F (t + 1)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ range T, (1 : ℝ) := sL (fun t _ => hF _)
          _ = T := by simp
      have h2 : |(T : ℝ) * C| ≤ T := by
        rw [abs_mul, Nat.abs_cast]
        have : (0 : ℝ) ≤ T := cN T
        nlinarith [aN C]
      have h3 : (T : ℝ) ≤ m := by exact_mod_cast hT.le
      calc |∑ t ∈ range T, F (t + 1) - T * C|
          ≤ |∑ t ∈ range T, F (t + 1)| + |(T : ℝ) * C| := abs_sub _ _
        _ ≤ 2 * m := by linarith
    · push Not at hT
      obtain ⟨k, rfl⟩ : ∃ k, T = k + m := ⟨T - m, by omega⟩
      have hk := ih k (by omega)
      rw [sum_range_add]
      have h5 : ∑ x ∈ range m, F (k + x + 1) = m * C := by
        rw [← hS, ← E4 F m hper (k + 1)]
        apply sC rfl
        intro t _
        congr 1
        omega
      rw [h5]
      push_cast
      have e : ∑ x ∈ range k, F (x + 1) + m * C - (k + m) * C
          = ∑ x ∈ range k, F (x + 1) - k * C := by ring
      rw [e]
      exact hk

theorem D9 {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (U : Finset ι) (g : ι → ℕ → ℝ) (hg : ∀ i j, |g i j| ≤ 1) (T : ℕ) :
    |∑ t ∈ range T, ∏ i ∈ U, g i ((t + 1) % p i)
      - T * ∏ i ∈ U, ((1 : ℝ) / p i * ∑ j ∈ range (p i), g i j)| ≤ 2 * ∏ i ∈ U, (p i : ℝ) := by
  have hm : 0 < ∏ i ∈ U, p i := prod_pos (fun i _ => (hp i).pos)
  have hper : ∀ t, (fun t => ∏ i ∈ U, g i (t % p i)) (t + ∏ i ∈ U, p i)
      = (fun t => ∏ i ∈ U, g i (t % p i)) t := by
    intro t
    simp only
    apply prod_congr rfl
    intro i hi
    obtain ⟨k, hk⟩ := dvd_prod_of_mem p hi
    rw [hk, Nat.add_mul_mod_self_left]
  have hF : ∀ t, |(fun t => ∏ i ∈ U, g i (t % p i)) t| ≤ 1 := by
    intro t
    simp only
    rw [abs_prod]
    exact prod_le_one (fun _ _ => aN _) (fun i _ => hg _ _)
  have hC : |∏ i ∈ U, ((1 : ℝ) / p i * ∑ j ∈ range (p i), g i j)| ≤ 1 := by
    rw [abs_prod]
    apply prod_le_one (fun _ _ => aN _)
    intro i _
    have hpi : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
    have hs : |∑ j ∈ range (p i), g i j| ≤ p i := by
      calc |∑ j ∈ range (p i), g i j|
          ≤ ∑ j ∈ range (p i), |g i j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range (p i), (1 : ℝ) := sL (fun j _ => hg _ _)
        _ = p i := by simp
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / p i)]
    calc 1 / (p i : ℝ) * |∑ j ∈ range (p i), g i j| ≤ 1 / p i * p i := by
          gcongr
      _ = 1 := by field_simp
  have hS : ∑ t ∈ range (∏ i ∈ U, p i), (fun t => ∏ i ∈ U, g i (t % p i)) t
      = ((∏ i ∈ U, p i : ℕ) : ℝ)
        * ∏ i ∈ U, ((1 : ℝ) / p i * ∑ j ∈ range (p i), g i j) := by
    simp only
    rw [E1 p hp hinj g U, Nat.cast_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hpi : (p i : ℝ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
    field_simp
  have h := E0 (fun t => ∏ i ∈ U, g i (t % p i)) _ hm _ hper hF hC hS T
  rw [Nat.cast_prod] at h
  exact h

theorem G2 (y : ℝ) (hy : 0 ≤ y) : y ^ 3 / 27 ≤ exp y := by
  have h := add_one_le_exp (y / 3)
  have he : exp y = exp (y / 3) ^ 3 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [he]
  calc y ^ 3 / 27 = (y / 3) ^ 3 := by ring
    _ ≤ (y / 3 + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ ≤ exp (y / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h 3

theorem F8 (x s C k S2 : ℝ) (hx : 100 ≤ x) (hs0 : 0 ≤ s) (hs : s ≤ x) (hC0 : 0 ≤ C)
    (hC : C ≤ x) (hk0 : 0 ≤ k) (hk : k ≤ (x + 1) / 10) (hS0 : 0 ≤ S2)
    (hS : S2 ≤ 2 * (s + C) / (x ^ 4 - 1)) : 4 * k ^ 2 * S2 ≤ 1 / 40 := by
  have hx2 : 100 * x ≤ x ^ 2 := by nlinarith
  have hx4 : 10000 * x ^ 2 ≤ x ^ 4 := by nlinarith
  have hpos : 0 < x ^ 4 - 1 := by nlinarith
  have h1 : S2 * (x ^ 4 - 1) ≤ 2 * (s + C) := (le_div_iff₀ hpos).mp hS
  have h2 : S2 * x ^ 4 ≤ 8 * x := by
    nlinarith [mN hS0 (by nlinarith : (0:ℝ) ≤ x ^ 4 - 2)]
  have h3 : S2 * x ^ 3 ≤ 8 := by
    have e : S2 * x ^ 4 = x * (S2 * x ^ 3) := by ring
    rw [e] at h2
    have hxp : 0 < x := by linarith
    nlinarith
  have h4 : S2 * x ^ 2 ≤ 8 / 100 := by
    have e : S2 * x ^ 3 = x * (S2 * x ^ 2) := by ring
    rw [e] at h3
    have hS2x : 0 ≤ S2 * x ^ 2 := by positivity
    nlinarith
  have hk2 : k ^ 2 ≤ ((x + 1) / 10) ^ 2 := pow_le_pow_left₀ hk0 hk 2
  have hk3 : ((x + 1) / 10) ^ 2 ≤ x ^ 2 / 25 := by nlinarith
  have h5 : 4 * k ^ 2 * S2 ≤ 4 * (x ^ 2 / 25) * S2 :=
    mR (by linarith) hS0
  nlinarith

theorem G8 (x k lg : ℝ) (hx : 100 ≤ x) (hk0 : 0 ≤ k) (hk : k ≤ (x + 1) / 10)
    (hlg : 1 ≤ lg) : 0 ≤ k * (x / 8) / ((x ^ 4 - 1) * lg) ∧
      k * (x / 8) / ((x ^ 4 - 1) * lg) ≤ 1 / 80 := by
  have hx2 : 100 * x ≤ x ^ 2 := by nlinarith
  have hx4 : 10000 * x ^ 2 ≤ x ^ 4 := by nlinarith
  have hd : 0 < x ^ 4 - 1 := by nlinarith
  have hQ : 0 < (x ^ 4 - 1) * lg := mP hd (by linarith)
  refine ⟨dN (by positivity) hQ.le, ?_⟩
  rw [div_le_iff₀ hQ]
  have h1 : x ^ 4 - 1 ≤ (x ^ 4 - 1) * lg := by nlinarith [mL hlg hd.le]
  have h2 : k * (x / 8) ≤ (x + 1) / 10 * (x / 8) :=
    mR hk (by linarith)
  nlinarith

theorem G3 (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1 / 80) : exp v - 1 ≤ 1 / 40 := by
  have hm := add_one_le_exp (-v)
  have hprod : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
  have hE0 : 0 < exp v := eP v
  have hA : exp v * (1 - v) ≤ 1 := by
    nlinarith [mL (by linarith : 1 - v ≤ exp (-v)) hE0.le]
  have hB : exp v * (79 / 80) ≤ 1 := by
    nlinarith [mL (by linarith : (79 / 80 : ℝ) ≤ 1 - v) hE0.le]
  have hC : exp v * v ≤ exp v * (1 / 80) := mL h1 hE0.le
  nlinarith

theorem F7 (x s L k K1 B b0 : ℝ) (hs : 3 ≤ s) (hx : x = s ^ 2) (hL0 : 0 < L)
    (hL : L ≤ s) (hK1 : 0 ≤ K1) (hb0 : 0 < b0) (hB : b0 ≤ B) (hk0 : 0 ≤ k)
    (hk : k ≤ b0 / (64 * (K1 + 1)) * (x + 1)) :
    -((1 / L) * (x / 8)) + k * (1 / L) * K1 / B ≤ -(s / 16) := by
  have hBp : 0 < B := by linarith
  have hx9 : 9 ≤ x := by nlinarith
  have hk' : k * (64 * (K1 + 1)) ≤ b0 * (x + 1) := by
    have := mR hk (by positivity : (0:ℝ) ≤ 64 * (K1 + 1))
    have e : b0 / (64 * (K1 + 1)) * (x + 1) * (64 * (K1 + 1)) = b0 * (x + 1) := by
      field_simp
    linarith
  have hq1 : k * K1 / B ≤ k * K1 / b0 :=
    div_le_div_of_nonneg_left (mN hk0 hK1) hb0 hB
  have hq2 : k * K1 / b0 ≤ (x + 1) / 64 := by
    rw [div_le_iff₀ hb0]
    nlinarith
  have e : -((1 / L) * (x / 8)) + k * (1 / L) * K1 / B = (-(x / 8) + k * K1 / B) / L := by
    field_simp
  rw [e, div_le_iff₀ hL0]
  nlinarith [mL hL (by linarith : (0:ℝ) ≤ s)]

theorem G6 (s : ℝ) (hs : 624 ≤ s) : exp (-(s / 16)) ≤ 1 / 40 := by
  have h1 : exp (-(s / 16)) * exp (s / 16) = 1 := by rw [← exp_add]; simp
  have h2 : 40 ≤ exp (s / 16) := by linarith [add_one_le_exp (s / 16)]
  have h3 := mL h2 (eP (-(s / 16))).le
  linarith

theorem F6 (s x k K1 E : ℝ) (hs : 110592 * (1 + K1) ^ 2 ≤ s) (hs1 : 1 ≤ s)
    (hx : x = s ^ 2) (hk0 : 0 ≤ k) (hk : k ≤ (x + 1) / 10) (hK1 : 0 ≤ K1) (hE : 0 ≤ E)
    (hE2 : E ≤ exp (-(s / 8))) : k * (2 * (2 * (1 + K1) ^ 2 * E)) ≤ 1 / 10 := by
  set c := (1 + K1) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set F := exp (s / 8) with hFdef
  have hF0 : 0 < F := eP _
  have hF1 : (s / 8) ^ 3 / 27 ≤ F := G2 (s / 8) (by linarith)
  have hx1 : x + 1 ≤ 2 * s ^ 2 := by nlinarith
  have h8 : 8 * c * s ^ 2 ≤ s ^ 3 / 13824 := by
    nlinarith [mR hs (sq_nonneg s)]
  have hF : (x + 1) * (4 * c) ≤ F := by
    nlinarith [mR hx1 (by positivity : (0:ℝ) ≤ 4 * c)]
  have hEF : E * F ≤ 1 := by
    have h := mR hE2 hF0.le
    have e : exp (-(s / 8)) * F = 1 := by rw [hFdef, ← exp_add]; simp
    linarith
  have hk4 : k * (4 * c) ≤ (x + 1) / 10 * (4 * c) := mR hk (by positivity)
  calc k * (2 * (2 * c * E)) = (k * (4 * c)) * E := by ring
    _ ≤ ((x + 1) / 10 * (4 * c)) * E := mR hk4 hE
    _ ≤ (F / 10) * E := mR (by linarith) hE
    _ ≤ 1 / 10 := by nlinarith

theorem G1 (x k lg : ℝ) (hx : 100 ≤ x) (hk0 : 0 ≤ k) (hk : k ≤ (x + 1) / 10)
    (hlg : 1 ≤ lg) : k * (2 * (2 * (2 * (x / 8) / ((x ^ 4 - 1) * lg)) ^ 2)) ≤ 1 / 10 := by
  have hx2 : 100 * x ≤ x ^ 2 := by nlinarith
  have hx4 : 10000 * x ^ 2 ≤ x ^ 4 := by nlinarith
  have hd : 0 < x ^ 4 - 1 := by nlinarith
  set Q := (x ^ 4 - 1) * lg with hQdef
  have hQ : 0 < Q := mP hd (by linarith)
  have hQ1 : x ^ 4 - 1 ≤ Q := by nlinarith [mL hlg hd.le]
  set η := 2 * (x / 8) / Q with hη
  have hη0 : 0 ≤ η := dN (by linarith) hQ.le
  have hηQ : η * Q = 2 * (x / 8) := div_mul_cancel₀ _ hQ.ne'
  have hη1 : η * (x + 1) ≤ 1 := by
    have h : (η * (x + 1)) * Q ≤ 1 * Q := by
      have e : (η * (x + 1)) * Q = (x / 4) * (x + 1) := by
        rw [show (η * (x + 1)) * Q = (η * Q) * (x + 1) by ring, hηQ]; ring
      rw [e]; nlinarith
    exact le_of_mul_le_mul_right h hQ
  have hη2 : η ≤ 1 / 4 := by nlinarith
  have hk' : k * η ^ 2 ≤ (x + 1) / 10 * η ^ 2 := mR hk (by positivity)
  have e2 : (x + 1) / 10 * η ^ 2 = η * (η * (x + 1)) / 10 := by ring
  have h3 : η * (η * (x + 1)) ≤ η * 1 := mL hη1 hη0
  nlinarith

theorem F9 (x T : ℝ) (k : ℕ) (hx : 300 ≤ x) (hk : (k : ℝ) ≤ (x + 1) / 10)
    (hT : exp x - 1 ≤ T) :
    ((k : ℝ) + 1) * (2 * (exp (x / 8) ^ 2 * 2 ^ k) ^ 2 / T) ≤ 1 / 10 := by
  have h2k : (2 : ℝ) ^ k ≤ exp k := by
    calc (2 : ℝ) ^ k ≤ exp 1 ^ k :=
          pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) k
      _ = exp k := by rw [← exp_nat_mul]; simp
  set G := exp (x / 2 + 2 * k) with hG
  set H := exp (x / 2 - 2 * k) with hH
  have hP : (exp (x / 8) ^ 2 * 2 ^ k) ^ 2 ≤ G := by
    calc (exp (x / 8) ^ 2 * 2 ^ k) ^ 2 ≤ (exp (x / 8) ^ 2 * exp k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mL h2k (by positivity)) 2
      _ = G := by
          rw [hG, show x / 2 + 2 * (k : ℝ) = (x / 8 + x / 8 + k) + (x / 8 + x / 8 + k) by ring]
          simp only [exp_add]; ring
  have hGH : G * H = exp x := by
    rw [hG, hH, ← exp_add]; congr 1; ring
  have hk0 : (0 : ℝ) ≤ k := cN k
  have hH1 : x ^ 3 / 1728 ≤ H := by
    have h := G2 (x / 4) (by linarith)
    have h' : exp (x / 4) ≤ H := exp_le_exp.mpr (by linarith)
    have e : (x / 4) ^ 3 / 27 = x ^ 3 / 1728 := by ring
    linarith
  have hx2 : 300 * x ≤ x ^ 2 := by nlinarith
  have hx3 : 300 * x ^ 2 ≤ x ^ 3 := by nlinarith
  have hH2 : 40 * (k + 1) ≤ H := by nlinarith
  have hG0 : 0 < G := eP _
  have hex : 2 ≤ exp x := by linarith [add_one_le_exp x]
  have hTp : 0 < T := by linarith
  rw [show ((k : ℝ) + 1) * (2 * (exp (x / 8) ^ 2 * 2 ^ k) ^ 2 / T)
      = ((k : ℝ) + 1) * (2 * (exp (x / 8) ^ 2 * 2 ^ k) ^ 2) / T by ring,
    div_le_iff₀ hTp]
  have h1 : ((k : ℝ) + 1) * (2 * (exp (x / 8) ^ 2 * 2 ^ k) ^ 2) ≤ ((k : ℝ) + 1) * (2 * G) :=
    mL (by linarith) (by linarith)
  have h2 : 40 * (k + 1) * G ≤ H * G := mR hH2 hG0.le
  nlinarith

theorem G4 (W k A H e a c : ℝ) (hk : 0 ≤ k) (h1 : (k + 1) * W ≤ 1 / 10)
    (h2 : k * (2 * A) ≤ 1 / 10) (h3 : k * (2 * (2 * H ^ 2)) ≤ 1 / 10) (he : e ≤ 1 / 40)
    (ha : a ≤ 1 / 40) (hc : c ≤ 1 / 40) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) :
    W + k * (2 * (A + 2 * H ^ 2) + W) < (1 - e) * (1 - a - c) := by
  have e1 : W + k * (2 * (A + 2 * H ^ 2) + W) = (k + 1) * W + k * (2 * A) + k * (2 * (2 * H ^ 2)) := by
    ring
  rw [e1]
  nlinarith [mN (by linarith : (0:ℝ) ≤ 1 - e - 39 / 40)
    (by linarith : (0:ℝ) ≤ 1 - a - c - 19 / 20)]

theorem G9 (b0 K1 C : ℝ) (hb0 : 0 < b0) (hK1 : 0 ≤ K1) (hC : 0 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (k T : ℕ) (L B S2 : ℝ),
      (k : ℝ) ≤ min (1 / 10) (b0 / (64 * (K1 + 1))) * ((n : ℝ) + 1) →
      √n - 1 ≤ L → L ≤ √n → b0 ≤ B →
      0 ≤ S2 → S2 ≤ 2 * (√n + C) / ((n : ℝ) ^ 4 - 1) →
      exp n - 1 ≤ T →
      exp (k * log (exp (n / 8)) / (((n : ℝ) ^ 4 - 1) * log ((n : ℝ) ^ 4))) - 1 ≤ 1 ∧
      2 * (exp (n / 8) ^ 2 * 2 ^ k) ^ 2 / T +
        k * (2 * (2 * (1 + K1) ^ 2 * exp (-(2 * (1 / L) * log (exp (n / 8))) +
            k * (2 * (1 / L)) * K1 / B) +
          2 * (2 * log (exp (n / 8)) / (((n : ℝ) ^ 4 - 1) * log ((n : ℝ) ^ 4))) ^ 2) +
          2 * (exp (n / 8) ^ 2 * 2 ^ k) ^ 2 / T) <
      (1 - (exp (k * log (exp (n / 8)) / (((n : ℝ) ^ 4 - 1) * log ((n : ℝ) ^ 4))) - 1)) *
        (1 - 4 * (k : ℝ) ^ 2 * S2 - exp (-((1 / L) * log (exp (n / 8))) + k * (1 / L) * K1 / B)) := by
  set R : ℝ := 110592 * (1 + K1) ^ 2 + C + 10000 with hRdef
  refine ⟨⌈R ^ 2⌉₊, fun n hn k T L B S2 hk hL1 hL2 hB hS0 hS2 hT => ?_⟩
  rw [log_exp]
  set x : ℝ := (n : ℝ) with hxdef
  have hR : R ^ 2 ≤ x := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
  have hR0 : 10000 ≤ R := by have := sq_nonneg (1 + K1); linarith
  have hRK : 110592 * (1 + K1) ^ 2 ≤ R := by linarith
  have hRC : C ≤ R := by have := sq_nonneg (1 + K1); linarith
  have hx0 : 0 ≤ x := by positivity
  set s := √x with hsdef
  have hs : R ≤ s := (le_sqrt' (by linarith)).mpr hR
  have hxs : x = s ^ 2 := (sq_sqrt hx0).symm
  have hsx : s ≤ x := by nlinarith
  have hxR : R ≤ x := by linarith
  have hk0 : (0 : ℝ) ≤ k := cN k
  have hx1 : (0 : ℝ) ≤ x + 1 := by linarith
  have hk10 : (k : ℝ) ≤ (x + 1) / 10 := by
    have := mR (min_le_left (1 / 10 : ℝ) (b0 / (64 * (K1 + 1)))) hx1
    linarith
  have hkb : (k : ℝ) ≤ b0 / (64 * (K1 + 1)) * (x + 1) :=
    hk.trans (mR (min_le_right _ _) hx1)
  have hlg : 1 ≤ log (x ^ 4) := by
    have h4 : x ≤ x ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have he : exp 1 ≤ x ^ 4 := by linarith [exp_one_lt_d9]
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (x ^ 4) := lL (eP 1) he
  obtain ⟨hv0, hv⟩ := G8 x k (log (x ^ 4)) (by linarith) hk0 hk10 hlg
  have he := G3 _ hv0 hv
  have hL0 : 0 < L := by linarith
  have hE1 := F7 x s L k K1 B b0 (by linarith) hxs hL0 hL2 hK1 hb0 hB hk0 hkb
  have hc : exp (-((1 / L) * (x / 8)) + k * (1 / L) * K1 / B) ≤ 1 / 40 :=
    (exp_le_exp.mpr hE1).trans (G6 s (by linarith))
  have hE2 : exp (-(2 * (1 / L) * (x / 8)) + k * (2 * (1 / L)) * K1 / B)
      ≤ exp (-(s / 8)) := by
    apply exp_le_exp.mpr
    have e : -(2 * (1 / L) * (x / 8)) + k * (2 * (1 / L)) * K1 / B
        = 2 * (-((1 / L) * (x / 8)) + k * (1 / L) * K1 / B) := by ring
    rw [e]; linarith
  refine ⟨by linarith, ?_⟩
  exact G4 _ _ _ _ _ _ _ hk0 (F9 x T k (by linarith) hk10 hT)
    (F6 s x k K1 _ (by linarith) (by linarith) hxs hk0 hk10 hK1 (eP _).le hE2)
    (G1 x k _ (by linarith) hk0 hk10 hlg) he
    (F8 x s C k S2 (by linarith) (by positivity) hsx hC (by linarith) hk0 hk10 hS0 hS2)
    hc (mN (by positivity) hS0) (eP _).le

theorem G5 (y t : ℝ) (hy : 0 < y) (h : y ≤ exp t) : log y ≤ t :=
  calc log y ≤ log (exp t) := lL hy h
    _ = t := log_exp t

theorem G7 : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    √n < (n : ℝ) * log 2 - log ((n : ℝ) + 1) - 2 * √n * log n := by
  refine ⟨27001 ^ 2, fun n hn => ?_⟩
  set x : ℝ := (n : ℝ) with hxdef
  have hR : (27001 : ℝ) ^ 2 ≤ x := by rw [hxdef]; exact_mod_cast hn
  have hx0 : 0 ≤ x := by positivity
  set s := √x with hsdef
  have hs : (27001 : ℝ) ≤ s := (le_sqrt' (by norm_num)).mpr hR
  have hxs : x = s ^ 2 := (sq_sqrt hx0).symm
  have hE : s ^ 3 / 27000 ≤ exp (s / 10) := by
    have h := G2 (s / 10) (by linarith)
    have e : (s / 10) ^ 3 / 27 = s ^ 3 / 27000 := by ring
    linarith
  have hs3 : 27001 * s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  have hs2 : 27001 * s ≤ s ^ 2 := by nlinarith
  have hx1 : x + 1 ≤ exp (s / 10) := by nlinarith
  have hl1 : log (x + 1) ≤ s / 10 := G5 _ _ (by linarith) hx1
  have hl2 : log x ≤ s / 10 := G5 _ _ (by nlinarith) (by linarith)
  have hl3 : 2 * s * log x ≤ 2 * s * (s / 10) :=
    mL hl2 (by linarith)
  have hlog2 := log_two_gt_d9
  have h4 : x * 0.6931471803 ≤ x * log 2 := mL hlog2.le hx0
  nlinarith

/-! ## The sieve framework -/

section Sieve

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- local factor `ψ_{s,p}(t)` -/
noncomputable def H5 (p : ι → ℕ) (ρ : ι → κ → ℕ) (i : ι) (s : κ) (t : ℕ) : ℝ :=
  if t % p i = ρ i s then -1 else 1 / ((p i : ℝ) - 1)

/-- local factor attached to an optional label -/
noncomputable def H6 (p : ι → ℕ) (ρ : ι → κ → ℕ) (i : ι) (o : Option κ) (t : ℕ) : ℝ :=
  match o with
  | none => 1
  | some s => H5 p ρ i s t

/-- local mean of a product of two local factors -/
noncomputable def F2 (p : ι → ℕ) (ρ : ι → κ → ℕ) (i : ι) (o o' : Option κ) : ℝ :=
  1 / (p i : ℝ) * ∑ j ∈ range (p i), H6 p ρ i o j * H6 p ρ i o' j

theorem O7 (n r : ℕ) (hr : r < n) (A B : ℝ) :
    ∑ j ∈ range n, (if j = r then A else B) = A + (n - 1) * B := by
  have h : ∀ j ∈ range n, (if j = r then A else B) = B + (if j = r then A - B else 0) := by
    intro j _; split_ifs <;> ring
  rw [sC rfl h, sum_add_distrib, sum_ite_eq' (range n) r,
    if_pos (mem_range.2 hr)]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

theorem O8 (n r r' : ℕ) (hr : r < n) (hr' : r' < n) (hne : r ≠ r') (A A' B : ℝ) :
    ∑ j ∈ range n, (if j = r then A else if j = r' then A' else B) = A + A' + (n - 2) * B := by
  have h : ∀ j ∈ range n, (if j = r then A else if j = r' then A' else B) =
      B + (if j = r then A - B else 0) + (if j = r' then A' - B else 0) := by
    intro j _
    by_cases h1 : j = r
    · subst h1; simp [hne]
    · have hne' : r' ≠ r := Ne.symm hne
      by_cases h2 : j = r' <;> simp [h1, h2, hne']
  rw [sC rfl h, sum_add_distrib, sum_add_distrib,
    sum_ite_eq' (range n) r, sum_ite_eq' (range n) r',
    if_pos (mem_range.2 hr), if_pos (mem_range.2 hr')]
  simp only [sum_const, card_range, nsmul_eq_mul]
  ring

variable (p : ι → ℕ) (ρ : ι → κ → ℕ)

theorem N4 (i : ι) (s : κ) (j : ℕ) (hj : j < p i) :
    H5 p ρ i s j = if j = ρ i s then -1 else 1 / ((p i : ℝ) - 1) := by
  unfold H5; rw [Nat.mod_eq_of_lt hj]

theorem L6 (hp : ∀ i, (p i).Prime) (i : ι) : F2 p ρ i none none = 1 := by
  unfold F2 H6
  have : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem L9 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i) (i : ι) (s : κ) :
    F2 p ρ i (some s) none = 0 := by
  unfold F2 H6
  simp only [mul_one]
  rw [sC rfl (fun j hj => N4 p ρ i s j (mem_range.1 hj)),
    O7 _ _ (hρ i s)]
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have : (p i : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem L7 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i) (i : ι) (s : κ) :
    F2 p ρ i none (some s) = 0 := by
  have := L9 p ρ hp hρ i s
  unfold F2 at *
  simpa [mul_comm] using this

theorem L4 (i : ι) (o o' : Option κ) : F2 p ρ i o o' = F2 p ρ i o' o := by
  unfold F2; simp only [mul_comm (H6 p ρ i o _)]

theorem L8 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i) (i : ι) (s : κ) :
    F2 p ρ i (some s) (some s) = 1 / ((p i : ℝ) - 1) := by
  unfold F2 H6
  have h : ∀ j ∈ range (p i), H5 p ρ i s j * H5 p ρ i s j =
      if j = ρ i s then 1 else 1 / ((p i : ℝ) - 1) * (1 / ((p i : ℝ) - 1)) := by
    intro j hj
    rw [N4 p ρ i s j (mem_range.1 hj)]
    split_ifs <;> ring
  rw [sC rfl h, O7 _ _ (hρ i s)]
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have : (p i : ℝ) - 1 ≠ 0 := by linarith
  have : (p i : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem L5 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i)
    (hρi : ∀ i, Function.Injective (ρ i)) (i : ι) (s s' : κ) (hss : s ≠ s') :
    F2 p ρ i (some s) (some s') = -(1 / ((p i : ℝ) - 1) ^ 2) := by
  unfold F2 H6
  have hne : ρ i s ≠ ρ i s' := fun h => hss (hρi i h)
  have h : ∀ j ∈ range (p i), H5 p ρ i s j * H5 p ρ i s' j =
      if j = ρ i s then -(1 / ((p i : ℝ) - 1)) else
        if j = ρ i s' then -(1 / ((p i : ℝ) - 1)) else 1 / ((p i : ℝ) - 1) * (1 / ((p i : ℝ) - 1)) := by
    intro j hj
    rw [N4 p ρ i s j (mem_range.1 hj),
      N4 p ρ i s' j (mem_range.1 hj)]
    by_cases h1 : j = ρ i s
    · have : j ≠ ρ i s' := h1 ▸ hne
      simp [h1, hne]
    · have hne' : ρ i s' ≠ ρ i s := Ne.symm hne
      by_cases h2 : j = ρ i s' <;> simp [h1, h2, hne']
  rw [sC rfl h, O8 _ _ _ (hρ i s) (hρ i s') hne]
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have : (p i : ℝ) - 1 ≠ 0 := by linarith
  have : (p i : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem N3 (hp : ∀ i, (p i).Prime) (i : ι) (o : Option κ) (t : ℕ) :
    |H6 p ρ i o t| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  cases o with
  | none => simp [H6]
  | some s =>
    simp only [H6, H5]
    split_ifs
    · simp
    · rw [abs_of_nonneg (by have : 0 < (p i : ℝ) - 1 := by linarith
                            positivity)]
      rw [div_le_one (by linarith)]; linarith

theorem N5 (i : ι) (o : Option κ) (t : ℕ) :
    H6 p ρ i o (t % p i) = H6 p ρ i o t := by
  cases o with
  | none => rfl
  | some s => simp only [H6, H5, Nat.mod_mod]

/-! ### labelled prime sets -/

/-- `∏_{i labelled} p_i` -/
noncomputable def B0 (f : ι → Option κ) : ℝ := ∏ i, (if f i = none then 1 else (p i : ℝ))

/-- `1/φ` of the labelled product -/
noncomputable def B3 (f : ι → Option κ) : ℝ :=
  ∏ i, (if f i = none then 1 else 1 / ((p i : ℝ) - 1))

/-- primes carrying label `s` -/
def H7 (f : ι → Option κ) (s : κ) : Finset ι := univ.filter (fun i => f i = some s)

/-- the product of local factors -/
noncomputable def B1 (f : ι → Option κ) (t : ℕ) : ℝ := ∏ i, H6 p ρ i (f i) t

/-- the Gram matrix -/
noncomputable def A9 (f g : ι → Option κ) : ℝ := ∏ i, F2 p ρ i (f i) (g i)

omit [DecidableEq κ] in
theorem N1 [DecidableEq κ] (h : ι → ℝ) (f : ι → Option κ) :
    ∏ s, ∏ i ∈ H7 f s, h i = ∏ i, (if f i = none then 1 else h i) := by
  unfold H7
  simp_rw [prod_filter]
  rw [prod_comm]
  refine prod_congr rfl (fun i _ => ?_)
  cases hfi : f i with
  | none => simp
  | some s0 => simp [prod_ite_eq']

theorem I8 (f : ι → Option κ) : 0 ≤ B0 p f := by
  unfold B0; exact pN (fun i _ => by split_ifs <;> positivity)

theorem I7 (hp : ∀ i, (p i).Prime) (f : ι → Option κ) : 1 ≤ B0 p f := by
  unfold B0
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by
      split_ifs
      · exact le_refl _
      · exact_mod_cast (hp i).one_lt.le)

theorem J3 (hp : ∀ i, (p i).Prime) (f : ι → Option κ) : 0 ≤ B3 p f := by
  unfold B3
  refine pN (fun i _ => ?_)
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  split_ifs
  · norm_num
  · have : 0 < (p i : ℝ) - 1 := by linarith
    positivity

theorem J8 (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (f g : ι → Option κ) (T : ℕ) :
    |∑ t ∈ range T, B1 p ρ f (t + 1) * B1 p ρ g (t + 1) - T * A9 p ρ f g|
      ≤ 2 * (B0 p f * B0 p g) := by
  classical
  set U := univ.filter (fun i => f i ≠ none ∨ g i ≠ none) with hU
  have hPsi : ∀ t, B1 p ρ f t * B1 p ρ g t =
      ∏ i ∈ U, (H6 p ρ i (f i) (t % p i) * H6 p ρ i (g i) (t % p i)) := by
    intro t
    unfold B1
    rw [← prod_mul_distrib, hU]
    rw [prod_filter_of_ne]
    · refine prod_congr rfl (fun i _ => ?_)
      rw [N5, N5]
    · intro i _ hne
      by_contra hc
      push Not at hc
      apply hne
      rw [hc.1, hc.2]; simp [H6]
  have hM : A9 p ρ f g = ∏ i ∈ U, ((1 : ℝ) / p i *
      ∑ j ∈ range (p i), H6 p ρ i (f i) j * H6 p ρ i (g i) j) := by
    unfold A9
    rw [hU, prod_filter_of_ne]
    · rfl
    · intro i _ hne
      by_contra hc
      push Not at hc
      apply hne
      rw [hc.1, hc.2]; exact L6 p ρ hp i
  have hbd : ∀ i j, |H6 p ρ i (f i) j * H6 p ρ i (g i) j| ≤ 1 := by
    intro i j
    rw [abs_mul]
    exact mul_le_one₀ (N3 p ρ hp i _ _) (aN _) (N3 p ρ hp i _ _)
  have key := D9 p hp hinj U (fun i j => H6 p ρ i (f i) j * H6 p ρ i (g i) j)
    hbd T
  rw [hM]
  simp_rw [hPsi]
  refine le_trans key ?_
  have hUle : ∏ i ∈ U, (p i : ℝ) ≤ B0 p f * B0 p g := by
    unfold B0
    rw [← prod_mul_distrib, hU, prod_filter]
    refine prod_le_prod (fun i _ => by split_ifs <;> positivity) (fun i _ => ?_)
    have h1 : (1 : ℝ) ≤ p i := by exact_mod_cast (hp i).one_lt.le
    by_cases hf : f i = none <;> by_cases hg : g i = none <;> simp [hf, hg] <;> nlinarith
  linarith

theorem J9 (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (c : (ι → Option κ) → ℝ) (T : ℕ) :
    |∑ t ∈ range T, (∑ f, c f * B1 p ρ f (t + 1)) ^ 2
      - T * ∑ f, ∑ g, c f * c g * A9 p ρ f g| ≤ 2 * (∑ f, |c f| * B0 p f) ^ 2 := by
  have hexp : ∀ t, (∑ f, c f * B1 p ρ f (t + 1)) ^ 2 =
      ∑ f, ∑ g, c f * c g * (B1 p ρ f (t + 1) * B1 p ρ g (t + 1)) := by
    intro t
    rw [sq, sum_mul_sum]
    refine sC rfl (fun f _ => sC rfl (fun g _ => by ring))
  simp_rw [hexp]
  rw [sum_comm]
  have h2 : ∀ f, ∑ t ∈ range T, ∑ g, c f * c g * (B1 p ρ f (t + 1) * B1 p ρ g (t + 1))
      = ∑ g, c f * c g * ∑ t ∈ range T, (B1 p ρ f (t + 1) * B1 p ρ g (t + 1)) := by
    intro f
    rw [sum_comm]
    refine sC rfl (fun g _ => by rw [mS])
  simp_rw [h2]
  rw [mS, ← sD]
  have h3 : ∀ f, ∑ g, c f * c g * ∑ t ∈ range T, (B1 p ρ f (t + 1) * B1 p ρ g (t + 1))
      - T * ∑ g, c f * c g * A9 p ρ f g = ∑ g, c f * c g *
        (∑ t ∈ range T, (B1 p ρ f (t + 1) * B1 p ρ g (t + 1)) - T * A9 p ρ f g) := by
    intro f
    rw [mS, ← sD]
    refine sC rfl (fun g _ => by ring)
  simp_rw [h3]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have h4 : ∀ f, |∑ g, c f * c g *
        (∑ t ∈ range T, (B1 p ρ f (t + 1) * B1 p ρ g (t + 1)) - T * A9 p ρ f g)|
      ≤ ∑ g, 2 * ((|c f| * B0 p f) * (|c g| * B0 p g)) := by
    intro f
    refine le_trans (abs_sum_le_sum_abs _ _) (sL (fun g _ => ?_))
    rw [abs_mul, abs_mul]
    have := J8 p ρ hp hinj f g T
    have hf := I8 p f
    have hg := I8 p g
    calc |c f| * |c g| * |∑ t ∈ range T, B1 p ρ f (t + 1) * B1 p ρ g (t + 1)
          - T * A9 p ρ f g| ≤ |c f| * |c g| * (2 * (B0 p f * B0 p g)) :=
          mL this (by positivity)
      _ = _ := by ring
  refine le_trans (sL (fun f _ => h4 f)) (le_of_eq ?_)
  rw [sq, sum_mul_sum, mS]
  refine sC rfl (fun f _ => by rw [mS])

theorem I5 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i) (f : ι → Option κ) :
    A9 p ρ f f = B3 p f := by
  unfold A9 B3
  refine prod_congr rfl (fun i _ => ?_)
  cases f i with
  | none => simp [L6 p ρ hp]
  | some s => simp [L8 p ρ hp hρ]

theorem I4 (f g : ι → Option κ) : A9 p ρ f g = A9 p ρ g f := by
  unfold A9
  exact prod_congr rfl (fun i _ => L4 p ρ i _ _)

theorem N8 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i)
    (hρi : ∀ i, Function.Injective (ρ i)) (f : ι → Option κ) :
    ∑ g, |A9 p ρ f g| = B3 p f *
      ∏ i, (if f i = none then 1 else 1 + ((Fintype.card κ : ℝ) - 1) / ((p i : ℝ) - 1)) := by
  unfold A9 B3
  simp_rw [abs_prod]
  rw [← Fintype.prod_sum (fun i o => |F2 p ρ i (f i) o|), ← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_option]
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  cases hfi : f i with
  | none =>
    simp [L6 p ρ hp, L7 p ρ hp hρ]
  | some s0 =>
    simp only [L9 p ρ hp hρ, abs_zero, zero_add, reduceCtorEq, if_false]
    rw [← add_sum_erase _ _ (mem_univ s0), L8 p ρ hp hρ]
    have hrest : ∑ x ∈ univ.erase s0, |F2 p ρ i (some s0) (some x)| =
        ∑ x ∈ univ.erase s0, 1 / ((p i : ℝ) - 1) ^ 2 := by
      refine sC rfl (fun x hx => ?_)
      rw [L5 p ρ hp hρ hρi i s0 x (Ne.symm (ne_of_mem_erase hx)), abs_neg,
        abs_of_nonneg (by positivity)]
    rw [hrest, sum_const, card_erase_of_mem (mem_univ _), nsmul_eq_mul,
      card_univ]
    have hk : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.2 ⟨s0⟩
    rw [Nat.cast_sub hk]
    have : 0 < (p i : ℝ) - 1 := by linarith
    rw [abs_of_pos (by positivity)]
    field_simp
    ring

theorem L0 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i)
    (c : (ι → Option κ) → ℝ) :
    |∑ f, ∑ g, c f * c g * A9 p ρ f g - ∑ f, c f ^ 2 * B3 p f|
      ≤ ∑ f, c f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f) := by
  classical
  set E : (ι → Option κ) → (ι → Option κ) → ℝ :=
    fun f g => A9 p ρ f g - if f = g then B3 p f else 0 with hE
  have hsplit : ∑ f, ∑ g, c f * c g * A9 p ρ f g - ∑ f, c f ^ 2 * B3 p f =
      ∑ f, ∑ g, c f * c g * E f g := by
    rw [← sD]
    refine sC rfl (fun f _ => ?_)
    simp only [hE, mul_sub, sD, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, if_true]
    ring
  have hEsymm : ∀ f g, |E f g| = |E g f| := by
    intro f g
    simp only [hE]
    by_cases h : f = g
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), I4]
  have hErow : ∀ f, ∑ g, |E f g| = ∑ g, |A9 p ρ f g| - B3 p f := by
    intro f
    have hpt : ∀ g, |E f g| = |A9 p ρ f g| - if f = g then B3 p f else 0 := by
      intro g
      simp only [hE]
      by_cases h : f = g
      · subst h
        simp only [if_true, I5 p ρ hp hρ, sub_self, abs_zero,
          abs_of_nonneg (J3 p hp f)]
      · rw [if_neg h, sub_zero, sub_zero]
    simp_rw [hpt]
    rw [sD, sum_ite_eq]
    simp
  rw [hsplit]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hb : ∀ f g, |c f * c g * E f g| ≤ (c f ^ 2 * |E f g| + c g ^ 2 * |E g f|) / 2 := by
    intro f g
    rw [abs_mul, abs_mul, hEsymm g f]
    have h1 : |c f| * |c g| ≤ (c f ^ 2 + c g ^ 2) / 2 := by
      have := sq_nonneg (|c f| - |c g|)
      have h3 : |c f| ^ 2 = c f ^ 2 := sq_abs _
      have h4 : |c g| ^ 2 = c g ^ 2 := sq_abs _
      nlinarith
    have := mR h1 (aN (E f g))
    linarith
  calc ∑ f, |∑ g, c f * c g * E f g| ≤ ∑ f, ∑ g, |c f * c g * E f g| :=
        sL (fun f _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ f, ∑ g, (c f ^ 2 * |E f g| + c g ^ 2 * |E g f|) / 2 :=
        sL (fun f _ => sL (fun g _ => hb f g))
    _ = (∑ f, ∑ g, c f ^ 2 * |E f g| + ∑ f, ∑ g, c g ^ 2 * |E g f|) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sC rfl (fun f _ => ?_)
        rw [← sum_add_distrib, sum_div]
    _ = ∑ f, ∑ g, c f ^ 2 * |E f g| := by
        rw [sum_comm (f := fun f g => c g ^ 2 * |E g f|)]
        ring
    _ = ∑ f, c f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f) := by
        refine sC rfl (fun f _ => ?_)
        rw [← hErow, mS]

end Sieve

/-! ### coefficient facts -/

section Coef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)

theorem M8 : H3 p ∅ = 1 := by simp [H3]

theorem M3 : H0 p ∅ = 1 := by simp [H0]

theorem J7 : B4 p ∅ = 1 := by simp [B4]

theorem M9 (hp : ∀ i, (p i).Prime) (T : Finset ι) (i : ι) (hi : i ∈ T) :
    (p i : ℝ) ≤ H3 p T := by
  unfold H3
  rw [← mul_prod_erase T _ hi]
  have h1 : (1 : ℝ) ≤ ∏ j ∈ T.erase i, (p j : ℝ) := by
    calc (1 : ℝ) = ∏ j ∈ T.erase i, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun j _ => by
          exact_mod_cast (hp j).one_lt.le)
  have h2 : (0 : ℝ) ≤ p i := by positivity
  nlinarith

theorem N0 (hp : ∀ i, (p i).Prime) (T : Finset ι) : 1 ≤ H3 p T := by
  unfold H3
  calc (1 : ℝ) = ∏ j ∈ T, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun j _ => by
        exact_mod_cast (hp j).one_lt.le)

theorem M5 (hp : ∀ i, (p i).Prime) (T : Finset ι) : 0 ≤ H0 p T := by
  unfold H0
  refine pN (fun i _ => ?_)
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have : 0 < (p i : ℝ) - 1 := by linarith
  positivity

theorem M4 (hp : ∀ i, (p i).Prime) (T : Finset ι) : H0 p T ≤ 1 := by
  unfold H0
  refine prod_le_one (fun i _ => ?_) (fun i _ => ?_)
  · have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
    have : 0 < (p i : ℝ) - 1 := by linarith
    positivity
  · have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
    rw [div_le_one (by linarith)]; linarith

theorem L1 (hp : ∀ i, (p i).Prime) (T : Finset ι) :
    1 / H3 p T ≤ H0 p T := by
  unfold H3 H0
  rw [one_div, ← prod_inv_distrib]
  refine prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  rw [one_div]
  exact inv_anti₀ (by linarith) (by linarith)

variable {z : ℝ}

theorem L3 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (T : Finset ι) (hT : T ≠ ∅) : log z ≤ log (H3 p T) := by
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hT
  exact lL (by linarith) ((hpz i).le.trans (M9 p hp T i hi))

theorem I1 (hz : 1 < z) (hB : 1 ≤ A7 p * log z) : 0 < A7 p := by
  have hl : 0 < log z := log_pos hz
  by_contra h
  push Not at h
  nlinarith

theorem J4 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (T : Finset ι) (hT : T ≠ ∅) :
    |B4 p T| = 1 / (A7 p * log (H3 p T)) := by
  have hBp := I1 p hz hB
  have hl := L3 p hp hz hpz T hT
  have hl0 : 0 < log z := log_pos hz
  unfold B4
  rw [if_neg hT, neg_div, abs_neg, abs_of_pos (by apply div_pos one_pos; nlinarith)]

theorem J6 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (T : Finset ι) (hT : T ≠ ∅) :
    |B4 p T| * log (H3 p T) = 1 / A7 p := by
  have hBp := I1 p hz hB
  have hl := L3 p hp hz hpz T hT
  have hl0 : 0 < log z := log_pos hz
  rw [J4 p hp hz hpz hB T hT]
  have : log (H3 p T) ≠ 0 := by linarith
  field_simp

theorem J5 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (T : Finset ι) : |B4 p T| ≤ 1 := by
  by_cases hT : T = ∅
  · subst hT; simp [J7]
  have hBp := I1 p hz hB
  have hl := L3 p hp hz hpz T hT
  rw [J4 p hp hz hpz hB T hT, div_le_one (by nlinarith [log_pos hz])]
  nlinarith

theorem P0 (F : Finset ι → ℝ) :
    ∑ T, F T = F ∅ + ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅), F T := by
  rw [filter_ne', add_sum_erase _ _ (mem_univ _)]

theorem O3 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) :
    ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅), |B4 p T| * H0 p T = 1 := by
  have hBp := I1 p hz hB
  have h : ∀ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
      |B4 p T| * H0 p T = (1 / A7 p) * (H0 p T / log (H3 p T)) := by
    intro T hT
    rw [mem_filter] at hT
    rw [J4 p hp hz hpz hB T hT.2]
    have hl := L3 p hp hz hpz T hT.2
    have hl0 : 0 < log z := log_pos hz
    have : log (H3 p T) ≠ 0 := by linarith
    field_simp
  rw [sC rfl h, ← mS]
  change 1 / A7 p * A7 p = 1
  field_simp

theorem O2 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) :
    ∑ T, B4 p T * H0 p T = 0 := by
  rw [P0]
  have h : ∀ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
      B4 p T * H0 p T = -(|B4 p T| * H0 p T) := by
    intro T hT
    rw [mem_filter] at hT
    have hBp := I1 p hz hB
    have hl := L3 p hp hz hpz T hT.2
    have hl0 : 0 < log z := log_pos hz
    have hneg : B4 p T < 0 := by
      unfold B4; rw [if_neg hT.2]
      apply div_neg_of_neg_of_pos (by norm_num); nlinarith
    rw [abs_of_neg hneg]; ring
  rw [sC rfl h, sum_neg_distrib, O3 p hp hz hpz hB,
    J7, M3]
  ring

theorem O4 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) :
    ∑ T, |B4 p T| * H0 p T = 2 := by
  rw [P0, O3 p hp hz hpz hB, J7, M3]
  norm_num

/-- the paper's (4.7) -/
theorem O1 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (i : ι) :
    ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), |B4 p T| * H0 p T
      ≤ 2 / ((p i : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
  have hpi : 0 < (p i : ℝ) - 1 := by linarith
  have hBp := I1 p hz hB
  have hl0 : 0 < log z := log_pos hz
  have hlz : log z ≤ log (p i) := lL (by linarith) (hpz i).le
  set F : Finset ι → ℝ := fun T => |B4 p T| * H0 p T with hF
  have hFn : ∀ T, 0 ≤ F T := fun T => mN (aN _) (M5 p hp T)
  have hterm : ∀ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T),
      |B4 p T| * H0 p T ≤ 1 / ((p i : ℝ) - 1) * F (T.erase i) := by
    intro T hT
    rw [mem_filter] at hT
    have hphi : H0 p T = 1 / ((p i : ℝ) - 1) * H0 p (T.erase i) := by
      unfold H0; exact (mul_prod_erase T (fun j => 1 / ((p j : ℝ) - 1)) hT.2).symm
    have hprod : H3 p T = (p i : ℝ) * H3 p (T.erase i) := by
      unfold H3; exact (mul_prod_erase T (fun j => (p j : ℝ)) hT.2).symm
    have hTne : T ≠ ∅ := ne_empty_of_mem hT.2
    have hφ := M5 p hp (T.erase i)
    have hge := N0 p hp (T.erase i)
    have haT : |B4 p T| ≤ |B4 p (T.erase i)| := by
      rw [J4 p hp hz hpz hB T hTne, hprod]
      by_cases he : T.erase i = ∅
      · rw [he, J7, abs_one, M8, mul_one,
          div_le_one (by nlinarith)]
        nlinarith
      · rw [J4 p hp hz hpz hB _ he]
        have hl := L3 p hp hz hpz _ he
        have hmono : log (H3 p (T.erase i)) ≤
            log ((p i : ℝ) * H3 p (T.erase i)) :=
          lL (by linarith) (by nlinarith)
        apply one_div_le_one_div_of_le (by nlinarith)
        nlinarith
    rw [hphi, hF]
    have := mR haT hφ
    have h1p : 0 ≤ 1 / ((p i : ℝ) - 1) := by positivity
    calc |B4 p T| * (1 / ((p i : ℝ) - 1) * H0 p (T.erase i))
        = 1 / ((p i : ℝ) - 1) * (|B4 p T| * H0 p (T.erase i)) := by ring
      _ ≤ 1 / ((p i : ℝ) - 1) * (|B4 p (T.erase i)| * H0 p (T.erase i)) :=
        mL this h1p
  refine le_trans (sL hterm) ?_
  rw [← mS]
  have hinj : Set.InjOn (fun T => T.erase i)
      (((univ : Finset (Finset ι)).filter (fun T => i ∈ T)) : Set (Finset ι)) := by
    intro T1 h1 T2 h2 heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    have := congrArg (insert i) heq
    simp only [insert_erase h1, insert_erase h2] at this
    exact this
  rw [← sum_image (f := F) hinj]
  have hle : ∑ T ∈ ((univ : Finset (Finset ι)).filter (fun T => i ∈ T)).image
      (fun T => T.erase i), F T ≤ ∑ T, F T := sum_le_univ_sum_of_nonneg hFn
  have htot : ∑ T, F T = 2 := O4 p hp hz hpz hB
  rw [htot] at hle
  calc 1 / ((p i : ℝ) - 1) * _ ≤ 1 / ((p i : ℝ) - 1) * 2 :=
        mL hle (by positivity)
    _ = 2 / ((p i : ℝ) - 1) := by ring

theorem N9 (d γ : ℝ) (hd : 1 ≤ d) (hγ : 0 ≤ γ) :
    d ^ γ - 1 ≤ γ * log d * d ^ γ := by
  have hd0 : 0 < d := by linarith
  rw [rpow_def_of_pos hd0]
  set v := log d * γ
  have hv : 0 ≤ v := mN (lN hd) hγ
  have h1 := add_one_le_exp (-v)
  have h2 : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp v := eP v
  have : γ * log d = v := by ring
  rw [this]
  nlinarith

theorem H8 (hp : ∀ i, (p i).Prime) : 1 ≤ ∑ T, B4 p T ^ 2 * H0 p T := by
  rw [P0, J7, M3]
  have : 0 ≤ ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
      B4 p T ^ 2 * H0 p T :=
    sN (fun T _ => mN (sq_nonneg _) (M5 p hp T))
  linarith

/-- `A_γ ≤ A (1 + γ K1 / B)` -/
theorem H9 (hp : ∀ i, (p i).Prime) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (K1 γ : ℝ) (hγ : 0 ≤ γ) (hK1 : 0 ≤ K1)
    (hK : ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ γ * H0 p T ≤ K1) :
    ∑ T, B4 p T ^ 2 * H0 p T * H3 p T ^ γ ≤
      (∑ T, B4 p T ^ 2 * H0 p T) * (1 + γ * K1 / A7 p) := by
  have hBp := I1 p hz hB
  have hA1 := H8 p hp
  have hdiff : ∑ T, B4 p T ^ 2 * H0 p T * H3 p T ^ γ
      - ∑ T, B4 p T ^ 2 * H0 p T ≤ γ * K1 / A7 p := by
    rw [← sD, P0]
    simp only [M8, one_rpow, mul_one, sub_self, zero_add]
    have hterm : ∀ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        B4 p T ^ 2 * H0 p T * H3 p T ^ γ - B4 p T ^ 2 * H0 p T ≤
          (γ / A7 p) * (|B4 p T| * H3 p T ^ γ * H0 p T) := by
      intro T hT
      rw [mem_filter] at hT
      have hal := J6 p hp hz hpz hB T hT.2
      have hd1 := N0 p hp T
      have hrp := N9 (H3 p T) γ hd1 hγ
      have hφ := M5 p hp T
      have hsq : B4 p T ^ 2 = |B4 p T| * |B4 p T| := by rw [← sq_abs, sq]
      have e1 : B4 p T ^ 2 * H0 p T * H3 p T ^ γ - B4 p T ^ 2 * H0 p T
          = B4 p T ^ 2 * H0 p T * (H3 p T ^ γ - 1) := by ring
      rw [e1]
      have hnn : 0 ≤ B4 p T ^ 2 * H0 p T := mN (sq_nonneg _) hφ
      calc B4 p T ^ 2 * H0 p T * (H3 p T ^ γ - 1)
          ≤ B4 p T ^ 2 * H0 p T * (γ * log (H3 p T) * H3 p T ^ γ) :=
            mL hrp hnn
        _ = γ * (|B4 p T| * log (H3 p T)) *
              (|B4 p T| * H3 p T ^ γ * H0 p T) := by rw [hsq]; ring
        _ = _ := by rw [hal]; ring
    refine le_trans (sL hterm) ?_
    rw [← mS]
    have : 0 ≤ γ / A7 p := by positivity
    calc γ / A7 p * _ ≤ γ / A7 p * K1 := mL hK this
      _ = _ := by ring
  have : 0 ≤ γ * K1 / A7 p := by positivity
  nlinarith

end Coef

/-! ### labelled sets versus tuples of sets -/

section Tuples

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (p : ι → ℕ)

theorem I6 (f : ι → Option κ) : B0 p f = ∏ s, H3 p (H7 f s) := by
  unfold B0 H3; rw [N1]

theorem J2 (f : ι → Option κ) : B3 p f = ∏ s, H0 p (H7 f s) := by
  unfold B3 H0; rw [N1]

omit [Fintype κ] in
theorem M1 (f : ι → Option κ) (s : κ) (i : ι) : i ∈ H7 f s ↔ f i = some s := by
  simp [H7]

theorem O0 : Function.Injective (fun (f : ι → Option κ) => fun s => H7 f s) := by
  intro f g hfg
  funext i
  have h : ∀ s, (i ∈ H7 f s ↔ i ∈ H7 g s) := fun s => by
    have := congrFun hfg s
    simp only at this
    rw [this]
  cases hf : f i with
  | none =>
    cases hg : g i with
    | none => rfl
    | some s =>
      have := (h s).2 ((M1 g s i).2 hg)
      rw [M1, hf] at this
      exact absurd this (by simp)
  | some s =>
    have := (h s).1 ((M1 f s i).2 hf)
    rw [M1] at this
    exact this.symm

theorem O5 (h : (κ → Finset ι) → ℝ) (hh : ∀ F, 0 ≤ h F) :
    ∑ f : ι → Option κ, h (fun s => H7 f s) ≤ ∑ F, h F := by
  rw [← sum_image (f := h) (fun f _ g _ hfg => O0 hfg)]
  exact sum_le_univ_sum_of_nonneg hh

/-- every pairwise disjoint family comes from a labelling -/
theorem M0 (F : κ → Finset ι)
    (hF : ∀ i s s', s ≠ s' → ¬ (i ∈ F s ∧ i ∈ F s')) :
    F ∈ (univ : Finset (ι → Option κ)).image (fun f => fun s => H7 f s) := by
  classical
  rw [mem_image]
  refine ⟨fun i => if h : ∃ s, i ∈ F s then some h.choose else none, mem_univ _, ?_⟩
  funext s
  ext i
  rw [M1]
  constructor
  · intro hi
    by_cases h : ∃ s, i ∈ F s
    · simp only [h, dif_pos, Option.some.injEq] at hi
      rw [← hi]; exact h.choose_spec
    · simp only [h, dif_neg, not_false_eq_true, reduceCtorEq] at hi
  · intro hi
    have h : ∃ s, i ∈ F s := ⟨s, hi⟩
    simp only [h, dif_pos, Option.some.injEq]
    by_contra hne
    exact hF i _ _ hne ⟨h.choose_spec, hi⟩

theorem P1 (h : (κ → Finset ι) → ℝ) (hh : ∀ F, 0 ≤ h F) :
    ∑ F, h F ≤ ∑ f : ι → Option κ, h (fun s => H7 f s) +
      ∑ s, ∑ s', ∑ i, (if s ≠ s' then
        ∑ F, (if i ∈ F s ∧ i ∈ F s' then h F else 0) else 0) := by
  classical
  set Im := (univ : Finset (ι → Option κ)).image (fun f => fun s => H7 f s) with hIm
  rw [← sum_filter_add_sum_filter_not univ (fun F => F ∈ Im)]
  have h1 : ∑ F ∈ univ.filter (fun F => F ∈ Im), h F = ∑ f : ι → Option κ, h (fun s => H7 f s) := by
    rw [filter_mem_eq_inter, univ_inter, hIm,
      sum_image (f := h) (fun f _ g _ hfg => O0 hfg)]
  rw [h1]
  refine add_le_add_right ?_ (∑ f : ι → Option κ, h (fun s => H7 f s))
  set Bad : (κ → Finset ι) → ℝ := fun F => ∑ s, ∑ s', ∑ i, (if s ≠ s' then
      (if i ∈ F s ∧ i ∈ F s' then h F else 0) else 0) with hBad
  have hBadnn : ∀ F, 0 ≤ Bad F := fun F => sN (fun s _ => sN
    (fun s' _ => sN (fun i _ => by split_ifs <;> first | exact hh F | exact le_refl _)))
  have hpt : ∀ F ∈ univ.filter (fun F => F ∉ Im), h F ≤ Bad F := by
    intro F hF
    rw [mem_filter] at hF
    have : ∃ i s s', s ≠ s' ∧ (i ∈ F s ∧ i ∈ F s') := by
      by_contra hc
      push Not at hc
      exact hF.2 (M0 F (fun i s s' hss h2 => by
        have := hc i s s' hss h2.1; exact this h2.2))
    obtain ⟨i, s, s', hss, hi⟩ := this
    have e : h F = (if s ≠ s' then (if i ∈ F s ∧ i ∈ F s' then h F else 0) else 0) := by
      rw [if_pos hss, if_pos hi]
    rw [e, hBad]
    refine le_trans ?_ (single_le_sum (fun s _ => sN (fun s' _ =>
      sN (fun i _ => by split_ifs <;> first | exact hh F | exact le_refl _)))
      (mem_univ s))
    refine le_trans ?_ (single_le_sum (fun s' _ =>
      sN (fun i _ => by split_ifs <;> first | exact hh F | exact le_refl _))
      (mem_univ s'))
    exact single_le_sum (f := fun i => if s ≠ s' then (if i ∈ F s ∧ i ∈ F s' then h F
      else 0) else 0) (fun i _ => by split_ifs <;> first | exact hh F | exact le_refl _)
      (mem_univ i)
  refine le_trans (sL hpt) ?_
  refine le_trans (sum_le_univ_sum_of_nonneg hBadnn) (le_of_eq ?_)
  rw [hBad, sum_comm]
  refine sC rfl (fun s _ => ?_)
  rw [sum_comm]
  refine sC rfl (fun s' _ => ?_)
  rw [sum_comm]
  refine sC rfl (fun i _ => ?_)
  split_ifs <;> simp

/-- the doubly-occupied mass of a product weight -/
theorem M2 (g : Finset ι → ℝ) (hg : ∀ T, 0 ≤ g T) (hA : 1 ≤ ∑ T, g T)
    (s s' : κ) (hss : s ≠ s') (i : ι) :
    ∑ F : κ → Finset ι, (if i ∈ F s ∧ i ∈ F s' then ∏ s'', g (F s'') else 0) ≤
      (∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), g T) ^ 2 *
        (∑ T, g T) ^ Fintype.card κ := by
  classical
  set G : κ → Finset ι → ℝ := fun s'' T =>
    if s'' = s ∨ s'' = s' then (if i ∈ T then g T else 0) else g T with hG
  have hpt : ∀ F : κ → Finset ι, (if i ∈ F s ∧ i ∈ F s' then ∏ s'', g (F s'') else 0) =
      ∏ s'', G s'' (F s'') := by
    intro F
    by_cases hc : i ∈ F s ∧ i ∈ F s'
    · rw [if_pos hc]
      refine prod_congr rfl (fun s'' _ => ?_)
      simp only [hG]
      split_ifs with h1 h2
      · rfl
      · rcases h1 with h1 | h1 <;> subst h1
        · exact absurd hc.1 h2
        · exact absurd hc.2 h2
      · rfl
    · rw [if_neg hc]
      symm
      rw [not_and_or] at hc
      rcases hc with hc | hc
      · exact prod_eq_zero (mem_univ s) (by simp [hG, hc])
      · exact prod_eq_zero (mem_univ s') (by simp [hG, hc])
  simp_rw [hpt]
  rw [← Fintype.prod_sum (fun s'' T => G s'' T)]
  set σ := ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), g T
  set A := ∑ T, g T
  have hσ : ∀ s'', (s'' = s ∨ s'' = s') → ∑ T, G s'' T = σ := by
    intro s'' h
    simp only [hG, if_pos h]
    rw [← sum_filter]
  have hA' : ∀ s'', ¬ (s'' = s ∨ s'' = s') → ∑ T, G s'' T = A := by
    intro s'' h
    simp only [hG, if_neg h]
    rfl
  have hσ0 : 0 ≤ σ := sN (fun T _ => hg T)
  rw [← mul_prod_erase _ _ (mem_univ s),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hss, mem_univ s'⟩),
    hσ s (Or.inl rfl), hσ s' (Or.inr rfl)]
  have hrest : ∏ x ∈ (univ.erase s).erase s', ∑ T, G x T ≤ A ^ Fintype.card κ := by
    have : ∏ x ∈ (univ.erase s).erase s', ∑ T, G x T = A ^ ((univ.erase s).erase s').card := by
      rw [← prod_const]
      refine prod_congr rfl (fun x hx => hA' x ?_)
      rw [mem_erase, mem_erase] at hx
      push Not
      exact ⟨hx.2.1, hx.1⟩
    rw [this]
    exact pow_le_pow_right₀ hA (le_trans (card_le_card (fun x hx =>
      mem_of_mem_erase (mem_of_mem_erase hx))) (le_of_eq card_univ))
  have : σ * (σ * ∏ x ∈ (univ.erase s).erase s', ∑ T, G x T) ≤ σ * (σ * A ^ Fintype.card κ) :=
    mL (mL hrest hσ0) hσ0
  linarith [this]

end Tuples

/-! ### the main weight and its diagonal mass -/

section Main

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p : ι → ℕ) (ρ : ι → κ → ℕ)

/-- the truncated product coefficients -/
noncomputable def B6 (D : ℝ) (f : ι → Option κ) : ℝ :=
  if B0 p f ≤ D then ∏ s, B4 p (H7 f s) else 0

theorem L2 (hp : ∀ i, (p i).Prime) (f : ι → Option κ) :
    log (B0 p f) = ∑ i, (if f i = none then 0 else log (p i)) := by
  unfold B0
  rw [log_prod (fun i _ => by
    have : (0 : ℝ) < p i := by exact_mod_cast (hp i).pos
    split_ifs <;> positivity)]
  refine sC rfl (fun i _ => by split_ifs <;> simp)

/-- `∑_{i labelled} 1/(p_i - 1) ≤ log N / ((z-1) log z)` -/
theorem O6 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z)
    (hpz : ∀ i, z < p i) (f : ι → Option κ) :
    ∑ i, (if f i = none then 0 else 1 / ((p i : ℝ) - 1)) ≤
      log (B0 p f) / ((z - 1) * log z) := by
  have hl0 : 0 < log z := log_pos hz
  rw [L2 p hp, sum_div]
  refine sL (fun i _ => ?_)
  split_ifs
  · simp
  · have hzi := hpz i
    have hlz : log z ≤ log (p i) := lL (by linarith) hzi.le
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith

theorem N7 (hp : ∀ i, (p i).Prime) (hρ : ∀ i s, ρ i s < p i)
    (hρi : ∀ i, Function.Injective (ρ i)) {z D : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (f : ι → Option κ) (hN : B0 p f ≤ D) :
    ∑ g, |A9 p ρ f g| - B3 p f ≤
      (exp (Fintype.card κ * log D / ((z - 1) * log z)) - 1) * B3 p f := by
  rw [N8 p ρ hp hρ hρi]
  have hW := J3 p hp f
  have hl0 : 0 < log z := log_pos hz
  set k : ℝ := (Fintype.card κ : ℝ) with hkdef
  have hk : 0 ≤ k := cN _
  have hG : ∏ i, (if f i = none then 1 else 1 + (k - 1) / ((p i : ℝ) - 1)) ≤
      exp (k * log D / ((z - 1) * log z)) := by
    have h1 : ∏ i, (if f i = none then 1 else 1 + (k - 1) / ((p i : ℝ) - 1)) ≤
        ∏ i, exp (k * (if f i = none then 0 else 1 / ((p i : ℝ) - 1))) := by
      refine prod_le_prod (fun i _ => ?_) (fun i _ => ?_)
      · have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
        split_ifs
        · norm_num
        · have : 0 < (p i : ℝ) - 1 := by linarith
          by_cases hk1 : 1 ≤ k
          · have : 0 ≤ (k - 1) / ((p i : ℝ) - 1) := dN (by linarith) this.le
            linarith
          · have hkc : k = 0 := by
              have hc : (Fintype.card κ : ℝ) < 1 := lt_of_not_ge hk1
              have hc2 : Fintype.card κ < 1 := by exact_mod_cast hc
              have hc3 : Fintype.card κ = 0 := by omega
              rw [hkdef, hc3]; simp
            rw [hkc]
            have : (1 : ℝ) / ((p i : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            have : (0 - 1) / ((p i : ℝ) - 1) = -(1 / ((p i : ℝ) - 1)) := by ring
            linarith
      · have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
        split_ifs
        · simp
        · refine le_trans ?_ (add_one_le_exp _)
          have : 0 < (p i : ℝ) - 1 := by linarith
          have : (k - 1) / ((p i : ℝ) - 1) ≤ k * (1 / ((p i : ℝ) - 1)) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) this.le
          linarith
    refine le_trans h1 ?_
    rw [← exp_sum, exp_le_exp, ← mS]
    have h3 := O6 p hp hz hpz f
    have hN1 := I7 p hp f
    have hlog : log (B0 p f) ≤ log D := lL (by linarith) hN
    have hz1 : 0 < (z - 1) * log z := by
      have : 0 < z - 1 := by linarith
      positivity
    have h4 : log (B0 p f) / ((z - 1) * log z) ≤ log D / ((z - 1) * log z) :=
      div_le_div_of_nonneg_right hlog hz1.le
    calc k * ∑ i, (if f i = none then 0 else 1 / ((p i : ℝ) - 1))
        ≤ k * (log D / ((z - 1) * log z)) :=
          mL (h3.trans h4) hk
      _ = k * log D / ((z - 1) * log z) := by ring
  have := mL hG hW
  nlinarith

theorem K2 (D : ℝ) (f : ι → Option κ) :
    B6 p D f ^ 2 * B3 p f =
      if B0 p f ≤ D then ∏ s, (B4 p (H7 f s) ^ 2 * H0 p (H7 f s)) else 0 := by
  unfold B6
  split_ifs
  · rw [J2, ← prod_pow, ← prod_mul_distrib]
  · simp

theorem M6 (g : Finset ι → ℝ) :
    (∑ T, g T) ^ Fintype.card κ = ∑ F : κ → Finset ι, ∏ s, g (F s) := by
  rw [← Fintype.prod_sum (fun (_ : κ) T => g T), prod_const, card_univ]

/-- `∑_f ∏_s G(r_s f) prod^γ ≤ A_γ^k` -/
theorem O9 (hp : ∀ i, (p i).Prime) (g : Finset ι → ℝ) (hg : ∀ T, 0 ≤ g T)
    (γ : ℝ) :
    ∑ f : ι → Option κ, ∏ s, (g (H7 f s) * H3 p (H7 f s) ^ γ) ≤
      (∑ T, g T * H3 p T ^ γ) ^ Fintype.card κ := by
  rw [M6]
  exact O5 (fun F => ∏ s, (g (F s) * H3 p (F s) ^ γ))
    (fun F => pN (fun s _ => mN (hg _)
      (rpow_nonneg (le_trans zero_le_one (N0 p hp _)) _)))

theorem I9 (hp : ∀ i, (p i).Prime) (f : ι → Option κ) (γ : ℝ) :
    B0 p f ^ γ = ∏ s, H3 p (H7 f s) ^ γ := by
  rw [I6, finsetProd_rpow _ _ (fun s _ =>
    le_trans zero_le_one (N0 p hp _))]

/-- tail of the diagonal sum beyond the cutoff `D` -/
theorem P2 (hp : ∀ i, (p i).Prime) (g : Finset ι → ℝ) (hg : ∀ T, 0 ≤ g T)
    (D β : ℝ) (hD : 0 < D) (hβ : 0 ≤ β) :
    ∑ f : ι → Option κ, (if B0 p f ≤ D then 0 else ∏ s, g (H7 f s)) ≤
      exp (-(β * log D)) * (∑ T, g T * H3 p T ^ β) ^ Fintype.card κ := by
  have hpt : ∀ f : ι → Option κ, (if B0 p f ≤ D then 0 else ∏ s, g (H7 f s)) ≤
      exp (-(β * log D)) * ∏ s, (g (H7 f s) * H3 p (H7 f s) ^ β) := by
    intro f
    have hP : 0 ≤ ∏ s, g (H7 f s) := pN (fun s _ => hg _)
    rw [prod_mul_distrib, ← I9 p hp]
    have hN1 := I7 p hp f
    split_ifs with h
    · have : 0 ≤ B0 p f ^ β := rpow_nonneg (by linarith) _
      positivity
    · push Not at h
      have hratio : 1 ≤ exp (-(β * log D)) * B0 p f ^ β := by
        rw [rpow_def_of_pos (by linarith), ← exp_add, one_le_exp_iff]
        have := lL hD h.le
        nlinarith
      nlinarith
  refine le_trans (sL (fun f _ => hpt f)) ?_
  rw [← mS]
  exact mL (O9 p hp g hg β) (eP _).le

/-- lower bound for the diagonal mass `Δ` -/
theorem I3 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (D β K1 : ℝ) (hD : 0 < D) (hβ : 0 ≤ β) (hK1 : 0 ≤ K1)
    (hK : ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ β * H0 p T ≤ K1) :
    (∑ T, B4 p T ^ 2 * H0 p T) ^ Fintype.card κ *
      (1 - 4 * (Fintype.card κ : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2
        - exp (-(β * log D) + Fintype.card κ * β * K1 / A7 p))
      ≤ ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f := by
  set g : Finset ι → ℝ := fun T => B4 p T ^ 2 * H0 p T with hgdef
  have hg : ∀ T, 0 ≤ g T := fun T => mN (sq_nonneg _) (M5 p hp T)
  set A := ∑ T, g T with hAdef
  have hA1 : 1 ≤ A := H8 p hp
  set k := Fintype.card κ with hk
  have hBp := I1 p hz hB
  -- σ_i bound
  have hσ : ∀ i, ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), g T ≤
      2 / ((p i : ℝ) - 1) := by
    intro i
    refine le_trans (sL (fun T _ => ?_)) (O1 p hp hz hpz hB i)
    have ha := J5 p hp hz hpz hB T
    have hφ := M5 p hp T
    have : B4 p T ^ 2 ≤ |B4 p T| := by
      rw [← sq_abs]; nlinarith [aN (B4 p T)]
    exact mR this hφ
  -- the full sum over labellings
  have hfull : A ^ k * (1 - 4 * (k : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2) ≤
      ∑ f : ι → Option κ, ∏ s, g (H7 f s) := by
    have hs := P1 (κ := κ) (fun F => ∏ s, g (F s))
      (fun F => pN (fun s _ => hg _))
    rw [← M6] at hs
    have hpair : ∑ s : κ, ∑ s' : κ, ∑ i : ι, (if s ≠ s' then
        ∑ F : κ → Finset ι, (if i ∈ F s ∧ i ∈ F s' then ∏ s'', g (F s'') else 0) else 0) ≤
        ∑ s : κ, ∑ s' : κ, ∑ i : ι, 4 / ((p i : ℝ) - 1) ^ 2 * A ^ k := by
      refine sL (fun s _ => sL (fun s' _ =>
        sL (fun i _ => ?_)))
      have h2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      have hpos : 0 < (p i : ℝ) - 1 := by linarith
      split_ifs with hss
      · refine le_trans (M2 g hg hA1 s s' hss i) ?_
        have hσi := hσ i
        have hσ0 : 0 ≤ ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), g T :=
          sN (fun T _ => hg T)
        have hsq : (∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => i ∈ T), g T) ^ 2 ≤
            4 / ((p i : ℝ) - 1) ^ 2 := by
          have := pow_le_pow_left₀ hσ0 hσi 2
          rw [div_pow] at this; norm_num at this; linarith
        exact mR hsq (pow_nonneg (by linarith) _)
      · exact mN (by positivity) (pow_nonneg (by linarith) _)
    have hcnt : ∑ s : κ, ∑ s' : κ, ∑ i : ι, 4 / ((p i : ℝ) - 1) ^ 2 * A ^ k =
        A ^ k * (4 * (k : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
      rw [show (∑ i, 4 / ((p i : ℝ) - 1) ^ 2) = 4 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2 by
        rw [mS]; exact sC rfl (fun i _ => by ring)]
      rw [← hk]
      ring
    nlinarith [hs, hpair, hcnt]
  have htail := P2 (κ := κ) p hp g hg D β hD hβ
  have hAb := H9 p hp hz hpz hB K1 β hβ hK1 hK
  have hAbk : (∑ T, g T * H3 p T ^ β) ^ k ≤
      A ^ k * exp (k * β * K1 / A7 p) := by
    have h0 : 0 ≤ ∑ T, g T * H3 p T ^ β := sN (fun T _ => mN (hg T)
      (rpow_nonneg (le_trans zero_le_one (N0 p hp _)) _))
    have h1 : (∑ T, g T * H3 p T ^ β) ^ k ≤ (A * (1 + β * K1 / A7 p)) ^ k :=
      pow_le_pow_left₀ h0 hAb k
    have h2 : (1 + β * K1 / A7 p) ^ k ≤ exp (k * β * K1 / A7 p) := by
      have := add_one_le_exp (β * K1 / A7 p)
      calc (1 + β * K1 / A7 p) ^ k ≤ exp (β * K1 / A7 p) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = exp (k * β * K1 / A7 p) := by
            rw [← exp_nat_mul]; ring_nf
    rw [mul_pow] at h1
    exact le_trans h1 (mL h2 (pow_nonneg (by linarith) _))
  have hsplit : ∑ f : ι → Option κ, ∏ s, g (H7 f s) =
      ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f +
      ∑ f : ι → Option κ, (if B0 p f ≤ D then 0 else ∏ s, g (H7 f s)) := by
    rw [← sum_add_distrib]
    refine sC rfl (fun f _ => ?_)
    rw [K2]
    split_ifs <;> simp [hgdef]
  have hexp : exp (-(β * log D)) * (A ^ k * exp (k * β * K1 / A7 p)) =
      A ^ k * exp (-(β * log D) + k * β * K1 / A7 p) := by
    rw [exp_add]; ring
  have htail2 : ∑ f : ι → Option κ, (if B0 p f ≤ D then 0 else ∏ s, g (H7 f s)) ≤
      A ^ k * exp (-(β * log D) + k * β * K1 / A7 p) := by
    rw [← hexp]
    exact le_trans htail (mL hAbk (eP _).le)
  have e : A ^ k * (1 - 4 * (k : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2
      - exp (-(β * log D) + k * β * K1 / A7 p)) =
      A ^ k * (1 - 4 * (k : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2)
      - A ^ k * exp (-(β * log D) + k * β * K1 / A7 p) := by ring
  rw [e]
  linarith [hfull, hsplit, htail2]

end Main

/-! ### one uncovered form: the modified weight -/

section Eps

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ)

/-- the truncated one-coordinate sum `ε(m)` stays small -/
theorem K9 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (Fr : Finset ι) (N' D β K1 : ℝ) (hN' : 1 ≤ N')
    (hD : 0 < D) (hβ : 0 ≤ β)
    (hK : ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ β * H0 p T ≤ K1) :
    |∑ T ∈ Fr.powerset, (if N' * H3 p T ≤ D then B4 p T * H0 p T else 0)| ≤
      (1 + K1) * (N' ^ β * exp (-(β * log D))) +
        ∑ i ∈ univ.filter (fun i => i ∉ Fr), 2 / ((p i : ℝ) - 1) := by
  classical
  set Y : Finset ι → ℝ := fun T => B4 p T * H0 p T with hY
  have hYabs : ∀ T, |Y T| = |B4 p T| * H0 p T := fun T => by
    rw [hY]; simp only; rw [abs_mul, abs_of_nonneg (M5 p hp T)]
  set good : Finset ι → Prop := fun T => T ⊆ Fr ∧ N' * H3 p T ≤ D with hgood
  have h1 : ∑ T ∈ Fr.powerset, (if N' * H3 p T ≤ D then Y T else 0) =
      ∑ T, (if good T then Y T else 0) := by
    rw [← sum_filter, ← sum_filter]
    apply sC _ (fun _ _ => rfl)
    ext T; simp [hgood, mem_powerset]
  have h0 : ∑ T, Y T = 0 := O2 p hp hz hpz hB
  have h2 : ∑ T, (if good T then Y T else 0) = -∑ T, (if good T then 0 else Y T) := by
    have : ∑ T, (if good T then Y T else 0) + ∑ T, (if good T then 0 else Y T) = ∑ T, Y T := by
      rw [← sum_add_distrib]
      exact sC rfl (fun T _ => by split_ifs <;> simp)
    linarith
  rw [h1, h2, abs_neg]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  -- pointwise split
  have hpt : ∀ T, |(if good T then 0 else Y T)| ≤
      (∑ i ∈ univ.filter (fun i => i ∉ Fr), (if i ∈ T then |Y T| else 0)) +
        (N' * H3 p T) ^ β * exp (-(β * log D)) * |Y T| := by
    intro T
    have hnn1 : 0 ≤ ∑ i ∈ univ.filter (fun i => i ∉ Fr), (if i ∈ T then |Y T| else 0) :=
      sN (fun i _ => by split_ifs <;> simp)
    have hP1 := N0 p hp T
    have hNP : 1 ≤ N' * H3 p T := by nlinarith
    have hnn2 : 0 ≤ (N' * H3 p T) ^ β * exp (-(β * log D)) * |Y T| := by
      have := rpow_nonneg (by linarith : (0 : ℝ) ≤ N' * H3 p T) β
      positivity
    by_cases hg : good T
    · rw [if_pos hg, abs_zero]; linarith
    rw [if_neg hg]
    simp only [hgood, not_and_or] at hg
    rcases hg with hg | hg
    · obtain ⟨i, hiT, hiF⟩ := not_subset.1 hg
      have : |Y T| ≤ ∑ i ∈ univ.filter (fun i => i ∉ Fr), (if i ∈ T then |Y T| else 0) := by
        have hmem : i ∈ univ.filter (fun i => i ∉ Fr) := by simp [hiF]
        have := single_le_sum (f := fun i => if i ∈ T then |Y T| else 0)
          (fun i _ => by split_ifs <;> simp) hmem
        simpa [hiT] using this
      linarith
    · push Not at hg
      have hratio : 1 ≤ (N' * H3 p T) ^ β * exp (-(β * log D)) := by
        rw [rpow_def_of_pos (by linarith), ← exp_add, one_le_exp_iff]
        have := lL hD hg.le
        nlinarith
      have := mR hratio (aN (Y T))
      linarith
  refine le_trans (sL (fun T _ => hpt T)) ?_
  rw [sum_add_distrib, add_comm]
  refine add_le_add ?_ ?_
  · -- the cutoff part
    have e : ∀ T, (N' * H3 p T) ^ β * exp (-(β * log D)) * |Y T| =
        (N' ^ β * exp (-(β * log D))) * (|B4 p T| * H3 p T ^ β * H0 p T) := by
      intro T
      rw [mul_rpow (by linarith) (le_trans zero_le_one (N0 p hp T)), hYabs]
      ring
    simp_rw [e]
    rw [← mS, P0]
    simp only [J7, abs_one, M8, one_rpow, M3,
      mul_one]
    have : 0 ≤ N' ^ β * exp (-(β * log D)) :=
      mN (rpow_nonneg (by linarith) _) (eP _).le
    nlinarith
  · rw [sum_comm]
    refine sL (fun i _ => ?_)
    refine le_trans (le_of_eq ?_) (O1 p hp hz hpz hB i)
    rw [sum_filter]
    exact sC rfl (fun T _ => by rw [hYabs])

end Eps

section Uncov

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p : ι → ℕ) (ρ : ι → κ → ℕ)

/-- forget label `s0` -/
def P4 (s0 : κ) (f : ι → Option κ) : ι → Option κ :=
  fun i => if f i = some s0 then none else f i

/-- coefficients of the weight with form `s0` replaced by its uncovered value -/
noncomputable def E5 (D : ℝ) (s0 : κ) (f' : ι → Option κ) : ℝ :=
  ∑ f ∈ univ.filter (fun f => P4 s0 f = f'), B6 p D f * H0 p (H7 f s0)

theorem J0 (hp : ∀ i, (p i).Prime) (s0 : κ) (f : ι → Option κ) :
    B0 p (P4 s0 f) ≤ B0 p f := by
  unfold B0 P4
  refine prod_le_prod (fun i _ => by split_ifs <;> positivity) (fun i _ => ?_)
  by_cases h : f i = some s0
  · simp only [h, if_true, reduceCtorEq, if_false]
    exact_mod_cast (hp i).one_lt.le
  · simp [h]

theorem J1 (hp : ∀ i, (p i).Prime) (D : ℝ) (s0 : κ) (t : ℕ)
    (ht : ∀ i, t % p i ≠ ρ i s0) :
    ∑ f, B6 p D f * B1 p ρ f t = ∑ f', E5 p D s0 f' * B1 p ρ f' t := by
  have hpt : ∀ f : ι → Option κ, B1 p ρ f t =
      H0 p (H7 f s0) * B1 p ρ (P4 s0 f) t := by
    intro f
    unfold B1 H0 H7
    rw [prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    unfold P4
    by_cases h : f i = some s0
    · rw [h]; simp only [H6, H5, if_neg (ht i), if_true, mul_one]
    · rw [if_neg h, if_neg h, one_mul]
  rw [sC rfl (fun f _ => by rw [hpt f])]
  unfold E5
  simp_rw [sum_mul]
  rw [← sum_fiberwise (s := (univ : Finset (ι → Option κ))) (g := P4 s0)
    (f := fun (f : ι → Option κ) => B6 p D f * (H0 p (H7 f s0) *
      B1 p ρ (P4 s0 f) t))]
  refine sC rfl (fun f' _ => sC rfl (fun f hf => ?_))
  rw [mem_filter] at hf
  rw [hf.2]; ring

theorem K4 (hp : ∀ i, (p i).Prime) (D : ℝ) (s0 : κ) :
    ∑ f', |E5 p D s0 f'| * B0 p f' ≤ ∑ f : ι → Option κ, |B6 p D f| * B0 p f := by
  rw [← sum_fiberwise (s := (univ : Finset (ι → Option κ))) (g := P4 s0)
    (f := fun (f : ι → Option κ) => |B6 p D f| * B0 p f)]
  refine sL (fun f' _ => ?_)
  unfold E5
  have hN := I8 p f'
  refine le_trans (mR (abs_sum_le_sum_abs _ _) hN) ?_
  rw [sum_mul]
  refine sL (fun f hf => ?_)
  rw [mem_filter] at hf
  rw [abs_mul, abs_of_nonneg (M5 p hp _), ← hf.2]
  have h1 := M4 p hp (H7 f s0)
  have h2 := J0 p hp s0 f
  have h3 := M5 p hp (H7 f s0)
  have h4 := I8 p (P4 s0 f)
  have h5 := aN (B6 p D f)
  calc |B6 p D f| * H0 p (H7 f s0) * B0 p (P4 s0 f)
      ≤ |B6 p D f| * 1 * B0 p (P4 s0 f) := by gcongr
    _ ≤ |B6 p D f| * B0 p f := by rw [mul_one]; gcongr

theorem K6 (hp : ∀ i, (p i).Prime) (D : ℝ) (s0 : κ) (f' : ι → Option κ) (h : E5 p D s0 f' ≠ 0) :
    B0 p f' ≤ D := by
  by_contra hc
  apply h
  unfold E5
  refine sum_eq_zero (fun f hf => ?_)
  rw [mem_filter] at hf
  have : ¬ B0 p f ≤ D := fun h' => hc (le_trans (hf.2 ▸ J0 p hp s0 f) h')
  simp [B6, this]

theorem N2 (s0 : κ) (x : ℝ) (y : κ → ℝ) (hy : y s0 = 1) :
    ∏ s, (if s = s0 then x else y s) = x * ∏ s, y s := by
  rw [← mul_prod_erase _ _ (mem_univ s0), ← mul_prod_erase _ y
    (mem_univ s0), hy, if_pos rfl, one_mul]
  congr 1
  exact prod_congr rfl (fun s hs => by rw [if_neg (ne_of_mem_erase hs)])

/-- explicit form of `c'` on labellings avoiding `s0` -/
theorem K5 (D : ℝ) (s0 : κ) (f' : ι → Option κ) (hav : ∀ i, f' i ≠ some s0) :
    E5 p D s0 f' = (∏ s, B4 p (H7 f' s)) *
      ∑ T ∈ (univ.filter (fun i => f' i = none)).powerset,
        (if B0 p f' * H3 p T ≤ D then B4 p T * H0 p T else 0) := by
  classical
  set Fr := univ.filter (fun i => f' i = none) with hFr
  set ext : Finset ι → ι → Option κ := fun T i => if i ∈ T then some s0 else f' i with hext
  have hr0 : H7 f' s0 = ∅ := by
    ext i; simp [H7, hav i]
  have hr_ext : ∀ T, T ⊆ Fr → ∀ s, H7 (ext T) s = if s = s0 then T else H7 f' s := by
    intro T hT s
    ext i
    rw [M1]
    simp only [hext]
    by_cases hs : s = s0
    · subst hs
      rw [if_pos rfl]
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi, hav i]
    · rw [if_neg hs, M1]
      by_cases hi : i ∈ T
      · have : f' i = none := by
          have := hT hi; rw [hFr, mem_filter] at this; exact this.2
        simp [hi, this, Ne.symm hs]
      · simp [hi]
  have hN_ext : ∀ T, T ⊆ Fr → B0 p (ext T) = B0 p f' * H3 p T := by
    intro T hT
    unfold B0 H3
    rw [show ∏ i ∈ T, (p i : ℝ) = ∏ i, (if i ∈ T then (p i : ℝ) else 1) by
      rw [← prod_filter]; congr 1; ext; simp, ← prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    simp only [hext, mem_univ, true_and]
    by_cases hi : i ∈ T
    · have : f' i = none := by
        have := hT hi; rw [hFr, mem_filter] at this; exact this.2
      simp [hi, this]
    · simp [hi]
  unfold E5
  rw [mS]
  refine sum_nbij' (fun f => H7 f s0) ext ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    simp only [mem_coe, mem_powerset]
    intro i hi
    rw [M1] at hi
    rw [hFr, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← hf]; simp [P4, hi]
  · intro T hT
    simp only [mem_coe, mem_powerset] at hT
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    funext i
    simp only [P4, hext]
    by_cases hi : i ∈ T
    · have : f' i = none := by
        have := hT hi; rw [hFr, mem_filter] at this; exact this.2
      simp [hi, this]
    · simp [hi, hav i]
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    funext i
    simp only [hext, M1]
    by_cases hi : f i = some s0
    · simp [hi]
    · rw [if_neg hi, ← hf]; simp [P4, hi]
  · intro T hT
    simp only [mem_coe, mem_powerset] at hT
    rw [hr_ext T hT s0, if_pos rfl]
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    have hTsub : H7 f s0 ⊆ Fr := by
      intro i hi
      rw [M1] at hi
      rw [hFr, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← hf]; simp [P4, hi]
    have hfe : ext (H7 f s0) = f := by
      funext i
      simp only [hext, M1]
      by_cases hi : f i = some s0
      · simp [hi]
      · rw [if_neg hi, ← hf]; simp [P4, hi]
    conv_lhs => rw [← hfe]
    unfold B6
    rw [hN_ext _ hTsub]
    have hprod : ∏ s, B4 p (H7 (ext (H7 f s0)) s) =
        B4 p (H7 f s0) * ∏ s, B4 p (H7 f' s) := by
      simp_rw [hr_ext _ hTsub]
      have := N2 s0 (B4 p (H7 f s0)) (fun s => B4 p (H7 f' s))
        (by simp only [hr0, J7])
      rw [← this]
      exact prod_congr rfl (fun s _ => by split_ifs <;> rfl)
    rw [hprod]
    split_ifs <;> (try rw [hfe]) <;> ring

end Uncov

/-! ### the comparison -/

section Final

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p : ι → ℕ) (ρ : ι → κ → ℕ)

theorem I0 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (K1 γ : ℝ) (hγ : 0 ≤ γ) (hK1 : 0 ≤ K1)
    (hK : ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ γ * H0 p T ≤ K1) (k : ℕ) :
    (∑ T, B4 p T ^ 2 * H0 p T * H3 p T ^ γ) ^ k ≤
      (∑ T, B4 p T ^ 2 * H0 p T) ^ k * exp (k * γ * K1 / A7 p) := by
  have hBp := I1 p hz hB
  have hA1 := H8 p hp
  have hAb := H9 p hp hz hpz hB K1 γ hγ hK1 hK
  have h0 : 0 ≤ ∑ T, B4 p T ^ 2 * H0 p T * H3 p T ^ γ :=
    sN (fun T _ => mN (mN (sq_nonneg _)
      (M5 p hp T))
      (rpow_nonneg (le_trans zero_le_one (N0 p hp _)) _))
  have h1 := pow_le_pow_left₀ h0 hAb k
  have h2 : (1 + γ * K1 / A7 p) ^ k ≤ exp (k * γ * K1 / A7 p) := by
    have := add_one_le_exp (γ * K1 / A7 p)
    calc (1 + γ * K1 / A7 p) ^ k ≤ exp (γ * K1 / A7 p) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = exp (k * γ * K1 / A7 p) := by
          rw [← exp_nat_mul]; ring_nf
  rw [mul_pow] at h1
  exact le_trans h1 (mL h2 (pow_nonneg (by linarith) _))

theorem K3 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (D : ℝ) (hD : 1 ≤ D) :
    ∑ f : ι → Option κ, |B6 p D f| * B0 p f ≤ D ^ 2 * 2 ^ Fintype.card κ := by
  set g : Finset ι → ℝ := fun T => |B4 p T| * H0 p T with hg
  have hgn : ∀ T, 0 ≤ g T := fun T => mN (aN _) (M5 p hp T)
  have hpt : ∀ f : ι → Option κ, |B6 p D f| * B0 p f ≤ D ^ 2 * ∏ s, g (H7 f s) := by
    intro f
    unfold B6
    split_ifs with h
    · have hN1 := I7 p hp f
      have hdiv : (∏ s, |B4 p (H7 f s)|) / B0 p f ≤ ∏ s, g (H7 f s) := by
        rw [I6, ← prod_div_distrib]
        refine prod_le_prod (fun s _ => dN (aN _)
          (le_trans zero_le_one (N0 p hp _))) (fun s _ => ?_)
        rw [hg, div_eq_mul_one_div]
        exact mL (L1 p hp _) (aN _)
      rw [abs_prod]
      have hP : 0 ≤ ∏ s, |B4 p (H7 f s)| := pN (fun s _ => aN _)
      have e : (∏ s, |B4 p (H7 f s)|) * B0 p f =
          B0 p f ^ 2 * ((∏ s, |B4 p (H7 f s)|) / B0 p f) := by
        field_simp
      rw [e]
      have hN2 : B0 p f ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h 2
      have hq : 0 ≤ (∏ s, |B4 p (H7 f s)|) / B0 p f := dN hP (by linarith)
      calc B0 p f ^ 2 * ((∏ s, |B4 p (H7 f s)|) / B0 p f)
          ≤ D ^ 2 * ((∏ s, |B4 p (H7 f s)|) / B0 p f) := mR hN2 hq
        _ ≤ D ^ 2 * ∏ s, g (H7 f s) := mL hdiv (by positivity)
    · simp only [abs_zero, zero_mul]
      exact mN (by positivity) (pN (fun s _ => hgn _))
  refine le_trans (sL (fun f _ => hpt f)) ?_
  rw [← mS]
  refine mL ?_ (by positivity)
  have h1 := O5 (κ := κ) (fun F => ∏ s, g (F s))
    (fun F => pN (fun s _ => hgn _))
  rw [← M6] at h1
  refine le_trans h1 (le_of_eq ?_)
  rw [hg, O4 p hp hz hpz hB]

/-- diagonal mass of the modified weight -/
theorem I2 (hp : ∀ i, (p i).Prime) {z : ℝ} (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (D β K1 : ℝ) (hD : 1 ≤ D) (hβ : 0 ≤ β) (hK1 : 0 ≤ K1)
    (hK : ∀ γ, 0 ≤ γ → γ ≤ 2 * β → ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ γ * H0 p T ≤ K1) (s0 : κ) :
    ∑ f', E5 p D s0 f' ^ 2 * B3 p f' ≤
      (∑ T, B4 p T ^ 2 * H0 p T) ^ Fintype.card κ *
        (2 * (1 + K1) ^ 2 * exp (-(2 * β * log D) +
          Fintype.card κ * (2 * β) * K1 / A7 p) +
         2 * (2 * log D / ((z - 1) * log z)) ^ 2) := by
  set g : Finset ι → ℝ := fun T => B4 p T ^ 2 * H0 p T with hgdef
  have hg : ∀ T, 0 ≤ g T := fun T => mN (sq_nonneg _) (M5 p hp T)
  set η := 2 * log D / ((z - 1) * log z) with hη
  set E := exp (-(β * log D)) with hE
  have hl0 : 0 < log z := log_pos hz
  have hz1 : 0 < (z - 1) * log z := mP (by linarith) hl0
  have hη0 : 0 ≤ η := dN (by have := lN hD; linarith) hz1.le
  have hD0 : 0 < D := by linarith
  -- pointwise bound
  have hpt : ∀ f' : ι → Option κ, E5 p D s0 f' ^ 2 * B3 p f' ≤
      (∏ s, g (H7 f' s)) * (2 * (1 + K1) ^ 2 * (B0 p f' ^ (2 * β) * E ^ 2) + 2 * η ^ 2) := by
    intro f'
    have hPg : 0 ≤ ∏ s, g (H7 f' s) := pN (fun s _ => hg _)
    have hN1 := I7 p hp f'
    have hR : 0 ≤ 2 * (1 + K1) ^ 2 * (B0 p f' ^ (2 * β) * E ^ 2) + 2 * η ^ 2 := by
      have := rpow_nonneg (by linarith : (0 : ℝ) ≤ B0 p f') (2 * β)
      positivity
    by_cases hc : E5 p D s0 f' = 0
    · rw [hc]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact mN hPg hR
    have hND := K6 p hp D s0 f' hc
    have hav : ∀ i, f' i ≠ some s0 := by
      intro i hi
      apply hc
      unfold E5
      refine sum_eq_zero (fun f hf => ?_)
      rw [mem_filter] at hf
      have := congrFun hf.2 i
      simp only [P4] at this
      split_ifs at this with h
      · rw [hi] at this; exact absurd this (by simp)
      · rw [hi] at this; exact absurd this h
    rw [K5 p D s0 f' hav]
    set ε := ∑ T ∈ (univ.filter (fun i => f' i = none)).powerset,
        (if B0 p f' * H3 p T ≤ D then B4 p T * H0 p T else 0) with hε
    have hεb := K9 p hp hz hpz hB (univ.filter (fun i => f' i = none)) (B0 p f') D β K1
      hN1 hD0 hβ (hK β hβ (by linarith))
    have hlab : ∑ i ∈ univ.filter (fun i => i ∉ univ.filter (fun i => f' i = none)),
        2 / ((p i : ℝ) - 1) ≤ η := by
      have h1 : ∑ i ∈ univ.filter (fun i => i ∉ univ.filter (fun i => f' i = none)),
          2 / ((p i : ℝ) - 1) = 2 * ∑ i, (if f' i = none then 0 else 1 / ((p i : ℝ) - 1)) := by
        rw [sum_filter, mS]
        refine sC rfl (fun i _ => ?_)
        by_cases h : f' i = none <;> simp [h] <;> ring
      rw [h1, hη]
      have h2 := O6 p hp hz hpz f'
      have h3 : log (B0 p f') ≤ log D := lL (by linarith) hND
      have h4 := div_le_div_of_nonneg_right h3 hz1.le
      rw [mul_div_assoc]
      linarith
    set x := (1 + K1) * (B0 p f' ^ β * E) with hx
    have hx0 : 0 ≤ x := by
      have := rpow_nonneg (by linarith : (0 : ℝ) ≤ B0 p f') β
      have : 0 < E := eP _
      positivity
    have hεabs : |ε| ≤ x + η := by linarith
    have hεsq : ε ^ 2 ≤ 2 * x ^ 2 + 2 * η ^ 2 := by
      have h1 : ε ^ 2 ≤ (x + η) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (aN _) hεabs 2
      nlinarith [sq_nonneg (x - η)]
    have hxsq : x ^ 2 = (1 + K1) ^ 2 * (B0 p f' ^ (2 * β) * E ^ 2) := by
      rw [hx, mul_pow, mul_pow, mul_comm 2 β, rpow_mul (by linarith), rpow_two]
    have hPW : (∏ s, B4 p (H7 f' s)) ^ 2 * B3 p f' = ∏ s, g (H7 f' s) := by
      rw [J2, ← prod_pow, ← prod_mul_distrib]
    calc ((∏ s, B4 p (H7 f' s)) * ε) ^ 2 * B3 p f'
        = (∏ s, g (H7 f' s)) * ε ^ 2 := by rw [← hPW]; ring
      _ ≤ (∏ s, g (H7 f' s)) * (2 * x ^ 2 + 2 * η ^ 2) := mL hεsq hPg
      _ = _ := by rw [hxsq]; ring
  refine le_trans (sL (fun f' _ => hpt f')) ?_
  -- sum up
  have hsplit : ∀ f' : ι → Option κ,
      (∏ s, g (H7 f' s)) * (2 * (1 + K1) ^ 2 * (B0 p f' ^ (2 * β) * E ^ 2) + 2 * η ^ 2) =
      (2 * (1 + K1) ^ 2 * E ^ 2) * ∏ s, (g (H7 f' s) * H3 p (H7 f' s) ^ (2 * β)) +
      (2 * η ^ 2) * ∏ s, g (H7 f' s) := by
    intro f'
    rw [show ∏ s, (g (H7 f' s) * H3 p (H7 f' s) ^ (2 * β)) =
        (∏ s, g (H7 f' s)) * B0 p f' ^ (2 * β) by
      rw [prod_mul_distrib (f := fun s => g (H7 f' s)), I9 p hp]]
    ring
  rw [sC rfl (fun f' _ => hsplit f')]
  rw [sum_add_distrib, ← mS, ← mS]
  have hs1 := O9 (κ := κ) p hp g hg (2 * β)
  have hs0 : ∑ f' : ι → Option κ, ∏ s, g (H7 f' s) ≤ (∑ T, g T) ^ Fintype.card κ := by
    have h1 := O5 (κ := κ) (fun F => ∏ s, g (F s))
      (fun F => pN (fun s _ => hg _))
    rw [← M6] at h1
    exact h1
  have hAp := I0 p hp hz hpz hB K1 (2 * β) (by linarith) hK1 (hK _ (by linarith) le_rfl)
    (Fintype.card κ)
  set A := ∑ T, B4 p T ^ 2 * H0 p T
  have hA1 : 1 ≤ A := H8 p hp
  have hE2 : E ^ 2 * exp (Fintype.card κ * (2 * β) * K1 / A7 p) =
      exp (-(2 * β * log D) + Fintype.card κ * (2 * β) * K1 / A7 p) := by
    rw [hE, sq, ← exp_add, ← exp_add]; ring_nf
  have hc1 : 0 ≤ 2 * (1 + K1) ^ 2 * E ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * η ^ 2 := by positivity
  have t1 : 2 * (1 + K1) ^ 2 * E ^ 2 * ∑ f' : ι → Option κ,
      ∏ s, (g (H7 f' s) * H3 p (H7 f' s) ^ (2 * β)) ≤
      2 * (1 + K1) ^ 2 * E ^ 2 * (A ^ Fintype.card κ *
        exp (Fintype.card κ * (2 * β) * K1 / A7 p)) :=
    mL (le_trans hs1 hAp) hc1
  have t2 : 2 * η ^ 2 * ∑ f' : ι → Option κ, ∏ s, g (H7 f' s)
      ≤ 2 * η ^ 2 * A ^ Fintype.card κ := mL hs0 hc2
  have e3 : 2 * (1 + K1) ^ 2 * E ^ 2 * (A ^ Fintype.card κ *
        exp (Fintype.card κ * (2 * β) * K1 / A7 p)) =
      A ^ Fintype.card κ * (2 * (1 + K1) ^ 2 *
        exp (-(2 * β * log D) + Fintype.card κ * (2 * β) * K1 / A7 p)) := by
    rw [← hE2]; ring
  nlinarith [t1, t2, e3]

/-- **The abstract covering theorem.** -/
theorem B5 (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hρ : ∀ i s, ρ i s < p i) (hρi : ∀ i, Function.Injective (ρ i))
    (z D β K1 : ℝ) (T : ℕ) (hz : 1 < z) (hpz : ∀ i, z < p i)
    (hB : 1 ≤ A7 p * log z) (hD : 1 ≤ D) (hβ : 0 ≤ β) (hK1 : 0 ≤ K1)
    (hK : ∀ γ, 0 ≤ γ → γ ≤ 2 * β → ∑ T ∈ (univ : Finset (Finset ι)).filter (fun T => T ≠ ∅),
        |B4 p T| * H3 p T ^ γ * H0 p T ≤ K1) (hT : 0 < T)
    (hεG : exp (Fintype.card κ * log D / ((z - 1) * log z)) - 1 ≤ 1)
    (hmain : 2 * (D ^ 2 * 2 ^ Fintype.card κ) ^ 2 / T +
      Fintype.card κ * (2 * (2 * (1 + K1) ^ 2 * exp (-(2 * β * log D) +
          Fintype.card κ * (2 * β) * K1 / A7 p) +
         2 * (2 * log D / ((z - 1) * log z)) ^ 2) +
        2 * (D ^ 2 * 2 ^ Fintype.card κ) ^ 2 / T) <
      (1 - (exp (Fintype.card κ * log D / ((z - 1) * log z)) - 1)) *
        (1 - 4 * (Fintype.card κ : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2
          - exp (-(β * log D) + Fintype.card κ * β * K1 / A7 p))) :
    ∃ t < T, ∀ s, ∃ i, (t + 1) % p i = ρ i s := by
  by_contra hcon
  push Not at hcon
  set k := Fintype.card κ with hk
  set εG := exp (k * log D / ((z - 1) * log z)) - 1 with hεGdef
  have hεG0 : 0 ≤ εG := by
    have hl0 : 0 < log z := log_pos hz
    have : 0 ≤ k * log D / ((z - 1) * log z) :=
      dN (mN (cN _) (lN hD))
        (mP (by linarith) hl0).le
    have := add_one_le_exp (k * log D / ((z - 1) * log z))
    linarith
  set A := ∑ T, B4 p T ^ 2 * H0 p T with hA
  have hA1 : 1 ≤ A := H8 p hp
  have hAk : 1 ≤ A ^ k := one_le_pow₀ hA1
  set Y := 2 * (1 + K1) ^ 2 * exp (-(2 * β * log D) + k * (2 * β) * K1 / A7 p) +
         2 * (2 * log D / ((z - 1) * log z)) ^ 2 with hY
  set e := 1 - 4 * (k : ℝ) ^ 2 * ∑ i, 1 / ((p i : ℝ) - 1) ^ 2
          - exp (-(β * log D) + k * β * K1 / A7 p) with he
  set X := D ^ 2 * 2 ^ k with hX
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hXc : ∑ f : ι → Option κ, |B6 p D f| * B0 p f ≤ X :=
    K3 (κ := κ) p hp hz hpz hB D hD
  have hX0 : 0 ≤ ∑ f : ι → Option κ, |B6 p D f| * B0 p f :=
    sN (fun f _ => mN (aN _) (I8 p f))
  -- lower bound for S1
  set S1 := ∑ t ∈ range T, (∑ f, B6 p D f * B1 p ρ f (t + 1)) ^ 2 with hS1
  have hQ := J9 p ρ hp hinj (B6 p D) T
  have hG := L0 p ρ hp hρ (B6 p D)
  have hrow : ∑ f, B6 p D f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f) ≤
      εG * ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f := by
    rw [mS]
    refine sL (fun f _ => ?_)
    by_cases hc : B6 p D f = 0
    · simp [hc]
    have hN : B0 p f ≤ D := by
      by_contra h; apply hc; simp [B6, h]
    have := N7 p ρ hp hρ hρi hz hpz f hN
    have hc2 : 0 ≤ B6 p D f ^ 2 := sq_nonneg _
    calc B6 p D f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f)
        ≤ B6 p D f ^ 2 * (εG * B3 p f) := mL this hc2
      _ = _ := by ring
  have hΔ := I3 (κ := κ) p hp hz hpz hB D β K1 (by linarith) hβ hK1
    (hK β hβ (by linarith))
  have hX2 : (∑ f : ι → Option κ, |B6 p D f| * B0 p f) ^ 2 ≤ X ^ 2 :=
    pow_le_pow_left₀ hX0 hXc 2
  have hS1low : (T : ℝ) * ((1 - εG) * (A ^ k * e)) - 2 * X ^ 2 ≤ S1 := by
    have h1 : (1 - εG) * (A ^ k * e) ≤ ∑ f, ∑ g, B6 p D f * B6 p D g * A9 p ρ f g := by
      have hΔ' : (1 - εG) * (A ^ k * e) ≤
          (1 - εG) * ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f :=
        mL hΔ (by linarith)
      have := abs_le.1 hG
      have e1 : (1 - εG) * ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f =
          ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f -
            εG * ∑ f : ι → Option κ, B6 p D f ^ 2 * B3 p f := by ring
      linarith
    have h2 := abs_le.1 hQ
    have h3 := mL h1 hTpos.le
    linarith
  -- upper bound for S1
  have hstep : ∀ t ∈ range T, (∑ f, B6 p D f * B1 p ρ f (t + 1)) ^ 2 ≤
      ∑ s, (∑ f', E5 p D s f' * B1 p ρ f' (t + 1)) ^ 2 := by
    intro t ht
    obtain ⟨s, hs⟩ := hcon t (mem_range.1 ht)
    rw [J1 p ρ hp D s (t + 1) hs]
    exact single_le_sum (f := fun s => (∑ f', E5 p D s f' * B1 p ρ f' (t + 1)) ^ 2)
      (fun s _ => sq_nonneg _) (mem_univ s)
  have hper : ∀ s, ∑ t ∈ range T, (∑ f', E5 p D s f' * B1 p ρ f' (t + 1)) ^ 2 ≤
      (T : ℝ) * (2 * (A ^ k * Y)) + 2 * X ^ 2 := by
    intro s
    have hQs := J9 p ρ hp hinj (E5 p D s) T
    have hGs := L0 p ρ hp hρ (E5 p D s)
    have hrows : ∑ f, E5 p D s f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f) ≤
        εG * ∑ f, E5 p D s f ^ 2 * B3 p f := by
      rw [mS]
      refine sL (fun f _ => ?_)
      by_cases hc : E5 p D s f = 0
      · simp [hc]
      have hN := K6 p hp D s f hc
      have := N7 p ρ hp hρ hρi hz hpz f hN
      have hc2 : 0 ≤ E5 p D s f ^ 2 := sq_nonneg _
      calc E5 p D s f ^ 2 * (∑ g, |A9 p ρ f g| - B3 p f)
          ≤ E5 p D s f ^ 2 * (εG * B3 p f) := mL this hc2
        _ = _ := by ring
    have hΔs := I2 p hp hz hpz hB D β K1 hD hβ hK1 hK s
    have hΔs0 : 0 ≤ ∑ f, E5 p D s f ^ 2 * B3 p f :=
      sN (fun f _ => mN (sq_nonneg _) (J3 p hp f))
    have hXs := K4 p hp D s
    have hXs0 : 0 ≤ ∑ f', |E5 p D s f'| * B0 p f' :=
      sN (fun f _ => mN (aN _) (I8 p f))
    have hXs2 : (∑ f', |E5 p D s f'| * B0 p f') ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ hXs0 (le_trans hXs hXc) 2
    have hq1 : ∑ f, ∑ g, E5 p D s f * E5 p D s g * A9 p ρ f g ≤ 2 * (A ^ k * Y) := by
      have := abs_le.1 hGs
      have hm1 : εG * ∑ f, E5 p D s f ^ 2 * B3 p f ≤ 1 * ∑ f, E5 p D s f ^ 2 * B3 p f :=
        mR hεG hΔs0
      linarith
    have h2 := abs_le.1 hQs
    have h3 := mL hq1 hTpos.le
    linarith
  have hS1up : S1 ≤ k * ((T : ℝ) * (2 * (A ^ k * Y)) + 2 * X ^ 2) := by
    refine le_trans (sL hstep) ?_
    rw [sum_comm]
    refine le_trans (sL (fun s _ => hper s)) (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hk]
  -- contradiction
  have hmain' : 2 * X ^ 2 / T + k * (2 * Y + 2 * X ^ 2 / T) < (1 - εG) * e := hmain
  have hTA : 0 < (T : ℝ) * A ^ k := by positivity
  have hm := mul_lt_mul_of_pos_left hmain' hTA
  have hXX : 2 * X ^ 2 ≤ (T : ℝ) * A ^ k * (2 * X ^ 2 / T) := by
    rw [show (T : ℝ) * A ^ k * (2 * X ^ 2 / T) = A ^ k * (2 * X ^ 2) by field_simp]
    nlinarith [sq_nonneg X]
  have hk0 : (0 : ℝ) ≤ k := cN _
  have hkX : (k : ℝ) * (2 * X ^ 2) ≤ k * ((T : ℝ) * A ^ k * (2 * X ^ 2 / T)) :=
    mL hXX hk0
  have hexp : (T : ℝ) * A ^ k * (2 * X ^ 2 / T + k * (2 * Y + 2 * X ^ 2 / T)) =
      (T : ℝ) * A ^ k * (2 * X ^ 2 / T) + k * ((T : ℝ) * A ^ k * (2 * X ^ 2 / T)) +
        k * ((T : ℝ) * (2 * (A ^ k * Y))) := by ring
  have hexp2 : (T : ℝ) * A ^ k * ((1 - εG) * e) = (T : ℝ) * ((1 - εG) * (A ^ k * e)) := by ring
  have hk2 : (k : ℝ) * ((T : ℝ) * (2 * (A ^ k * Y)) + 2 * X ^ 2) =
      k * ((T : ℝ) * (2 * (A ^ k * Y))) + k * (2 * X ^ 2) := by ring
  linarith [hS1low, hS1up, hm, hXX, hkX, hexp, hexp2, hk2]

end Final

/-! ### Proposition 1.2 -/

section Prop12

/-- divisibility from the residue condition -/
theorem K8 (q Q b s t : ℕ) (hq : q.Prime) (hQ : ¬ q ∣ Q)
    (ht : t % q = ((-((b + s : ℕ) : ZMod q)) * ((Q : ZMod q))⁻¹).val) :
    q ∣ b + Q * t + s := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hQ0 : (Q : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hQ
  have h1 : ((t : ℕ) : ZMod q) = (-((b + s : ℕ) : ZMod q)) * ((Q : ZMod q))⁻¹ := by
    rw [← ZMod.natCast_mod, ht, ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h1]
  push_cast
  field_simp
  ring

theorem N6 (q Q b H : ℕ) (hq : q.Prime) (hQ : ¬ q ∣ Q) (hH : H < q) (s s' : ℕ)
    (hs : s ≤ H) (hs' : s' ≤ H)
    (h : ((-((b + s : ℕ) : ZMod q)) * ((Q : ZMod q))⁻¹).val =
      ((-((b + s' : ℕ) : ZMod q)) * ((Q : ZMod q))⁻¹).val) : s = s' := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hQ0 : (Q : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hQ
  have h1 := ZMod.val_injective q h
  have h2 : ((b + s : ℕ) : ZMod q) = ((b + s' : ℕ) : ZMod q) := by
    have := congrArg (fun v => -v * (Q : ZMod q)) h1
    simp only [neg_mul, neg_neg] at this
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hQ0, mul_one, mul_one] at this
    exact this
  push_cast at h2
  have h3 : ((s : ℕ) : ZMod q) = ((s' : ℕ) : ZMod q) := add_left_cancel h2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact h3

theorem K7 (x : ℝ) (n : ℕ) (hn : 3 ≤ n) (hx1 : 1 ≤ x) (hxn : x < n + 1) :
    x * log x ^ 2 < (n : ℝ) ^ 4 := by
  have hl0 : 0 ≤ log x := lN hx1
  have hl : log x < x := lt_of_le_of_lt (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hl0 hl.le 2
  have h2 : x * log x ^ 2 ≤ x ^ 3 := by nlinarith
  have h3 : x ^ 3 < ((n : ℝ) + 1) ^ 3 := pow_lt_pow_left₀ hxn (by linarith) (by norm_num)
  have h4 : ((n : ℝ) + 1) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith [sq_nonneg ((n : ℝ) - 3)]
  linarith

theorem M7 (n Y : ℕ) (hY : Y = ⌊exp (√n)⌋₊) (C : ℝ)
    (hM : |∑ p ∈ (range (Y + 1)).filter Nat.Prime, (1 : ℝ) / p - log (log Y)| ≤ C) :
    ∑ q ∈ H2 n, 1 / (q : ℝ) ≤ log (log Y) + C := by
  have hsub : H2 n ⊆ (range (Y + 1)).filter Nat.Prime := by
    intro q hq
    rw [H2, mem_filter, mem_Ioc] at hq
    rw [mem_filter, mem_range]
    exact ⟨by omega, hq.2⟩
  have h1 : ∑ q ∈ H2 n, 1 / (q : ℝ) ≤
      ∑ q ∈ (range (Y + 1)).filter Nat.Prime, 1 / (q : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
  have := (abs_le.1 hM).2
  linarith

theorem H4 :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ H : ℕ, x < H → (H : ℝ) ≤ x * log x ^ 2 →
    ∀ S : Finset ℕ, S ⊆ Icc 1 H → (S.card : ℝ) ≤ δ * x →
    ∀ b : ℕ, b < primorial ⌊x⌋₊ →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ exp x ∧ ∀ s ∈ S, ¬ (b + primorial ⌊x⌋₊ * t + s).Prime := by
  obtain ⟨b0, K1, hb0, hK1, n1, hcoef⟩ := D8
  obtain ⟨C, hC⟩ := F5
  obtain ⟨N, hN⟩ := G9 b0 K1 (max C 0) hb0 hK1 (le_max_right _ _)
  obtain ⟨Nθ, hNθ⟩ := G7
  set δ := min (1 / 10) (b0 / (64 * (K1 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ0, (N + n1 + Nθ + ⌈exp (1 / b0)⌉₊ + 100 : ℕ), ?_⟩
  intro x hx H hxH hHx S hS hSc b _hb
  set n := ⌊x⌋₊ with hn
  have hx0 : (0 : ℝ) ≤ x := le_trans (cN _) hx
  have hnM : N + n1 + Nθ + ⌈exp (1 / b0)⌉₊ + 100 ≤ n := Nat.le_floor hx
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hn3 : 3 ≤ n := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
  have hx1 : 1 ≤ x := by linarith
  -- the data
  set P := H2 n with hP
  set Y := ⌊exp (√n)⌋₊ with hYdef
  set Q := primorial n with hQ
  let p : P → ℕ := fun i => (i : ℕ)
  have hmemP : ∀ q ∈ P, q.Prime ∧ n ^ 4 < q ∧ q ≤ Y := by
    intro q hq
    rw [hP, H2, mem_filter, mem_Ioc] at hq
    exact ⟨hq.2, hq.1.1, hq.1.2⟩
  have hp : ∀ i : P, (p i).Prime := fun i => (hmemP i.1 i.2).1
  have hpinj : Function.Injective p := Subtype.val_injective
  have hHn : H < n ^ 4 := by
    have := K7 x n hn3 hx1 hxn
    have h' : (H : ℝ) < (n : ℝ) ^ 4 := lt_of_le_of_lt hHx this
    exact_mod_cast h'
  have hpH : ∀ i : P, H < p i := fun i => lt_trans hHn (hmemP i.1 i.2).2.1
  have hQd : ∀ i : P, ¬ p i ∣ Q := by
    intro i hd
    have := ((hp i).dvd_primorial_iff).1 hd
    have h2 : n ^ 4 < p i := (hmemP i.1 i.2).2.1
    have : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    omega
  let ρ : P → S → ℕ := fun i s =>
    ((-((b + (s : ℕ) : ℕ) : ZMod (p i))) * ((Q : ZMod (p i)))⁻¹).val
  have hρ : ∀ i s, ρ i s < p i := by
    intro i s
    have : NeZero (p i) := ⟨(hp i).ne_zero⟩
    exact ZMod.val_lt _
  have hρi : ∀ i, Function.Injective (ρ i) := by
    intro i s s' h
    have hs := mem_Icc.1 (hS s.2)
    have hs' := mem_Icc.1 (hS s'.2)
    exact Subtype.ext (N6 (p i) Q b H (hp i) (hQd i) (hpH i) s s' hs.2 hs'.2 h)
  -- parameters
  have hnn1 : n1 ≤ n := by omega
  obtain ⟨hBb, hKc⟩ := hcoef n hnn1
  set B := A7 p with hBdef
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : 1 / b0 ≤ log n := by
    have h1 : exp (1 / b0) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega :
      ⌈exp (1 / b0)⌉₊ ≤ n))
    calc 1 / b0 = log (exp (1 / b0)) := (log_exp _).symm
      _ ≤ log n := lL (eP _) h1
  have hz : (1 : ℝ) < (n : ℝ) ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
  have hlogz : log ((n : ℝ) ^ 4) = 4 * log n := by
    rw [log_pow]; push_cast; ring
  have hB : 1 ≤ B * log ((n : ℝ) ^ 4) := by
    rw [hlogz]
    have h1 : b0 * (1 / b0) = 1 := by field_simp
    have h2 : 0 ≤ log n := le_trans (by positivity) hlogn
    have h3 : b0 * (1 / b0) ≤ B * log n :=
      mul_le_mul hBb hlogn (by positivity) (le_trans hb0.le hBb)
    nlinarith
  have hpz : ∀ i : P, (n : ℝ) ^ 4 < p i := by
    intro i; exact_mod_cast (hmemP i.1 i.2).2.1
  -- the size of Y
  have hsq1 : 1 ≤ √n := by
    rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
  have hYle : (Y : ℝ) ≤ exp (√n) := Nat.floor_le (eP _).le
  have hYge : exp (√n) - 1 < Y := Nat.sub_one_lt_floor _
  have hexp1 : exp (√n - 1) ≤ exp (√n) - 1 := by
    have he : exp (√n) = exp (√n - 1) * exp 1 := by
      rw [← exp_add]; ring_nf
    have h2 : (2 : ℝ) ≤ exp 1 := by
      have := add_one_le_exp (1 : ℝ); linarith
    have h3 : 1 ≤ exp (√n - 1) := one_le_exp (by linarith)
    rw [he]; nlinarith
  have hYpos : (0 : ℝ) < Y := lt_of_le_of_lt (le_trans (eP _).le hexp1) hYge
  set L := log (Y : ℝ) with hL
  have hL1 : L ≤ √n := by
    rw [hL, ← log_exp (√n)]; exact lL hYpos hYle
  have hL2 : √n - 1 ≤ L := by
    rw [hL, ← log_exp (√n - 1)]
    exact lL (eP _) (le_trans hexp1 hYge.le)
  have hLpos : 0 < L := by
    have : (2 : ℝ) ≤ √n := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith)
    linarith
  -- T
  set T := ⌊exp x⌋₊ with hTdef
  have hTge : exp n - 1 ≤ T := by
    have := Nat.sub_one_lt_floor (exp x)
    have h2 : exp n ≤ exp x := exp_le_exp.2 hnx
    linarith
  have hTpos : 0 < T := by
    have h1 : (1 : ℝ) < exp n - 1 := by
      have := add_one_le_exp (n : ℝ); linarith
    have : (1 : ℝ) < T := lt_of_lt_of_le h1 hTge
    exact_mod_cast (lt_trans zero_lt_one this)
  -- the prime sum
  have hS2 : ∑ i : P, 1 / ((p i : ℝ) - 1) ^ 2 ≤ 2 * (√n + max C 0) / ((n : ℝ) ^ 4 - 1) := by
    have hz1 : 0 < (n : ℝ) ^ 4 - 1 := by linarith
    have h1 : ∀ i : P, 1 / ((p i : ℝ) - 1) ^ 2 ≤ 2 / ((n : ℝ) ^ 4 - 1) * (1 / (p i : ℝ)) := by
      intro i
      have hpi := hpz i
      have hp2 : (2 : ℝ) ≤ p i := by exact_mod_cast (hp i).two_le
      rw [div_le_iff₀ (by nlinarith)]
      have : 0 < (p i : ℝ) := by linarith
      field_simp
      nlinarith
    refine le_trans (sL (fun i _ => h1 i)) ?_
    rw [← mS]
    have hsum : ∑ i : P, 1 / (p i : ℝ) ≤ √n + max C 0 := by
      have e : ∑ i : P, 1 / (p i : ℝ) = ∑ q ∈ P, 1 / (q : ℝ) :=
        sum_coe_sort P (fun q => 1 / (q : ℝ))
      rw [e]
      have hY2 : 2 ≤ Y := by
        have : (1 : ℝ) < Y := by
          have := add_one_le_exp (√n - 1)
          linarith
        have : (1 : ℕ) < Y := by exact_mod_cast this
        omega
      have hps := M7 n Y hYdef C (hC Y hY2)
      have hll : log (log (Y : ℝ)) ≤ √n := by
        rw [← hL]
        calc log L ≤ L - 1 := log_le_sub_one_of_pos hLpos
          _ ≤ √n := by linarith
      have : C ≤ max C 0 := le_max_left _ _
      linarith
    have h2 : 0 ≤ 2 / ((n : ℝ) ^ 4 - 1) := by positivity
    calc 2 / ((n : ℝ) ^ 4 - 1) * ∑ i : P, 1 / (p i : ℝ)
        ≤ 2 / ((n : ℝ) ^ 4 - 1) * (√n + max C 0) := mL hsum h2
      _ = _ := by ring
  have hS20 : 0 ≤ ∑ i : P, 1 / ((p i : ℝ) - 1) ^ 2 := sN (fun i _ => dN zero_le_one (sq_nonneg _))
  have hk : (Fintype.card S : ℝ) ≤ δ * ((n : ℝ) + 1) := by
    rw [Fintype.card_coe]
    calc (S.card : ℝ) ≤ δ * x := hSc
      _ ≤ δ * ((n : ℝ) + 1) := mL hxn.le hδ0.le
  have hNn : N ≤ n := by omega
  obtain ⟨hεG, hmain⟩ := hN n hNn (Fintype.card S) T L B _ hk hL2 hL1 hBb hS20 hS2 hTge
  -- apply the abstract theorem
  have hK : ∀ γ, 0 ≤ γ → γ ≤ 2 * (1 / L) → ∑ T ∈ (univ : Finset (Finset P)).filter
      (fun T => T ≠ ∅), |B4 p T| * H3 p T ^ γ * H0 p T ≤ K1 := by
    intro γ hγ hγ2
    have h' : γ ≤ 2 / L := by rw [div_eq_mul_one_div]; exact hγ2
    exact hKc γ hγ h'
  obtain ⟨t, htT, hcov⟩ := B5 p ρ hp hpinj hρ hρi ((n : ℝ) ^ 4) (exp (n / 8))
    (1 / L) K1 T hz hpz hB (one_le_exp (by positivity)) (by positivity) hK1 hK hTpos
    hεG hmain
  -- conclude
  have hQY : (Y : ℝ) < Q := by
    have h1 := hNθ n (by omega)
    have h2 := Chebyshev.theta_ge n
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h2
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast primorial_pos n
    have h3 : √n < log Q := by rw [hQ]; linarith
    calc (Y : ℝ) ≤ exp (√n) := hYle
      _ < exp (log Q) := exp_lt_exp.2 h3
      _ = Q := exp_log hQpos
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · have h1 : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast htT
    exact le_trans h1 (Nat.floor_le (eP _).le)
  · intro s hs hprime
    obtain ⟨i, hi⟩ := hcov ⟨s, hs⟩
    have hd := K8 (p i) Q b s (t + 1) (hp i) (hQd i) hi
    rcases (Nat.Prime.eq_one_or_self_of_dvd hprime (p i) hd) with h1 | h1
    · exact (hp i).one_lt.ne' h1
    · have hpY : (p i : ℝ) ≤ Y := by exact_mod_cast (hmemP i.1 i.2).2.2
      have hQle : Q ≤ b + Q * (t + 1) + s := by
        have : Q ≤ Q * (t + 1) := Nat.le_mul_of_pos_right Q (by omega)
        omega
      have : (Q : ℝ) ≤ (p i : ℝ) := by rw [h1]; exact_mod_cast hQle
      linarith

end Prop12

end Translates

/-- Proposition 1.2 (short translates). -/
lemma A4 : A0 := H4

end OMAErdos4

theorem OMA.solution : type_of% @Erdos4.erdos_4 :=
  OMAErdos4.A3 OMAErdos4.A4
