import FormalConjectures.ErdosProblems.«138»

/-! Shorter proof of `Erdos138.monoAP_guarantee_set_nonempty` via Hales–Jewett. -/

open Finset

theorem OMA.solution : type_of% @Erdos138.monoAP_guarantee_set_nonempty := by
  intro r k
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let := fi
  let N := 1 + Fintype.card ι * k
  refine ⟨N, fun c => ?_⟩
  let p (w : ι → Fin k) : Icc 1 N := ⟨1 + ∑ i, (w i).val, mem_Icc.2 ⟨by omega, by
    have := sum_le_card_nsmul univ (fun i => (w i).val) k fun i _ => (w i).isLt.le
    simpa [N] using this⟩⟩
  obtain ⟨l, co, m⟩ := hj fun w => c (p w)
  let z i : ℕ := ((l.idxFun i).map Fin.val).getD 0
  let q i : ℕ := if l.idxFun i = none then 1 else 0
  let a := 1 + ∑ i, z i
  let d := ∑ i, q i
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, mem_univ i, by simp [q, hi]⟩
  have v (j : Fin k) : (p (l j)).val = a + j.val * d := by
    have g i : (l j i).val = z i + j.val * q i := by
      cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, z, q, h]
    change 1 + ∑ i, (l j i).val = (1 + ∑ i, z i) + j.val * ∑ i, q i
    simp only [g, sum_add_distrib, mul_sum, Nat.add_assoc]
  let f : Fin k → Icc 1 N := fun j => p (l j)
  have hf : Function.Injective f := fun i j h => Fin.ext <| by simpa [f, v, hd.ne'] using congrArg Subtype.val h
  refine ⟨co, Set.range f, ⟨a, d, ?_, ?_⟩, by rintro _ ⟨j, rfl⟩; exact m j⟩
  · rw [ENat.card_image_of_injective _ _ Subtype.val_injective,
      ← ENat.card_congr (Equiv.ofInjective f hf), ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simpa [f] using (v i).symm⟩
    · rintro ⟨n, hn, rfl⟩
      let j : Fin k := ⟨n, by exact_mod_cast hn⟩
      exact ⟨f j, ⟨j, rfl⟩, by simpa [f] using v j⟩
