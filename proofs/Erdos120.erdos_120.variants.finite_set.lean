import FormalConjectures.ErdosProblems.«120»

open Set MeasureTheory Filter
open scoped Topology Pointwise

theorem OMA.solution : type_of% @Erdos120.erdos_120.variants.finite_set := by
  rintro A h ⟨E, m, o, v⟩
  lift A to Finset ℝ using h
  obtain ⟨K, e, k, p⟩ := m.exists_lt_isCompact o
  have t : Tendsto (fun a => ∑ x ∈ A, volume ((a * x +ᵥ K) \ K)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finsetSum A fun x _ =>
      (tendsto_measure_vadd_sdiff_isCompact_isClosed k k.isClosed).comp
        (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const x)
  obtain ⟨a, s, q⟩ := (((t.eventually_lt_const p).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  refine s.not_ge ((le_trans (measure_mono fun b c => ?_)
    (measure_biUnion_finset_le A fun x => -(a * x) +ᵥ ((a * x +ᵥ K) \ K))).trans_eq ?_)
  · obtain ⟨_, ⟨x, hx, rfl⟩, u⟩ := not_subset.mp (v a b q)
    exact mem_iUnion₂.mpr ⟨x, hx, a * x + b,
      ⟨⟨b, c, rfl⟩, (u <| e ·)⟩, neg_add_cancel_left _ _⟩
  · simp [measure_vadd]
