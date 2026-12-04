import OMAStatements.S_mo_296521

theorem OMA.solution : type_of% @OMA.S_mo_296521.main := by
  intro R _ a ha
  constructor
  · intro h
    let J : Ideal R :=
      { carrier := {x | ¬ x ∣ a}
        zero_mem' := by simpa using ha
        add_mem' := by
          rintro x y hx hy ⟨s, hs⟩
          rw [add_mul] at hs
          obtain ⟨r, hr | hr⟩ := h _ _ hs
          · exact hx ⟨r * s, by rw [hr]; ring⟩
          · exact hy ⟨r * s, by rw [hr]; ring⟩
        smul_mem' := by
          rintro r x hx hd
          exact hx ((dvd_mul_left x r).trans hd) }
    refine ⟨J, fun hmem => hmem (dvd_refl a), ?_⟩
    intro K hk x hx
    rintro ⟨d, rfl⟩
    exact hk (K.mul_mem_right d hx)
  · rintro ⟨J, haJ, hJ⟩ b c hbc
    suffices b ∣ a ∨ c ∣ a by
      simpa [dvd_def, mul_comm, exists_or] using this
    by_contra! neither
    have mem (x : R) (hx : ¬ x ∣ a) : x ∈ J :=
      hJ (Ideal.span {x}) (fun h => hx (Ideal.mem_span_singleton.mp h))
        (Ideal.subset_span (Set.mem_singleton x))
    exact (haJ (hbc ▸ J.add_mem (mem b neither.1) (mem c neither.2))).elim
