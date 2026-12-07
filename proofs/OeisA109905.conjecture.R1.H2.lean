import OMAReductions.R_OeisA109905_conjecture_R1

namespace OMA.F1OeisA109905

theorem H2_holds : OMA.R_OeisA109905_conjecture_R1.H2 := by
  intro n hn hno
  refine ⟨by omega, ?_, ?_⟩
  · unfold OeisA109905.a
    have hempty : ((Finset.Icc 1 (n / 2)).image (fun k => k * (n - k) + 1)).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact hno k hk
    simp [hempty]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

end OMA.F1OeisA109905

theorem OMA.solution : OMA.R_OeisA109905_conjecture_R1.H2 := OMA.F1OeisA109905.H2_holds
