import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

/-! Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H3`. -/

-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ _ hmod
  refine ⟨n / p, ?_⟩
  have h := Nat.div_add_mod n p
  rw [hmod] at h
  exact Nat.sub_eq_of_eq_add h.symm
