import OMAStatements.S_mo_235641

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset J)) (f := fun i j => q i * C i j * B j k)]
  simp_rw [← Finset.sum_mul, h]
