import OMAStatements.S_mo_203155

open scoped NNReal

open OMA.S_mo_203155

theorem OMA.solution : type_of% @OMA.S_mo_203155.main := by
  intro X _ _ f L K hf hK
  exact LipschitzWith.uniformEquicontinuous _ K fun n =>
    ((hf (2*n + 2)).comp (hf (2*n + 1))).weaken (hK n)
