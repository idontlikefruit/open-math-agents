import OMAStatements.S_mo_290345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  refine ⟨fun z => ∏ i, z i, ?_, ⟨fun _ => 1, fun _ => 0, ?_⟩, ?_⟩
  · fun_prop
  · simp [zero_pow hn.ne']
  · intro r hr
    ext z
    refine ⟨fun h => h.1, fun h => ⟨h, fun w hw => ?_⟩⟩
    simp only [norm_prod]
    rw [Finset.prod_congr rfl (fun i _ => h i)]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hw i)
