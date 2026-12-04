import OMAStatements.S_mo_149908
import Mathlib
open OMA.S_mo_149908
theorem OMA.solution : type_of% @OMA.S_mo_149908.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d z
    have split (k : Fin (1 + d + 1)) : ∃ i : Fin 2, ∃ j : Fin (d+1), k.val = i.val + j.val :=
      ⟨⟨k.val - d, by omega⟩, ⟨min k.val d, by omega⟩, by simp⟩
    obtain ⟨a,b,h⟩ := split z.1
    obtain ⟨c,e,g⟩ := split z.2
    exact ⟨(a,c), (b,e), h, g⟩
  · intro d z
    let j := min d (z.val / 4)
    refine ⟨⟨z.val - 4*j, ?_⟩, (⟨j, ?_⟩, ⟨j, ?_⟩), ?_⟩ <;> simp only [res, j] <;> omega
  · decide
