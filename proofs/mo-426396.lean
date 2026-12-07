import OMAStatements.S_mo_426396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp
  have e : {π : Nat.Partition (m + 1) // 1 ∈ π.parts} ≃ Nat.Partition m :=
    { toFun := fun π => ⟨π.1.parts.erase 1, fun hi => π.1.parts_pos (Multiset.mem_of_mem_erase hi), by
        have h := Multiset.sum_erase π.2
        rw [π.1.parts_sum] at h
        omega⟩
      invFun := fun σ => ⟨⟨1 ::ₘ σ.parts, fun hi => by
          rcases Multiset.mem_cons.1 hi with h | h
          · omega
          · exact σ.parts_pos h, by
          have h := σ.parts_sum
          simp
          omega⟩, by simp⟩
      left_inv := fun π => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.cons_erase π.2
      right_inv := fun σ => by
        apply Nat.Partition.ext
        exact Multiset.erase_cons_head 1 σ.parts }
  rw [← Fintype.card_congr e]
  have := Fintype.card_subtype_le (fun π : Nat.Partition (m + 1) => 1 ∈ π.parts)
  omega
