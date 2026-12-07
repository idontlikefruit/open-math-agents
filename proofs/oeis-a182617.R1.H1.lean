import OMAReductions.R_oeis_a182617_R1

-- Step oeis-a182617.R1.H1: hypothesis H1 of reduction oeis-a182617.R1
-- Credit: @58trgrgy2s-oss
-- H1 := ∀ s ≤ t, cells s ≤ cells t: each step only adds a point to the visited list, so the set of
-- ON cells only grows, and it is finite (it embeds in the visited list shifted by dvec 0).

namespace OMA.P_oeis_a182617_R1_H1

open OMA.S_oeis_a182617

theorem walk_succ (t : ℕ) : walk (t + 1) = step (walk t) := by
  unfold walk
  rw [Function.iterate_succ_apply']

theorem visited_mono (s t : ℕ) (h : s ≤ t) : ∀ x ∈ (walk s).2.2, x ∈ (walk t).2.2 := by
  induction t, h using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ t _ ih =>
    intro x hx
    rw [walk_succ]
    exact List.mem_cons_of_mem _ (ih x hx)

theorem cells_finite (t : ℕ) :
    {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2}.Finite := by
  apply ((walk t).2.2.map (fun x => x - dvec 0)).finite_toSet.subset
  intro c hc
  simp only [Set.mem_setOf_eq] at hc
  simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_map]
  exact ⟨c + dvec 0, hc 0, by abel⟩

theorem main_H1 : ∀ s t : ℕ, s ≤ t → cells s ≤ cells t := by
  intro s t h
  unfold cells
  apply Set.ncard_le_ncard _ (cells_finite t)
  intro c hc k
  exact visited_mono s t h _ (hc k)

end OMA.P_oeis_a182617_R1_H1

theorem OMA.solution : OMA.R_oeis_a182617_R1.H1 := by
  intro s t h
  exact OMA.P_oeis_a182617_R1_H1.main_H1 s t h
