import OMAStatements.S_mo_124337
import Mathlib

/-!
The null quadric of q(x,y) = xy over ZMod 2 is {(0,0),(1,0),(0,1)}, and (0,0)
pairs to 0 with everything. So a good set either contains (0,0), and then is
{(0,0)}, or is contained in {(1,0),(0,1)}: its size is at most 2. The set
{(1,0),(0,1)} is good, with size 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  have key : ∀ a b : ZMod 2, a * b = 0 → (a, b) ≠ (0, 0) →
      (a, b) ∈ ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  refine ⟨fun S hS => ?_, ⟨{(1, 0), (0, 1)}, ⟨?_, ?_⟩, by decide⟩⟩
  · obtain ⟨h1, h2⟩ := hS
    by_cases h0 : ((0 : ZMod 2), (0 : ZMod 2)) ∈ S
    · have hsub : S ⊆ {((0 : ZMod 2), (0 : ZMod 2))} := by
        intro v hv
        by_contra hne
        exact h2 _ h0 v hv (fun h => hne (by rw [← h]; simp)) (by simp)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : S ⊆ {(1, 0), (0, 1)} := by
        intro v hv
        obtain ⟨a, b⟩ := v
        exact key a b (h1 _ hv) (fun h => h0 (by rw [← h]; exact hv))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · decide
  · decide
