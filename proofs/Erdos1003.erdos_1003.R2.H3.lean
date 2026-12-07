import OMAReductions.R_Erdos1003_erdos_1003_R2
import Mathlib

/-! A nonempty set of naturals in which every element has a larger element is infinite. -/

namespace Erdos1003Step

lemma inf_of_step (S : Set ℕ) (h0 : S.Nonempty) (hs : ∀ n ∈ S, ∃ m ∈ S, n < m) :
    S.Infinite := by
  intro hfin
  obtain ⟨m, hm, hlt⟩ := hs _ (Nat.sSup_mem h0 hfin.bddAbove)
  exact absurd (le_csSup hfin.bddAbove hm) (not_le.mpr hlt)

end Erdos1003Step

open scoped Nat in
theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  rintro ⟨n, hn⟩ hs
  exact Erdos1003Step.inf_of_step _ ⟨n, hn⟩ (fun k hk => by
    obtain ⟨m, h1, h2⟩ := hs k hk
    exact ⟨m, h2, h1⟩)
