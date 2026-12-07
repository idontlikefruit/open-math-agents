import OMAStatements.S_mo_212540
import Mathlib

/-!
Every zero `t > 0` of `w` lies in the set, since the running maximum on `[0, t]` is positive while
`c * |w t| = 0`. Zeros accumulate at `0`, and the set is bounded below by `0`, so its infimum is `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hpos
  have hmem : ∀ t, 0 < t → w t = 0 →
      t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} := by
    intro t ht hwt
    obtain ⟨s, hs, hws⟩ := hpos t ht
    have hb : BddAbove (w '' Set.Icc (0 : ℝ) t) :=
      (isCompact_Icc.image hw).bddAbove
    have : w s ≤ sSup (w '' Set.Icc (0 : ℝ) t) := le_csSup hb ⟨s, hs, rfl⟩
    refine ⟨ht, ?_⟩
    rw [hwt, abs_zero, mul_zero]
    linarith
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
    ⟨0, fun t ht => ht.1.le⟩
  obtain ⟨t1, ht1, -, hw1⟩ := hz 1 one_pos
  have hne : {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)}.Nonempty :=
    ⟨t1, hmem t1 ht1 hw1⟩
  have h0 : 0 ≤ sInf {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
    le_csInf hne (fun t ht => ht.1.le)
  refine le_antisymm ?_ h0
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, ht, htl, hwt⟩ := hz _ hlt
  have := csInf_le hbdd (hmem t ht hwt)
  linarith
