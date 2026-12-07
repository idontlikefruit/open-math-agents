import OMAStatements.S_mo_467955
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467955.main := by
  refine ⟨70, ?_⟩
  intro X _ _ 𝓕 hF
  -- one greedy phase
  have stepA : ∀ (Y : Finset X) (t : ℕ), ∃ T ⊆ 𝓕, T.card ≤ t ∧
      100 ^ t * (Y.filter (fun x => ∀ F ∈ T, x ∉ F)).card ≤ 99 ^ t * Y.card := by
    intro Y t
    induction t with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨T, hT, hc, hb⟩ := ih
      set R := Y.filter (fun x => ∀ F ∈ T, x ∉ F) with hR
      obtain ⟨F, hFm, hFb⟩ := hF R
      refine ⟨insert F T, Finset.insert_subset hFm hT, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · have h1 : (Y.filter (fun x => ∀ G ∈ insert F T, x ∉ G)) = R.filter (fun x => x ∉ F) := by
          ext x; simp [hR, Finset.mem_filter]; tauto
        rw [h1]
        have h2 := Finset.card_filter_add_card_filter_not (s := R) (fun x => x ∈ F)
        have h3 : (R.filter (fun x => x ∈ F)) = F ∩ R := by
          ext x; simp [Finset.mem_filter, Finset.mem_inter]; tauto
        rw [h3] at h2
        have h4 : 100 * (R.filter (fun x => x ∉ F)).card ≤ 99 * R.card := by omega
        calc 100 ^ (t+1) * (R.filter (fun x => x ∉ F)).card
            = 100 ^ t * (100 * (R.filter (fun x => x ∉ F)).card) := by ring
          _ ≤ 100 ^ t * (99 * R.card) := Nat.mul_le_mul_left _ h4
          _ = 99 * (100 ^ t * R.card) := by ring
          _ ≤ 99 * (99 ^ t * Y.card) := Nat.mul_le_mul_left _ hb
          _ = 99 ^ (t+1) * Y.card := by ring
  have key : ∀ k : ℕ, ∀ Y : Finset X, Y.card < 2 ^ k →
      ∃ T ⊆ 𝓕, (∀ x ∈ Y, ∃ F ∈ T, x ∈ F) ∧ T.card ≤ 70 * k := by
    intro k
    induction k with
    | zero =>
      intro Y hY
      have : Y = ∅ := Finset.card_eq_zero.mp (by simpa using hY)
      exact ⟨∅, by simp, by simp [this], by simp⟩
    | succ k ih =>
      intro Y hY
      obtain ⟨T1, hT1, hc1, hb1⟩ := stepA Y 70
      set R := Y.filter (fun x => ∀ F ∈ T1, x ∉ F) with hR
      have hmul : 2 * 99 ^ 70 ≤ 100 ^ 70 := by norm_num
      have hRY : 2 * R.card ≤ Y.card := by
        have : 100 ^ 70 * (2 * R.card) ≤ 100 ^ 70 * Y.card := by
          calc 100 ^ 70 * (2 * R.card) = 2 * (100 ^ 70 * R.card) := by ring
            _ ≤ 2 * (99 ^ 70 * Y.card) := Nat.mul_le_mul_left _ hb1
            _ = (2 * 99 ^ 70) * Y.card := by ring
            _ ≤ 100 ^ 70 * Y.card := Nat.mul_le_mul_right _ hmul
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have hRlt : R.card < 2 ^ k := by
        have : 2 * R.card < 2 * 2 ^ k := by
          calc 2 * R.card ≤ Y.card := hRY
            _ < 2 ^ (k+1) := hY
            _ = 2 * 2 ^ k := by ring
        omega
      obtain ⟨T2, hT2, hc2, hb2⟩ := ih R hRlt
      refine ⟨T1 ∪ T2, Finset.union_subset hT1 hT2, ?_, ?_⟩
      · intro x hx
        by_cases h : ∃ F ∈ T1, x ∈ F
        · obtain ⟨F, hFm, hxF⟩ := h
          exact ⟨F, Finset.mem_union_left _ hFm, hxF⟩
        · push_neg at h
          have : x ∈ R := by simp only [hR, Finset.mem_filter]; exact ⟨hx, h⟩
          obtain ⟨F, hFm, hxF⟩ := hc2 x this
          exact ⟨F, Finset.mem_union_right _ hFm, hxF⟩
      · calc (T1 ∪ T2).card ≤ T1.card + T2.card := Finset.card_union_le _ _
          _ ≤ 70 * (k+1) := by omega
  have hn : Fintype.card X < 2 ^ (Nat.log 2 (Fintype.card X) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨T, hT, hc, hb⟩ := key _ Finset.univ (by simpa using hn)
  exact ⟨T, hT, fun x => hc x (Finset.mem_univ x), by
    calc T.card ≤ 70 * (Nat.log 2 (Fintype.card X) + 1) := hb⟩
