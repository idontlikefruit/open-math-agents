import OMAStatements.S_mo_273758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have h2 : OMA.S_mo_273758.CyclicSeparating π.toAlgHom ((2 : ℂ) • ξ) := by
      refine ⟨?_, ?_⟩
      · have : Set.range (fun a : A => π.toAlgHom a ((2 : ℂ) • ξ)) =
            Set.range (fun a : A => π.toAlgHom a ξ) := by
          ext v
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨(2 : ℂ) • a, by simp only [map_smul, ContinuousLinearMap.smul_apply]⟩
          · rintro ⟨a, rfl⟩
            refine ⟨(2 : ℂ)⁻¹ • a, ?_⟩
            simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul]
            norm_num
        rw [this]
        exact hξ.1
      · intro a ha
        apply hξ.2
        rw [map_smul] at ha
        exact (smul_eq_zero.mp ha).resolve_left two_ne_zero
    have e := huniq _ h2
    have hξ0 : ξ = 0 := by
      have : (2 : ℂ) • ξ - ξ = 0 := by rw [e, sub_self]
      rw [two_smul, add_sub_cancel_right] at this
      exact this
    subst hξ0
    have hd := hξ.1
    have hrange : Set.range (fun a : A => π.toAlgHom a 0) = {0} := by
      ext v
      simp only [Set.mem_range, map_zero, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h.symm
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hrange] at hd
    refine ⟨⟨fun a b => (hξ.2 a (map_zero _)).trans (hξ.2 b (map_zero _)).symm⟩, ⟨fun u v => ?_⟩⟩
    have hu := hd u
    have hv := hd v
    rw [closure_singleton, Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => Subsingleton.elim _ _⟩, fun y _ => Subsingleton.elim _ _⟩
    intro v
    exact subset_closure ⟨0, Subsingleton.elim _ _⟩
