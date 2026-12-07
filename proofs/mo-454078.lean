import OMAStatements.S_mo_454078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  intro G H _ _ ι _ S0 hgen v hsurj hninj hconv C
  classical
  by_contra hcon
  push Not at hcon
  choose α T hTC hT using hcon
  -- pigeonhole: some T is hit infinitely often
  obtain ⟨T0, hT0⟩ : ∃ T0 : C, Set.Infinite {n : ℕ | (⟨T n, hTC n⟩ : C) = T0} := by
    have := Finite.exists_infinite_fiber (fun n : ℕ => (⟨T n, hTC n⟩ : C))
    obtain ⟨y, hy⟩ := this
    exact ⟨y, Set.infinite_coe_iff.mp hy⟩
  obtain ⟨n0, hn0⟩ := hT0.nonempty
  have hn0' : T n0 = T0.1 := congrArg Subtype.val hn0
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, v n0 a = v n0 b ∧ a ≠ b := by
    have := hninj n0
    unfold Function.Injective at this
    push Not at this
    exact this
  set g := a * b⁻¹ with hg
  have hg1 : g ≠ 1 := by
    intro h; apply hne; rw [hg, mul_inv_eq_one] at h; exact h
  have hvg : v n0 g = 1 := by rw [hg, map_mul, map_inv, hab, mul_inv_cancel]
  obtain ⟨N, hN⟩ := hconv {1, g}
  obtain ⟨m, hm, hmN⟩ := hT0.exists_gt N
  have hm' : T m = T0.1 := congrArg Subtype.val hm
  -- v m = β ∘ v n0
  have heq : v m = ((α m).symm.toMonoidHom.comp (α n0).toMonoidHom).comp (v n0) := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro x ⟨i, rfl⟩
    have h1 := congrFun (hT m) i
    have h2 := congrFun (hT n0) i
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [h2, hn0', ← hm', ← h1, MulEquiv.symm_apply_apply]
  have hvm : v m g = v m 1 := by
    rw [heq, MonoidHom.comp_apply, MonoidHom.comp_apply, hvg, map_one, map_one, map_one]
  have := hN m hmN.le (by simp) (by simp) hvm
  exact hg1 this
