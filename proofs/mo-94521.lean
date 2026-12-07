import OMAStatements.S_mo_94521
import Mathlib

open scoped Quaternion in
theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  let P : Submodule ℝ OMA.S_mo_94521.V :=
    { carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
      add_mem' := by
        rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [ha1, ha2, ha3, hb1, hb2, hb3]
      zero_mem' := by simp [Quaternion.imJ_zero, Quaternion.imK_zero]
      smul_mem' := by
        rintro c x ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3] }
  let L : Submodule ℝ OMA.S_mo_94521.V :=
    { carrier := {x | x.2 = 0}
      add_mem' := by rintro a b ha hb; simp only [Set.mem_setOf_eq] at *; simp [ha, hb]
      zero_mem' := by simp
      smul_mem' := by rintro c x hx; simp only [Set.mem_setOf_eq] at *; simp [hx] }
  have hIr : OMA.S_mo_94521.I.re = 0 := rfl
  have hIi : OMA.S_mo_94521.I.imI = 1 := rfl
  have hIj : OMA.S_mo_94521.I.imJ = 0 := rfl
  have hIk : OMA.S_mo_94521.I.imK = 0 := rfl
  refine ⟨P, L, fun x => Iff.rfl, fun x => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_94521.act, h1]
    · simp [OMA.S_mo_94521.act, Quaternion.imJ_mul, hIr, hIi, hIj, hIk, h2, h3]
    · simp [OMA.S_mo_94521.act, Quaternion.imK_mul, hIr, hIi, hIj, hIk, h2, h3]
  · refine ⟨OMA.S_mo_94521.I, ⟨rfl, by simp [OMA.S_mo_94521.dot, OMA.S_mo_94521.I]⟩, ?_, ?_⟩
    · rintro x ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [OMA.S_mo_94521.act, h1]
      · simp [OMA.S_mo_94521.act, Quaternion.imJ_mul, hIr, hIi, hIj, hIk, h2, h3]
      · simp [OMA.S_mo_94521.act, Quaternion.imK_mul, hIr, hIi, hIj, hIk, h2, h3]
    · intro b hb0 hbI x hx y hy
      obtain ⟨hx1, hx2, hx3⟩ := hx
      obtain ⟨hy1, hy2, hy3⟩ := hy
      simp only [OMA.S_mo_94521.dot, OMA.S_mo_94521.I] at hbI
      simp [OMA.S_mo_94521.metric, OMA.S_mo_94521.act, OMA.S_mo_94521.dot, hx1, hy1,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        hx2, hx3, hy2, hy3, hb0]
      have : b.imI = 0 := by linarith
      simp [this]
  · intro x hx
    simp only [OMA.S_mo_94521.act]
    show _ = _
    simp [show x.2 = 0 from hx]
  · rintro ⟨a, ⟨ha0, ha1⟩, -, hb⟩
    by_cases hc : a.imI = 0 ∧ a.imJ = 0
    · have := hb OMA.S_mo_94521.I hIr (by simp [OMA.S_mo_94521.dot, hIr, hIi, hIj, hIk, hc.1, hc.2])
        (1, 0) (show (0:OMA.S_mo_94521.H) = 0 from rfl)
        (OMA.S_mo_94521.I, 0) (show (0:OMA.S_mo_94521.H) = 0 from rfl)
      simp [OMA.S_mo_94521.metric, OMA.S_mo_94521.act, OMA.S_mo_94521.dot, hIr, hIi, hIj, hIk] at this
    · let b : OMA.S_mo_94521.H := ⟨0, a.imJ, -a.imI, 0⟩
      have hbr : b.re = 0 := rfl
      have hbi : b.imI = a.imJ := rfl
      have hbj : b.imJ = -a.imI := rfl
      have hbk : b.imK = 0 := rfl
      have := hb b hbr (by simp [OMA.S_mo_94521.dot, hbr, hbi, hbj, hbk]; ring) (1, 0)
        (show (0:OMA.S_mo_94521.H) = 0 from rfl)
        (b, 0) (show (0:OMA.S_mo_94521.H) = 0 from rfl)
      simp [OMA.S_mo_94521.metric, OMA.S_mo_94521.act, OMA.S_mo_94521.dot, hbr, hbi, hbj, hbk] at this
      apply hc
      constructor <;> nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ]
