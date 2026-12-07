import OMAStatements.S_mo_159296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, 0, by norm_num, squarefree_one⟩
    · by_cases hsf : Squarefree n
      · exact ⟨n, 1, by ring, hsf⟩
      · simp only [Squarefree, not_forall, Classical.not_imp] at hsf
        rcases hsf with ⟨x, hx_dvd, hx_nu⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hx_dvd
          omega
        have hx1 : x ≠ 1 := by
          intro h
          subst h
          exact hx_nu isUnit_one
        have hx2 : 2 ≤ x := by omega
        have hxx : 1 < x * x := by nlinarith
        have hm_lt : n / (x * x) < n := Nat.div_lt_self hn hxx
        rcases ih (n / (x * x)) hm_lt with ⟨a, b, hab, ha_sf⟩
        refine ⟨a, x * b, ?_, ha_sf⟩
        calc
          (x * b) ^ 2 * a = x * x * (b ^ 2 * a) := by ring
          _ = x * x * (n / (x * x)) := by rw [hab]
          _ = n := Nat.mul_div_cancel' hx_dvd
