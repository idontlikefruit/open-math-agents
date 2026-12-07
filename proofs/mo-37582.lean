import OMAStatements.S_mo_37582
import Mathlib

namespace P37582
open OMA.S_mo_37582

theorem key : ∀ n ∈ Finset.range 61, Even n → ∀ j ∈ Finset.range (n + 1),
    s n (v n j) * Cmax n < v n j * 2 ^ n := by
  decide +kernel

theorem cpos (n : ℕ) : 0 < Cmax n := by
  have h : v n 0 ≤ Cmax n := Finset.le_sup (f := v n) (Finset.mem_range.2 (by omega))
  have h0 : v n 0 = 1 := by
    unfold v
    simp [Nat.div_self (Nat.factorial_pos n)]
  omega

end P37582

open OMA.S_mo_37582 P37582 in
theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  have h := key n hn he j hj
  have hC : (0:ℚ) < Cmax n := by exact_mod_cast cpos n
  rw [div_mul_eq_mul_div, lt_div_iff₀ hC]
  exact_mod_cast h
