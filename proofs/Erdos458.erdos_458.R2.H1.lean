import OMAReductions.R_Erdos458_erdos_458_R2
import Mathlib

/-! The case `k = 0`: `p₀ = 2`, `p₁ = 3`, and `lcm(1..2) = 2 < 2 * lcm(1..2) = 4`. -/

theorem OMA.solution : OMA.R_Erdos458_erdos_458_R2.H1 := by
  have hP : (Prime : ℕ → Prop) = Nat.Prime := funext fun p => propext Nat.prime_iff.symm
  show Erdos458.lcm_upto ((0 + 1).nth Prime - 1) < ((0 : ℕ).nth Prime) * Erdos458.lcm_upto ((0 : ℕ).nth Prime)
  rw [hP, zero_add, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
  decide +kernel
