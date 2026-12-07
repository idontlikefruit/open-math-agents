import OMAStatements.S_oeis_a111018

namespace A111018Proof

theorem L1 : ∀ m : ℕ, 2 ∈ Nat.digits 3 m → 3 ∣ Nat.choose (2 * m) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0] at hm
      simp at hm
    · have hF : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      rw [Nat.digits_def' (b := 3) (by norm_num) hpos] at hm
      have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * m) (k := m) (p := 3)
      have hdiv : 3 ∣ Nat.choose (2 * m % 3) (m % 3) * Nat.choose (2 * m / 3) (m / 3) := by
        by_cases hr : m % 3 = 2
        · have hz : Nat.choose (2 * m % 3) (m % 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hz, zero_mul]
          exact dvd_zero 3
        · rcases List.mem_cons.mp hm with h2 | h2
          · omega
          · have hlt : m / 3 < m := Nat.div_lt_self hpos (by norm_num)
            have ih' := ih (m / 3) hlt h2
            have e2 : 2 * m / 3 = 2 * (m / 3) := by omega
            rw [e2]
            exact Dvd.dvd.mul_left ih' _
      exact (Nat.modEq_zero_iff_dvd).1 (hL.trans ((Nat.modEq_zero_iff_dvd).2 hdiv))

theorem key (n : ℕ) (hn : 2 ∈ Nat.digits 3 n) (hs : 2 ∈ Nat.digits 3 (n + 1)) :
    3 ∣ catalan n := by
  by_cases hr : n % 3 = 2
  · have hrel : (n + 1).centralBinom = (2 * (2*n + 1)) * catalan n := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
      rw [Nat.succ_mul_centralBinom_succ, ← succ_mul_catalan_eq_centralBinom]
      simp only [Nat.succ_eq_add_one]
      ac_rfl
    have hd := L1 (n+1) hs
    rw [← Nat.centralBinom_eq_two_mul_choose, hrel] at hd
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (by omega)
  · have hd := L1 n hn
    rw [← Nat.centralBinom_eq_two_mul_choose, ← succ_mul_catalan_eq_centralBinom] at hd
    exact (Nat.prime_three.dvd_mul.mp hd).resolve_left (by omega)

end A111018Proof

open OMA.S_oeis_a111018 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111018.main := by
  refine ⟨A111018Proof.key, fun n hn hs => A111018Proof.key n ?_ ?_⟩
  · exact Classical.byContradiction hn
  · exact Classical.byContradiction hs
