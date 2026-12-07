import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1.H1 := by
  intro h2 n k hk hcomp
  have hn_comp : n.Composite := by simpa using hcomp ⟨0, by omega⟩
  have hn_not_prime : ¬ n.Prime := hn_comp.2
  have hn_ge4 : 4 ≤ n := by
    have hgt1 : 1 < n := hn_comp.1
    by_contra hlt
    interval_cases n
    · exact hn_not_prime Nat.prime_two
    · exact hn_not_prime Nat.prime_three
  have hcnt_pos : 0 < Nat.count Nat.Prime n := by
    have hmono : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime n := Nat.count_monotone _ (by omega)
    have h3 : 0 < Nat.count Nat.Prime 3 := by decide
    omega
  let j : ℕ := Nat.count Nat.Prime n - 1
  have hcnt_eq : Nat.count Nat.Prime n = j + 1 := by omega
  have hpj_lt : Nat.nth Nat.Prime j < n :=
    Nat.nth_lt_of_lt_count (by omega)
  have hn_le_next : n ≤ Nat.nth Nat.Prime (j + 1) := by
    by_contra hgt
    push Not at hgt
    have hle : Nat.count Nat.Prime (Nat.nth Nat.Prime (j + 1) + 1) ≤ Nat.count Nat.Prime n :=
      Nat.count_monotone _ (by omega)
    have hcnt_nth : Nat.count Nat.Prime (Nat.nth Nat.Prime (j + 1)) = j + 1 :=
      Nat.count_nth_of_infinite Nat.infinite_setOf_prime (j + 1)
    have hstep : Nat.count Nat.Prime (Nat.nth Nat.Prime (j + 1) + 1) = j + 2 := by
      rw [Nat.count_succ, hcnt_nth, if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (j + 1))]
    omega
  have hnk_le_next : n + k ≤ Nat.nth Nat.Prime (j + 1) := by
    by_contra hgt
    push Not at hgt
    let i : ℕ := Nat.nth Nat.Prime (j + 1) - n
    have hi_lt : i < k := by omega
    have hci : (n + i).Composite := hcomp ⟨i, hi_lt⟩
    have heq : n + i = Nat.nth Nat.Prime (j + 1) := by omega
    rw [heq] at hci
    exact hci.2 (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (j + 1))
  have hgap9 : 9 ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j := by omega
  have hbound := h2 j hgap9
  have hk_le : k ≤ Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1 := by omega
  have hlog_le : Nat.log 2 (Nat.nth Nat.Prime j + 1) ≤ Nat.log 2 n :=
    Nat.log_mono_right (by omega)
  calc k ^ 2
      ≤ (Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j - 1) ^ 2 := Nat.pow_le_pow_left hk_le 2
    _ ≤ (Nat.log 2 (Nat.nth Nat.Prime j + 1)) ^ 5 := hbound
    _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog_le 5
