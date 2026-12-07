-- Credit: @Qwer2077
import OMAReductions.R_oeis_a285797_R1

open OMA.S_oeis_a285797

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range (Nat.sqrt m + 1)).all (fun d => decide (d < 2) || decide (m % d ≠ 0))

private lemma isPrimeB_sound {m : ℕ} (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hm2, hall⟩
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha : a ≤ 1
  · left
    rw [Nat.isUnit_iff]
    have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hab; omega
    omega
  · by_cases hb : b ≤ 1
    · right
      rw [Nat.isUnit_iff]
      have hb0 : b ≠ 0 := by intro h0; subst h0; simp at hab; omega
      omega
    · exfalso
      have hmin : min a b ≤ Nat.sqrt m := by
        rw [Nat.le_sqrt]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]
          calc a * a ≤ a * b := Nat.mul_le_mul_left a hle
            _ = m := hab.symm
        · rw [min_eq_right (Nat.le_of_not_le hle)]
          calc b * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_not_le hle)
            _ = m := hab.symm
      have hmem : min a b ∈ List.range (Nat.sqrt m + 1) := List.mem_range.mpr (by omega)
      have hc := hall (min a b) hmem
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      have hge2 : ¬ min a b < 2 := by omega
      have hndiv := hc.resolve_left hge2
      have hdiv : min a b ∣ m := by
        rw [hab]
        by_cases hle : a ≤ b
        · rw [min_eq_left hle]; exact dvd_mul_right a b
        · rw [min_eq_right (Nat.le_of_not_le hle)]; exact dvd_mul_left b a
      exact hndiv (Nat.mod_eq_zero_of_dvd hdiv)

private lemma oddProd_prime {p : ℕ} (hp : p.Prime) : IsOddDistinctPrimeProduct p := by
  refine ⟨hp.squarefree, ?_⟩
  rw [hp.primeFactors]
  simp

private lemma oddProd_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsOddDistinctPrimeProduct (p * q * r) := by
  have hsq : Squarefree (p * q * r) := by
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, ?_, hr.squarefree⟩
    · exact Nat.Coprime.mul_left
        (hp.coprime_iff_not_dvd.mpr fun h => hpr ((hr.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
        (hq.coprime_iff_not_dvd.mpr fun h => hqr ((hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))
    · rw [Nat.squarefree_mul_iff]
      exact ⟨hp.coprime_iff_not_dvd.mpr fun h => hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one),
        hp.squarefree, hq.squarefree⟩
  have hpf : (p * q * r).primeFactors = {p, q, r} := by
    rw [Nat.primeFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors, hr.primeFactors]
    ext x
    simp [or_assoc]
  refine ⟨hsq, ?_⟩
  rw [hpf, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
    Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
  decide

private def isOddProdB (a : ℕ) : Bool :=
  isPrimeB a || (decide (a = 30) || decide (a = 42) || decide (a = 66) || decide (a = 70) || decide (a = 78) || decide (a = 110) || decide (a = 130) || decide (a = 154))

private lemma isOddProdB_sound {a : ℕ} (h : isOddProdB a = true) : IsOddDistinctPrimeProduct a := by
  unfold isOddProdB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hp | (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact oddProd_prime (isPrimeB_sound hp)
  · exact oddProd_three 2 3 5 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 3 7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 3 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 5 7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 3 13 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 5 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 5 13 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  · exact oddProd_three 2 7 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)

private def wits : List (ℕ × ℕ) := [(5, 53), (30, 29), (7, 53), (2, 59), (3, 59), (2, 61), (3, 61), (42, 23), (5, 61), (30, 37), (7, 61), (2, 67), (3, 67), (30, 41), (5, 67), (2, 71), (3, 71), (2, 73), (3, 73), (30, 47), (5, 73), (42, 37), (7, 73), (2, 79), (3, 79), (30, 53), (5, 79), (2, 83), (3, 83), (70, 17), (5, 83), (30, 59), (7, 83), (2, 89), (3, 89), (70, 23), (5, 89), (42, 53), (7, 89), (30, 67), (19, 79), (2, 97), (3, 97), (30, 71), (5, 97), (2, 101), (3, 101), (2, 103), (3, 103), (66, 41), (5, 103), (2, 107), (3, 107), (2, 109), (3, 109), (30, 83), (5, 109), (2, 113), (3, 113), (70, 47), (5, 113), (30, 89), (7, 113), (42, 79), (13, 109), (70, 53), (11, 113), (42, 83), (13, 113), (30, 97), (19, 109), (2, 127), (3, 127), (30, 101), (5, 127), (2, 131), (3, 131), (130, 5), (5, 131), (30, 107), (7, 131), (2, 137), (3, 137), (2, 139), (3, 139), (30, 113), (5, 139), (42, 103), (7, 139), (110, 37), (11, 137), (42, 107), (11, 139), (2, 149), (3, 149), (2, 151), (3, 151), (42, 113), (5, 151), (30, 127), (7, 151), (2, 157), (3, 157), (30, 131), (5, 157), (66, 97), (7, 157), (2, 163), (3, 163), (30, 137), (5, 163), (2, 167), (3, 167), (70, 101), (5, 167), (42, 131), (7, 167), (2, 173), (3, 173), (70, 107), (5, 173), (30, 149), (7, 173), (2, 179), (3, 179), (2, 181), (3, 181), (78, 107), (5, 181), (30, 157), (7, 181), (110, 79), (11, 179), (42, 149), (11, 181), (2, 191), (3, 191), (2, 193), (3, 193), (30, 167), (5, 193), (2, 197), (3, 197), (2, 199), (3, 199), (30, 173), (5, 199), (42, 163), (7, 199), (70, 137), (11, 197), (30, 179), (11, 199), (30, 181), (13, 199), (2, 211), (3, 211), (42, 173), (5, 211), (66, 151), (7, 211), (70, 149), (23, 197), (30, 191), (11, 211), (30, 193), (13, 211), (2, 223), (3, 223), (30, 197), (5, 223), (2, 227), (3, 227), (2, 229), (3, 229), (42, 191), (5, 229), (2, 233), (3, 233), (70, 167), (5, 233), (42, 197), (7, 233), (2, 239), (3, 239), (2, 241), (3, 241), (66, 179), (5, 241), (66, 181), (7, 241), (70, 179), (11, 239), (70, 181), (11, 241), (2, 251), (3, 251), (154, 101), (5, 251), (30, 227), (7, 251), (2, 257), (3, 257), (70, 191), (5, 257), (30, 233), (7, 257), (2, 263), (3, 263), (70, 197), (5, 263), (30, 239), (7, 263), (2, 269), (3, 269), (2, 271), (3, 271), (42, 233), (5, 271), (66, 211), (7, 271), (2, 277), (3, 277), (30, 251), (5, 277), (2, 281), (3, 281), (2, 283), (3, 283), (30, 257), (5, 283), (66, 223), (7, 283), (110, 181), (11, 281), (30, 263), (11, 283), (2, 293), (3, 293), (70, 227), (5, 293), (30, 269), (7, 293)]

private def checkFrom : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, (a, b) :: rest => (isOddProdB a && isOddProdB b && decide (n = a + b)) && checkFrom (n + 1) rest

private lemma checkFrom_sound : ∀ (k : ℕ) (ws : List (ℕ × ℕ)) (n : ℕ),
    checkFrom k ws = true → k ≤ n → n < k + ws.length →
    ∃ a b : ℕ, IsOddDistinctPrimeProduct a ∧ IsOddDistinctPrimeProduct b ∧ n = a + b
  | _, [], _, _, hge, hlt => by simp at hlt; omega
  | k, (a, b) :: rest, n, hck, hge, hlt => by
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at hck
    by_cases heq : n = k
    · subst heq
      exact ⟨a, b, isOddProdB_sound hck.1.1.1, isOddProdB_sound hck.1.1.2, hck.1.2⟩
    · exact checkFrom_sound (k + 1) rest n hck.2 (by omega) (by simp at hlt; omega)

private lemma checkAll : checkFrom 58 wits = true := by decide +kernel
private lemma wits_len : wits.length = 243 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a285797_R1.H1 := by
  intro n hle hgt
  exact checkFrom_sound 58 wits n checkAll (by omega) (by rw [wits_len]; omega)
