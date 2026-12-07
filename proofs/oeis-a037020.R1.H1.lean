import OMAReductions.R_oeis_a037020_R1

namespace OMA.P_oeis_a037020_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 1000) (h : isPrimeB v = true) : v.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 31 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := by
    have : v.minFac = 2 ∨ v.minFac = 3 ∨ v.minFac = 4 ∨ v.minFac = 5 ∨ v.minFac = 6 ∨
        v.minFac = 7 ∨ v.minFac = 8 ∨ v.minFac = 9 ∨ v.minFac = 10 ∨ v.minFac = 11 ∨
        v.minFac = 12 ∨ v.minFac = 13 ∨ v.minFac = 14 ∨ v.minFac = 15 ∨ v.minFac = 16 ∨
        v.minFac = 17 ∨ v.minFac = 18 ∨ v.minFac = 19 ∨ v.minFac = 20 ∨ v.minFac = 21 ∨
        v.minFac = 22 ∨ v.minFac = 23 ∨ v.minFac = 24 ∨ v.minFac = 25 ∨ v.minFac = 26 ∨
        v.minFac = 27 ∨ v.minFac = 28 ∨ v.minFac = 29 ∨ v.minFac = 30 ∨ v.minFac = 31 := by
      have := hd_prime.two_le; omega
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h] at hd_prime ⊢; first | (exact absurd hd_prime (by decide)) | decide
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def w0 : List ℕ := [3, 3, 3, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13]
private def w250 : List ℕ := [13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3]

private def checkRange (lo : ℕ) (W : List ℕ) : Bool :=
  (List.range 251).all fun d =>
    let k := lo + d
    let m := 2 * k
    decide (k < 4) || decide (500 < k) ||
      let q := W.getD d 0
      decide (q < m) && decide (q ≠ m - q) && isPrimeB q && isPrimeB (m - q)

set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 w0 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk250 : checkRange 250 w250 = true := by rfl

private lemma solve_from_range {lo k : ℕ} {W : List ℕ}
    (hlo : lo ≤ k) (hhi : k < lo + 251) (h4 : 4 ≤ k) (hle : k ≤ 500)
    (hchk : checkRange lo W = true) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 2 * k = q + r := by
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (k - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (k - lo) = k := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_lt | h_gt) | hok
  · omega
  · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hqm, hne⟩, hqp⟩, hrp⟩ := hok
    set q := W.getD (k - lo) 0
    exact ⟨q, 2 * k - q, isPrimeB_sound (by omega) hqp, isPrimeB_sound (by omega) hrp, hne, by omega⟩

end OMA.P_oeis_a037020_R1_H1

theorem OMA.solution : OMA.R_oeis_a037020_R1.H1 := by
  intro m h8 ⟨k, hk⟩ hle
  subst hk
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  by_cases h250 : k < 250
  · exact OMA.P_oeis_a037020_R1_H1.solve_from_range (by omega) (by omega) (by omega) (by omega) OMA.P_oeis_a037020_R1_H1.chk0
  · exact OMA.P_oeis_a037020_R1_H1.solve_from_range (by omega) (by omega) (by omega) (by omega) OMA.P_oeis_a037020_R1_H1.chk250
