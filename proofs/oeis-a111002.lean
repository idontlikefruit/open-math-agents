import OMAStatements.S_oeis_a111002

-- Problem: Colin Barker's recurrence for A111002.
-- Credit: @vavo. The gcd factorization follows the proof by @agchua.

open OMA.S_oeis_a111002 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111002.main := by
  have residues (x : ZMod 14) :
      (x ^ 2 - x + 1).val.gcd ((x ^ 2 + 3 * x + 3).val.gcd 14) =
        if x.val % 7 = 3 then 7 else 1 := by
    revert x
    decide
  have formula (n : ℕ) : a n = (n ^ 2 + n + 1) * (if n % 7 = 3 then 7 else 1) := by
    have hle : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    let B := n ^ 2 - n + 1
    let C := n ^ 2 + 3 * n + 3
    have hf : f n = (n ^ 2 + n + 1) * B := by
      unfold f B
      zify [hle]
      ring
    have hf' : f (n + 1) = (n ^ 2 + n + 1) * C := by
      unfold f C
      ring
    have divides : B.gcd C ∣ 14 := by
      have hB := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left B C)
      have hC := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right B C)
      have h := dvd_sub (dvd_mul_of_dvd_right hB (2 * (n : ℤ) + 5))
        (dvd_mul_of_dvd_right hC (2 * (n : ℤ) - 3))
      have he : (2 * (n : ℤ) + 5) * (B : ℤ) - (2 * (n : ℤ) - 3) * (C : ℤ) = 14 := by
        dsimp [B, C]
        push_cast [Nat.cast_sub hle]
        ring
      rw [he] at h
      exact_mod_cast h
    have hB : (B : ZMod 14) = (n : ZMod 14) ^ 2 - n + 1 := by
      dsimp [B]
      push_cast [Nat.cast_sub hle]
      rfl
    have hC : (C : ZMod 14) = (n : ZMod 14) ^ 2 + 3 * n + 3 := by
      dsimp [C]
      push_cast
      rfl
    have hg : B.gcd C = (B % 14).gcd ((C % 14).gcd 14) := by
      calc
        B.gcd C = (B.gcd C).gcd 14 := (Nat.gcd_eq_left divides).symm
        _ = (Nat.gcd 14 B).gcd C := by rw [Nat.gcd_right_comm, Nat.gcd_comm B 14]
        _ = _ := by rw [Nat.gcd_rec 14 B, Nat.gcd_assoc, Nat.gcd_rec 14 C]
    have h := residues (n : ZMod 14)
    rw [← hB, ← hC] at h
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd n (by decide : 7 ∣ 14)] at h
    unfold a
    rw [hf, hf', Nat.gcd_mul_left, hg, h]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel]
  rw [formula (m + 21), formula (m + 14), formula (m + 7), formula m]
  split_ifs <;> first | omega | push_cast; ring
