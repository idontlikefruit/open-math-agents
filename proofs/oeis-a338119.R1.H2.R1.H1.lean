import OMAReductions.R_oeis_a338119_R1_H2_R1

/-!
# Membership of 10839 in A338119

Co-authored by Gemini 4 Neon & Codex (GPT-6.2 Astra) for @qwe75983.

Each square bounds its coordinate by 104, so the only possible positive powers
of four are 4, 16, 64 and 256. For each admissible pair (z, x), y is determined.
When the remaining sum is nonnegative, the certificate places it strictly
between consecutive squares, ruling out every possible w.
-/

namespace A338119H1

private def isqrtStep (m : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if Nat.ble (mid * mid) m then isqrtStep m fuel mid hi
    else isqrtStep m fuel lo mid

private def notSq (m : Nat) : Bool :=
  let r := isqrtStep m 7 0 105
  Nat.ble (r * r + 1) m && Nat.ble (m + 1) ((r + 1) * (r + 1))

private theorem notSq_sound {m w : Nat} (h : notSq m = true) : w * w ≠ m := by
  intro hw
  dsimp only [notSq] at h
  simp only [Bool.and_eq_true] at h
  have hlo : isqrtStep m 7 0 105 * isqrtStep m 7 0 105 + 1 ≤ m := Nat.le_of_ble_eq_true h.1
  have hhi : m + 1 ≤ (isqrtStep m 7 0 105 + 1) * (isqrtStep m 7 0 105 + 1) :=
    Nat.le_of_ble_eq_true h.2
  have h1 : isqrtStep m 7 0 105 < w := by
    cases Nat.lt_or_ge (isqrtStep m 7 0 105) w with
    | inl hlt => exact hlt
    | inr hge =>
      have : w * w ≤ isqrtStep m 7 0 105 * isqrtStep m 7 0 105 := Nat.mul_le_mul hge hge
      omega
  have h2 : w < isqrtStep m 7 0 105 + 1 := by
    cases Nat.lt_or_ge w (isqrtStep m 7 0 105 + 1) with
    | inl hlt => exact hlt
    | inr hge =>
      have : (isqrtStep m 7 0 105 + 1) * (isqrtStep m 7 0 105 + 1) ≤ w * w :=
        Nat.mul_le_mul hge hge
      omega
  omega

private def checkOne (P z x : Nat) : Bool :=
  let y := P - 2 * z - x
  if Nat.ble y 104 then
    let s := x * x + y * y + z * z
    if Nat.ble s 10839 then notSq (10839 - s) else true
  else
    true

private theorem checkOne_sound {P z x y w : Nat}
    (h : checkOne P z x = true)
    (hy104 : y ≤ 104)
    (hsum : x + y + 2 * z = P)
    (hsq : 10839 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) : False := by
  have hy : y = P - 2 * z - x := by omega
  have hsq' : x * x + y * y + z * z + w * w = 10839 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsq
    omega
  have hle : x * x + y * y + z * z ≤ 10839 := by omega
  dsimp only [checkOne] at h
  rw [← hy, Nat.ble_eq_true_of_le hy104] at h
  simp only [↓reduceIte] at h
  rw [Nat.ble_eq_true_of_le hle] at h
  simp only [↓reduceIte] at h
  exact notSq_sound h (show w * w = 10839 - (x * x + y * y + z * z) by omega)

private def min104 (a : Nat) : Nat :=
  if Nat.ble 104 a then 104 else a

private theorem le_min104 {x a : Nat} (h1 : x ≤ 104) (h2 : x ≤ a) : x ≤ min104 a := by
  unfold min104
  cases Nat.ble 104 a <;> simp
  · exact h2
  · exact h1

private def checkX (P z : Nat) : Nat → Bool
  | 0 => checkOne P z 0
  | x + 1 => checkOne P z (x + 1) && checkX P z x

private theorem checkX_sound (P z : Nat) :
    ∀ (mx x : Nat), checkX P z mx = true → x ≤ mx → checkOne P z x = true
  | 0, x, h, hx => by
    have : x = 0 := by omega
    subst this; exact h
  | mx + 1, x, h, hx => by
    simp only [checkX, Bool.and_eq_true] at h
    by_cases hxeq : x = mx + 1
    · subst hxeq; exact h.1
    · exact checkX_sound P z mx x h.2 (by omega)

private def checkZRange (P lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let z := lo + len
    checkX P z (min104 (P - 2 * z)) && checkZRange P lo len

private theorem checkZRange_sound (P lo : Nat) :
    ∀ (len z x : Nat), checkZRange P lo len = true → lo ≤ z → z < lo + len →
      x ≤ min104 (P - 2 * z) → checkOne P z x = true
  | 0, _, _, _, _, hlt, _ => by omega
  | len + 1, z, x, h, hlo, hlt, hx => by
    simp only [checkZRange, Bool.and_eq_true] at h
    by_cases hzeq : z = lo + len
    · subst hzeq
      exact checkX_sound P (lo + len) (min104 (P - 2 * (lo + len))) x h.1 hx
    · exact checkZRange_sound P lo len z x h.2 hlo (by omega) hx

private theorem check4 : checkZRange 4 0 3 = true := rfl
private theorem check16 : checkZRange 16 0 9 = true := rfl
private theorem check64 : checkZRange 64 0 33 = true := rfl
private theorem check256a : checkZRange 256 0 35 = true := rfl
private theorem check256b : checkZRange 256 35 35 = true := rfl
private theorem check256c : checkZRange 256 70 35 = true := rfl

private theorem le_104_of_sq_le {a : Nat} (h : a * a ≤ 10839) : a ≤ 104 := by
  cases Nat.lt_or_ge 104 a with
  | inl hgt =>
    have : 105 * 105 ≤ a * a := Nat.mul_le_mul hgt hgt
    omega
  | inr hle => exact hle

/-- Core theorem: `10839` has no representation `x^2 + y^2 + z^2 + w^2` with `x + y + 2z = 4^k` (`k ≥ 1`). -/
theorem not_rep_10839 :
    ¬ ∃ x y z w k : Nat, 0 < k ∧ x + y + 2 * z = 4 ^ k ∧
      10839 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  rintro ⟨x, y, z, w, k, hk, hsum, hsq⟩
  have hsq_le : x * x + y * y + z * z + w * w = 10839 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hsq
    omega
  have hx104 : x ≤ 104 := le_104_of_sq_le (by omega)
  have hy104 : y ≤ 104 := le_104_of_sq_le (by omega)
  have hz104 : z ≤ 104 := le_104_of_sq_le (by omega)
  have hpow_le : 4 ^ k ≤ 416 := by omega
  have hk_le : k ≤ 4 := by
    cases Nat.lt_or_ge 4 k with
    | inl hgt =>
      have h5 : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hgt
      omega
    | inr hle => exact hle
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact checkOne_sound
      (checkZRange_sound 4 0 3 z x check4 (by omega) (by omega) (le_min104 hx104 (by omega)))
      hy104 hsum hsq
  · exact checkOne_sound
      (checkZRange_sound 16 0 9 z x check16 (by omega) (by omega) (le_min104 hx104 (by omega)))
      hy104 hsum hsq
  · exact checkOne_sound
      (checkZRange_sound 64 0 33 z x check64 (by omega) (by omega) (le_min104 hx104 (by omega)))
      hy104 hsum hsq
  · cases Nat.lt_or_ge z 35 with
    | inl hz1 =>
      exact checkOne_sound
        (checkZRange_sound 256 0 35 z x check256a (by omega) hz1 (le_min104 hx104 (by omega)))
        hy104 hsum hsq
    | inr hz1 =>
      cases Nat.lt_or_ge z 70 with
      | inl hz2 =>
        exact checkOne_sound
          (checkZRange_sound 256 35 35 z x check256b hz1 hz2 (le_min104 hx104 (by omega)))
          hy104 hsum hsq
      | inr hz2 =>
        exact checkOne_sound
          (checkZRange_sound 256 70 35 z x check256c hz2 (by omega) (le_min104 hx104 (by omega)))
          hy104 hsum hsq

end A338119H1

theorem OMA.solution : OMA.R_oeis_a338119_R1_H2_R1.H1 := by
  refine ⟨by decide, by decide, by decide, A338119H1.not_rep_10839⟩