import OMAStatements.S_mo_311790
import Mathlib

/-! If `n` is prime, `k ≠ 0` is invertible in the field `ZMod n`, so every `i` is a multiple
`m * k` with `m` a natural number, and `v (m * k) = v 0` by induction. If `n` is not prime, take a
divisor `1 < d < n`, `k = d` and `v` the indicator of the residues divisible by `d` (well defined
because `d ∣ n`): it is `k`-periodic but `v 0 = 1 ≠ 0 = v 1`. -/

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  have hN : NeZero n := ⟨by omega⟩
  constructor
  · intro hp k hk v hv i
    have hF : Fact n.Prime := ⟨hp⟩
    have hm : ∀ m : ℕ, v ((m : ZMod n) * k) = v 0 := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, zero_mul]
      | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, hv, ih]
    have h1 := hm (i * k⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hk, mul_one] at h1
    exact h1
  · intro H
    by_contra hnp
    obtain ⟨d, hdn, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hn hnp
    have hk : (d : ZMod n) ≠ 0 := by
      intro h
      have h1 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d n).1 h)
      omega
    have hv : ∀ i : ZMod n, (if d ∣ (i + (d : ZMod n)).val then (1 : ℝ) else 0) =
        if d ∣ i.val then 1 else 0 := by
      intro i
      have e : d ∣ (i + (d : ZMod n)).val ↔ d ∣ i.val := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt, Nat.dvd_mod_iff hdn,
          Nat.dvd_add_self_right]
      simp only [e]
    have h1 : (if d ∣ (1 : ZMod n).val then (1 : ℝ) else 0) =
        if d ∣ (0 : ZMod n).val then 1 else 0 :=
      H (d : ZMod n) hk (fun i => if d ∣ i.val then 1 else 0) hv 1
    have hd1 : ¬ d ∣ 1 := by
      intro h
      have h' := Nat.le_of_dvd one_pos h
      omega
    rw [ZMod.val_zero, if_pos (dvd_zero d), ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn,
      if_neg hd1] at h1
    exact zero_ne_one h1
