import OMAStatements.S_mo_417374
import Mathlib

/-!
# Proof of mo-417374: Fermat's theorem for x⁴ + y⁴ = z²

Proves `a ^ 4 + b ^ 4 ≠ c ^ 2` for nonzero integers `a, b` by Fermat's infinite descent on
natural-number solutions `x ^ 4 + y ^ 4 = z ^ 2` via primitive Pythagorean triples.
-/

namespace OMA.P_mo_417374

private lemma coprime_mul_eq_sq {a b k : ℕ} (hcop : Nat.Coprime a b) (heq : a * b = k ^ 2) :
    ∃ u : ℕ, a = u ^ 2 := by
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  let d := Nat.gcd a k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k ha_pos
  have hd_a : d ∣ a := Nat.gcd_dvd_left a k
  have hd_k : d ∣ k := Nat.gcd_dvd_right a k
  let u := a / d
  let v := k / d
  have ha_eq : a = d * u := (Nat.mul_div_cancel' hd_a).symm
  have hk_eq : k = d * v := (Nat.mul_div_cancel' hd_k).symm
  have huv_cop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hd_pos
  have hmul : d * (u * b) = d * (d * v ^ 2) := by
    calc d * (u * b) = (d * u) * b := by ring
      _ = a * b := by rw [← ha_eq]
      _ = k ^ 2 := heq
      _ = (d * v) ^ 2 := by rw [hk_eq]
      _ = d * (d * v ^ 2) := by ring
  have hcancel : u * b = d * v ^ 2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul
  have hu_dvd_d : u ∣ d := (huv_cop.pow_right 2).dvd_of_dvd_mul_right ⟨b, hcancel.symm⟩
  have hdb_cop : Nat.Coprime d b := hcop.coprime_dvd_left hd_a
  have hd_dvd_u : d ∣ u := hdb_cop.dvd_of_dvd_mul_right ⟨v ^ 2, hcancel⟩
  have hud : u = d := Nat.dvd_antisymm hu_dvd_d hd_dvd_u
  refine ⟨d, ?_⟩
  rw [ha_eq, hud, sq]

private lemma pyth_prim {a b c : ℕ} (ha : Odd a) (hb : Even b) (hb_pos : 0 < b)
    (hcop : Nat.Coprime a b) (heq : a ^ 2 + b ^ 2 = c ^ 2) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧
      a = s ^ 2 - r ^ 2 ∧ b = 2 * r * s ∧ c = r ^ 2 + s ^ 2 := by
  have hc_odd : Odd c := by
    by_contra hce
    rw [Nat.not_odd_iff_even] at hce
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kb, rfl⟩ := hb
    obtain ⟨kc, rfl⟩ := hce
    have hmod := congrArg (· % 2) heq
    have ha2 : (2 * ka + 1) ^ 2 % 2 = 1 := by ring_nf; omega
    have hb2 : (kb + kb) ^ 2 % 2 = 0 := by
      have : (kb + kb) ^ 2 = 2 * (2 * kb ^ 2) := by ring
      rw [this]; omega
    have hc2 : (kc + kc) ^ 2 % 2 = 0 := by
      have : (kc + kc) ^ 2 = 2 * (2 * kc ^ 2) := by ring
      rw [this]; omega
    omega
  have ha_le_c : a ≤ c := by
    by_contra hca
    have hlt : c < a := by omega
    have hsq : c ^ 2 < a ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    omega
  obtain ⟨t, ht⟩ := hb
  have hb_eq : b = 2 * t := by omega
  have ht_pos : 0 < t := by omega
  have hca_even : Even (c - a) := by
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kc, rfl⟩ := hc_odd
    exact ⟨kc - ka, by omega⟩
  have hca_even' : Even (c + a) := by
    obtain ⟨ka, rfl⟩ := ha
    obtain ⟨kc, rfl⟩ := hc_odd
    exact ⟨kc + ka + 1, by omega⟩
  obtain ⟨p, hp⟩ := hca_even
  obtain ⟨q, hq⟩ := hca_even'
  have hp_eq : c - a = 2 * p := by omega
  have hq_eq : c + a = 2 * q := by omega
  have hsum : p + q = c := by omega
  have hdiff : q - p = a := by omega
  have hprod_t : p * q = t ^ 2 := by
    have h4 : 4 * (p * q) = 4 * t ^ 2 := by
      calc 4 * (p * q) = (2 * p) * (2 * q) := by ring
        _ = (c - a) * (c + a) := by rw [hp_eq, hq_eq]
        _ = c ^ 2 - a ^ 2 := by
            have : (c - a) * (c + a) + a ^ 2 = c ^ 2 := by
              zify [ha_le_c]; ring
            omega
        _ = b ^ 2 := by omega
        _ = (2 * t) ^ 2 := by rw [hb_eq]
        _ = 4 * t ^ 2 := by ring
    omega
  have hpq_cop : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    let g := Nat.gcd p q
    have hg_p : g ∣ p := Nat.gcd_dvd_left p q
    have hg_q : g ∣ q := Nat.gcd_dvd_right p q
    have hg_a : g ∣ a := by rw [← hdiff]; exact Nat.dvd_sub hg_q hg_p
    have hg_t2 : g ∣ t ^ 2 := by rw [← hprod_t]; exact dvd_mul_of_dvd_left hg_p q
    have hg_b2 : g ∣ b ^ 2 := by
      rw [hb_eq]; calc g ∣ t ^ 2 := hg_t2
        _ ∣ 4 * t ^ 2 := dvd_mul_left _ _
        _ = (2 * t) ^ 2 := by ring
    have hg_a1 : Nat.Coprime g b := hcop.coprime_dvd_left hg_a
    have hg_b : g ∣ b := by
      have hg_b2' : g ∣ b * b := by simpa [sq] using hg_b2
      exact (hg_a1.dvd_of_dvd_mul_left hg_b2')
    have hg_one : g ∣ 1 := Nat.dvd_gcd hg_a hg_b |>.trans (by rw [hcop.gcd_eq_one])
    exact hg1 (Nat.dvd_one.mp hg_one)
  obtain ⟨r, hr⟩ := coprime_mul_eq_sq hpq_cop hprod_t
  obtain ⟨s, hs⟩ := coprime_mul_eq_sq hpq_cop.symm (by rw [mul_comm]; exact hprod_t)
  have hrs_cop : Nat.Coprime r s := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := Nat.gcd r s
    have hg_p : g ∣ p := by rw [hr, sq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left r s) r
    have hg_q : g ∣ q := by rw [hs, sq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right r s) s
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hg_p hg_q).trans (by rw [hpq_cop.gcd_eq_one]))
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    rw [hr', zero_pow (by norm_num)] at hr
    rw [hr, zero_mul] at hprod_t
    nlinarith [ht_pos]
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs' : s = 0 := by omega
    rw [hs', zero_pow (by norm_num)] at hs
    rw [hs, mul_zero] at hprod_t
    nlinarith [ht_pos]
  have hb_2rs : b = 2 * r * s := by
    have hsq : b ^ 2 = (2 * r * s) ^ 2 := by
      calc b ^ 2 = 4 * t ^ 2 := by rw [hb_eq]; ring
        _ = 4 * (p * q) := by rw [hprod_t]
        _ = 4 * (r ^ 2 * s ^ 2) := by rw [hr, hs]
        _ = (2 * r * s) ^ 2 := by ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : b ^ 2 < (2 * r * s) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    · have : (2 * r * s) ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      omega
  exact ⟨r, s, hr_pos, hs_pos, hrs_cop, by omega, hb_2rs, by omega⟩

private lemma not_odd_odd_sq_add_sq {a b c : ℕ} (ha : Odd a) (hb : Odd b) :
    a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  intro heq
  obtain ⟨ka, rfl⟩ := ha
  obtain ⟨kb, rfl⟩ := hb
  have hmod4 : (2 * ka + 1) ^ 2 + (2 * kb + 1) ^ 2 = 4 * (ka ^ 2 + ka + kb ^ 2 + kb) + 2 := by ring
  have hc_mod : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
    have h2 : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
    rcases h2 with h0 | h1
    · left
      have hc2 : c = 2 * (c / 2) := by omega
      have hsq : c ^ 2 = 4 * (c / 2) ^ 2 := by
        calc c ^ 2 = (2 * (c / 2)) ^ 2 := by rw [← hc2]
          _ = 4 * (c / 2) ^ 2 := by ring
      omega
    · right
      have hc2 : c = 2 * (c / 2) + 1 := by omega
      have hsq : c ^ 2 = 4 * ((c / 2) ^ 2 + (c / 2)) + 1 := by
        calc c ^ 2 = (2 * (c / 2) + 1) ^ 2 := by rw [← hc2]
          _ = 4 * ((c / 2) ^ 2 + (c / 2)) + 1 := by ring
      omega
  omega

private lemma fermat_descent : ∀ z : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → 0 < z →
    x ^ 4 + y ^ 4 = z ^ 2 → False := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro x y hx hy hz heq
    let g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    by_cases hg1 : 1 < g
    · have hg_x : g ∣ x := Nat.gcd_dvd_left x y
      have hg_y : g ∣ y := Nat.gcd_dvd_right x y
      have hg2_z2 : (g ^ 2) ^ 2 ∣ z ^ 2 := by
        rw [← heq]
        have hx4 : g ^ 4 ∣ x ^ 4 := pow_dvd_pow_of_dvd hg_x 4
        have hy4 : g ^ 4 ∣ y ^ 4 := pow_dvd_pow_of_dvd hg_y 4
        rw [show (g ^ 2) ^ 2 = g ^ 4 by ring]
        exact dvd_add hx4 hy4
      have hg2_z : g ^ 2 ∣ z := (Nat.pow_dvd_pow_iff (by norm_num)).mp hg2_z2
      let x' := x / g
      let y' := y / g
      let z' := z / g ^ 2
      have hx_eq : x = g * x' := (Nat.mul_div_cancel' hg_x).symm
      have hy_eq : y = g * y' := (Nat.mul_div_cancel' hg_y).symm
      have hz_eq : z = g ^ 2 * z' := (Nat.mul_div_cancel' hg2_z).symm
      have hx'_pos : 0 < x' := Nat.div_pos (Nat.le_of_dvd hx hg_x) hg_pos
      have hy'_pos : 0 < y' := Nat.div_pos (Nat.le_of_dvd hy hg_y) hg_pos
      have hz'_pos : 0 < z' := Nat.div_pos (Nat.le_of_dvd hz hg2_z) (by positivity)
      have hz'_lt : z' < z := Nat.div_lt_self hz (by nlinarith)
      have heq' : x' ^ 4 + y' ^ 4 = z' ^ 2 := by
        have hmul : g ^ 4 * (x' ^ 4 + y' ^ 4) = g ^ 4 * z' ^ 2 := by
          calc g ^ 4 * (x' ^ 4 + y' ^ 4) = (g * x') ^ 4 + (g * y') ^ 4 := by ring
            _ = x ^ 4 + y ^ 4 := by rw [← hx_eq, ← hy_eq]
            _ = z ^ 2 := heq
            _ = (g ^ 2 * z') ^ 2 := by rw [hz_eq]
            _ = g ^ 4 * z' ^ 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      exact ih z' hz'_lt x' y' hx'_pos hy'_pos hz'_pos heq'
    · have hcop : Nat.Coprime x y := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
      have hwlog : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → Odd a → Even b →
          a ^ 4 + b ^ 4 = z ^ 2 → False := by
        intro a b ha_pos hb_pos hab ha_odd hb_even hab_eq
        have ha2_odd : Odd (a ^ 2) := ha_odd.pow
        have hb2_even : Even (b ^ 2) := hb_even.pow_of_ne_zero (by norm_num)
        have hcop2 : Nat.Coprime (a ^ 2) (b ^ 2) := (hab.pow_left 2).pow_right 2
        have hpy1 : (a ^ 2) ^ 2 + (b ^ 2) ^ 2 = z ^ 2 := by
          calc (a ^ 2) ^ 2 + (b ^ 2) ^ 2 = a ^ 4 + b ^ 4 := by ring
            _ = z ^ 2 := hab_eq
        obtain ⟨r, s, hr_pos, hs_pos, hrs_cop, ha2_eq, hb2_eq, hz_eq⟩ :=
          pyth_prim ha2_odd hb2_even (by positivity) hcop2 hpy1
        have hxr : a ^ 2 + r ^ 2 = s ^ 2 := by
          have ha2_pos : 0 < a ^ 2 := by positivity
          have hr2_le : r ^ 2 ≤ s ^ 2 := by omega
          omega
        have hr_even : Even r := by
          by_contra hr_odd
          rw [Nat.not_even_iff_odd] at hr_odd
          exact not_odd_odd_sq_add_sq ha_odd hr_odd hxr
        have hs_odd : Odd s := by
          by_contra hs_even
          rw [Nat.not_odd_iff_even] at hs_even
          have hrs2 : 2 ∣ r ∧ 2 ∣ s := ⟨even_iff_two_dvd.mp hr_even, even_iff_two_dvd.mp hs_even⟩
          have h2_1 : 2 ∣ 1 := (Nat.dvd_gcd hrs2.1 hrs2.2).trans (by rw [hrs_cop.gcd_eq_one])
          omega
        have har_cop : Nat.Coprime a r := by
          rw [Nat.coprime_iff_gcd_eq_one]
          let d := Nat.gcd a r
          have hd_s2 : d ^ 2 ∣ s ^ 2 := by
            rw [← hxr]
            exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a r) 2)
              (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a r) 2)
          have hd_s : d ∣ s := (Nat.pow_dvd_pow_iff (by norm_num)).mp hd_s2
          have hd_1 : d ∣ 1 := (Nat.dvd_gcd (Nat.gcd_dvd_right a r) hd_s).trans
            (by rw [hrs_cop.gcd_eq_one])
          exact Nat.dvd_one.mp hd_1
        obtain ⟨w, hw⟩ := hb_even
        have hbw : b = 2 * w := by omega
        obtain ⟨r0, hr0⟩ := hr_even
        have hr_eq : r = 2 * r0 := by omega
        have hr0_pos : 0 < r0 := by omega
        have hr0s : r0 * s = w ^ 2 := by
          have h4 : 4 * (r0 * s) = 4 * w ^ 2 := by
            calc 4 * (r0 * s) = 2 * (2 * r0) * s := by ring
              _ = 2 * r * s := by rw [← hr_eq]
              _ = b ^ 2 := hb2_eq.symm
              _ = (2 * w) ^ 2 := by rw [hbw]
              _ = 4 * w ^ 2 := by ring
          omega
        have hr0s_cop : Nat.Coprime r0 s := hrs_cop.coprime_dvd_left ⟨2, by omega⟩
        obtain ⟨v, hv⟩ := coprime_mul_eq_sq hr0s_cop hr0s
        obtain ⟨u, hu⟩ := coprime_mul_eq_sq hr0s_cop.symm (by rw [mul_comm]; exact hr0s)
        have hv_pos : 0 < v := by
          by_contra hv0
          have : v = 0 := by omega
          rw [this, zero_pow (by norm_num)] at hv
          omega
        have hu_pos : 0 < u := by
          by_contra hu0
          have : u = 0 := by omega
          rw [this, zero_pow (by norm_num)] at hu
          omega
        have hr_2v2 : r = 2 * v ^ 2 := by rw [hr_eq, hv]
        have hpy2 : a ^ 2 + (2 * v ^ 2) ^ 2 = (u ^ 2) ^ 2 := by
          rw [← hr_2v2, ← hu]; exact hxr
        have ha2v_cop : Nat.Coprime a (2 * v ^ 2) := by rwa [← hr_2v2]
        obtain ⟨p, q, hp_pos, hq_pos, hpq_cop, -, h2v_pq, hu2_pq⟩ :=
          pyth_prim ha_odd (by exact ⟨v ^ 2, by ring⟩) (by positivity) ha2v_cop hpy2
        have hpq_v2 : p * q = v ^ 2 := by
          have : 2 * (p * q) = 2 * v ^ 2 := by rw [← mul_assoc, ← h2v_pq]
          omega
        obtain ⟨p0, hp0⟩ := coprime_mul_eq_sq hpq_cop hpq_v2
        obtain ⟨q0, hq0⟩ := coprime_mul_eq_sq hpq_cop.symm (by rw [mul_comm]; exact hpq_v2)
        have hp0_pos : 0 < p0 := by
          by_contra h0
          have : p0 = 0 := by omega
          rw [this, zero_pow (by norm_num)] at hp0
          omega
        have hq0_pos : 0 < q0 := by
          by_contra h0
          have : q0 = 0 := by omega
          rw [this, zero_pow (by norm_num)] at hq0
          omega
        have hpq_eq : p0 ^ 4 + q0 ^ 4 = u ^ 2 := by
          calc p0 ^ 4 + q0 ^ 4 = (p0 ^ 2) ^ 2 + (q0 ^ 2) ^ 2 := by ring
            _ = p ^ 2 + q ^ 2 := by rw [← hp0, ← hq0]
            _ = u ^ 2 := hu2_pq.symm
        have hu_lt_z : u < z := by
          have hu2 : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num) u
          have hs_le : u ≤ s := by rw [hu]; exact hu2
          have hr1 : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr_pos
          have hs2 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
          calc u ≤ s := hs_le
            _ ≤ s ^ 2 := hs2
            _ < r ^ 2 + s ^ 2 := Nat.lt_add_of_pos_left hr1
            _ = z := hz_eq.symm
        exact ih u hu_lt_z p0 q0 hp0_pos hq0_pos hu_pos hpq_eq
      rcases Nat.even_or_odd x with hx_e | hx_o
      · have hy_o : Odd y := by
          by_contra hy_e
          rw [Nat.not_odd_iff_even] at hy_e
          have h2 : 2 ∣ 1 := (Nat.dvd_gcd (even_iff_two_dvd.mp hx_e)
            (even_iff_two_dvd.mp hy_e)).trans (by rw [hcop.gcd_eq_one])
          omega
        exact hwlog y x hy hx hcop.symm hy_o hx_e (by rw [add_comm]; exact heq)
      · rcases Nat.even_or_odd y with hy_e | hy_o
        · exact hwlog x y hx hy hcop hx_o hy_e heq
        · exact not_odd_odd_sq_add_sq (hx_o.pow) (hy_o.pow) (by
            calc (x ^ 2) ^ 2 + (y ^ 2) ^ 2 = x ^ 4 + y ^ 4 := by ring
              _ = z ^ 2 := heq)

theorem main_proof : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro a b c ha hb heq
  have hnat : a.natAbs ^ 4 + b.natAbs ^ 4 = c.natAbs ^ 2 := by
    zify
    calc |a| ^ 4 + |b| ^ 4 = (|a| ^ 2) ^ 2 + (|b| ^ 2) ^ 2 := by ring
      _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := by rw [sq_abs, sq_abs]
      _ = a ^ 4 + b ^ 4 := by ring
      _ = c ^ 2 := heq
      _ = |c| ^ 2 := (sq_abs c).symm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at heq
    have ha_pos : 0 < a ^ 4 := by
      have : a ^ 2 > 0 := sq_pos_of_ne_zero ha
      nlinarith
    have hb_pos : 0 < b ^ 4 := by
      have : b ^ 2 > 0 := sq_pos_of_ne_zero hb
      nlinarith
    linarith
  exact fermat_descent c.natAbs a.natAbs b.natAbs
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb) (Int.natAbs_pos.mpr hc0) hnat

end OMA.P_mo_417374

theorem OMA.solution : type_of% @OMA.S_mo_417374.main := OMA.P_mo_417374.main_proof
