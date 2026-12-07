import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hf_tm, hf⟩
  refine ⟨f, hf_tm, fun p g h hp hg_lt hh_lt hord hh_ne => ?_⟩
  have hh_pos : 1 ≤ h := by
    by_contra hh0
    have h0 : h = 0 := by omega
    subst h0
    exact hh_ne (by simp)
  by_cases hp2 : p = 2
  · subst hp2
    have hh1 : h = 1 := by omega
    subst hh1
    have hg1 : (g : ZMod 2) = 1 := by
      have hpow := pow_orderOf_eq_one (g : ZMod 2)
      rw [hord, show 2 - 1 = 1 from rfl, pow_one] at hpow
      exact hpow
    rw [hg1, one_pow, Nat.cast_one]
  · have : Fact p.Prime := ⟨hp⟩
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hg_ne0 : (g : ZMod p) ≠ 0 := by
      intro hg0
      rw [hg0, orderOf_zero] at hord
      omega
    have hg_ne1 : (g : ZMod p) ≠ 1 := by
      intro hg1
      rw [hg1, orderOf_one] at hord
      omega
    have hg0 : g ≠ 0 := by
      intro h0
      subst h0
      exact hg_ne0 (by simp)
    have hg1 : g ≠ 1 := by
      intro h1
      subst h1
      exact hg_ne1 (by simp)
    have hg2 : 2 ≤ g := by omega
    have hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hq_div hmod
      have hpow1 : (g : ZMod p) ^ ((p - 1) / q) = 1 := by
        have hcast := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hmod
        simpa using hcast
      have hdvd : orderOf (g : ZMod p) ∣ (p - 1) / q := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      rw [hord] at hdvd
      have hdiv_pos : 0 < (p - 1) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_div) hq.pos
      have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hdiv_pos hdvd
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self (by omega) hq.one_lt
      omega
    have hres := hf p g h hp hodd hg2 hg_lt hh_pos hh_lt hlucas
    have hcast := (ZMod.natCast_eq_natCast_iff _ h p).mpr hres
    simpa using hcast
