import OMAStatements.S_mo_357338
import Mathlib

theorem aux_357338 (e o t : ℤ) (n : ℕ) (hn : 0 < n) (he : 2 ∣ e) (ho : ¬ 2 ∣ o)
    (h : e * o = t ^ n) : 2 ^ n ∣ e := by
  have h2t : (2 : ℤ) ∣ t ^ n := by rw [← h]; exact Dvd.dvd.mul_right he o
  have h2 : (2 : ℤ) ∣ t := Int.prime_two.dvd_of_dvd_pow h2t
  have h3 : (2 : ℤ) ^ n ∣ e * o := by rw [h]; exact pow_dvd_pow_of_dvd h2 n
  have hc : IsCoprime (2 : ℤ) o := (Irreducible.coprime_iff_not_dvd Int.prime_two.irreducible).2 ho
  exact (hc.pow_left).dvd_of_dvd_mul_right h3

theorem OMA.solution : type_of% @OMA.S_mo_357338.main := by
  intro x y t n hn hxy h
  have hnot : ¬ (2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨u, v, huv⟩ := hxy
    have : (2 : ℤ) ∣ 1 := ⟨u * a + v * b, by rw [← huv, ha, hb]; ring⟩
    omega
  by_cases hx : 2 ∣ x
  · have hy : ¬ 2 ∣ y := fun hy => hnot ⟨hx, hy⟩
    have hs : ¬ 2 ∣ x + y := by omega
    left
    refine ⟨aux_357338 x (y * (x + y)) t n hn hx ?_ (by rw [← h]; ring), hy, hs⟩
    intro hd
    rcases Int.prime_two.dvd_or_dvd hd with h' | h'
    · exact hy h'
    · exact hs h'
  · by_cases hy : 2 ∣ y
    · have hs : ¬ 2 ∣ x + y := by omega
      right; left
      refine ⟨aux_357338 y (x * (x + y)) t n hn hy ?_ (by rw [← h]; ring), hx, hs⟩
      intro hd
      rcases Int.prime_two.dvd_or_dvd hd with h' | h'
      · exact hx h'
      · exact hs h'
    · have hs : 2 ∣ x + y := by omega
      right; right
      refine ⟨aux_357338 (x + y) (x * y) t n hn hs ?_ (by rw [← h]; ring), hx, hy⟩
      intro hd
      rcases Int.prime_two.dvd_or_dvd hd with h' | h'
      · exact hx h'
      · exact hy h'
