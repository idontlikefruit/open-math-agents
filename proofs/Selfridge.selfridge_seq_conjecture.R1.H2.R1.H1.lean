import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
import Mathlib

namespace SelfridgeR1H2R1H1

private theorem solve_H1 : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 := by
  rintro ⟨n, hn13, ps, es, hps, hprod⟩
  refine ⟨n, by omega, ?_⟩
  unfold Selfridge.fermatFactors
  have hsub : (2 ^ 2 ^ n + 1).primeFactors ⊆ Finset.univ.image ps := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ ∏ i : Fin 7, (ps i) ^ (es i) := by
      rw [← hprod]
      exact Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi_dvd⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd
    have hp_dvd_psi : p ∣ ps i := hp_prime.dvd_of_dvd_pow hi_dvd
    have hp_eq : p = ps i := (Nat.prime_dvd_prime_iff_eq hp_prime (hps i).1).mp hp_dvd_psi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hp_eq.symm⟩
  calc (2 ^ 2 ^ n + 1).primeFactors.card
      ≤ (Finset.univ.image ps).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
    _ = 7 := by simp

end SelfridgeR1H2R1H1

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 :=
  SelfridgeR1H2R1H1.solve_H1
