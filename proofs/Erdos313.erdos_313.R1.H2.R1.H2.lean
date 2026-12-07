import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1
import Mathlib

/-! Fix `p ∈ P`. Every cofactor `∏ q ∈ P.erase x, q` with `x ≠ p` contains the factor `p`, so
modulo `p` the sum `∑ x ∈ P, ∏ q ∈ P.erase x, q + 1` agrees with `∏ q ∈ P.erase p, q + 1`, which
`p` divides by hypothesis. The primes of `P` are distinct, so their product divides the sum. -/

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1.H2 := by
  intro P hP hdiv
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (hP p hp).prime
  · intro p hp
    rw [← Finset.add_sum_erase P (fun x => ∏ q ∈ P.erase x, q) hp]
    have h2 : p ∣ ∑ x ∈ P.erase p, ∏ q ∈ P.erase x, q := by
      apply Finset.dvd_sum
      intro x hx
      apply Finset.dvd_prod_of_mem
      exact Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hx).symm, hp⟩
    have e : (∏ q ∈ P.erase p, q) + (∑ x ∈ P.erase p, ∏ q ∈ P.erase x, q) + 1 =
        ((∏ q ∈ P.erase p, q) + 1) + ∑ x ∈ P.erase p, ∏ q ∈ P.erase x, q := by
      ring
    rw [e]
    exact dvd_add (hdiv p hp) h2
