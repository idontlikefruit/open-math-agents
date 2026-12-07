import OMAReductions.R_oeis_a357039_R1
import Mathlib

open OMA.S_oeis_a357039

lemma ad_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : ad (p * q) = p + q := by
  unfold ad
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  have : ({p} ∪ {q} : Finset ℕ) = {p, q} := rfl
  rw [this, Finset.sum_pair hne, Nat.factorization_mul hp.ne_zero hq.ne_zero]
  simp [hp.factorization, hq.factorization, Finsupp.single_apply, hne, hne.symm,
    Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  omega

lemma ad_sq (p : ℕ) (hp : p.Prime) : ad (p ^ 2) = 2 * p := by
  unfold ad
  rw [Nat.primeFactors_pow _ (by norm_num), hp.primeFactors, Finset.sum_singleton,
    Nat.factorization_pow]
  simp [hp.factorization, sq, Nat.mul_div_cancel _ hp.pos]
  ring

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn h2
  interval_cases n
  · exact ⟨4, by simpa using ad_sq 2 (by norm_num)⟩
  · exact ⟨9, by simpa using ad_sq 3 (by norm_num)⟩
  · exact ⟨15, by simpa using ad_pq 3 5 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨21, by simpa using ad_pq 3 7 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨35, by simpa using ad_pq 5 7 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨33, by simpa using ad_pq 3 11 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨39, by simpa using ad_pq 3 13 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨65, by simpa using ad_pq 5 13 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨51, by simpa using ad_pq 3 17 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨57, by simpa using ad_pq 3 19 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨95, by simpa using ad_pq 5 19 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨69, by simpa using ad_pq 3 23 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨115, by simpa using ad_pq 5 23 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨161, by simpa using ad_pq 7 23 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨87, by simpa using ad_pq 3 29 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨93, by simpa using ad_pq 3 31 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨155, by simpa using ad_pq 5 31 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨217, by simpa using ad_pq 7 31 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨111, by simpa using ad_pq 3 37 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨185, by simpa using ad_pq 5 37 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨123, by simpa using ad_pq 3 41 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨129, by simpa using ad_pq 3 43 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨215, by simpa using ad_pq 5 43 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨141, by simpa using ad_pq 3 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨235, by simpa using ad_pq 5 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨329, by simpa using ad_pq 7 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨159, by simpa using ad_pq 3 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨265, by simpa using ad_pq 5 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨371, by simpa using ad_pq 7 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨177, by simpa using ad_pq 3 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨183, by simpa using ad_pq 3 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨305, by simpa using ad_pq 5 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨427, by simpa using ad_pq 7 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨201, by simpa using ad_pq 3 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨335, by simpa using ad_pq 5 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨213, by simpa using ad_pq 3 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨219, by simpa using ad_pq 3 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨365, by simpa using ad_pq 5 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨511, by simpa using ad_pq 7 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨237, by simpa using ad_pq 3 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨395, by simpa using ad_pq 5 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨249, by simpa using ad_pq 3 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨415, by simpa using ad_pq 5 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨581, by simpa using ad_pq 7 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨267, by simpa using ad_pq 3 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨445, by simpa using ad_pq 5 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨623, by simpa using ad_pq 7 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1501, by simpa using ad_pq 19 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨291, by simpa using ad_pq 3 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨485, by simpa using ad_pq 5 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨303, by simpa using ad_pq 3 101 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨309, by simpa using ad_pq 3 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨515, by simpa using ad_pq 5 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨321, by simpa using ad_pq 3 107 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨327, by simpa using ad_pq 3 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨545, by simpa using ad_pq 5 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨339, by simpa using ad_pq 3 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨565, by simpa using ad_pq 5 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨791, by simpa using ad_pq 7 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1417, by simpa using ad_pq 13 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1243, by simpa using ad_pq 11 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1469, by simpa using ad_pq 13 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨2071, by simpa using ad_pq 19 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨381, by simpa using ad_pq 3 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨635, by simpa using ad_pq 5 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨393, by simpa using ad_pq 3 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨655, by simpa using ad_pq 5 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨917, by simpa using ad_pq 7 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨411, by simpa using ad_pq 3 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨417, by simpa using ad_pq 3 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨695, by simpa using ad_pq 5 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨973, by simpa using ad_pq 7 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1507, by simpa using ad_pq 11 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1529, by simpa using ad_pq 11 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨447, by simpa using ad_pq 3 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨453, by simpa using ad_pq 3 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨755, by simpa using ad_pq 5 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1057, by simpa using ad_pq 7 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨471, by simpa using ad_pq 3 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨785, by simpa using ad_pq 5 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1099, by simpa using ad_pq 7 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨489, by simpa using ad_pq 3 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨815, by simpa using ad_pq 5 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨501, by simpa using ad_pq 3 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨835, by simpa using ad_pq 5 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1169, by simpa using ad_pq 7 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨519, by simpa using ad_pq 3 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨865, by simpa using ad_pq 5 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1211, by simpa using ad_pq 7 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨537, by simpa using ad_pq 3 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨543, by simpa using ad_pq 3 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨905, by simpa using ad_pq 5 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1267, by simpa using ad_pq 7 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1969, by simpa using ad_pq 11 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨1991, by simpa using ad_pq 11 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨573, by simpa using ad_pq 3 191 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨579, by simpa using ad_pq 3 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨965, by simpa using ad_pq 5 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨591, by simpa using ad_pq 3 197 (by norm_num) (by norm_num) (by norm_num)⟩
