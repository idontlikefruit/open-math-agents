import OMAReductions.R_oeis_a285796_R1
import Mathlib

theorem semi_mu {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    ArithmeticFunction.moebius (p * q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 h),
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 2 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 41)⟩
  · exact ⟨2 * 5, 2 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 37)⟩
  · exact ⟨2 * 17, 3 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 17)⟩
  · exact ⟨1, 5 * 17, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 17)⟩
  · exact ⟨1, 2 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 43)⟩
  · exact ⟨1, 3 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 29)⟩
  · exact ⟨3 * 5, 2 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 37)⟩
  · exact ⟨3 * 7, 3 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 23)⟩
  · exact ⟨2 * 3, 5 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 17)⟩
  · exact ⟨1, 7 * 13, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 13)⟩
  · exact ⟨2 * 3, 3 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 29)⟩
  · exact ⟨1, 3 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 31)⟩
  · exact ⟨1, 2 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 47)⟩
  · exact ⟨1, 5 * 19, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 19)⟩
  · exact ⟨2 * 3, 7 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 13)⟩
  · exact ⟨3 * 7, 7 * 11, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 11)⟩
  · exact ⟨2 * 3, 3 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 31)⟩
  · exact ⟨2 * 3, 2 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 47)⟩
  · exact ⟨2 * 3, 5 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 19)⟩
  · exact ⟨3 * 5, 3 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 29)⟩
  · exact ⟨2 * 5, 3 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 31)⟩
  · exact ⟨2 * 5, 2 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 47)⟩
  · exact ⟨2 * 5, 5 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 19)⟩
  · exact ⟨3 * 5, 7 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 13)⟩
  · exact ⟨1, 2 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 53)⟩
  · exact ⟨2 * 7, 2 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 47)⟩
  · exact ⟨2 * 7, 5 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 19)⟩
  · exact ⟨3 * 5, 5 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 19)⟩
  · exact ⟨2 * 13, 5 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 17)⟩
  · exact ⟨1, 3 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 37)⟩
  · exact ⟨2 * 11, 7 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 13)⟩
  · exact ⟨3 * 7, 3 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 31)⟩
  · exact ⟨3 * 7, 2 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 47)⟩
  · exact ⟨1, 5 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 23)⟩
  · exact ⟨2 * 3, 3 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 37)⟩
  · exact ⟨3 * 11, 5 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 17)⟩
  · exact ⟨1, 2 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 59)⟩
  · exact ⟨1, 7 * 17, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 17)⟩
  · exact ⟨2 * 3, 5 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 23)⟩
  · exact ⟨5 * 7, 3 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 29)⟩
  · exact ⟨1, 2 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 61)⟩
  · exact ⟨1, 3 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨2 * 3, 7 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 17)⟩
  · exact ⟨3 * 5, 3 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 37)⟩
  · exact ⟨3 * 7, 2 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 53)⟩
  · exact ⟨2 * 3, 2 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 61)⟩
  · exact ⟨2 * 3, 3 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨1, 3 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 43)⟩
  · exact ⟨2 * 19, 3 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 19), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 31)⟩
  · exact ⟨2 * 5, 2 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 61)⟩
  · exact ⟨2 * 5, 3 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨1, 7 * 19, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 19)⟩
  · exact ⟨1, 2 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 67)⟩
  · exact ⟨2 * 7, 2 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 61)⟩
  · exact ⟨2 * 7, 3 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨3 * 5, 3 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨2 * 3, 7 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 19)⟩
  · exact ⟨2 * 3, 2 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 67)⟩
  · exact ⟨2 * 11, 7 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 17)⟩
  · exact ⟨1, 3 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 47)⟩
  · exact ⟨1, 2 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 71)⟩
  · exact ⟨1, 11 * 13, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 13)⟩
  · exact ⟨2 * 11, 3 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 41)⟩
  · exact ⟨1, 5 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 29)⟩
  · exact ⟨1, 2 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 73)⟩
  · exact ⟨2 * 3, 2 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 71)⟩
  · exact ⟨2 * 3, 11 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 13)⟩
  · exact ⟨3 * 7, 3 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 43)⟩
  · exact ⟨2 * 3, 5 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 29)⟩
  · exact ⟨2 * 3, 2 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 73)⟩
  · exact ⟨2 * 5, 11 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 13)⟩
  · exact ⟨3 * 7, 7 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 19)⟩
  · exact ⟨2 * 5, 5 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 29)⟩
  · exact ⟨1, 5 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 31)⟩
  · exact ⟨2 * 7, 11 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 13)⟩
  · exact ⟨3 * 5, 11 * 13, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 13)⟩
  · exact ⟨1, 2 * 79, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 79)⟩
  · exact ⟨1, 3 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨2 * 3, 5 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 31)⟩
  · exact ⟨1, 7 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨3 * 7, 2 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 71)⟩
  · exact ⟨2 * 3, 2 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 79)⟩
  · exact ⟨2 * 3, 3 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨3 * 7, 5 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 29)⟩
  · exact ⟨1, 2 * 83, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 83)⟩
  · exact ⟨2 * 5, 2 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 79)⟩
  · exact ⟨2 * 5, 3 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨3 * 5, 5 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 31)⟩
  · exact ⟨2 * 5, 7 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨2 * 3, 2 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 83)⟩
  · exact ⟨2 * 7, 3 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨3 * 5, 3 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨2 * 7, 7 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨2 * 5, 2 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 83)⟩
  · exact ⟨2 * 11, 5 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 31)⟩
  · exact ⟨1, 3 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 59)⟩
  · exact ⟨1, 2 * 89, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 89)⟩
  · exact ⟨2 * 7, 2 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 83)⟩
  · exact ⟨3 * 5, 2 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 83)⟩
  · exact ⟨3 * 7, 7 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨2 * 3, 3 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 59)⟩
  · exact ⟨1, 3 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 61)⟩
  · exact ⟨2 * 13, 3 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 53)⟩
  · exact ⟨1, 5 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 37)⟩
  · exact ⟨2 * 5, 3 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 59)⟩
  · exact ⟨1, 11 * 17, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 17)⟩
  · exact ⟨2 * 3, 3 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 61)⟩
  · exact ⟨5 * 7, 5 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 31)⟩
  · exact ⟨2 * 3, 5 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 37)⟩
  · exact ⟨2 * 7, 2 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 89)⟩
  · exact ⟨2 * 3, 11 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 17)⟩
  · exact ⟨3 * 11, 7 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨1, 2 * 97, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 97)⟩
  · exact ⟨5 * 7, 7 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 23)⟩
  · exact ⟨2 * 5, 11 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 17)⟩
  · exact ⟨3 * 5, 3 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 61)⟩
  · exact ⟨2 * 7, 5 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 37)⟩
  · exact ⟨2 * 3, 2 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 97)⟩
  · exact ⟨2 * 7, 11 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 17)⟩
  · exact ⟨1, 3 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 67)⟩
  · exact ⟨1, 2 * 101, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 101)⟩
  · exact ⟨1, 7 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 29)⟩
  · exact ⟨2 * 11, 3 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 61)⟩
  · exact ⟨1, 5 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 41)⟩
  · exact ⟨1, 2 * 103, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 103)⟩
  · exact ⟨2 * 3, 2 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 101)⟩
  · exact ⟨2 * 3, 7 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 29)⟩
  · exact ⟨1, 11 * 19, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 19)⟩
  · exact ⟨2 * 3, 5 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 41)⟩
  · exact ⟨2 * 3, 2 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 103)⟩
  · exact ⟨2 * 5, 7 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 29)⟩
  · exact ⟨1, 3 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 71)⟩
  · exact ⟨1, 2 * 107, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 107)⟩
  · exact ⟨1, 5 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 43)⟩
  · exact ⟨2 * 7, 7 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 29)⟩
  · exact ⟨1, 7 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 31)⟩
  · exact ⟨1, 2 * 109, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 109)⟩
  · exact ⟨1, 3 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 73)⟩
  · exact ⟨2 * 3, 5 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 43)⟩
  · exact ⟨1, 13 * 17, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 17)⟩
  · exact ⟨2 * 3, 7 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 31)⟩
  · exact ⟨2 * 3, 2 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 109)⟩
  · exact ⟨2 * 3, 3 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 73)⟩
  · exact ⟨3 * 7, 5 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 41)⟩
  · exact ⟨1, 2 * 113, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 113)⟩
  · exact ⟨2 * 5, 2 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 109)⟩
  · exact ⟨2 * 5, 3 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 73)⟩
  · exact ⟨3 * 5, 5 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 43)⟩
  · exact ⟨2 * 5, 13 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 17)⟩
  · exact ⟨2 * 3, 2 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 113)⟩
  · exact ⟨2 * 7, 3 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 73)⟩
  · exact ⟨3 * 5, 3 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 73)⟩
  · exact ⟨2 * 7, 13 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 17)⟩
  · exact ⟨1, 5 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨2 * 11, 5 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 43)⟩
  · exact ⟨1, 3 * 79, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨3 * 7, 2 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 109)⟩
  · exact ⟨2 * 7, 2 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 113)⟩
  · exact ⟨2 * 3, 5 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨3 * 7, 13 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 17)⟩
  · exact ⟨2 * 3, 3 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨2 * 13, 2 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 109)⟩
  · exact ⟨2 * 5, 5 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨3 * 11, 3 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 71)⟩
  · exact ⟨2 * 5, 3 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨1, 13 * 19, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 19)⟩
  · exact ⟨2 * 7, 5 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨1, 3 * 83, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 83)⟩
  · exact ⟨2 * 7, 3 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨3 * 5, 3 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨2 * 3, 13 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 19)⟩
  · exact ⟨1, 11 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 23)⟩
  · exact ⟨1, 2 * 127, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 127)⟩
  · exact ⟨3 * 7, 5 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨2 * 5, 13 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 19)⟩
  · exact ⟨3 * 7, 3 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 79)⟩
  · exact ⟨2 * 3, 11 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 23)⟩
  · exact ⟨1, 7 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨2 * 7, 13 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 19)⟩
  · exact ⟨3 * 5, 13 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 19)⟩
  · exact ⟨1, 2 * 131, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 131)⟩
  · exact ⟨2 * 5, 2 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 127)⟩
  · exact ⟨2 * 3, 7 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨1, 5 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨2 * 7, 11 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 23)⟩
  · exact ⟨1, 3 * 89, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 89)⟩
  · exact ⟨2 * 5, 7 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨3 * 7, 3 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 83)⟩
  · exact ⟨2 * 3, 5 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨2 * 5, 2 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 131)⟩
  · exact ⟨2 * 3, 3 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 89)⟩
  · exact ⟨3 * 5, 7 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨1, 2 * 137, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 137)⟩
  · exact ⟨2 * 7, 2 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 131)⟩
  · exact ⟨2 * 5, 3 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 89)⟩
  · exact ⟨3 * 19, 13 * 17, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 19), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 17)⟩
  · exact ⟨1, 2 * 139, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 139)⟩
  · exact ⟨2 * 3, 2 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 137)⟩
  · exact ⟨2 * 7, 3 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 89)⟩
  · exact ⟨3 * 5, 3 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 89)⟩
  · exact ⟨3 * 7, 2 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 131)⟩
  · exact ⟨2 * 3, 2 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 139)⟩
  · exact ⟨2 * 13, 7 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨3 * 7, 5 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨2 * 11, 5 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨1, 7 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 41)⟩
  · exact ⟨3 * 5, 2 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 137)⟩
  · exact ⟨5 * 11, 5 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 47)⟩
  · exact ⟨2 * 13, 5 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨1, 3 * 97, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 97)⟩
  · exact ⟨2 * 3, 7 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 41)⟩
  · exact ⟨5 * 7, 7 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 37)⟩
  · exact ⟨3 * 7, 2 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 137)⟩
  · exact ⟨1, 5 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 59)⟩
  · exact ⟨2 * 3, 3 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 97)⟩
  · exact ⟨3 * 11, 5 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 53)⟩
  · exact ⟨1, 2 * 149, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 149)⟩
  · exact ⟨1, 13 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 23)⟩
  · exact ⟨2 * 3, 5 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 59)⟩
  · exact ⟨1, 7 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 43)⟩
  · exact ⟨1, 2 * 151, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 151)⟩
  · exact ⟨1, 3 * 101, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 101)⟩
  · exact ⟨2 * 3, 13 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 23)⟩
  · exact ⟨1, 5 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 61)⟩
  · exact ⟨2 * 3, 7 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 43)⟩
  · exact ⟨2 * 3, 2 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 151)⟩
  · exact ⟨2 * 3, 3 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 101)⟩
  · exact ⟨1, 3 * 103, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 103)⟩
  · exact ⟨2 * 3, 5 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 61)⟩
  · exact ⟨2 * 5, 2 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 151)⟩
  · exact ⟨2 * 5, 3 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 101)⟩
  · exact ⟨3 * 5, 13 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 23)⟩
  · exact ⟨1, 2 * 157, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 157)⟩
  · exact ⟨2 * 7, 2 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 151)⟩
  · exact ⟨2 * 7, 3 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 101)⟩
  · exact ⟨3 * 5, 3 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 101)⟩
  · exact ⟨2 * 5, 3 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 103)⟩
  · exact ⟨1, 11 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 29)⟩
  · exact ⟨2 * 11, 13 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 23)⟩
  · exact ⟨1, 3 * 107, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 107)⟩
  · exact ⟨2 * 7, 3 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 103)⟩
  · exact ⟨1, 17 * 19, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 19)⟩
  · exact ⟨2 * 3, 11 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 29)⟩
  · exact ⟨3 * 7, 5 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 61)⟩
  · exact ⟨1, 2 * 163, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 163)⟩
  · exact ⟨1, 3 * 109, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 109)⟩
  · exact ⟨2 * 3, 17 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 19)⟩
  · exact ⟨1, 7 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 47)⟩
  · exact ⟨2 * 5, 3 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 107)⟩
  · exact ⟨2 * 3, 2 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 163)⟩
  · exact ⟨2 * 3, 3 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 109)⟩
  · exact ⟨3 * 5, 11 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 29)⟩
  · exact ⟨1, 2 * 167, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 167)⟩
  · exact ⟨1, 5 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 67)⟩
  · exact ⟨2 * 5, 3 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 109)⟩
  · exact ⟨3 * 5, 17 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 19)⟩
  · exact ⟨2 * 5, 7 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 47)⟩
  · exact ⟨1, 3 * 113, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 113)⟩
  · exact ⟨2 * 3, 5 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 67)⟩
  · exact ⟨1, 11 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 31)⟩
  · exact ⟨2 * 7, 7 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 47)⟩
  · exact ⟨2 * 5, 2 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 167)⟩
  · exact ⟨2 * 3, 3 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 113)⟩
  · exact ⟨3 * 17, 5 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 59)⟩
  · exact ⟨1, 2 * 173, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 173)⟩
  · exact ⟨2 * 7, 2 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 167)⟩
  · exact ⟨2 * 5, 3 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 113)⟩
  · exact ⟨3 * 5, 5 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 67)⟩
  · exact ⟨2 * 5, 11 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 31)⟩
  · exact ⟨2 * 3, 2 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 173)⟩
  · exact ⟨2 * 7, 3 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 113)⟩
  · exact ⟨3 * 5, 3 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 113)⟩
  · exact ⟨2 * 7, 11 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 31)⟩
  · exact ⟨1, 5 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨2 * 11, 5 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 67)⟩
  · exact ⟨5 * 7, 17 * 19, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 19)⟩
  · exact ⟨1, 2 * 179, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 179)⟩
  · exact ⟨2 * 7, 2 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 173)⟩
  · exact ⟨2 * 3, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨3 * 7, 11 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 31)⟩
  · exact ⟨1, 2 * 181, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 181)⟩
  · exact ⟨2 * 3, 2 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 179)⟩
  · exact ⟨2 * 5, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨1, 5 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 73)⟩
  · exact ⟨3 * 7, 2 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 173)⟩
  · exact ⟨2 * 3, 2 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 181)⟩
  · exact ⟨2 * 7, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨3 * 5, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨2 * 3, 5 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 73)⟩
  · exact ⟨1, 7 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨3 * 5, 2 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 179)⟩
  · exact ⟨3 * 11, 11 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 31)⟩
  · exact ⟨2 * 5, 5 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 73)⟩
  · exact ⟨2 * 7, 2 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 181)⟩
  · exact ⟨2 * 3, 7 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨1, 13 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 29)⟩
  · exact ⟨2 * 7, 5 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 73)⟩
  · exact ⟨3 * 5, 5 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 73)⟩
  · exact ⟨2 * 5, 7 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨1, 3 * 127, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 127)⟩
  · exact ⟨1, 2 * 191, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 191)⟩
  · exact ⟨2 * 11, 2 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 181)⟩
  · exact ⟨2 * 7, 7 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨3 * 5, 7 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨1, 2 * 193, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 193)⟩
  · exact ⟨2 * 3, 2 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 191)⟩
  · exact ⟨2 * 17, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨5 * 7, 5 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 71)⟩
  · exact ⟨2 * 5, 3 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 127)⟩
  · exact ⟨1, 17 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 23)⟩
  · exact ⟨2 * 11, 7 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 53)⟩
  · exact ⟨1, 3 * 131, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 131)⟩
  · exact ⟨1, 2 * 197, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 197)⟩
  · exact ⟨1, 5 * 79, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 79)⟩
  · exact ⟨2 * 3, 17 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 23)⟩
  · exact ⟨3 * 7, 13 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 29)⟩
  · exact ⟨1, 2 * 199, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 199)⟩
  · exact ⟨2 * 3, 2 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 197)⟩
  · exact ⟨2 * 3, 5 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 79)⟩
  · exact ⟨3 * 7, 3 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 127)⟩
  · exact ⟨2 * 5, 3 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 131)⟩
  · exact ⟨1, 13 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 31)⟩
  · exact ⟨2 * 5, 5 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 79)⟩
  · exact ⟨3 * 5, 17 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 23)⟩
  · exact ⟨2 * 7, 3 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 131)⟩
  · exact ⟨1, 11 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 37)⟩
  · exact ⟨2 * 3, 13 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 31)⟩
  · exact ⟨3 * 5, 5 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 79)⟩
  · exact ⟨2 * 17, 13 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 29)⟩
  · exact ⟨1, 3 * 137, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 137)⟩
  · exact ⟨2 * 3, 11 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 37)⟩
  · exact ⟨1, 7 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 59)⟩
  · exact ⟨3 * 7, 2 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 197)⟩
  · exact ⟨1, 5 * 83, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 83)⟩
  · exact ⟨2 * 3, 3 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 137)⟩
  · exact ⟨1, 3 * 139, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 139)⟩
  · exact ⟨2 * 3, 7 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 59)⟩
  · exact ⟨2 * 11, 2 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 199)⟩
  · exact ⟨2 * 3, 5 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 83)⟩
  · exact ⟨3 * 5, 11 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 37)⟩
  · exact ⟨1, 2 * 211, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 211)⟩
  · exact ⟨3 * 7, 13 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 31)⟩
  · exact ⟨2 * 5, 5 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 83)⟩
  · exact ⟨3 * 5, 3 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 137)⟩
  · exact ⟨2 * 5, 3 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 139)⟩
  · exact ⟨1, 7 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨2 * 7, 5 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 83)⟩
  · exact ⟨3 * 5, 5 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 83)⟩
  · exact ⟨2 * 7, 3 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 139)⟩
  · exact ⟨2 * 5, 2 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 211)⟩
  · exact ⟨2 * 3, 7 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨3 * 7, 7 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 59)⟩
  · exact ⟨2 * 11, 7 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 59)⟩
  · exact ⟨2 * 7, 2 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 211)⟩
  · exact ⟨2 * 5, 7 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨1, 19 * 23, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 23)⟩
  · exact ⟨2 * 11, 3 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 139)⟩
  · exact ⟨3 * 11, 11 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 37)⟩
  · exact ⟨2 * 7, 7 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨3 * 5, 7 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨2 * 3, 19 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 23)⟩
  · exact ⟨2 * 11, 2 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 211)⟩
  · exact ⟨2 * 17, 3 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 137)⟩
  · exact ⟨1, 5 * 89, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 89)⟩
  · exact ⟨1, 2 * 223, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 223)⟩
  · exact ⟨1, 3 * 149, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 149)⟩
  · exact ⟨2 * 11, 7 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 61)⟩
  · exact ⟨3 * 11, 3 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 139)⟩
  · exact ⟨2 * 3, 5 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 89)⟩
  · exact ⟨1, 11 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 41)⟩
  · exact ⟨2 * 3, 3 * 149, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 149)⟩
  · exact ⟨1, 3 * 151, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 151)⟩
  · exact ⟨1, 2 * 227, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 227)⟩
  · exact ⟨2 * 5, 2 * 223, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 223)⟩
  · exact ⟨2 * 3, 11 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 41)⟩
  · exact ⟨3 * 7, 19 * 23, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 23)⟩
  · exact ⟨1, 2 * 229, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 229)⟩
  · exact ⟨2 * 3, 2 * 227, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 227)⟩
  · exact ⟨2 * 5, 11 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 41)⟩
  · exact ⟨3 * 5, 3 * 149, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 149)⟩
  · exact ⟨2 * 5, 3 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 151)⟩
  · exact ⟨2 * 3, 2 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 229)⟩
  · exact ⟨2 * 7, 11 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 41)⟩
  · exact ⟨3 * 5, 11 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 41)⟩
  · exact ⟨1, 2 * 233, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 233)⟩
  · exact ⟨2 * 5, 2 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 229)⟩
  · exact ⟨3 * 5, 2 * 227, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 227)⟩
  · exact ⟨1, 7 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 67)⟩
  · exact ⟨2 * 13, 5 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 89)⟩
  · exact ⟨1, 3 * 157, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨3 * 5, 2 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 229)⟩
  · exact ⟨1, 11 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 43)⟩
  · exact ⟨2 * 3, 7 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 67)⟩
  · exact ⟨2 * 5, 2 * 233, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 233)⟩
  · exact ⟨2 * 3, 3 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨3 * 11, 5 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 89)⟩
  · exact ⟨1, 2 * 239, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 239)⟩
  · exact ⟨2 * 7, 2 * 233, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 233)⟩
  · exact ⟨2 * 5, 3 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨1, 13 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 37)⟩
  · exact ⟨1, 2 * 241, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 241)⟩
  · exact ⟨2 * 3, 2 * 239, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 239)⟩
  · exact ⟨2 * 7, 3 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨1, 5 * 97, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 97)⟩
  · exact ⟨2 * 3, 13 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 37)⟩
  · exact ⟨2 * 3, 2 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 241)⟩
  · exact ⟨5 * 7, 2 * 227, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 227)⟩
  · exact ⟨1, 3 * 163, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 163)⟩
  · exact ⟨2 * 3, 5 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 97)⟩
  · exact ⟨2 * 5, 2 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 241)⟩
  · exact ⟨3 * 5, 2 * 239, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 239)⟩
  · exact ⟨1, 17 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 29)⟩
  · exact ⟨2 * 3, 3 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 163)⟩
  · exact ⟨2 * 7, 2 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 241)⟩
  · exact ⟨3 * 5, 2 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 241)⟩
  · exact ⟨1, 7 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 71)⟩
  · exact ⟨2 * 3, 17 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 29)⟩
  · exact ⟨3 * 5, 5 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 97)⟩
  · exact ⟨5 * 7, 2 * 233, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 233)⟩
  · exact ⟨1, 3 * 167, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 167)⟩
  · exact ⟨1, 2 * 251, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 251)⟩
  · exact ⟨3 * 5, 3 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 163)⟩
  · exact ⟨2 * 17, 3 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨1, 5 * 101, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 101)⟩
  · exact ⟨2 * 3, 3 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 167)⟩
  · exact ⟨2 * 3, 2 * 251, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 251)⟩
  · exact ⟨2 * 19, 3 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 19), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 157)⟩
  · exact ⟨3 * 7, 3 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 163)⟩
  · exact ⟨2 * 3, 5 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 101)⟩
  · exact ⟨1, 7 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 73)⟩
  · exact ⟨5 * 7, 2 * 239, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 239)⟩
  · exact ⟨3 * 7, 17 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 29)⟩
  · exact ⟨1, 2 * 257, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 257)⟩
  · exact ⟨1, 5 * 103, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 103)⟩
  · exact ⟨2 * 3, 7 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 73)⟩
  · exact ⟨1, 11 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 47)⟩
  · exact ⟨2 * 7, 5 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 101)⟩
  · exact ⟨1, 3 * 173, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 173)⟩
  · exact ⟨2 * 3, 5 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 103)⟩
  · exact ⟨3 * 7, 3 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 167)⟩
  · exact ⟨2 * 3, 11 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 47)⟩
  · exact ⟨2 * 5, 2 * 257, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 257)⟩
  · exact ⟨2 * 3, 3 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 173)⟩
  · exact ⟨3 * 5, 7 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 73)⟩
  · exact ⟨1, 2 * 263, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 263)⟩
  · exact ⟨1, 17 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 31)⟩
  · exact ⟨2 * 5, 3 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 173)⟩
  · exact ⟨3 * 5, 5 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 103)⟩
  · exact ⟨2 * 7, 11 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 47)⟩
  · exact ⟨2 * 3, 2 * 263, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 263)⟩
  · exact ⟨2 * 3, 17 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 31)⟩
  · exact ⟨1, 13 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 41)⟩
  · exact ⟨3 * 7, 2 * 257, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 257)⟩
  · exact ⟨1, 5 * 107, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 107)⟩
  · exact ⟨2 * 5, 17 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 31)⟩
  · exact ⟨1, 3 * 179, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 179)⟩
  · exact ⟨1, 2 * 269, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 269)⟩
  · exact ⟨2 * 7, 2 * 263, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 263)⟩
  · exact ⟨2 * 3, 5 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 107)⟩
  · exact ⟨3 * 5, 17 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 31)⟩
  · exact ⟨1, 2 * 271, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 271)⟩
  · exact ⟨1, 3 * 181, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 181)⟩
  · exact ⟨2 * 5, 5 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 107)⟩
  · exact ⟨1, 5 * 109, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 109)⟩
  · exact ⟨2 * 5, 3 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 179)⟩
  · exact ⟨2 * 3, 2 * 271, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 271)⟩
  · exact ⟨2 * 3, 3 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 181)⟩
  · exact ⟨3 * 5, 5 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 107)⟩
  · exact ⟨2 * 3, 5 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 109)⟩
  · exact ⟨1, 19 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 29)⟩
  · exact ⟨2 * 5, 3 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 181)⟩
  · exact ⟨1, 7 * 79, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 79)⟩
  · exact ⟨1, 2 * 277, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 277)⟩
  · exact ⟨2 * 7, 2 * 271, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 271)⟩
  · exact ⟨2 * 3, 19 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 29)⟩
  · exact ⟨3 * 5, 3 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 181)⟩
  · exact ⟨2 * 3, 7 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 79)⟩
  · exact ⟨1, 13 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 43)⟩
  · exact ⟨2 * 5, 19 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 29)⟩
  · exact ⟨5 * 7, 17 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 31)⟩
  · exact ⟨1, 2 * 281, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 281)⟩
  · exact ⟨2 * 5, 2 * 277, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 277)⟩
  · exact ⟨2 * 3, 13 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 43)⟩
  · exact ⟨1, 5 * 113, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 113)⟩
  · exact ⟨1, 2 * 283, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 283)⟩
  · exact ⟨2 * 3, 2 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 281)⟩
  · exact ⟨2 * 5, 13 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 43)⟩
  · exact ⟨3 * 11, 3 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 179)⟩
  · exact ⟨2 * 3, 5 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 113)⟩
  · exact ⟨2 * 3, 2 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 283)⟩
  · exact ⟨2 * 7, 13 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 43)⟩
  · exact ⟨1, 3 * 191, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 191)⟩
  · exact ⟨2 * 5, 5 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 113)⟩
  · exact ⟨2 * 5, 2 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 283)⟩
  · exact ⟨3 * 5, 2 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 281)⟩
  · exact ⟨3 * 11, 5 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 109)⟩
  · exact ⟨2 * 3, 3 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 191)⟩
  · exact ⟨1, 3 * 193, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 193)⟩
  · exact ⟨3 * 5, 2 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 283)⟩
  · exact ⟨1, 7 * 83, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 83)⟩
  · exact ⟨2 * 5, 3 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 191)⟩
  · exact ⟨1, 11 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 53)⟩
  · exact ⟨2 * 3, 3 * 193, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 193)⟩
  · exact ⟨3 * 7, 5 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 113)⟩
  · exact ⟨1, 2 * 293, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 293)⟩
  · exact ⟨3 * 5, 3 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 191)⟩
  · exact ⟨2 * 3, 11 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 53)⟩
  · exact ⟨1, 19 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨2 * 5, 7 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 83)⟩
  · exact ⟨1, 3 * 197, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨2 * 5, 11 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 53)⟩
  · exact ⟨3 * 5, 3 * 193, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 193)⟩
  · exact ⟨2 * 3, 19 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨2 * 5, 2 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 293)⟩
  · exact ⟨2 * 3, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨1, 3 * 199, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨2 * 5, 19 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨2 * 7, 2 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 293)⟩
  · exact ⟨2 * 5, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨3 * 7, 7 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 83)⟩
  · exact ⟨2 * 3, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨3 * 5, 19 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨2 * 7, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨3 * 5, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨2 * 5, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨2 * 11, 2 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 293)⟩
  · exact ⟨2 * 13, 11 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 53)⟩
  · exact ⟨3 * 7, 19 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨2 * 7, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨1, 13 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨2 * 11, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨3 * 11, 7 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 83)⟩
  · exact ⟨1, 2 * 307, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 307)⟩
  · exact ⟨3 * 11, 11 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 53)⟩
  · exact ⟨2 * 3, 13 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨3 * 7, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨2 * 11, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨2 * 3, 2 * 307, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 307)⟩
  · exact ⟨2 * 5, 13 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨3 * 11, 19 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 31)⟩
  · exact ⟨1, 2 * 311, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 311)⟩
  · exact ⟨1, 7 * 89, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨2 * 7, 13 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨3 * 5, 13 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨1, 2 * 313, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 313)⟩
  · exact ⟨2 * 3, 2 * 311, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 311)⟩
  · exact ⟨2 * 3, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨1, 17 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 37)⟩
  · exact ⟨2 * 17, 3 * 199, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 199)⟩
  · exact ⟨2 * 3, 2 * 313, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 313)⟩
  · exact ⟨2 * 5, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨1, 3 * 211, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨1, 2 * 317, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨1, 5 * 127, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨2 * 7, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨3 * 5, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨2 * 3, 3 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨2 * 3, 2 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨2 * 3, 5 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨3 * 17, 3 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 197)⟩
  · exact ⟨2 * 5, 3 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨2 * 5, 2 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨2 * 5, 5 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨5 * 7, 13 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 47)⟩
  · exact ⟨2 * 7, 3 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨2 * 7, 2 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨2 * 7, 5 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨1, 11 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 59)⟩
  · exact ⟨2 * 11, 17 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 37)⟩
  · exact ⟨2 * 13, 2 * 313, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 313)⟩
  · exact ⟨3 * 13, 2 * 307, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 307)⟩
  · exact ⟨3 * 7, 3 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨2 * 3, 11 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 59)⟩
  · exact ⟨1, 5 * 131, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 131)⟩
  · exact ⟨2 * 11, 5 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨5 * 7, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨2 * 5, 11 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 59)⟩
  · exact ⟨2 * 13, 2 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨2 * 3, 5 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 131)⟩
  · exact ⟨3 * 11, 17 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 37)⟩
  · exact ⟨1, 2 * 331, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 331)⟩
  · exact ⟨3 * 5, 11 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 59)⟩
  · exact ⟨2 * 5, 5 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 131)⟩
  · exact ⟨3 * 11, 3 * 211, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 211)⟩
  · exact ⟨3 * 11, 2 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 317)⟩
  · exact ⟨1, 23 * 29, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 29)⟩
  · exact ⟨2 * 7, 5 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 131)⟩
  · exact ⟨1, 3 * 223, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 223)⟩
  · exact ⟨2 * 11, 11 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 59)⟩
  · exact ⟨1, 11 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 61)⟩
  · exact ⟨2 * 3, 23 * 29, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 29)⟩
  · exact ⟨3 * 13, 5 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 127)⟩
  · exact ⟨1, 2 * 337, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 337)⟩
  · exact ⟨2 * 7, 2 * 331, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 331)⟩
  · exact ⟨2 * 3, 11 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 61)⟩
  · exact ⟨5 * 11, 7 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 89)⟩
  · exact ⟨2 * 5, 3 * 223, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 223)⟩
  · exact ⟨1, 7 * 97, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 97)⟩
  · exact ⟨2 * 5, 11 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 61)⟩
  · exact ⟨1, 3 * 227, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 227)⟩
  · exact ⟨2 * 7, 3 * 223, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 223)⟩
  · exact ⟨2 * 5, 2 * 337, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 337)⟩
  · exact ⟨2 * 3, 7 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 97)⟩
  · exact ⟨1, 5 * 137, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 137)⟩
  · exact ⟨2 * 3, 3 * 227, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 227)⟩
  · exact ⟨1, 3 * 229, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 229)⟩
  · exact ⟨2 * 5, 7 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 97)⟩
  · exact ⟨1, 13 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 53)⟩
  · exact ⟨2 * 3, 5 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 137)⟩
  · exact ⟨3 * 7, 11 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 61)⟩
  · exact ⟨2 * 3, 3 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 229)⟩
  · exact ⟨3 * 5, 7 * 97, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 97)⟩
  · exact ⟨1, 2 * 347, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 347)⟩
  · exact ⟨1, 5 * 139, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 139)⟩
  · exact ⟨2 * 5, 3 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 229)⟩
  · exact ⟨1, 17 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 41)⟩
  · exact ⟨1, 2 * 349, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 349)⟩
  · exact ⟨1, 3 * 233, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 233)⟩
  · exact ⟨2 * 3, 5 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 139)⟩
  · exact ⟨3 * 5, 3 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 229)⟩
  · exact ⟨2 * 3, 17 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 41)⟩
  · exact ⟨1, 19 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 37)⟩
  · exact ⟨2 * 3, 3 * 233, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 233)⟩
  · exact ⟨3 * 7, 5 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 137)⟩
  · exact ⟨1, 2 * 353, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 353)⟩
  · exact ⟨1, 7 * 101, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 101)⟩
  · exact ⟨2 * 3, 19 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 37)⟩
  · exact ⟨3 * 5, 5 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 139)⟩
  · exact ⟨2 * 7, 17 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 41)⟩
  · exact ⟨2 * 3, 2 * 353, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 353)⟩
  · exact ⟨2 * 3, 7 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 101)⟩
  · exact ⟨1, 23 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 31)⟩
  · exact ⟨3 * 7, 2 * 347, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 347)⟩
  · exact ⟨2 * 5, 2 * 353, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 353)⟩
  · exact ⟨2 * 5, 7 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 101)⟩
  · exact ⟨1, 3 * 239, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 239)⟩
  · exact ⟨1, 2 * 359, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 359)⟩
  · exact ⟨2 * 7, 2 * 353, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 353)⟩
  · exact ⟨2 * 7, 7 * 101, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 101)⟩
  · exact ⟨1, 7 * 103, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 103)⟩
  · exact ⟨2 * 3, 3 * 239, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 239)⟩
  · exact ⟨1, 3 * 241, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 241)⟩
  · exact ⟨2 * 11, 19 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 37)⟩
  · exact ⟨3 * 13, 3 * 229, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 229)⟩
  · exact ⟨2 * 3, 7 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 103)⟩
  · exact ⟨2 * 5, 2 * 359, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 359)⟩
  · exact ⟨2 * 3, 3 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 241)⟩
  · exact ⟨3 * 11, 17 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 41)⟩
  · exact ⟨2 * 5, 7 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 103)⟩
  · exact ⟨1, 17 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨2 * 5, 3 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 241)⟩
  · exact ⟨3 * 7, 23 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 31)⟩
  · exact ⟨1, 2 * 367, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 367)⟩
  · exact ⟨3 * 5, 7 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 103)⟩
  · exact ⟨2 * 3, 17 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨1, 11 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 67)⟩
  · exact ⟨3 * 7, 2 * 359, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 359)⟩
  · exact ⟨2 * 3, 2 * 367, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 367)⟩
  · exact ⟨2 * 5, 17 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨3 * 7, 7 * 103, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 103)⟩
  · exact ⟨2 * 3, 11 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 67)⟩
  · exact ⟨2 * 5, 2 * 367, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 367)⟩
  · exact ⟨2 * 7, 17 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨1, 5 * 149, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 149)⟩
  · exact ⟨1, 2 * 373, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 373)⟩
  · exact ⟨2 * 7, 2 * 367, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 367)⟩
  · exact ⟨3 * 5, 2 * 367, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 367)⟩
  · exact ⟨1, 7 * 107, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 107)⟩
  · exact ⟨2 * 3, 5 * 149, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 149)⟩
  · exact ⟨2 * 3, 2 * 373, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 373)⟩
  · exact ⟨2 * 11, 17 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨1, 3 * 251, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 251)⟩
  · exact ⟨2 * 3, 7 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 107)⟩
  · exact ⟨1, 5 * 151, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 151)⟩
  · exact ⟨2 * 13, 17 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 43)⟩
  · exact ⟨3 * 7, 11 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 67)⟩
  · exact ⟨1, 2 * 379, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 379)⟩
  · exact ⟨2 * 7, 2 * 373, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 373)⟩
  · exact ⟨2 * 3, 5 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 151)⟩
  · exact ⟨3 * 13, 3 * 241, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 241)⟩
  · exact ⟨2 * 5, 3 * 251, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 251)⟩
  · exact ⟨1, 7 * 109, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 109)⟩
  · exact ⟨2 * 5, 5 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 151)⟩
  · exact ⟨3 * 7, 5 * 149, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 149)⟩
  · exact ⟨1, 2 * 383, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 383)⟩
  · exact ⟨1, 13 * 59, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 59)⟩
  · exact ⟨2 * 3, 7 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 109)⟩
  · exact ⟨3 * 5, 5 * 151, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 151)⟩
  · exact ⟨2 * 11, 7 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 107)⟩
  · exact ⟨1, 3 * 257, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 257)⟩
  · exact ⟨2 * 3, 13 * 59, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 59)⟩
  · exact ⟨3 * 7, 3 * 251, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 251)⟩
  · exact ⟨2 * 11, 3 * 251, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 251)⟩
  · exact ⟨2 * 5, 2 * 383, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 383)⟩
  · exact ⟨2 * 3, 3 * 257, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 257)⟩
  · exact ⟨3 * 5, 7 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 109)⟩
  · exact ⟨1, 2 * 389, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 389)⟩
  · exact ⟨1, 19 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 41)⟩
  · exact ⟨2 * 5, 3 * 257, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 257)⟩
  · exact ⟨1, 11 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 71)⟩
  · exact ⟨2 * 17, 7 * 107, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 107)⟩
  · exact ⟨2 * 3, 2 * 389, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 389)⟩
  · exact ⟨2 * 3, 19 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 41)⟩
  · exact ⟨1, 5 * 157, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 157)⟩
  · exact ⟨2 * 3, 11 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 71)⟩
  · exact ⟨2 * 5, 2 * 389, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 389)⟩
  · exact ⟨2 * 5, 19 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 41)⟩
  · exact ⟨1, 3 * 263, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 263)⟩
  · exact ⟨2 * 3, 5 * 157, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 157)⟩
  · exact ⟨1, 7 * 113, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 113)⟩
  · exact ⟨2 * 7, 19 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 41)⟩
  · exact ⟨1, 13 * 61, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 61)⟩
  · exact ⟨1, 2 * 397, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 397)⟩
  · exact ⟨3 * 5, 11 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 71)⟩
  · exact ⟨2 * 3, 7 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 113)⟩
  · exact ⟨5 * 7, 7 * 109, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 109)⟩
  · exact ⟨2 * 3, 13 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 61)⟩
  · exact ⟨1, 17 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 47)⟩
  · exact ⟨2 * 5, 7 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 113)⟩
  · exact ⟨3 * 7, 11 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 71)⟩
  · exact ⟨1, 2 * 401, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 401)⟩
  · exact ⟨1, 11 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 73)⟩
  · exact ⟨2 * 3, 17 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 47)⟩
  · exact ⟨3 * 5, 7 * 113, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 113)⟩
  · exact ⟨2 * 7, 13 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 61)⟩
  · exact ⟨1, 3 * 269, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨2 * 3, 11 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 73)⟩
  · exact ⟨3 * 7, 3 * 263, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 263)⟩
  · exact ⟨2 * 11, 3 * 263, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 263)⟩
  · exact ⟨2 * 5, 2 * 401, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 401)⟩
  · exact ⟨2 * 3, 3 * 269, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨1, 3 * 271, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 271)⟩
  · exact ⟨3 * 7, 2 * 397, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 397)⟩
  · exact ⟨1, 5 * 163, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨2 * 5, 3 * 269, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨1, 19 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 43)⟩
  · exact ⟨1, 2 * 409, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨3 * 7, 17 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 47)⟩
  · exact ⟨2 * 3, 5 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨3 * 5, 3 * 269, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨2 * 3, 19 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 43)⟩
  · exact ⟨2 * 3, 2 * 409, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨2 * 5, 5 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨3 * 11, 13 * 61, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 61)⟩
  · exact ⟨2 * 5, 19 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 43)⟩
  · exact ⟨2 * 5, 2 * 409, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨2 * 7, 5 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨3 * 5, 5 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨2 * 7, 19 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 43)⟩
  · exact ⟨1, 3 * 277, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 277)⟩
  · exact ⟨3 * 5, 2 * 409, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨3 * 7, 3 * 271, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 271)⟩
  · exact ⟨2 * 11, 3 * 271, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 271)⟩
  · exact ⟨1, 5 * 167, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 167)⟩
  · exact ⟨2 * 3, 3 * 277, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 277)⟩
  · exact ⟨3 * 7, 19 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 43)⟩
  · exact ⟨1, 2 * 419, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 419)⟩
  · exact ⟨2 * 11, 2 * 409, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨2 * 3, 5 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 167)⟩
  · exact ⟨5 * 7, 3 * 269, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨1, 2 * 421, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 421)⟩
  · exact ⟨1, 3 * 281, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨2 * 5, 5 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 167)⟩
  · exact ⟨3 * 5, 3 * 277, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 277)⟩
  · exact ⟨2 * 17, 3 * 271, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 271)⟩
  · exact ⟨2 * 3, 2 * 421, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 421)⟩
  · exact ⟨2 * 3, 3 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨1, 3 * 283, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 283)⟩
  · exact ⟨3 * 11, 2 * 409, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 409)⟩
  · exact ⟨1, 23 * 37, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 37)⟩
  · exact ⟨2 * 5, 3 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨3 * 13, 5 * 163, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 163)⟩
  · exact ⟨2 * 3, 3 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 283)⟩
  · exact ⟨2 * 7, 2 * 421, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 421)⟩
  · exact ⟨2 * 3, 23 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 37)⟩
  · exact ⟨3 * 5, 3 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨2 * 5, 3 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 283)⟩
  · exact ⟨2 * 11, 2 * 419, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 419)⟩
  · exact ⟨2 * 5, 23 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 37)⟩
  · exact ⟨5 * 11, 3 * 269, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 269)⟩
  · exact ⟨1, 2 * 431, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 431)⟩
  · exact ⟨3 * 5, 3 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 283)⟩
  · exact ⟨2 * 7, 23 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 37)⟩
  · exact ⟨1, 5 * 173, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 173)⟩
  · exact ⟨1, 2 * 433, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 433)⟩
  · exact ⟨2 * 3, 2 * 431, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 431)⟩
  · exact ⟨2 * 13, 3 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨1, 11 * 79, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 79)⟩
  · exact ⟨2 * 3, 5 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 173)⟩
  · exact ⟨1, 13 * 67, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 67)⟩
  · exact ⟨2 * 11, 23 * 37, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 37)⟩
  · exact ⟨3 * 13, 5 * 167, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 167)⟩
  · exact ⟨2 * 3, 11 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 79)⟩
  · exact ⟨2 * 5, 2 * 433, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 433)⟩
  · exact ⟨2 * 3, 13 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 67)⟩
  · exact ⟨5 * 7, 3 * 281, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 281)⟩
  · exact ⟨1, 2 * 439, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 439)⟩
  · exact ⟨1, 3 * 293, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 293)⟩
  · exact ⟨2 * 5, 13 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 67)⟩
  · exact ⟨3 * 11, 3 * 283, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 283)⟩
  · exact ⟨2 * 7, 11 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 79)⟩
  · exact ⟨2 * 3, 2 * 439, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 439)⟩
  · exact ⟨2 * 3, 3 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 293)⟩
  · exact ⟨3 * 5, 13 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 67)⟩
  · exact ⟨1, 2 * 443, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 443)⟩
  · exact ⟨2 * 5, 2 * 439, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 439)⟩
  · exact ⟨2 * 5, 3 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 293)⟩
  · exact ⟨1, 7 * 127, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 127)⟩
  · exact ⟨2 * 11, 11 * 79, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 79)⟩
  · exact ⟨2 * 3, 2 * 443, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 443)⟩
  · exact ⟨2 * 7, 3 * 293, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 293)⟩
  · exact ⟨1, 19 * 47, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 47)⟩
  · exact ⟨2 * 3, 7 * 127, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 127)⟩
  · exact ⟨1, 5 * 179, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 179)⟩
  · exact ⟨2 * 13, 13 * 67, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 67)⟩
  · exact ⟨3 * 11, 5 * 173, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 173)⟩
  · exact ⟨1, 2 * 449, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 449)⟩
  · exact ⟨1, 29 * 31, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨2 * 3, 5 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 179)⟩
  · exact ⟨1, 17 * 53, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 53)⟩
  · exact ⟨2 * 5, 19 * 47, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 19 ≠ 47)⟩
  · exact ⟨2 * 3, 2 * 449, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 449)⟩
  · exact ⟨2 * 3, 29 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨1, 5 * 181, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 181)⟩
  · exact ⟨2 * 3, 17 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 53)⟩
  · exact ⟨2 * 5, 2 * 449, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 449)⟩
  · exact ⟨2 * 5, 29 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨3 * 5, 5 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 179)⟩
  · exact ⟨2 * 3, 5 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 181)⟩
  · exact ⟨2 * 7, 2 * 449, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 449)⟩
  · exact ⟨2 * 7, 29 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨1, 11 * 83, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 83)⟩
  · exact ⟨1, 2 * 457, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 457)⟩
  · exact ⟨3 * 5, 17 * 53, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 17 ≠ 53)⟩
  · exact ⟨2 * 11, 5 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 179)⟩
  · exact ⟨1, 7 * 131, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 131)⟩
  · exact ⟨2 * 3, 11 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 83)⟩
  · exact ⟨2 * 3, 2 * 457, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 457)⟩
  · exact ⟨2 * 11, 29 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨1, 3 * 307, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 307)⟩
  · exact ⟨1, 2 * 461, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 461)⟩
  · exact ⟨1, 13 * 71, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨2 * 13, 29 * 31, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 29 ≠ 31)⟩
  · exact ⟨3 * 7, 5 * 181, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 181)⟩
  · exact ⟨1, 2 * 463, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 463)⟩
  · exact ⟨2 * 3, 2 * 461, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 461)⟩
  · exact ⟨2 * 3, 13 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨5 * 7, 5 * 179, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 179)⟩
  · exact ⟨2 * 5, 3 * 307, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 307)⟩
  · exact ⟨2 * 3, 2 * 463, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 463)⟩
  · exact ⟨2 * 5, 13 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨1, 3 * 311, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 311)⟩
  · exact ⟨1, 2 * 467, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 467)⟩
  · exact ⟨2 * 5, 2 * 463, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 463)⟩
  · exact ⟨2 * 7, 13 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨3 * 5, 13 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨2 * 3, 3 * 311, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 311)⟩
  · exact ⟨1, 3 * 313, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 313)⟩
  · exact ⟨3 * 5, 2 * 463, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 463)⟩
  · exact ⟨3 * 7, 3 * 307, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 307)⟩
  · exact ⟨2 * 5, 3 * 311, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 311)⟩
  · exact ⟨1, 23 * 41, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 41)⟩
  · exact ⟨2 * 3, 3 * 313, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 313)⟩
  · exact ⟨3 * 11, 11 * 83, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 83)⟩
  · exact ⟨2 * 7, 3 * 311, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 311)⟩
  · exact ⟨2 * 7, 2 * 467, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 467)⟩
  · exact ⟨2 * 3, 23 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 41)⟩
  · exact ⟨1, 13 * 73, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 73)⟩
  · exact ⟨2 * 17, 7 * 131, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 17), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 131)⟩
  · exact ⟨1, 3 * 317, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 317)⟩
  · exact ⟨2 * 5, 23 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 41)⟩
  · exact ⟨3 * 5, 3 * 313, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 313)⟩
  · exact ⟨2 * 3, 13 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 73)⟩
  · exact ⟨1, 5 * 191, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 191)⟩
  · exact ⟨2 * 3, 3 * 317, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 317)⟩
  · exact ⟨3 * 5, 23 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 41)⟩
  · exact ⟨1, 2 * 479, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 479)⟩
  · exact ⟨1, 7 * 137, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 137)⟩
  · exact ⟨2 * 3, 5 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 191)⟩
  · exact ⟨3 * 13, 13 * 71, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 13), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 71)⟩
  · exact ⟨2 * 7, 13 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 73)⟩
  · exact ⟨2 * 3, 2 * 479, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 479)⟩
  · exact ⟨2 * 3, 7 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 137)⟩
  · exact ⟨1, 5 * 193, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 193)⟩
  · exact ⟨3 * 11, 2 * 467, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 467)⟩
  · exact ⟨2 * 5, 2 * 479, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 479)⟩
  · exact ⟨2 * 5, 7 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 137)⟩
  · exact ⟨3 * 5, 5 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 191)⟩
  · exact ⟨2 * 3, 5 * 193, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 193)⟩
  · exact ⟨2 * 7, 2 * 479, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 479)⟩
  · exact ⟨2 * 7, 7 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 137)⟩
  · exact ⟨1, 7 * 139, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 139)⟩
  · exact ⟨1, 2 * 487, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 487)⟩
  · exact ⟨3 * 7, 5 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 191)⟩
  · exact ⟨2 * 11, 5 * 191, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 191)⟩
  · exact ⟨5 * 7, 23 * 41, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 41)⟩
  · exact ⟨2 * 3, 7 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 139)⟩
  · exact ⟨1, 11 * 89, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 89)⟩
  · exact ⟨2 * 11, 7 * 137, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 137)⟩
  · exact ⟨3 * 11, 13 * 73, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 13 ≠ 73)⟩
  · exact ⟨1, 2 * 491, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 491)⟩
  · exact ⟨2 * 5, 2 * 487, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 487)⟩
  · exact ⟨2 * 3, 11 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 89)⟩
  · exact ⟨1, 5 * 197, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 197)⟩
  · exact ⟨2 * 7, 7 * 139, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 7 ≠ 139)⟩
  · exact ⟨2 * 3, 2 * 491, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 491)⟩
  · exact ⟨2 * 5, 11 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 89)⟩
  · exact ⟨1, 23 * 43, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 43)⟩
  · exact ⟨2 * 3, 5 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 197)⟩
  · exact ⟨2 * 5, 2 * 491, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 491)⟩
  · exact ⟨2 * 7, 11 * 89, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 7), semi_mu (by norm_num) (by norm_num) (by norm_num : 11 ≠ 89)⟩
  · exact ⟨1, 3 * 331, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 331)⟩
  · exact ⟨2 * 3, 23 * 43, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 3), semi_mu (by norm_num) (by norm_num) (by norm_num : 23 ≠ 43)⟩
  · exact ⟨1, 5 * 199, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 199)⟩
  · exact ⟨3 * 5, 2 * 491, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 491)⟩
  · exact ⟨3 * 11, 5 * 193, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 11), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 193)⟩
  · exact ⟨1, 2 * 499, by norm_num, by norm_num, by norm_num, ArithmeticFunction.moebius_apply_one, semi_mu (by norm_num) (by norm_num) (by norm_num : 2 ≠ 499)⟩
  · exact ⟨3 * 5, 5 * 197, by norm_num, by norm_num, by norm_num, semi_mu (by norm_num) (by norm_num) (by norm_num : 3 ≠ 5), semi_mu (by norm_num) (by norm_num) (by norm_num : 5 ≠ 197)⟩
