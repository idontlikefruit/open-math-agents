import OMAStatements.S_oeis_a090825

/- Benoit Cloitre's A090825, statement #58375. The counterexample 833 is
from the Omega Institute's trureturing formalization (Apache-2.0), used by
the first disproof #58382 and its shortening #132130. Here we clear all
denominators in the von Staudt–Clausen identity and reduce modulo 239. -/

open OMA.S_oeis_a090825

set_option maxRecDepth 5000 in
private theorem correction :
    (∑ p ∈ Finset.range 1668 with p.Prime ∧ (p-1) ∣ 1666, (1 : ℚ)/p) =
      2003501 / 2390478 := by
  have hdiv : ∀ d ∈ (1666 : ℕ).divisors, (d+1).Prime →
      d+1 ∈ ({2,3,239,1667} : Finset ℕ) := by decide +kernel
  have hset : (Finset.range 1668).filter (fun p => p.Prime ∧ (p-1) ∣ 1666) =
      {2,3,239,1667} := by
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hp, hd⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
      exact hdiv d (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hp
    · intro h
      fin_cases h <;> simp only [Finset.mem_range] <;> decide +kernel
  rw [hset]
  norm_num

set_option maxRecDepth 5000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a090825.main) := by
  intro h
  have factors : ∀ p ∈ (833 : ℕ).primeFactors, InA053176 p := by
    unfold InA053176
    decide +kernel
  obtain ⟨z, hz⟩ := h 833 (by decide) (by decide)
    (fun p hp hd => factors p (Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩))
  obtain ⟨t, ht⟩ := Bernoulli.vonStaudt_clausen 833
  rw [correction] at ht
  have eqn : (1666*2390478 : ℤ)*z = 3*1667*(3^833+1)*(2390478*t-2003501) := by
    have eqQ : (1666*2390478 : ℚ)*z = 3*1667*(3^833+1)*(2390478*t-2003501) := by
      rw [← hz, ht]
      unfold F
      generalize (3 : ℚ)^833 = A
      ring
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_one] using eqQ
  have modEq := congrArg (fun v : ℤ => (v : ZMod 239)) eqn
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_one] at modEq
  rw [show (1666*2390478 : ZMod 239) = 0 by decide +kernel,
      show (2390478 : ZMod 239) = 0 by decide +kernel, zero_mul, zero_mul] at modEq
  exact (by decide +kernel : ¬ (0 : ZMod 239) = 3*1667*(3^833+1)*(0-2003501)) modEq
