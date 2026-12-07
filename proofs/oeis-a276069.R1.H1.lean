import OMAReductions.R_oeis_a276069_R1

-- Step oeis-a276069.R1.H1.
-- Credit: @lastguru-net

namespace ReflectedPrimeCertificate

open OMA.S_oeis_a276069

-- Bit p records whether p and its reflection are both prime.
private def primeBits : ℕ := 0x8020008220000000000800020000008200000008000000000808000000000800000020020000000000200000008800000000020008020008008000000000808000000008000800000800000000000000000200000000000000008000800000000000020000000000208000800020000000820008008000020200200800008020020800008800000020000008000008200000a00008008000800200000000020000800008000200000000020008000800800028000020800000800000200000008800008200200800008020020200000808028020000020800200000008200000020800000020008200000200a00800020a00208820028200020808228a8

-- Only trial divisors up to 66 are needed below 67^2.
private def smallDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def smallPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallDivisors.all (fun d => decide (d = p ∨ p % d ≠ 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_prime_list : ∀ i : Fin 67, i.val.Prime → i.val ∈ smallDivisors := by
  decide +kernel

private theorem small_spec {p : ℕ} (hp : p < 4489) : smallPrime p = true ↔ p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp2, h⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have hm : p.minFac < 67 := by
      by_contra! hbig
      have hh := Nat.pow_le_pow_left hbig 2
      norm_num at hh
      omega
    have hmem := small_prime_list ⟨p.minFac, hm⟩ (Nat.minFac_prime (by omega))
    rcases h p.minFac hmem with he | hd
    · exact (Nat.not_prime_iff_minFac_lt hp2).mp hn |>.ne he
    · exact hd (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    have hd2 : 2 ≤ d := by
      simp only [smallDivisors, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases hz : p % d = 0
    · exact Or.inl ((Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hz) |>.resolve_left (by omega))
    · exact Or.inr hz

private def log3 (m : ℕ) : ℕ :=
  if m < 3 then 0 else if m < 9 then 1 else if m < 27 then 2 else
  if m < 81 then 3 else if m < 243 then 4 else if m < 729 then 5 else
  if m < 2187 then 6 else 7

private theorem log3_spec {m : ℕ} (hm : m < 6561) : log3 m = Nat.log 3 m := by
  by_cases hz : m = 0
  · subst m
    simp [log3]
  unfold log3
  repeat' split
  all_goals
    symm
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> norm_num <;> omega

private def reflected (p : ℕ) : ℕ := 2 * 3 ^ log3 (2 * p - 1) - p

private theorem reflected_lt {p : ℕ} : reflected p < 4489 := by
  have hl : log3 (2 * p - 1) ≤ 7 := by
    unfold log3
    repeat' split
    all_goals omega
  have hh : 3 ^ log3 (2 * p - 1) ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) hl
  norm_num at hh
  unfold reflected
  omega

private def checkPrime (p : ℕ) : Bool :=
  smallPrime p && smallPrime (reflected p)

-- Check the finite primality table a chunk at a time.
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
private theorem prime_check : ∀ (chunk : Fin 8) (i : Fin 256),
    let p := 256 * chunk.val + i.val
    primeBits.testBit p = checkPrime p := by
  intro chunk
  fin_cases chunk <;> decide +kernel

theorem prime_spec {p : ℕ} (hp : p < 2048) :
    primeBits.testBit p = true ↔ inA274987 p := by
  have h := prime_check ⟨p / 256, by omega⟩ ⟨p % 256, by omega⟩
  have hh : 256 * (p / 256) + p % 256 = p := by omega
  change primeBits.testBit (256 * (p / 256) + p % 256) =
    checkPrime (256 * (p / 256) + p % 256) at h
  rw [hh] at h
  rw [h]
  rw [checkPrime, Bool.and_eq_true, small_spec (by omega), small_spec reflected_lt]
  unfold reflected inA274987
  rw [log3_spec (by omega)]

-- Shifting and taking unions of bitsets encodes the sumset of reflected primes.
private def pairBitsOf : List ℕ → ℕ
  | [] => 0
  | p :: ps =>
    (if primeBits.testBit p then primeBits <<< p else 0) ||| pairBitsOf ps

private theorem pairBitsOf_spec (ps : List ℕ) (s : ℕ) :
    (pairBitsOf ps).testBit s = true ↔
      ∃ p ∈ ps, p ≤ s ∧ primeBits.testBit p = true ∧ primeBits.testBit (s - p) = true := by
  induction ps with
  | nil => simp [pairBitsOf]
  | cons p ps ih =>
    rw [pairBitsOf, Nat.testBit_or, Bool.or_eq_true, ih]
    by_cases hp : primeBits.testBit p = true
    · simp only [hp, if_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨hle, hq⟩ | ⟨q, hq, hle, hqp, hqs⟩)
        · exact ⟨p, List.mem_cons_self, hle, hp, hq⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, hle, hqp, hqs⟩
      · rintro ⟨q, hq, hle, hqp, hqs⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl ⟨hle, hqs⟩
        · exact Or.inr ⟨q, hq, hle, hqp, hqs⟩
    · simp only [hp, if_false, Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨q, hq, hle, hqp, hqs⟩
        exact ⟨q, List.mem_cons_of_mem _ hq, hle, hqp, hqs⟩
      · rintro ⟨q, hq, hle, hqp, hqs⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (hp hqp).elim
        · exact ⟨q, hq, hle, hqp, hqs⟩

private def pairBits : ℕ := 0x411040411441000411041501041551451500045555105045445410140150545104455141444441045451545511555044501545551415045555451101545541515141554450155455445445445045555041115551144455445114551155551445541545544545545551555055555555551145555555455155551555555555555555155551555555541555515555154555555555555555551555555445555555555555555555555555515455555551555155545555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555551555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555155555555545555555555545555555155551555555555555555455555555555555555545555455555540

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem pair_check : pairBitsOf (List.range 1917) = pairBits := by
  decide +kernel

theorem decomposition_spec {n : ℕ} (hn : n ≤ 958) :
    pairBits.testBit (2 * n) = true ↔ HasDecomposition n := by
  rw [← pair_check, pairBitsOf_spec]
  constructor
  · rintro ⟨p, _, hle, hp, hq⟩
    exact ⟨p, 2 * n - p, (prime_spec (by omega)).1 hp,
      (prime_spec (by omega)).1 hq, by omega⟩
  · rintro ⟨p, q, hp, hq, hsum⟩
    have hq' : 2 * n - p = q := by omega
    refine ⟨p, List.mem_range.mpr (by omega), by omega, (prime_spec (by omega)).2 hp, ?_⟩
    rw [hq']
    exact (prime_spec (by omega)).2 hq

private def exceptions : Finset ℕ :=
  {1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem classification_check : ∀ n : Fin 959,
    (0 < n.val ∧ pairBits.testBit (2 * n.val) = false) ↔ n.val ∈ exceptions := by
  decide +kernel

theorem classification {n : ℕ} (hn : n ≤ 958) :
    n ∈ ZeroIndices ↔ n ∈
      ({1, 2, 16, 26, 64, 97, 107, 122, 146, 167, 194, 391, 451, 496, 707, 856, 958} : Set ℕ) := by
  have hd : ¬ HasDecomposition n ↔ pairBits.testBit (2 * n) = false := by
    rw [← decomposition_spec hn]
    cases pairBits.testBit (2 * n) <;> simp
  change (0 < n ∧ ¬ HasDecomposition n) ↔ _
  rw [hd]
  simpa only [exceptions, Finset.mem_insert, Finset.mem_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff] using classification_check ⟨n, by omega⟩

end ReflectedPrimeCertificate

theorem OMA.solution : OMA.R_oeis_a276069_R1.H1 :=
  fun _ hn => ReflectedPrimeCertificate.classification hn
