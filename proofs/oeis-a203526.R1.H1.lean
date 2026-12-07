import OMAReductions.R_oeis_a203526_R1

namespace OMA.P_oeis_a203526_R1_H1

open OMA.S_oeis_a203526

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime240 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 15) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrime240_iff {v : ℕ} (hv : v ≤ 240) : isPrime240 v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrime240, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 15 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrime240, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      rcases hv_p.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def countFast : ℕ → ℕ
  | 0 => 0
  | n + 1 => countFast n + if isPrime240 n then 1 else 0

private lemma count_eq_countFast : ∀ m ≤ 240, Nat.count Nat.Prime m = countFast m
  | 0, _ => by simp [countFast]
  | n + 1, hle => by
    rw [Nat.count_succ, countFast, count_eq_countFast n (by omega)]
    have hiff : isPrime240 n = true ↔ n.Prime := isPrime240_iff (by omega)
    by_cases hp : n.Prime
    · simp [hp, hiff.mpr hp]
    · have hf : isPrime240 n = false := by
        cases h : isPrime240 n
        · rfl
        · exact absurd (hiff.mp h) hp
      simp [hp, hf]

private def primes51 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def checkPrimes : Bool :=
  (List.range 51).all fun idx =>
    let p := primes51.getD idx 0
    decide (p ≤ 235) && isPrime240 p && decide (countFast p = idx)

set_option maxRecDepth 4000 in
private lemma checkPrimes_eq : checkPrimes = true := by rfl

private lemma f_eq_table {j : ℕ} (hj : j ≤ 50) : f j = primes51.getD j 0 ∧ primes51.getD j 0 ≤ 235 := by
  have hchk := checkPrimes_eq
  unfold checkPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk j (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp_le, hp_b⟩, hcnt⟩ := h
  set p := primes51.getD j 0
  have hp : p.Prime := (isPrime240_iff (by omega)).mp hp_b
  have hcnt' : Nat.count Nat.Prime p = j := by
    rw [count_eq_countFast p (by omega), hcnt]
  exact ⟨by unfold f; rw [← hcnt', Nat.nth_count hp], hp_le⟩

private def vpAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m % p = 0 then 1 + vpAux p fuel (m / p) else 0

private lemma factorization_eq_vpAux {p : ℕ} (hp : p.Prime) :
    ∀ fuel m, 0 < m → m < p ^ fuel → m.factorization p = vpAux p fuel m
  | 0, m, hm, hlt => by simp at hlt; omega
  | fuel + 1, m, hm, hlt => by
    unfold vpAux
    by_cases hmod : m % p = 0
    · rw [if_pos hmod]
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      have hm' : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hdiv_lt : m / p < p ^ fuel := by
        have : p * (m / p) < p * p ^ fuel := by
          rw [← hm', ← pow_succ']
          exact hlt
        exact Nat.lt_of_mul_lt_mul_left this
      conv_lhs => rw [hm']
      rw [Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
        hp.factorization_self, factorization_eq_vpAux hp fuel (m / p) hdiv_pos hdiv_lt]
    · rw [if_neg hmod]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd))

private lemma factorization_eq_vp10 {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m) (hm : m ≤ 500) :
    m.factorization p = vpAux p 10 m := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : m < p ^ 10 := by
    have : 2 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp2 10
    omega
  exact factorization_eq_vpAux hp 10 m hm0 hlt

private lemma factorial_eq_prod (i : ℕ) : Nat.factorial i = ∏ m ∈ Finset.Icc 1 i, m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ih, mul_comm]

private def lhsFast (p n : ℕ) : ℕ :=
  ((List.range n).map fun i => ((List.range i).map fun m => vpAux p 10 (m + 1)).sum).sum

private def rhsFast (p n : ℕ) : ℕ :=
  ((List.range n).map fun k0 =>
    let k := k0 + 1
    ((List.range (k - 1)).map fun j0 =>
      let j := j0 + 1
      vpAux p 10 (primes51.getD k 0 + primes51.getD j 0)).sum).sum

private lemma list_sum_range_eq_finset {g : ℕ → ℕ} (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma d_fact_eq {p n : ℕ} (hp : p.Prime) (hn : n ≤ 50) :
    (d n).factorization p = lhsFast p n := by
  unfold d lhsFast
  have hne : ∀ i ∈ Finset.range n, Nat.factorial i ≠ 0 := fun i _ => Nat.factorial_ne_zero i
  rw [Nat.factorization_prod hne, Finsupp.finset_sum_apply, list_sum_range_eq_finset]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [factorial_eq_prod i, Nat.factorization_prod (fun m hm => by rw [Finset.mem_Icc] at hm; omega),
    Finsupp.finset_sum_apply, list_sum_range_eq_finset]
  have hshift : ∑ m ∈ Finset.Icc 1 i, m.factorization p = ∑ m ∈ Finset.range i, (m + 1).factorization p := by
    clear hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [hshift]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  exact factorization_eq_vp10 hp (by omega) (by omega)

private lemma v_fact_eq {p n : ℕ} (hp : p.Prime) (hn : n ≤ 50) :
    (v n).factorization p = rhsFast p n := by
  unfold v rhsFast
  have hne_inner : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Ico 1 k, f k + f j ≠ 0 := by
    intro k hk j hj
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ico] at hj
    have hfk : (f k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
    have := hfk.two_le; omega
  have hne_outer : ∀ k ∈ Finset.Icc 1 n, (∏ j ∈ Finset.Ico 1 k, (f k + f j)) ≠ 0 := by
    intro k hk
    exact Finset.prod_ne_zero_iff.mpr (hne_inner k hk)
  rw [Nat.factorization_prod hne_outer, Finsupp.finset_sum_apply, list_sum_range_eq_finset]
  have hshift_k : ∑ k ∈ Finset.Icc 1 n, (∏ j ∈ Finset.Ico 1 k, (f k + f j)).factorization p =
      ∑ k0 ∈ Finset.range n, (∏ j ∈ Finset.Ico 1 (k0 + 1), (f (k0 + 1) + f j)).factorization p := by
    clear hn hne_inner hne_outer
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [hshift_k]
  refine Finset.sum_congr rfl fun k0 hk0 => ?_
  rw [Finset.mem_range] at hk0
  rw [Nat.factorization_prod (hne_inner (k0 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
    Finsupp.finset_sum_apply, list_sum_range_eq_finset]
  have hshift_j : ∀ m, ∑ j ∈ Finset.Ico 1 (m + 1), (f (k0 + 1) + f j).factorization p =
      ∑ j0 ∈ Finset.range m, (f (k0 + 1) + f (j0 + 1)).factorization p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [hshift_j k0]
  refine Finset.sum_congr rfl fun j0 hj0 => ?_
  rw [Finset.mem_range] at hj0
  obtain ⟨hfk, hfk_le⟩ := f_eq_table (j := k0 + 1) (by omega)
  obtain ⟨hfj, hfj_le⟩ := f_eq_table (j := j0 + 1) (by omega)
  have hfk_pos : 0 < f (k0 + 1) := (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (k0 + 1)).pos
  rw [factorization_eq_vp10 hp (by omega) (by rw [hfk, hfj]; omega), hfk, hfj]

private def primesLt50 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private lemma prime_lt_50_mem {p : ℕ} (hp : p.Prime) (hlt : p < 50) : p ∈ primesLt50 := by
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  all_goals first | (exact absurd hp (by decide)) | (simp [primesLt50])

private def checkAll : Bool :=
  (List.range 51).all fun n =>
    decide (n = 0) || primesLt50.all fun p => decide (lhsFast p n ≤ rhsFast p n)

set_option maxRecDepth 8000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a203526_R1_H1

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n h1 hle
  have hd_ne : OMA.S_oeis_a203526.d n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.factorial_ne_zero i)
  have hv_ne : OMA.S_oeis_a203526.v n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    have hfk : (OMA.S_oeis_a203526.f k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime k
    have := hfk.pos; omega
  rw [← Nat.factorization_le_iff_dvd hd_ne hv_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < 50
    · rw [OMA.P_oeis_a203526_R1_H1.d_fact_eq hp hle, OMA.P_oeis_a203526_R1_H1.v_fact_eq hp hle]
      have hchk := OMA.P_oeis_a203526_R1_H1.checkAll_eq
      unfold OMA.P_oeis_a203526_R1_H1.checkAll at hchk
      rw [List.all_eq_true] at hchk
      have h := hchk n (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      rcases h with h0 | hall
      · omega
      · exact hall p (OMA.P_oeis_a203526_R1_H1.prime_lt_50_mem hp hlt)
    · have hndvd : ¬ p ∣ OMA.S_oeis_a203526.d n := by
        intro hdvd
        have hprime_p : Prime p := hp.prime
        rw [OMA.S_oeis_a203526.d, hprime_p.dvd_finset_prod_iff] at hdvd
        obtain ⟨i, hi, hi_dvd⟩ := hdvd
        rw [Finset.mem_range] at hi
        have := hp.dvd_factorial.mp hi_dvd
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
