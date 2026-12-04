import OMAReductions.R_oeis_a083557_R1

/-!
# Counting one-step entries into the two nontrivial known A083557 cycles

We count positive starts m ≤ N whose first iterate belongs to a finite target.
If the largest target p is a prime congruent to 2 modulo 3 and p ≥ 5, the
count grows on the order of (log N)^d, where d counts primes ≤ p other than 3.
The explicit upper and lower bounds below give d = 189 for the cycle through
5 and d = 239 for the cycle through 167. Starts on the cycle are included.
-/

namespace A083557CycleEntries

open Finset OMA.S_oeis_a083557

def entries (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun m => orbit m 1 ∈ S

def primesTo (p : ℕ) : Finset ℕ := (range (p+1)).filter fun q => q.Prime ∧ q ≠ 3

def base (p : ℕ) : ℕ := ∏ q ∈ primesTo p, q

private lemma mem_primes {p q : ℕ} : q ∈ primesTo p ↔ q ≤ p ∧ q.Prime ∧ q ≠ 3 := by
  simp [primesTo]

private theorem base_ne (p : ℕ) : base p ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => (mem_primes.mp h).2.1.ne_zero

private theorem primes_base (p : ℕ) : (base p).primeFactors = primesTo p :=
  Nat.primeFactors_prod fun _ h => (mem_primes.mp h).2.1

private theorem exponent_one {p q : ℕ} (hq : q ∈ primesTo p) :
    (base p).factorization q = 1 := by
  unfold base
  rw [Nat.factorization_prod (fun r (hr : r ∈ primesTo p) => (mem_primes.mp hr).2.1.ne_zero),
    Finsupp.finsetSum_apply]
  apply (Finset.sum_eq_single q ?_ ?_).trans
  · simp [(mem_primes.mp hq).2.1.factorization]
  · intro r hr hne
    simp [(mem_primes.mp hr).2.1.factorization, hne]
  · simp [hq]

private theorem count_divisors (p k : ℕ) :
    ((base p)^k).divisors.card = (k+1)^(primesTo p).card := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.card_divisors (pow_ne_zero _ (base_ne p)), Nat.primeFactors_pow_succ, primes_base,
      Nat.factorization_pow]
    calc
      _ = ∏ _q ∈ primesTo p, (k+1+1) := by
        apply Finset.prod_congr rfl
        intro q hq
        simp [Finsupp.smul_apply, exponent_one hq]
      _ = _ := by simp

/-- Factor 3m+2. Its exponents are each at most log₂(3N+2). -/
theorem entries_upper (S : Finset ℕ) (p N : ℕ) (hS : ∀ q ∈ S, q ≤ p) :
    (entries S N).card ≤ (Nat.log 2 (3*N+2)+1)^(primesTo p).card := by
  let k := Nat.log 2 (3*N+2)
  rw [← count_divisors]
  apply Finset.card_le_card_of_injOn (fun m => 3*m+2)
  · intro m hm
    obtain ⟨hi, hm⟩ := mem_filter.mp hm
    obtain ⟨_, hN⟩ := mem_Icc.mp hi
    have hn : 3*m+2 ≠ 0 := by omega
    have hb := pow_ne_zero k (base_ne p)
    refine Nat.mem_divisors.mpr ⟨(Nat.factorization_le_iff_dvd hn hb).mp ?_, hb⟩
    intro q
    by_cases hq : q ∈ (3*m+2).primeFactors
    · obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      have hle : q ≤ orbit m 1 := Finset.le_sup (f := id) hq
      have hq' : q ∈ primesTo p := mem_primes.mpr ⟨hle.trans (hS _ hm),hp,by rintro rfl; omega⟩
      have hpow := (Nat.pow_le_pow_left hp.two_le ((3*m+2).factorization q)).trans
        (Nat.ordProj_le q hn)
      change _ ≤ ((base p)^k).factorization q
      rw [Nat.factorization_pow, Finsupp.smul_apply, exponent_one hq', smul_eq_mul, mul_one]
      exact (Nat.le_log_iff_pow_le (by decide) (by omega : 3*N+2 ≠ 0)).mpr
        (hpow.trans (by omega))
    · have hz : (3*m+2).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact hq
      simp [hz]
  · intro x _ y _ he
    dsimp at he
    omega

private lemma divisor_primes {p k u : ℕ} (hu : u ∣ (base p)^k) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ u) : q ∈ primesTo p := by
  rw [← primes_base]
  exact hq.mem_primeFactors (hq.dvd_of_dvd_pow (hd.trans hu)) (base_ne p)

/-- For each divisor u of (base p)^k, (p*u²-2)/3 is integral and maps to p. -/
theorem entry_family {p k u : ℕ} (hp : p.Prime) (hmod : p % 3 = 2)
    (hu : u ∣ (base p)^k) :
    3*((p*u^2-2)/3)+2 = p*u^2 ∧ orbit ((p*u^2-2)/3) 1 = p := by
  have h3 : ¬ 3 ∣ u := fun h =>
    (mem_primes.mp (divisor_primes hu Nat.prime_three h)).2.2 rfl
  have hrem : u%3 = 1 ∨ u%3 = 2 := by omega
  have hprod : (p*u^2)%3 = 2 := by
    rw [Nat.mul_mod, Nat.pow_mod u, hmod]
    rcases hrem with h | h <;> rw [h]
  have he : 3*((p*u^2-2)/3)+2 = p*u^2 := by omega
  refine ⟨he, OMA.R_oeis_a083557_R1.gpf_step _ p (u^2) hp he ?_ ?_⟩
  · have : u ≠ 0 := by rintro rfl; simp at h3
    positivity
  · intro q hq hd
    exact (mem_primes.mp (divisor_primes hu hq (hq.dvd_of_dvd_pow hd))).1

/-- A constructive lower bound at exponential cutoffs. -/
theorem entries_lower (S : Finset ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hmod : p % 3 = 2) (hpS : p ∈ S) (k N : ℕ) (hN : p*((base p)^k)^2 ≤ 3*N+2) :
    (k+1)^(primesTo p).card ≤ (entries S N).card := by
  rw [← count_divisors]
  apply Finset.card_le_card_of_injOn (fun u => (p*u^2-2)/3)
  · intro u hu
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hu
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
    obtain ⟨he,hs⟩ := entry_family hp hmod hd
    have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hne)
    have hlow : p ≤ p*u^2 := by
      simpa using Nat.mul_le_mul_left p (Nat.pow_le_pow_left hu1 2)
    have hupp := (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hle 2)).trans hN
    change (p*u^2-2)/3 ∈ entries S N
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩, by rwa [hs]⟩
  · intro u hu v hv he
    obtain ⟨eu,_⟩ := entry_family hp hmod (Nat.mem_divisors.mp hu).1
    obtain ⟨ev,_⟩ := entry_family hp hmod (Nat.mem_divisors.mp hv).1
    dsimp at he
    rw [he, ev] at eu
    have hs := Nat.eq_of_mul_eq_mul_left hp.pos eu
    nlinarith

def cycle (c L : ℕ) : Finset ℕ := (range L).image (orbit c)

private def values19 (i : ℕ) := [5,17,53,23,71,43,131,79,239,719,127,383,
  1151,691,83,251,151,13,41].getD i 0

private def values5 (i : ℕ) := [167,503,1511,907,389].getD i 0

private lemma cycle_table {c L : ℕ} (f : ℕ → ℕ) (h0 : c = f 0)
    (hstep : ∀ i : Fin L, orbit (f i.val) 1 = f (i.val+1)) :
    cycle c (L+1) = (range (L+1)).image f := by
  have h (i : ℕ) (hi : i ≤ L) : orbit c i = f i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      change orbit (orbit c i) 1 = _
      rw [ih (by omega)]
      exact hstep ⟨i,by omega⟩
  exact Finset.image_congr fun i hi => h i (by have := mem_range.mp hi; omega)

/-- Check the small cofactor separately so evaluation never unfolds a nested orbit. -/
private lemma step_certificate (x p : ℕ) (hp : p.Prime) (hr : 0 < (3*x+2)/p)
    (he : 3*x+2 = p*((3*x+2)/p))
    (hh : ∀ q ∈ range ((3*x+2)/p+1), q.Prime → q ∣ (3*x+2)/p → q ≤ p) :
    orbit x 1 = p :=
  OMA.R_oeis_a083557_R1.gpf_step x p _ hp he hr fun q hq hd =>
    hh q (mem_range.mpr (by have := Nat.le_of_dvd hr hd; omega)) hq hd

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 38).all fun d => n == d+2 || n % (d+2) != 0

private lemma trial_iff (n : ℕ) (hn : n ≤ 1511) : trial n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hlo := Nat.minFac_prime (by omega : n ≠ 1) |>.two_le
    have hsmall : n.minFac < 40 := by nlinarith only [hs,hn]
    have hm := h (n.minFac-2) (by omega)
    rw [Nat.sub_add_cancel hlo] at hm
    rcases hm with he | hne
    · exact hnp (Nat.prime_def_minFac.mpr ⟨h2,he.symm⟩)
    · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_cases hd : n % (d+2) = 0
    · exact Or.inl ((hp.dvd_iff_eq (by omega : d+2 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hd))
    · exact Or.inr hd

private lemma count_by_trial (p : ℕ) (hp : p ≤ 1511) :
    (primesTo p).card = (List.range (p+1)).countP (fun n => trial n && n != 3) := by
  have he : primesTo p = (range (p+1)).filter (fun n => (trial n && n != 3) = true) := by
    apply Finset.filter_congr
    intro n hn
    have hle := mem_range.mp hn
    simp [trial_iff n (by omega)]
  rw [he, ← List.toFinset_range]
  simpa only [Bool.decide_eq_true] using (List.Nodup.card_eq_countP (l := List.range (p+1))
    (P := fun n => (trial n && n != 3) = true) List.nodup_range)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem cycle_data :
    1151 ∈ cycle 5 19 ∧ (∀ q ∈ cycle 5 19, q ≤ 1151) ∧
    1511 ∈ cycle 167 5 ∧ (∀ q ∈ cycle 167 5, q ≤ 1511) ∧
    (primesTo 1151).card = 189 ∧ (primesTo 1511).card = 239 := by
  have h19 := cycle_table (c := 5) (L := 18) values19 rfl (by
    intro i; fin_cases i <;> apply step_certificate <;> decide +kernel)
  have h5 := cycle_table (c := 167) (L := 4) values5 rfl (by
    intro i; fin_cases i <;> apply step_certificate <;> decide +kernel)
  rw [h19,h5,count_by_trial 1151 (by decide),count_by_trial 1511 le_rfl]
  decide +kernel

theorem cycle19_bounds (k N : ℕ) (hN : 1151*((base 1151)^k)^2 ≤ 3*N+2) :
    (k+1)^189 ≤ (entries (cycle 5 19) N).card ∧
    (entries (cycle 5 19) N).card ≤ (Nat.log 2 (3*N+2)+1)^189 := by
  obtain ⟨hm,hmax,_,_,hc,_⟩ := cycle_data
  rw [← hc]
  exact ⟨entries_lower _ (by norm_num : Nat.Prime 1151) (by decide) (by decide) hm k N hN,
    entries_upper _ _ N hmax⟩

theorem cycle5_bounds (k N : ℕ) (hN : 1511*((base 1511)^k)^2 ≤ 3*N+2) :
    (k+1)^239 ≤ (entries (cycle 167 5) N).card ∧
    (entries (cycle 167 5) N).card ≤ (Nat.log 2 (3*N+2)+1)^239 := by
  obtain ⟨_,_,hm,hmax,_,hc⟩ := cycle_data
  rw [← hc]
  exact ⟨entries_lower _ (by norm_num : Nat.Prime 1511) (by decide) (by decide) hm k N hN,
    entries_upper _ _ N hmax⟩

/-- Although at modest cutoffs the nineteen-cycle has more one-step entries,
the five-cycle eventually has more than any fixed multiple of that count. -/
theorem five_cycle_dominates (M : ℕ) : ∃ N₀, ∀ N ≥ N₀,
    M*(entries (cycle 5 19) N).card < (entries (cycle 167 5) N).card := by
  let P := base 1511
  let s := 1511+P^2
  let b := 2^s
  have hs : 0 < s := by dsimp only [s]; omega
  have hb : 1 < b := Nat.one_lt_pow hs.ne' (by decide)
  have hsb : s ≤ b := (show s < 2^s from Nat.lt_two_pow_self).le
  have hpb : 1511 ≤ b := le_trans (by dsimp only [s]; omega : 1511 ≤ s) hsb
  have hP : P^2 ≤ b := le_trans (by dsimp only [s]; omega : P^2 ≤ s) hsb
  let C := 2*s+3
  let T := M*C^189+1
  refine ⟨b^T, ?_⟩
  intro N hN
  let j := Nat.log b N
  have hj : T ≤ j := Nat.le_log_of_pow_le hb hN
  have hpos : 1 ≤ j := by dsimp only [T] at hj; omega
  have hNpos : N ≠ 0 := by
    have : 0 < b^T := Nat.pow_pos (Nat.zero_lt_of_lt hb)
    omega
  have hjN : b^j ≤ N := Nat.pow_log_le_self b hNpos
  have hfit : 1511*(P^(j-1))^2 ≤ 3*N+2 := by
    calc
      _ = 1511*(P^2)^(j-1) := by rw [← pow_mul, Nat.mul_comm (j-1) 2, pow_mul]
      _ ≤ b*b^(j-1) := Nat.mul_le_mul hpb (Nat.pow_le_pow_left hP _)
      _ = b^j := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ _ := by omega
  have h5 := (cycle5_bounds (j-1) N hfit).1
  rw [Nat.sub_add_cancel hpos] at h5
  obtain ⟨_,hmax,_,_,hc,_⟩ := cycle_data
  have h19 := entries_upper _ _ N hmax
  rw [hc] at h19
  have hsmall : 3*N+2 ≤ 2^(s*(j+1)+2) := by
    have hlt := Nat.lt_pow_succ_log_self hb N
    change N < b^(j+1) at hlt
    rw [pow_add, pow_mul]
    change 3*N+2 ≤ b^(j+1)*4
    omega
  have hlog := Nat.log_mono_right (b := 2) hsmall
  rw [Nat.log_pow (by decide)] at hlog
  have hbound : Nat.log 2 (3*N+2)+1 ≤ C*j := by
    have hsj : s ≤ s*j := by simpa using Nat.mul_le_mul_left s hpos
    dsimp only [C]
    nlinarith only [hlog, hsj, hpos]
  have hcoef : M*C^189 < j := by dsimp only [T] at hj; omega
  calc
    _ ≤ M*(C*j)^189 := Nat.mul_le_mul_left _ (h19.trans (Nat.pow_le_pow_left hbound _))
    _ = (M*C^189)*j^189 := by rw [mul_pow, Nat.mul_assoc]
    _ < j*j^189 := Nat.mul_lt_mul_of_pos_right hcoef (Nat.pow_pos hpos)
    _ = j^190 := (pow_succ' j 189).symm
    _ ≤ j^239 := Nat.pow_le_pow_right hpos (by decide)
    _ ≤ _ := h5

end A083557CycleEntries

#print axioms A083557CycleEntries.cycle19_bounds
#print axioms A083557CycleEntries.cycle5_bounds
#print axioms A083557CycleEntries.five_cycle_dominates
