import OMAReductions.R_oeis_a083557_R1

/-!
# The complete basin of 2 for OEIS A083557

The map sends every start to a prime and preserves oddness. Thus a start
which ever reaches the fixed point 2 already maps to 2 on its first step.
Equivalently, 3m+2 is an odd power of 2. The positive starts in this basin
are 2, 10, 42, 170, ... . We give their exact counting function on [1,N].
-/

namespace A083557FixedBasin

open OMA.S_oeis_a083557
open OMA.R_oeis_a083557_R1 (orbit_add cyc_2)
open Finset Filter

private lemma step_mem (m : ℕ) : orbit m 1 ∈ (3*m+2).primeFactors := by
  simpa [orbit, gpf] using (Finset.sup_mem_of_nonempty (f := id)
    (Nat.nonempty_primeFactors.mpr (by omega : 1 < 3*m+2)))

private lemma odd_orbit {p : ℕ} (hp : p % 2 = 1) (t : ℕ) : orbit p t % 2 = 1 := by
  induction t with
  | zero => exact hp
  | succ i ih =>
    have hm := step_mem (orbit p i)
    change orbit p (i+1) ∈ _ at hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    rcases (Nat.prime_of_mem_primeFactors hm).eq_two_or_odd with he | ho
    · rw [he] at hd
      omega
    · exact ho

/-- There are no late first arrivals at the fixed point. -/
theorem reaches_two_iff_first (m : ℕ) : (∃ t, orbit m t = 2) ↔ orbit m 1 = 2 := by
  refine ⟨?_, fun h => ⟨1,h⟩⟩
  rintro ⟨t, ht⟩
  cases t with
  | zero =>
    change m = 2 at ht
    exact ht ▸ cyc_2
  | succ t =>
    rcases (Nat.prime_of_mem_primeFactors (step_mem m)).eq_two_or_odd with he | ho
    · exact he
    · have h := odd_orbit ho t
      rw [← orbit_add, Nat.add_comm 1 t, ht] at h
      contradiction

/-- Every pair m and 4m+2 has exactly the same positive-time orbit. -/
theorem lift_orbit (m t : ℕ) : orbit (4*m+2) (1+t) = orbit m (1+t) := by
  have he : orbit (4*m+2) 1 = orbit m 1 := by
    change gpf (3*(4*m+2)+2) = gpf (3*m+2)
    rw [show 3*(4*m+2)+2 = 2^2*(3*m+2) by ring]
    have hp := (Nat.prime_of_mem_primeFactors (step_mem m)).two_le
    change 2 ≤ gpf (3*m+2) at hp
    unfold gpf at hp ⊢
    rw [Nat.primeFactors_mul (by decide : (2:ℕ)^2 ≠ 0) (by omega : 3*m+2 ≠ 0),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two, Finset.sup_union,
      Finset.sup_singleton]
    exact sup_eq_right.mpr hp
  rw [orbit_add, orbit_add m, he]

/-- Index zero includes the natural start 0. The positive starts begin at index one. -/
def seed : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*seed k + 2

theorem seed_formula (k : ℕ) : 3*seed k+2 = 2*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc
      _ = 4*(3*seed k+2) := by rw [seed]; ring
      _ = _ := by rw [ih,pow_succ]; ring

private lemma seed_strictMono : StrictMono seed :=
  strictMono_nat_of_lt_succ fun k => by change seed k < 4*seed k+2; omega

theorem reaches_two_iff_seed (m : ℕ) : (∃ t, orbit m t = 2) ↔ ∃ k, m = seed k := by
  rw [reaches_two_iff_first]
  constructor
  · intro he
    let n := 3*m+2
    have hset : n.primeFactors = {2} := by
      apply Finset.Subset.antisymm
      · intro q hq
        have hle : q ≤ orbit m 1 := Finset.le_sup (f := id) hq
        have hlo := (Nat.prime_of_mem_primeFactors hq).two_le
        exact Finset.mem_singleton.mpr (by omega)
      · exact Finset.singleton_subset_iff.mpr (he ▸ step_mem m)
    let e := n.factorization 2
    have hpow : n = 2^e := by
      simpa only [hset, Finset.prod_singleton] using
        (Nat.prod_primeFactors_pow_factorization (n := n) (by dsimp [n]; omega))
    have hfour (k : ℕ) : 4^k ≡ 1 [MOD 3] := by
      simpa using (show 4 ≡ 1 [MOD 3] by decide).pow k
    have hodd : e = 2*(e/2)+1 := by
      by_contra hn
      have heven : e = 2*(e/2) := by omega
      have hp : 2^e = 4^(e/2) := by
        conv_lhs => rw [heven,pow_mul]
        rfl
      have hmod := hfour (e/2)
      change 4^(e/2) % 3 = 1 at hmod
      rw [← hp, ← hpow] at hmod
      dsimp [n] at hmod
      omega
    refine ⟨e/2, ?_⟩
    have hp : 2^e = 2*4^(e/2) := by
      conv_lhs => rw [hodd,pow_succ',pow_mul]
      rfl
    have hs := seed_formula (e/2)
    change 3*m+2 = 2^e at hpow
    omega
  · rintro ⟨k,rfl⟩
    induction k with
    | zero => change gpf 2 = 2; simp [gpf, Nat.prime_two.primeFactors]
    | succ k ih => exact (lift_orbit (seed k) 0).trans ih

private lemma seed_le_iff (k N : ℕ) :
    seed k ≤ N ↔ k ≤ Nat.log 4 ((3*N+2)/2) := by
  rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
  have h := seed_formula k
  omega

/-- The positive starts up to N which eventually reach 2. -/
noncomputable def basinUpTo (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun m => ∃ t, orbit m t = 2

theorem count_basin (N : ℕ) : (basinUpTo N).card = Nat.log 4 ((3*N+2)/2) := by
  classical
  let K := Nat.log 4 ((3*N+2)/2)
  have he : basinUpTo N = (Icc 1 K).image seed := by
    ext m
    simp only [basinUpTo, mem_filter, mem_Icc, reaches_two_iff_seed, mem_image]
    constructor
    · rintro ⟨⟨hm, hN⟩, k, rfl⟩
      refine ⟨k, ⟨?_, (seed_le_iff k N).mp hN⟩, rfl⟩
      cases k with
      | zero => change 1 ≤ 0 at hm; omega
      | succ k => omega
    · rintro ⟨k, ⟨hk, hK⟩, rfl⟩
      have hpos := seed_strictMono (show 0 < k by omega)
      exact ⟨⟨hpos,(seed_le_iff k N).mpr hK⟩, k, rfl⟩
  rw [he, Finset.card_image_of_injective _ seed_strictMono.injective, Nat.card_Icc]
  omega

/-- The entire basin of 2 has natural density zero among positive starts. -/
theorem basin_density_zero :
    Tendsto (fun N : ℕ => ((basinUpTo N).card : ℝ) / N) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (Real.log (N : ℝ) / N) / Real.log 4 + 1 / N)
      atTop (nhds 0) := by
    simpa using (hlog.div_const (Real.log 4)).add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hle := Nat.log_mono_right (b := 4) (show (3*N+2)/2 ≤ N*4 by omega)
  rw [Nat.log_mul_base (by decide) (by omega)] at hle
  have hc : ((basinUpTo N).card : ℝ) ≤ Real.logb 4 N + 1 := by
    rw [count_basin]
    exact (by exact_mod_cast hle : (Nat.log 4 ((3*N+2)/2) : ℝ) ≤ Nat.log 4 N + 1).trans
      (by simpa using add_le_add_left (Real.natLog_le_logb N 4) 1)
  calc
    _ ≤ (Real.logb 4 N + 1) / N := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by rw [Real.logb, add_div]; ring

end A083557FixedBasin

#print axioms A083557FixedBasin.lift_orbit
#print axioms A083557FixedBasin.reaches_two_iff_seed
#print axioms A083557FixedBasin.count_basin
#print axioms A083557FixedBasin.basin_density_zero
