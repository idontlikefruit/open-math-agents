import OMAReductions.R_oeis_a083557_R1

/-!
# OEIS A083557: all returns within eight steps

For any natural starting value, the only returns in one through eight steps
are the fixed point 2 and the five rotations of the cycle through 167.
The general eventual-periodicity conjecture remains open.

The finite-basin proof below is adapted from bennybuoy's Apache-2.0 revision of
proofs/oeis-a083557.R1.H1.lean (Git blob 2ed735651ed76620708b86d66e13703bde26f886).
Its original proof and credits are retained under a local theorem name.
The cofactor argument and classification are contributed by @idontlikefruit.

To check in the project's configured Lean environment, build the parent
OMAReductions.R_oeis_a083557_R1, then run lake env lean on this file.
-/

namespace A083557ShortCycles.FiniteBasin

/- A kernel check for the finite basin of attraction. The statement is due to
Gabriel Blacher (#24049); the reduction and its orbit composition lemma are
by Shiva Pochampally (#48281). Jud McCranie reported a larger numerical
periodicity check on OEIS A083557. Here each start need only hit a marked
cycle or a smaller positive start, rather than trace its whole orbit. -/

open OMA.S_oeis_a083557 OMA.R_oeis_a083557_R1

private def trial (n : Nat) : Nat → Nat → Nat
  | 0, k => Nat.minFacAux n k
  | t+1, k => if n < k*k then n else if n % k = 0 then k else trial n t (k+2)

private theorem trial_spec (n t k : Nat) : trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [trial, Nat.minFacAux]; simp only [Nat.dvd_iff_mod_eq_zero, ih]

private def least (n : Nat) := if n % 2 = 0 then 2 else trial n 2048 3

private theorem least_spec (n : Nat) : least n = n.minFac := by
  simp only [least, Nat.minFac_eq, Nat.dvd_iff_mod_eq_zero, trial_spec]

private def greatest : Nat → Nat → Nat
  | 0, n => gpf n
  | _+1, 0 => 0
  | _+1, 1 => 0
  | t+1, k+2 => let p := least (k+2); if p = k+2 then p else max p (greatest t ((k+2)/p))

private theorem greatest_spec (t n : Nat) : greatest t n = gpf n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rcases n with _ | _ | n
    · simp [greatest, gpf]
    · simp [greatest, gpf]
    · simp only [greatest, least_spec, ih]
      have hrec : gpf (n+2) = max (n+2).minFac (gpf ((n+2)/(n+2).minFac)) := by
        unfold gpf Nat.primeFactors
        rw [Nat.primeFactorsList, List.toFinset_cons, Finset.sup_insert]
        rfl
      rw [hrec]
      split <;> rename_i h
      · rw [h, Nat.div_self (by omega)]
        simp [gpf]
      · rfl

private def wins (x : Nat) := ∃ n, orbit x n = 2 ∨ orbit x n = 5 ∨ orbit x n = 167

private def walk (start : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | t+1, x => if x == 2 || x == 5 || x == 167 || (0 < x && x < start) then true
    else walk start t (greatest 32 (3*x+2))

private theorem walk_sound (m t x : Nat) (ih : ∀ y, 0 < y → y < m → wins y)
    (h : walk m t x = true) : wins x := by
  induction t generalizing x with
  | zero => contradiction
  | succ t ht =>
    simp only [walk] at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ((h|h)|h)|⟨hp,hl⟩
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr (Or.inl h)⟩
      · exact ⟨0, Or.inr (Or.inr h)⟩
      · exact ih x hp hl
    · obtain ⟨n, hn⟩ := ht _ h
      refine ⟨1+n, ?_⟩
      simpa only [orbit_add x 1 n, orbit, greatest_spec] using hn

private def block (a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => walk (a+k) 37 (a+k) && block a k

private theorem block_sound (a k x : Nat) (h : block a k = true) (h₁ : a ≤ x) (h₂ : x < a+k) :
    walk x 37 x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (show x ≤ a+k by omega) with e|e
    · simpa [e] using ht
    · exact ih hb e

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem checks (j : Fin 100) : block (1+100*j.val) 100 = true := by
  fin_cases j <;> decide +kernel

theorem reaches_cycle : OMA.R_oeis_a083557_R1.H1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hp hm
    let j : Fin 100 := ⟨(m-1)/100, by omega⟩
    apply walk_sound m 37 m (fun y hy h => ih y h hy (by omega))
    apply block_sound _ _ _ (checks j) <;> dsimp [j] <;> omega

end A083557ShortCycles.FiniteBasin

namespace A083557Cofactors
open OMA.S_oeis_a083557

def cofactor (m i : ℕ) := (3*orbit m i+2)/orbit m (i+1)

def modulus (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => modulus m i * cofactor m i

def offset (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 3*offset m i + 2*modulus m i

private lemma stepFacts (m i : ℕ) :
    (orbit m (i+1)).Prime ∧ orbit m (i+1) ∣ 3*orbit m i+2 := by
  have h : orbit m (i+1) ∈ (3*orbit m i+2).primeFactors := by
    simpa [orbit, gpf] using (Finset.sup_mem_of_nonempty (f := id)
      (Nat.nonempty_primeFactors.mpr (by omega : 1 < 3*orbit m i+2)))
  exact ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩

private theorem factor_eq (m i : ℕ) :
    cofactor m i * orbit m (i+1) = 3*orbit m i+2 := Nat.div_mul_cancel (stepFacts m i).2

private lemma positive (m i : ℕ) : 0 < cofactor m i := by
  by_contra! h
  have he := factor_eq m i
  rw [show cofactor m i = 0 by omega, zero_mul] at he
  omega

theorem modulus_pos (m i : ℕ) : 0 < modulus m i := by
  induction i with
  | zero => simp [modulus]
  | succ i ih => exact Nat.mul_pos ih (positive m i)

theorem affine_identity (m n : ℕ) :
    modulus m n * orbit m n = 3^n*m + offset m n := by
  induction n with
  | zero => simp [orbit, modulus, offset]
  | succ n ih =>
    calc
      _ = modulus m n * (cofactor m n * orbit m (n+1)) := by rw [modulus, Nat.mul_assoc]
      _ = 3*(modulus m n * orbit m n) + 2 * modulus m n := by rw [factor_eq]; ring
      _ = _ := by rw [ih,offset,pow_succ]; ring

private lemma modulus_mono (m : ℕ) : Monotone (modulus m) := by
  apply monotone_nat_of_le_succ
  intro i
  simpa only [modulus, Nat.mul_one] using
    Nat.mul_le_mul_left (modulus m i) (show 1 ≤ cofactor m i from positive m i)

/-- Before the first cofactor product exceeding 3^j, the accumulated
additive term has an explicit upper bound. -/
private theorem offset_bound (m n : ℕ) (h : ∀ i ≤ n, modulus m i ≤ 3^i) :
    offset m (n+1) ≤ 2*(n+1)*3^n := by
  induction n with
  | zero => simp [offset,modulus]
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    calc
      _ = 3 * offset m (n+1) + 2 * modulus m (n+1) := rfl
      _ ≤ 3 * (2*(n+1)*3^n) + 2 * 3^(n+1) := by gcongr; exact h _ le_rfl
      _ = _ := by ring

private theorem odd_parameters (m i : ℕ) (hm : m % 2 = 1) :
    orbit m i % 2 = 1 ∧ modulus m i % 2 = 1 := by
  induction i with
  | zero => exact ⟨hm,rfl⟩
  | succ i ih =>
    have he := congrArg (· % 2) (factor_eq m i)
    change (cofactor m i * orbit m (i+1)) % 2 = (3*orbit m i+2)%2 at he
    rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 3, ih.1] at he
    have hprod : cofactor m i % 2 = 1 ∧ orbit m (i+1) % 2 = 1 := by
      have hc := Nat.mod_lt (cofactor m i) (by decide : 0 < 2)
      have hx := Nat.mod_lt (orbit m (i+1)) (by decide : 0 < 2)
      by_cases c : cofactor m i % 2 = 0
      · simp [c] at he
      by_cases x : orbit m (i+1) % 2 = 0
      · simp [x] at he
      omega
    exact ⟨hprod.2, by rw [modulus,Nat.mul_mod,ih.2,hprod.1]⟩

/-- For an odd start above this threshold the first descent coincides, within
the given horizon, with the first cofactor product exceeding 3^j. -/
theorem odd_window_crossing (m n : ℕ) (hm : m % 2 = 1) (hb : (n+1)*3^n < m) :
    (∃ j ≤ n+1, orbit m j < m) ↔ (∃ j ≤ n+1, 3^j < modulus m j) := by
  constructor
  · rintro ⟨j,hj,hl⟩
    refine ⟨j,hj,?_⟩
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (orbit m j) hle
    have hlt := Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 3^j)
    have he := affine_identity m j
    omega
  · intro h
    let P (j : ℕ) := j ≤ n+1 ∧ 3^j < modulus m j
    have hex : ∃ j, P j := h
    let t := Nat.find hex
    have ht : P t := Nat.find_spec hex
    have hprev (i : ℕ) (hi : i < t) : modulus m i ≤ 3^i := by
      have hp := Nat.find_min hex hi
      have hle := ht.1
      exact le_of_not_gt (fun hg => hp ⟨by omega,hg⟩)
    obtain ⟨j,hj⟩ : ∃ j, t = j+1 := by
      cases hval : t with
      | zero => have := ht.2; rw [hval] at this; simp [modulus] at this
      | succ j => exact ⟨j,rfl⟩
    have hle := ht.1
    have hD := ht.2
    rw [hj] at hD hle
    have hoff := offset_bound m j (fun i hi => hprev i (by omega))
    have hbudget : (j+1)*3^j ≤ (n+1)*3^n :=
      Nat.mul_le_mul hle (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mul_assoc] at hoff
    have hb' : offset m (j+1) < 2*m := by omega
    have oddD := (odd_parameters m (j+1) hm).2
    have oddA : 3^(j+1) % 2 = 1 := by rw [Nat.pow_mod]; simp
    have hgap : 3^(j+1)+2 ≤ modulus m (j+1) := by omega
    refine ⟨j+1,hle,?_⟩
    by_contra! hstay
    have hmul := Nat.mul_le_mul hgap hstay
    rw [Nat.add_mul, affine_identity] at hmul
    omega

/-- At eight steps the general size threshold can be lowered to 10000.
The only possible product in the small gap above 3^8 would be the prime
6563. It requires seven preceding unit cofactors, which makes the offset
too small for the orbit to stay above its start. -/
theorem eight_step_product_le {m : ℕ} (hm : m % 2 = 1) (hb : 10000 ≤ m)
    (hs : ∀ j ≤ 8, m ≤ orbit m j) : modulus m 8 ≤ 3^8 := by
  have pref (i : ℕ) (hi : i ≤ 7) : modulus m i ≤ 3^i := by
    by_contra! hh
    obtain ⟨j,hj,hlt⟩ := (odd_window_crossing m 6 hm (by omega)).mpr ⟨i,hi,hh⟩
    exact (hs j (by omega)).not_gt hlt
  have off := offset_bound m 7 pref
  have he := affine_identity m 8
  have hprod := Nat.mul_le_mul_left (modulus m 8) (hs 8 le_rfl)
  rw [he] at hprod
  by_contra! hg
  have hu : modulus m 8 < 6565 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right m h
    norm_num at off hprod
    omega
  have ho := (odd_parameters m 8 hm).2
  have hD : modulus m 8 = 6563 := by norm_num at hg; omega
  have hdv : modulus m 7 ∣ 6563 := hD ▸ (dvd_mul_right (modulus m 7) (cofactor m 7))
  have hseven : modulus m 7 = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 6563)).mp hdv with h | h
    · exact h
    · have hle := pref 7 le_rfl; norm_num at hle; omega
  have hunit (j : ℕ) (hj : j ≤ 7) : modulus m j = 1 := by
    have hle := modulus_mono m hj
    have hp := modulus_pos m j
    omega
  have offset_eq (j : ℕ) (hj : j ≤ 8) : offset m j + 1 = 3^j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [offset,hunit j (by omega),pow_succ]
      have := ih (by omega)
      omega
  have h8 := offset_eq 8 le_rfl
  rw [hD] at hprod
  norm_num at h8 hprod
  omega

end A083557Cofactors

namespace A083557ShortCycles
open OMA.S_oeis_a083557
open OMA.R_oeis_a083557_R1 (orbit_add orbit_mul cyc_2 cyc_167)
open A083557Cofactors (modulus offset affine_identity odd_window_crossing)

private theorem period_shift {m L : ℕ} (h : orbit m L = m) (t : ℕ) :
    orbit (orbit m t) L = orbit m t := by
  rw [← orbit_add, Nat.add_comm, orbit_add, h]

/-- At a least element, a return forces a cofactor crossing even though
the orbit cannot descend. -/
private theorem minimum_crosses {m L : ℕ} (hL : 0 < L) (h : orbit m L = m) :
    ∃ t, let c := orbit m t
         c.Prime ∧ (∀ j, c ≤ orbit c j) ∧ 3^L < modulus c L := by
  classical
  let P (v : ℕ) := ∃ t, orbit m t = v
  have hex : ∃ v, P v := ⟨m,0,rfl⟩
  let c := Nat.find hex
  obtain ⟨t,he⟩ : P c := Nat.find_spec hex
  have hc : orbit c L = c := he ▸ period_shift h t
  have least (j : ℕ) : c ≤ orbit c j := by
    apply Nat.find_min' hex
    exact ⟨t+j,by rw [orbit_add,he]⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hp : c.Prime := by
    have : orbit c (k+1) ∈ (3*orbit c k+2).primeFactors := by
      simpa [orbit,gpf] using (Finset.sup_mem_of_nonempty (f := id)
        (Nat.nonempty_primeFactors.mpr (by omega : 1 < 3*orbit c k+2)))
    exact hc ▸ Nat.prime_of_mem_primeFactors this
  have heq := affine_identity c (k+1)
  rw [hc] at heq
  have hoff : 0 < offset c (k+1) := by
    rw [offset]; have := A083557Cofactors.modulus_pos c k; omega
  have hcross : 3^(k+1) < modulus c (k+1) := by
    by_contra! hle
    have := Nat.mul_le_mul_right c hle
    omega
  exact ⟨t,by simpa only [he] using And.intro hp (And.intro least hcross)⟩

theorem cycle_minimum_bound {m L : ℕ} (hL : 0 < L) (h : orbit m L = m) :
    ∃ t, orbit m t = 2 ∨ (0 < orbit m t ∧ orbit m t ≤ L*3^(L-1)) := by
  obtain ⟨t,hp,least,hcross⟩ := minimum_crosses hL h
  refine ⟨t,?_⟩
  rcases hp.eq_two_or_odd with h2 | ho
  · exact Or.inl h2
  refine Or.inr ⟨hp.pos,?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  change orbit m t ≤ (k+1)*3^k
  by_contra! hbig
  obtain ⟨j,_,hj⟩ := (odd_window_crossing _ k ho hbig).mpr ⟨k+1,le_rfl,hcross⟩
  exact (least j).not_gt hj

private theorem hits_marker {m L : ℕ} (hL : 0 < L) (h8 : L ≤ 8) (h : orbit m L = m) :
    ∃ t, orbit m t = 2 ∨ orbit m t = 5 ∨ orbit m t = 167 := by
  have finish (t : ℕ) (hp : 0 < orbit m t) (hs : orbit m t < 10000) :
      ∃ n, orbit m n = 2 ∨ orbit m n = 5 ∨ orbit m n = 167 := by
    obtain ⟨s,hs⟩ := FiniteBasin.reaches_cycle (orbit m t) hp hs
    exact ⟨t+s,by rwa [orbit_add]⟩
  rcases Nat.eq_or_lt_of_le h8 with rfl | h7
  · obtain ⟨t,hp,least,hcross⟩ := minimum_crosses hL h
    apply finish t hp.pos
    by_contra! hb
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    exact (A083557Cofactors.eight_step_product_le ho hb (fun j _ => least j)).not_gt hcross
  obtain ⟨t,h2 | ⟨hc,hb⟩⟩ := cycle_minimum_bound hL h
  · exact ⟨t,Or.inl h2⟩
  have hsmall : L * 3^(L-1) ≤ 5103 := by
    exact (Nat.mul_le_mul (show L ≤ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show L-1 ≤ 6 by omega)) : L * 3^(L-1) ≤ 7*3^6)
  exact finish t hc (by omega)

private theorem rotate_back {m L : ℕ} (hL : 0 < L) (h : orbit m L = m) (t : ℕ) :
    ∃ s, orbit (orbit m t) s = m := by
  refine ⟨(L-1)*t,?_⟩
  rw [← orbit_add, show t+(L-1)*t = L*t by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    simp [Nat.succ_mul,Nat.add_comm]]
  exact orbit_mul m L t h

private theorem fixed_two (t : ℕ) : orbit 2 t = 2 := by simpa using orbit_mul 2 1 t cyc_2

/-- Exactly six starting values can return in one to eight steps. -/
theorem short_return_iff (m L : ℕ) (hL : 0 < L) (h8 : L ≤ 8) :
    orbit m L = m ↔ m = 2 ∨
      (L = 5 ∧ (m = 167 ∨ m = 503 ∨ m = 1511 ∨ m = 907 ∨ m = 389)) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := hits_marker hL h8 h
    have hs := period_shift h t
    obtain ⟨s,hu⟩ := rotate_back hL h t
    rcases ht with h2 | h5 | h167
    · rw [h2,fixed_two] at hu; exact Or.inl hu.symm
    · rw [h5] at hs
      interval_cases L <;> exact absurd hs (by decide +kernel)
    · rw [h167] at hs hu
      have hper : L = 5 := by
        interval_cases L <;> first | rfl | exact absurd hs (by decide +kernel)
      refine Or.inr ⟨hper,?_⟩
      have decomp : s = 5*(s/5)+s%5 := by omega
      rw [decomp,orbit_add,orbit_mul _ _ _ cyc_167] at hu
      rw [← hu]
      generalize he : s%5 = r
      have hr : r < 5 := by omega
      interval_cases r <;> decide +kernel
  · rintro (rfl | ⟨rfl, hm⟩)
    · exact fixed_two L
    · rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end A083557ShortCycles

#print axioms A083557ShortCycles.cycle_minimum_bound
#print axioms A083557ShortCycles.short_return_iff
