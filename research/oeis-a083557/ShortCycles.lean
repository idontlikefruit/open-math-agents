import OMAReductions.R_oeis_a083557_R1

/-!
# OEIS A083557: all returns within fourteen steps

For any natural starting value, the only returns in one through fourteen steps
come from the fixed point 2 or the five rotations of the cycle through 167.
The latter return at steps five and ten.
The general eventual-periodicity conjecture remains open.

For a hypothetical cycle with least term c ≥ 10000, let Dᵢ be the product
of the first i cofactors and Aᵢ the offset in Dᵢ xᵢ = 3ⁱ c + Aᵢ.
Multiplying the one-step bounds gives Dᵢ ≤ (30002/10000)ⁱ. At a return
of length L, Dₗ is 1 modulo 4 and every Dᵢ divides Dₗ. For each possible
chain of divisors the identity (Dₗ − 3ᴸ)c = Aₗ determines the only candidate
minimum. Lean checks its divisibility, size and orbit. Smaller minima are
covered by the finite-basin theorem below. For every positive L the Boolean
test fails exactly when an L-step return with minimum at least 10000 exists.

Every start from 10000 to 99999 strictly descends within eleven steps.
Prime starts descend within nine. The bounds are attained by 17869 and
66629, respectively. Every positive start below 100000 reaches 2, 5 or 167. Thus a closed orbit whose
minimum is at least 10000 has minimum at least 100000. At length fourteen
this cuts the number of possible positive product gaps from 4466 to 446.

The finite-basin proof below is adapted from bennybuoy's Apache-2.0 revision of
proofs/oeis-a083557.R1.H1.lean (Git blob 2ed735651ed76620708b86d66e13703bde26f886).
Its original proof and credits are retained under a local theorem name.
The cofactor argument, finite search and classification are contributed by @idontlikefruit.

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

private def checkStart (m : ℕ) : Bool :=
  walk m 10 m || (least m != m && walk m 12 m)

private def descentBlock (q : ℕ) : Bool :=
  (List.range 400).all fun r => checkStart (10000 + 400*q+r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem descentBlocks (q : Fin 225) : descentBlock q.val = true := by
  fin_cases q <;> decide +kernel

private theorem checked_start {m : ℕ} (lo : 10000 ≤ m) (hi : m < 100000) :
    checkStart m = true := by
  let d := m-10000
  let q : Fin 225 := ⟨d/400, by dsimp [d]; omega⟩
  have hr : d%400 ∈ List.range 400 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (descentBlocks q) (d%400) hr
  have he : 10000 + 400*q.val+d%400 = m := by dsimp [q,d]; omega
  change checkStart (10000 + 400*q.val+d%400) = true at h
  rwa [he] at h

private theorem walk_descends (p x k : ℕ) (hp : 10000 ≤ p) (hw : walk p k x = true) :
    ∃ j < k, 0 < orbit x j ∧ orbit x j < p := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    simp only [walk] at hw
    split at hw
    · rename_i hit
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hit
      refine ⟨0, by omega, ?_⟩
      change 0 < x ∧ x < p
      omega
    · obtain ⟨j, hj, hx⟩ := ih _ hw
      exact ⟨1+j, by omega, by simpa only [orbit_add x 1 j, orbit, greatest_spec] using hx⟩

/-- Every start in [10000, 100000) descends in at most eleven steps. -/
theorem descends_below_100000 {m : ℕ} (lo : 10000 ≤ m) (hi : m < 100000) :
    ∃ j < 12, 0 < orbit m j ∧ orbit m j < m := by
  rcases Bool.or_eq_true_iff.mp (checked_start lo hi) with h | h
  · obtain ⟨j, hj, hx⟩ := walk_descends m m 10 lo h
    exact ⟨j, by omega, hx⟩
  · exact walk_descends m m 12 lo (Bool.and_eq_true_iff.mp h).2

/-- For prime starts in the same interval, nine steps suffice. -/
theorem prime_descends_below_100000 {p : ℕ} (hp : p.Prime) (lo : 10000 ≤ p)
    (hi : p < 100000) : ∃ j < 10, 0 < orbit p j ∧ orbit p j < p := by
  apply walk_descends p p 10 lo
  simpa [checkStart, least_spec, hp.minFac_eq] using checked_start lo hi

theorem reaches_cycle_below_100000 (m : ℕ) (hm : 0 < m) (hi : m < 100000) :
    ∃ j, orbit m j = 2 ∨ orbit m j = 5 ∨ orbit m j = 167 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < 10000
    · exact reaches_cycle m hm hs
    obtain ⟨j, _, hp, hl⟩ := descends_below_100000 (by omega : 10000 ≤ m) hi
    obtain ⟨k, hk⟩ := ih _ hl hp (hl.trans hi)
    exact ⟨j+k, by rwa [orbit_add]⟩

private def evalOrbit (p : ℕ) : ℕ → ℕ
  | 0 => p
  | j+1 => greatest 32 (3*evalOrbit p j+2)

private theorem evalOrbit_eq (p j : ℕ) : evalOrbit p j = orbit p j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [evalOrbit, greatest_spec, ih, orbit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The first strict descent from 66629 is at step nine. -/
theorem nine_steps_attained : Nat.Prime 66629 ∧ orbit 66629 9 = 359 ∧
    ∀ j < 9, 66629 ≤ orbit 66629 j := by
  refine ⟨Nat.prime_def_minFac.mpr ⟨by decide, ?_⟩, ?_, ?_⟩
  · rw [← least_spec]
    decide +kernel
  · rw [← evalOrbit_eq]
    decide +kernel
  · intro j hj
    rw [← evalOrbit_eq]
    interval_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
/-- The first strict descent from 17869 is at step eleven. -/
theorem eleven_steps_attained : orbit 17869 11 = 619 ∧
    ∀ j < 11, 17869 ≤ orbit 17869 j := by
  constructor
  · rw [← evalOrbit_eq]
    decide +kernel
  · intro j hj
    rw [← evalOrbit_eq]
    interval_cases j <;> decide +kernel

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

theorem factor_eq (m i : ℕ) :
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
open A083557Cofactors (modulus offset cofactor factor_eq affine_identity odd_window_crossing)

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

/-- On a closed odd orbit the product of the cofactors is 1 modulo 4. -/
theorem cycle_product_mod_four {m L : ℕ} (hm : m % 2 = 1) (h : orbit m L = m) :
    modulus m L % 4 = 1 := by
  have inv (i : ℕ) : modulus m i * orbit m i ≡ m [MOD 4] := by
    induction i with
    | zero => simp [modulus,orbit]; rfl
    | succ i ih =>
      have hodd : orbit m i % 2 = 1 := by
        by_contra hn
        have hz : 2 ∣ orbit m i := by omega
        have he : 2 ∣ modulus m i * orbit m i := dvd_mul_of_dvd_right hz _
        change (modulus m i * orbit m i) % 4 = m % 4 at ih
        omega
      have he : 3*orbit m i+2 ≡ orbit m i [MOD 4] := by
        change _ % 4 = _ % 4
        omega
      rw [modulus,Nat.mul_assoc,factor_eq]
      exact (he.mul_left _).trans ih
  have he := inv L
  rw [h] at he
  change (modulus m L*m)%4 = m%4 at he
  rw [Nat.mul_mod] at he
  rcases (show m%4=1 ∨ m%4=3 by omega) with h1 | h3
  · rw [h1] at he; omega
  · rw [h3] at he; omega

private theorem product_not_three (m i : ℕ) : modulus m i % 3 ≠ 0 := by
  suffices hd : ¬ 3 ∣ modulus m i by
    simpa only [Nat.dvd_iff_mod_eq_zero] using hd
  induction i with
  | zero => change ¬ 3 ∣ 1; decide
  | succ i ih =>
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with hp | hc
    · exact ih hp
    · have hd := hc.trans (dvd_mul_right (cofactor m i) (orbit m (i+1)))
      rw [factor_eq] at hd
      omega

private def capAt (b i : ℕ) := (3*b+2)^i / b^i

private abbrev cap := capAt 10000

/-- The product estimate with an arbitrary positive lower bound for the cycle minimum. -/
private theorem prefix_cap_at {b m : ℕ} (hp : 0 < b) (hb : b ≤ m) (hs : ∀ i, m ≤ orbit m i) (i : ℕ) :
    modulus m i ≤ capAt b i := by
  have weighted (j : ℕ) : b^j * modulus m j * orbit m j ≤ (3*b+2)^j * m := by
    induction j with
    | zero => simp [modulus,orbit]
    | succ j ih =>
      have ho := hb.trans (hs j)
      have he : b*(3*orbit m j+2) ≤ (3*b+2)*orbit m j := by nlinarith
      calc
        _ = (b^j * modulus m j) * (b*(cofactor m j * orbit m (j+1))) := by
          rw [modulus,pow_succ]; ring
        _ ≤ (b^j * modulus m j) * ((3*b+2) * orbit m j) := by
          rw [factor_eq]; exact Nat.mul_le_mul_left _ he
        _ = (3*b+2) * (b^j * modulus m j * orbit m j) := by ring
        _ ≤ (3*b+2) * ((3*b+2)^j * m) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  have hle := (Nat.mul_le_mul_left (b^i * modulus m i) (hs i)).trans (weighted i)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < b^i)).mpr
  rw [Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hle (by omega)

private theorem prefix_dvd (m i L : ℕ) (hi : i ≤ L) : modulus m i ∣ modulus m L := by
  induction L with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact dvd_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hl
    · exact dvd_refl _
    · exact dvd_trans (ih (by omega)) (dvd_mul_right _ _)

/-- Enumerate divisors in pairs, with the smaller member at most sqrt D. -/
private def divisors (D : ℕ) : List ℕ :=
  (List.range (D.sqrt+1)).flatMap fun k =>
    if k ≠ 0 ∧ D % k = 0 then [k,D/k] else []

private theorem mem_divisors {D q : ℕ} (hD : 0 < D) (hq : q ∣ D) : q ∈ divisors D := by
  obtain ⟨r,he⟩ := hq
  have hpos : 0 < q ∧ 0 < r := by
    constructor <;> by_contra! hz <;> simp_all
  have insert (k : ℕ) (hk : 0 < k) (hs : k ≤ D.sqrt) (hd : k ∣ D) :
      k ∈ divisors D ∧ D/k ∈ divisors D := by
    have hlist : k ∈ List.range (D.sqrt+1) := List.mem_range.mpr (by omega)
    have hc : k ≠ 0 ∧ D%k=0 := ⟨hk.ne',Nat.mod_eq_zero_of_dvd hd⟩
    constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨k,hlist,by simp [hc]⟩
  rcases Nat.le_sqrt_of_eq_mul he with hs|hs
  · exact (insert q hpos.1 hs ⟨r,he⟩).1
  · have hd : r ∣ D := ⟨q,by rw [he,Nat.mul_comm]⟩
    have hh := (insert r hpos.2 hs hd).2
    simpa [he,Nat.mul_div_cancel _ hpos.2] using hh

/-- A descent excludes a cycle minimum. At the last step also test the return. -/
private def discarded (m : ℕ) : ℕ → ℕ → Bool
  | 0, x => x != m
  | k+1,x => if x < m then true else discarded m k (FiniteBasin.greatest 32 (3*x+2))

private theorem survives {m L : ℕ} (hr : orbit m L = m) (hs : ∀ i, m ≤ orbit m i)
    (k i : ℕ) (he : i+k=L) : discarded m k (orbit m i) = false := by
  induction k generalizing i with
  | zero => simp_all [discarded]
  | succ k ih =>
    simp only [discarded,if_neg (hs i).not_gt,FiniteBasin.greatest_spec]
    exact ih (i+1) (by omega)

private def leaf (L gap a : ℕ) : Bool :=
  a % gap != 0 || decide (a/gap < 10000) || discarded (a/gap) L (a/gap)

/-- P and A are the prefix product and affine offset. With k interior
prefixes left, the next prefix has index L-k. -/
private def paths (L gap : ℕ) (ds : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,p,a => leaf L gap (3*a+2*p)
  | k+1,p,a => ds.all fun q => if p ∣ q ∧ q ≤ cap (L-(k+1)) then
      paths L gap ds k q (3*a+2*p) else true

private theorem paths_sound {m L D gap : ℕ} (hb : 10000 ≤ m) (hr : orbit m L = m)
    (hs : ∀ i, m ≤ orbit m i) (hD : D = modulus m L) (hg : 0 < gap)
    (ha : offset m L = gap*m) (k i : ℕ) (hi : i+k+1=L) :
    paths L gap (divisors D) k (modulus m i) (offset m i) ≠ true := by
  induction k generalizing i with
  | zero =>
    have e : i+1=L := by omega
    change leaf L gap (offset m (i+1)) ≠ true
    rw [e,ha]
    have hv := survives hr hs L 0 (by omega)
    change discarded m L m = false at hv
    simp [leaf,Nat.mul_div_cancel_left _ hg, hv, Nat.not_lt_of_ge hb]
  | succ k ih =>
    intro hall
    have hdiv := prefix_dvd m (i+1) L (by omega)
    have hmem := mem_divisors (D := D) (hD ▸ A083557Cofactors.modulus_pos m L) (hD ▸ hdiv)
    have hx := List.all_eq_true.mp hall (modulus m (i+1)) hmem
    have hidx : L-(k+1)=i+1 := by omega
    have hc : modulus m i ∣ modulus m (i+1) ∧ modulus m (i+1) ≤ cap (L-(k+1)) :=
      ⟨dvd_mul_right _ _, hidx ▸ prefix_cap_at (by decide : 0 < 10000) hb hs (i+1)⟩
    simp only [if_pos hc] at hx
    exact ih (i+1) (by omega) hx

private def checkGap (L j : ℕ) : Bool :=
  let D := 3^L + j+1
  if D % 4 = 1 ∧ D % 3 ≠ 0 then paths L (j+1) (divisors D) (L-1) 1 0 else true

private def gapChecks (b L : ℕ) : Bool :=
  (List.range (capAt b L - 3^L)).all (checkGap L)

/-- For positive L, test whether every closed walk of length L visits a value below 10000. -/
def noLargeReturn (L : ℕ) : Bool := gapChecks 10000 L

private theorem minimum_below_bound {b m L : ℕ} (hbound : 10000 ≤ b)
    (hL : 0 < L) (h : orbit m L = m) (ht : gapChecks b L = true) :
    ∃ t, (orbit m t).Prime ∧ (∀ j, orbit m t ≤ orbit (orbit m t) j) ∧ orbit m t < b := by
  obtain ⟨t,hp,hs,hcross⟩ := minimum_crosses hL h
  let c := orbit m t
  have hr : orbit c L = c := period_shift h t
  refine ⟨t,hp,hs,?_⟩
  by_contra! hb
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  let D := modulus c L
  have hcap := prefix_cap_at (by omega : 0 < b) hb hs L
  change 3^L < D at hcross
  change D ≤ capAt b L at hcap
  let j := D - 3^L - 1
  have he : 3^L+j+1 = D := by dsimp only [j]; omega
  have hj : j ∈ List.range (capAt b L - 3^L) := List.mem_range.mpr (by dsimp only [j]; omega)
  have hv := List.all_eq_true.mp ht j hj
  change (if (3^L+j+1)%4=1 ∧ (3^L+j+1)%3≠0 then paths L (j+1) (divisors (3^L+j+1)) (L-1) 1 0 else true) = true at hv
  rw [he,if_pos (And.intro (cycle_product_mod_four ho hr) (product_not_three c L))] at hv
  have eqn := affine_identity c L
  rw [hr] at eqn
  change D*c = 3^L*c + offset c L at eqn
  rw [← he, Nat.add_assoc, Nat.add_mul] at eqn
  have ha : offset c L = (j+1)*c := by omega
  exact paths_sound (hbound.trans hb) hr hs rfl (by omega : 0 < j+1) ha (L-1) 0 (by omega) hv

private theorem certified_small {m L : ℕ} (hL : 0 < L) (h : orbit m L = m)
    (ht : noLargeReturn L = true) : ∃ t, 0 < orbit m t ∧ orbit m t < 10000 := by
  obtain ⟨t, hp, _, hb⟩ := minimum_below_bound (b := 10000) le_rfl hL h ht
  exact ⟨t, hp.pos, hb⟩

private theorem discarded_false_spec (c i k : ℕ)
    (h : discarded c k (orbit c i) = false) :
    orbit c (i+k) = c ∧ ∀ j, i ≤ j → j ≤ i+k → c ≤ orbit c j := by
  induction k generalizing i with
  | zero =>
    have he : orbit c i = c := by simpa [discarded] using h
    refine ⟨by simpa using he, ?_⟩
    intro j hlo hhi
    have : j = i := by omega
    simp [this, he]
  | succ k ih =>
    by_cases hlo : orbit c i < c
    · simp [discarded, hlo] at h
    · simp only [discarded, if_neg hlo, FiniteBasin.greatest_spec] at h
      obtain ⟨he, hm⟩ := ih (i+1) h
      refine ⟨by rwa [show i+k.succ = (i+1)+k by omega], ?_⟩
      intro j h₁ h₂
      rcases Nat.eq_or_lt_of_le h₁ with rfl | hj
      · exact Nat.le_of_not_gt hlo
      · exact hm j (by omega) (by omega)

private theorem failed_path_witness (L gap : ℕ) (ds : List ℕ) (k p a : ℕ)
    (h : paths L gap ds k p a = false) :
    ∃ c, 10000 ≤ c ∧ orbit c L = c ∧ ∀ j ≤ L, c ≤ orbit c j := by
  induction k generalizing p a with
  | zero =>
    let c := (3*a+2*p)/gap
    simp only [paths, leaf, Bool.or_eq_false_iff] at h
    have hb : 10000 ≤ c ∧ discarded c L c = false :=
      ⟨by simpa [c] using h.1.2, h.2⟩
    obtain ⟨he, hm⟩ := discarded_false_spec c 0 L hb.2
    exact ⟨c, hb.1, by simpa using he, fun j hj => hm j (Nat.zero_le _) (by simpa using hj)⟩
  | succ k ih =>
    obtain ⟨q, _, hq⟩ := List.all_eq_false.mp h
    by_cases hq' : p ∣ q ∧ q ≤ cap (L-(k+1))
    · exact ih q (3*a+2*p) (by simpa [hq'] using hq)
    · simp [hq'] at hq

/-- At every positive length, failure gives an actual orbit returning to its
minimum c ≥ 10000, and every such orbit makes the test fail. -/
theorem noLargeReturn_eq_false_iff (L : ℕ) (hL : 0 < L) :
    noLargeReturn L = false ↔
      ∃ c, 10000 ≤ c ∧ orbit c L = c ∧ ∀ j ≤ L, c ≤ orbit c j := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := List.all_eq_false.mp h
    let D := 3^L+j+1
    change ¬ (if D%4=1 ∧ D%3≠0 then
      paths L (j+1) (divisors D) (L-1) 1 0 else true) = true at hj
    by_cases hd : D%4=1 ∧ D%3≠0
    · apply failed_path_witness L (j+1) (divisors D) (L-1) 1 0
      simpa [hd] using hj
    · simp [hd] at hj
  · rintro ⟨c, hb, hr, hm⟩
    cases ht : noLargeReturn L with
    | false => rfl
    | true =>
      obtain ⟨t, _, hs⟩ := certified_small hL hr ht
      rw [← Nat.div_add_mod t L, orbit_add, orbit_mul c L (t/L) hr] at hs
      have := hm (t%L) (Nat.mod_lt t hL).le
      omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem blocks14 (q : Fin 14) :
    (List.range 32).all (fun r => checkGap 14 (32*q.val+r)) = true := by
  fin_cases q <;> decide +kernel

private theorem check14 : gapChecks 100000 14 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hcount : capAt 100000 14 - 3^14 = 446 := by decide +kernel
  have hj' := List.mem_range.mp hj
  rw [hcount] at hj'
  let q : Fin 14 := ⟨j/32, by omega⟩
  have hr : j%32 ∈ List.range 32 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (blocks14 q) (j%32) hr
  simpa only [q, Nat.div_add_mod] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem hits_marker_fourteen {m L : ℕ} (hL : 0 < L) (h14 : L ≤ 14) (hr : orbit m L = m) :
    ∃ t, orbit m t = 2 ∨ orbit m t = 5 ∨ orbit m t = 167 := by
  by_cases h8 : L ≤ 8
  · exact hits_marker hL h8 hr
  have lo : 9 ≤ L := by omega
  have hc : gapChecks 100000 L = true := by
    rcases Nat.eq_or_lt_of_le h14 with rfl | hlt
    · exact check14
    · interval_cases L <;> decide +kernel
  obtain ⟨t, hp, _, hb⟩ := minimum_below_bound (by decide : 10000 ≤ 100000) hL hr hc
  obtain ⟨i,hi⟩ := FiniteBasin.reaches_cycle_below_100000 _ hp.pos hb
  exact ⟨t+i,by rwa [orbit_add]⟩

/-- Across every natural starting value, the only positive returns through
fourteen steps are those of the fixed point and multiples of the five-cycle. -/
theorem short_return_through_fourteen (m L : ℕ) (hL : 0 < L) (h14 : L ≤ 14) :
    orbit m L = m ↔ m = 2 ∨
      (5 ∣ L ∧ (m = 167 ∨ m = 503 ∨ m = 1511 ∨ m = 907 ∨ m = 389)) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := hits_marker_fourteen hL h14 h
    have hs := period_shift h t
    obtain ⟨s,hu⟩ := rotate_back hL h t
    rcases ht with h2 | h5 | h167
    · rw [h2,fixed_two] at hu
      exact Or.inl hu.symm
    · rw [h5] at hs
      interval_cases L <;> exact absurd hs (by decide +kernel)
    · rw [h167] at hs hu
      have hd : 5 ∣ L := by
        interval_cases L <;> first | decide | exact absurd hs (by decide +kernel)
      refine Or.inr ⟨hd,?_⟩
      rw [show s = 5*(s/5)+s%5 by omega,orbit_add,
        orbit_mul _ _ _ cyc_167] at hu
      rw [← hu]
      generalize he : s%5 = r
      have hr : r < 5 := by omega
      interval_cases r <;> decide +kernel
  · rintro (rfl | ⟨⟨k,rfl⟩,hm⟩)
    · exact fixed_two L
    · apply orbit_mul m 5 k
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem short_return_through_thirteen (m L : ℕ) (hL : 0 < L) (h13 : L ≤ 13) :
    orbit m L = m ↔ m = 2 ∨
      (5 ∣ L ∧ (m = 167 ∨ m = 503 ∨ m = 1511 ∨ m = 907 ∨ m = 389)) :=
  short_return_through_fourteen m L hL (by omega)

theorem short_return_through_twelve (m L : ℕ) (hL : 0 < L) (h12 : L ≤ 12) :
    orbit m L = m ↔ m = 2 ∨
      (5 ∣ L ∧ (m = 167 ∨ m = 503 ∨ m = 1511 ∨ m = 907 ∨ m = 389)) :=
  short_return_through_thirteen m L hL (by omega)

/-- The original eight-step statement follows from the longer classification. -/
theorem short_return_iff (m L : ℕ) (hL : 0 < L) (h8 : L ≤ 8) :
    orbit m L = m ↔ m = 2 ∨
      (L = 5 ∧ (m = 167 ∨ m = 503 ∨ m = 1511 ∨ m = 907 ∨ m = 389)) := by
  have hd : 5 ∣ L ↔ L = 5 := by omega
  simpa only [hd] using short_return_through_twelve m L hL (by omega)

end A083557ShortCycles

#print axioms A083557ShortCycles.cycle_product_mod_four
#print axioms A083557ShortCycles.cycle_minimum_bound
#print axioms A083557ShortCycles.short_return_iff
#print axioms A083557ShortCycles.short_return_through_twelve
#print axioms A083557ShortCycles.short_return_through_thirteen
#print axioms A083557ShortCycles.noLargeReturn_eq_false_iff

#print axioms A083557ShortCycles.short_return_through_fourteen
#print axioms A083557ShortCycles.FiniteBasin.prime_descends_below_100000
#print axioms A083557ShortCycles.FiniteBasin.nine_steps_attained
#print axioms A083557ShortCycles.FiniteBasin.descends_below_100000
#print axioms A083557ShortCycles.FiniteBasin.eleven_steps_attained
#print axioms A083557ShortCycles.FiniteBasin.reaches_cycle_below_100000
