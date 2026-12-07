import OMAReductions.R_oeis_a209312_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a209312_R1.H1` (`2 < n ≤ 3000` case of OEIS A209312).

For each `3 ≤ n ≤ 3000`, we exhibit a certified practical number `p < n` such that either
`n - p` and `n + p` are both certified prime (using trial division up to `53`, valid up to
`3480 < 59^2`), or `n - p` and `n + p` are both certified practical via Stewart's
prime-power factorization criterion (`practical_mul_prime_pow`).
-/

namespace OeisA209312H1

open OMA.S_oeis_a209312

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def sp1 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private def smallPrimes : List ℕ := sp0 ++ sp1

private def firstDiv (ps : List ℕ) (m : ℕ) : Option ℕ :=
  match ps with
  | [] => none
  | p :: rest => if m % p = 0 then some p else firstDiv rest m

private def isPrimeFast (m : ℕ) : Bool :=
  if m ≤ 1 then false
  else
    match firstDiv smallPrimes m with
    | none => true
    | some p => p == m

private def isPrime120 (q : ℕ) : Bool :=
  Nat.ble 2 q && Nat.ble q 120 &&
  match firstDiv [2, 3, 5, 7] q with
  | none => true
  | some p => p == q

private lemma sp0_prime : ∀ p ∈ sp0, Nat.Prime p := by decide
private lemma sp1_prime : ∀ p ∈ sp1, Nat.Prime p := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact sp0_prime p h
  · exact sp1_prime p h

private lemma small4_prime : ∀ p ∈ ([2, 3, 5, 7] : List ℕ), Nat.Prime p := by decide
private lemma small4_le10 : ∀ d : ℕ, 2 ≤ d → d ≤ 10 → Nat.Prime d → d ∈ ([2, 3, 5, 7] : List ℕ) := by decide

private def checkSmallSpan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let d := lo + n
    (!(firstDiv [2, 3, 5, 7, 11] d).isNone || (d ∈ smallPrimes)) && checkSmallSpan lo n

private lemma smallSpan0 : checkSmallSpan 12 25 = true := by rfl
private lemma smallSpan1 : checkSmallSpan 37 22 = true := by rfl

private lemma firstDiv_none {ps : List ℕ} {m : ℕ} (h : firstDiv ps m = none) :
    ∀ p ∈ ps, ¬ p ∣ m := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp [firstDiv, hq] at h
    · simp only [firstDiv, hq, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact fun hd => hq (Nat.dvd_iff_mod_eq_zero.mp hd)
      · exact ih h p hp_rest

private lemma firstDiv_some {ps : List ℕ} {m p : ℕ} (h : firstDiv ps m = some p) :
    p ∈ ps ∧ p ∣ m := by
  induction ps with
  | nil => simp [firstDiv] at h
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp only [firstDiv, hq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hq⟩
    · simp only [firstDiv, hq, ↓reduceIte] at h
      obtain ⟨hm, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hd⟩

private lemma checkSmallSpan_spec : ∀ lo n d : ℕ,
    checkSmallSpan lo n = true → lo ≤ d → d < lo + n →
    (firstDiv [2, 3, 5, 7, 11] d = none → d ∈ smallPrimes) := by
  intro lo n
  induction n with
  | zero => intro d _ h1 h2; omega
  | succ n ih =>
    intro d hchk h1 h2 hnone
    simp only [checkSmallSpan, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hchk
    by_cases hd : d = lo + n
    · subst hd
      rcases hchk.1 with hnot | hmem
      · simp [hnone] at hnot
      · exact hmem
    · exact ih d hchk.2 h1 (by omega) hnone

private lemma smallPrimes_le11 : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → Nat.Prime d → d ∈ smallPrimes := by decide

private lemma smallPrimes_complete : ∀ d : ℕ, 2 ≤ d → d ≤ 58 → Nat.Prime d → d ∈ smallPrimes := by
  intro d hd2 hd58 hp
  by_cases h11 : d ≤ 11
  · exact smallPrimes_le11 d hd2 h11 hp
  · have hnone : firstDiv [2, 3, 5, 7, 11] d = none := by
      cases hfd : firstDiv [2, 3, 5, 7, 11] d with
      | none => rfl
      | some p =>
        obtain ⟨hmem, hdvd⟩ := firstDiv_some hfd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | heq
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases s0 : d < 37
    · exact checkSmallSpan_spec 12 25 d smallSpan0 (by omega) s0 hnone
    · exact checkSmallSpan_spec 37 22 d smallSpan1 (by omega) (by omega) hnone

private lemma isPrimeFast_sound {m : ℕ} (hm : m ≤ 3480) (h : isPrimeFast m = true) :
    m.Prime := by
  by_cases hm1 : m ≤ 1
  · simp [isPrimeFast, hm1] at h
  · simp only [isPrimeFast, show ¬ m ≤ 1 by omega, ↓reduceIte] at h
    cases hfd : firstDiv smallPrimes m with
    | none =>
      have hno := firstDiv_none hfd
      by_contra hnp
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hle : m.minFac ≤ 58 := by
        by_contra hgt
        have h59 : 59 ≤ m.minFac := by omega
        have : 59 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h59 2
        omega
      exact hno m.minFac (smallPrimes_complete m.minFac hp.two_le hle hp) (Nat.minFac_dvd m)
    | some p =>
      rw [hfd] at h
      simp only [beq_iff_eq] at h
      obtain ⟨hmem, _⟩ := firstDiv_some hfd
      rw [← h]
      exact smallPrimes_prime p hmem

private lemma isPrime120_sound {q : ℕ} (h : isPrime120 q = true) : q.Prime := by
  simp only [isPrime120, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨hq2, hq120⟩, hrest⟩
  cases hfd : firstDiv [2, 3, 5, 7] q with
  | none =>
    have hno := firstDiv_none hfd
    by_contra hnp
    have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
    have hle : q.minFac ≤ 10 := by
      by_contra hgt
      have h11 : 11 ≤ q.minFac := by omega
      have : 11 ^ 2 ≤ q.minFac ^ 2 := Nat.pow_le_pow_left h11 2
      omega
    exact hno q.minFac (small4_le10 q.minFac hp.two_le hle hp) (Nat.minFac_dvd q)
  | some p =>
    rw [hfd] at hrest
    simp only [beq_iff_eq] at hrest
    obtain ⟨hmem, _⟩ := firstDiv_some hfd
    rw [← hrest]
    exact small4_prime p hmem

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e + p ^ (e + 1)

private lemma geomSum_eq (p e : ℕ) : geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [geomSum, Finset.sum_range_succ, ih]

private lemma geomSum_succ_alt (p n : ℕ) : geomSum p (n + 1) = 1 + p * geomSum p n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    calc
      geomSum p (n + 2) = geomSum p (n + 1) + p ^ (n + 2) := rfl
      _ = (1 + p * geomSum p n) + p * p ^ (n + 1) := by rw [ih]; ring
      _ = 1 + p * (geomSum p n + p ^ (n + 1)) := by ring
      _ = 1 + p * geomSum p (n + 1) := by rfl

private lemma pow_le_geom_succ (p S n : ℕ) (hp : p ≤ S + 1) :
    p ^ (n + 1) ≤ S * geomSum p n + 1 := by
  induction n with
  | zero => simpa [geomSum] using hp
  | succ n ih =>
    calc
      p ^ (n + 2) = p * p ^ (n + 1) := by ring
      _ ≤ p * (S * geomSum p n + 1) := Nat.mul_le_mul_left p ih
      _ = S * (p * geomSum p n) + p := by ring
      _ ≤ S * (p * geomSum p n) + (S + 1) := by omega
      _ = S * (1 + p * geomSum p n) + 1 := by ring
      _ = S * geomSum p (n + 1) + 1 := by rw [geomSum_succ_alt]

private lemma practical_one : Practical 1 := by
  refine ⟨by decide, fun k hk => ?_⟩
  have hsum : (∑ d ∈ (1 : ℕ).divisors, d) = 1 := by decide
  rw [hsum] at hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private def layer (m p n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).biUnion fun i => m.divisors.image (· * p ^ i)

private lemma layer_subset {m p e n : ℕ} (hm : 0 < m) (hp : p.Prime) (hne : n ≤ e) :
    layer m p n ⊆ (m * p ^ e).divisors := by
  intro x hx
  simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
  rcases hx with ⟨i, hi, d, hd, rfl⟩
  exact Nat.mem_divisors.mpr
    ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hd) (Nat.pow_dvd_pow p (by omega)),
     (Nat.mul_pos hm (pow_pos hp.pos e)).ne'⟩

private lemma layer_disjoint {m p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) (n : ℕ) :
    Disjoint (layer m p n) (m.divisors.image (· * p ^ (n + 1))) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
  rcases hx1 with ⟨i, hi, d₁, hd₁, h1⟩
  rcases hx2 with ⟨d₂, hd₂, h2⟩
  have h_eq : d₁ * p ^ i = (d₂ * p ^ (n + 1 - i)) * p ^ i := by
    calc
      d₁ * p ^ i = x := h1
      _ = d₂ * p ^ (n + 1) := h2.symm
      _ = d₂ * (p ^ (n + 1 - i) * p ^ i) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = (d₂ * p ^ (n + 1 - i)) * p ^ i := by ring
  have hd_eq : d₁ = d₂ * p ^ (n + 1 - i) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos i) h_eq
  have hp_dvd_pow : p ∣ p ^ (n + 1 - i) := dvd_pow_self p (by omega)
  have hp_dvd_d1 : p ∣ d₁ := hd_eq ▸ dvd_mul_of_dvd_right hp_dvd_pow d₂
  exact hndvd (hp_dvd_d1.trans (Nat.dvd_of_mem_divisors hd₁))

private lemma layer_covers {m p S : ℕ} (hm : Practical m) (hS : ∑ d ∈ m.divisors, d = S)
    (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) :
    ∀ n k : ℕ, k ≤ S * geomSum p n → ∃ s ⊆ layer m p n, ∑ x ∈ s, x = k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hkS : k ≤ S := by simpa [geomSum] using hk
    obtain ⟨s, hs, hsum⟩ := hm.2 k (hS ▸ hkS)
    refine ⟨s, fun x hx => ?_, hsum⟩
    simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨0, by omega, x, hs hx, by simp⟩
  | succ n ih =>
    intro k hk
    let T := S * geomSum p n
    let P := p ^ (n + 1)
    have hP_pos : 0 < P := pow_pos hp.pos (n + 1)
    have hT_eq : S * geomSum p (n + 1) = T + S * P := by
      change S * (geomSum p n + P) = S * geomSum p n + S * P
      ring
    have hk' : k ≤ T + S * P := hT_eq ▸ hk
    let q := min S (k / P)
    let r := k - q * P
    have hq_le : q ≤ S := min_le_left _ _
    have hqp_le : q * P ≤ k := by
      by_cases hdiv : k / P ≤ S
      · have hq : q = k / P := min_eq_right hdiv
        rw [hq]
        exact Nat.div_mul_le_self k P
      · have hq : q = S := min_eq_left (by omega)
        rw [hq]
        exact le_trans (Nat.mul_le_mul_right P (by omega : S ≤ k / P)) (Nat.div_mul_le_self k P)
    have hpow_le : P ≤ T + 1 := pow_le_geom_succ p S n hle
    have hr_le : r ≤ T := by
      by_cases hdiv : k / P ≤ S
      · have hq : q = k / P := min_eq_right hdiv
        have hdm := Nat.div_add_mod k P
        have hmod : k % P < P := Nat.mod_lt k hP_pos
        dsimp [r]
        rw [hq]
        rw [mul_comm P (k / P)] at hdm
        omega
      · have hq : q = S := min_eq_left (by omega)
        dsimp [r]
        rw [hq]
        omega
    obtain ⟨s₀, hs₀, hsum₀⟩ := hm.2 q (hS ▸ hq_le)
    obtain ⟨s₁, hs₁, hsum₁⟩ := ih r hr_le
    let s₀' := s₀.image (· * P)
    have hs₀' : s₀' ⊆ m.divisors.image (· * P) := Finset.image_subset_image hs₀
    have hdisj : Disjoint s₁ s₀' := (layer_disjoint hp hndvd n).mono hs₁ hs₀'
    refine ⟨s₁ ∪ s₀', ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx0
      · have hmem := hs₁ hx1
        simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨i, hi, d, hd, hdx⟩
        exact ⟨i, by omega, d, hd, hdx⟩
      · have hmem := hs₀' hx0
        simp only [layer, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hmem ⊢
        rcases hmem with ⟨d, hd, hdx⟩
        exact ⟨n + 1, by omega, d, hd, hdx⟩
    · rw [Finset.sum_union hdisj, hsum₁]
      have hinj : Function.Injective (· * P) := fun a b hab => Nat.eq_of_mul_eq_mul_right hP_pos hab
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab), ← Finset.sum_mul, hsum₀]
      omega

private lemma practical_mul_prime_pow {m p e S : ℕ} (hm : Practical m)
    (hS : ∑ d ∈ m.divisors, d = S) (hp : p.Prime) (hndvd : ¬ p ∣ m) (hle : p ≤ S + 1) :
    Practical (m * p ^ e) ∧ ∑ d ∈ (m * p ^ e).divisors, d = S * geomSum p e := by
  have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
  have hsum : ∑ d ∈ (m * p ^ e).divisors, d = S * geomSum p e := by
    rw [hcop.sum_divisors_mul, Nat.sum_divisors_prime_pow hp, hS, geomSum_eq]
  refine ⟨⟨Nat.mul_pos hm.1 (pow_pos hp.pos e), fun k hk => ?_⟩, hsum⟩
  obtain ⟨s, hs, hksum⟩ := layer_covers hm hS hp hndvd hle e k (hsum ▸ hk)
  exact ⟨s, hs.trans (layer_subset hm.1 hp le_rfl), hksum⟩

private def checkPracAux (m S : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], target => m == target
  | (p, e) :: rest, target =>
    isPrime120 p && Nat.ble 1 e && !(m % p == 0) && Nat.ble p (S + 1) &&
      checkPracAux (m * p ^ e) (S * geomSum p e) rest target

private def checkPrac (target : ℕ) (cs : List (ℕ × ℕ)) : Bool :=
  checkPracAux 1 1 cs target

private lemma checkPracAux_sound : ∀ (cs : List (ℕ × ℕ)) (m S target : ℕ),
    Practical m → (∑ d ∈ m.divisors, d = S) →
    checkPracAux m S cs target = true → Practical target := by
  intro cs
  induction cs with
  | nil =>
    intro m S target hm _ h
    simp only [checkPracAux, beq_iff_eq] at h
    exact h ▸ hm
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    intro m S target hm hS h
    simp only [checkPracAux, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
    rcases h with ⟨⟨⟨⟨hp120, he1⟩, hmod⟩, hple⟩, hrest⟩
    have hp : p.Prime := isPrime120_sound hp120
    have hndvd : ¬ p ∣ m := fun hd => by simp [Nat.dvd_iff_mod_eq_zero.mp hd] at hmod
    obtain ⟨hm', hS'⟩ := practical_mul_prime_pow hm hS hp hndvd hple (e := e)
    exact ih (m * p ^ e) (S * geomSum p e) target hm' hS' hrest

private lemma checkPrac_sound (target : ℕ) (cs : List (ℕ × ℕ))
    (h : checkPrac target cs = true) : Practical target :=
  checkPracAux_sound cs 1 1 target practical_one (by decide) h

private inductive WitEntry where
  | prime (p : ℕ) (cp : List (ℕ × ℕ))
  | prac (p : ℕ) (cp ca cb : List (ℕ × ℕ))

private def checkWitEntry (n : ℕ) : WitEntry → Bool
  | .prime p cp =>
    Nat.ble (p + 1) n && Nat.ble (n + p) 3480 &&
    checkPrac p cp && isPrimeFast (n - p) && isPrimeFast (n + p)
  | .prac p cp ca cb =>
    Nat.ble (p + 1) n &&
    checkPrac p cp && checkPrac (n - p) ca && checkPrac (n + p) cb

private lemma checkWitEntry_sound (n : ℕ) (w : WitEntry) (h : checkWitEntry n w = true) :
    0 < a n := by
  have hpos : ∃ p, P n p := by
    cases w with
    | prime p cp =>
      simp only [checkWitEntry, Bool.and_eq_true, Nat.ble_eq] at h
      rcases h with ⟨⟨⟨⟨hpn, hbd⟩, hcp⟩, ha⟩, hb⟩
      refine ⟨p, checkPrac_sound p cp hcp, by omega, Or.inl ⟨?_, ?_⟩⟩
      · exact isPrimeFast_sound (by omega) ha
      · exact isPrimeFast_sound (by omega) hb
    | prac p cp ca cb =>
      simp only [checkWitEntry, Bool.and_eq_true, Nat.ble_eq] at h
      rcases h with ⟨⟨⟨hpn, hcp⟩, hca⟩, hcb⟩
      exact ⟨p, checkPrac_sound p cp hcp, by omega,
        Or.inr ⟨checkPrac_sound (n - p) ca hca, checkPrac_sound (n + p) cb hcb⟩⟩
  rcases hpos with ⟨p, hp⟩
  have hfin : ({t : ℕ | P n t} : Set ℕ).Finite :=
    (Finset.finite_toSet (Finset.range n)).subset fun t ht => Finset.mem_range.mpr ht.2.1
  exact (Set.ncard_pos hfin).mpr ⟨p, hp⟩

private def checkWitSpan (lo : ℕ) : List WitEntry → Bool
  | [] => true
  | w :: ws => checkWitEntry lo w && checkWitSpan (lo + 1) ws

private lemma checkWitSpan_sound (lo : ℕ) (ws : List WitEntry)
    (h : checkWitSpan lo ws = true) :
    ∀ n, lo ≤ n → n < lo + ws.length → 0 < a n := by
  induction ws generalizing lo with
  | nil => intro n h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n h1 h2
    simp only [checkWitSpan, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hcur : n = lo
    · subst hcur; exact checkWitEntry_sound n w h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private def wits0 : List WitEntry := [
  .prac 1 [] [(2, 1)] [(2, 2)],
  .prime 1 [],
  .prime 2 [(2, 1)],
  .prime 1 [],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 2)] [(2, 2), (3, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 3)] [(2, 2), (3, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prime 1 [],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1)] [(2, 4)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1)] [(2, 2), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4)] [(2, 3), (3, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1)] [(2, 3), (3, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1)] [(2, 2), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 1)] [(2, 2), (7, 1)],
  .prime 4 [(2, 2)]
]

private lemma wits0_ok : checkWitSpan 3 wits0 = true := by rfl

private lemma wits0_len : wits0.length = 25 := by rfl

private def wits1 : List WitEntry := [
  .prac 4 [(2, 2)] [(2, 3), (3, 1)] [(2, 5)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 1)] [(2, 2), (3, 2)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 5)] [(2, 2), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5)] [(2, 3), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2)] [(2, 3), (5, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 5)] [(2, 4), (3, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1)] [(2, 4), (3, 1)],
  .prime 2 [(2, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1)] [(2, 6)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1)] [(2, 1), (3, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1)] [(2, 4), (5, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1)] [(2, 3), (7, 1)]
]

private lemma wits1_ok : checkWitSpan 28 wits1 = true := by rfl

private lemma wits1_len : wits1.length = 25 := by rfl

private def wits2 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1)] [(2, 2), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1)] [(2, 6)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 3), (7, 1)] [(2, 2), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1)] [(2, 6)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1)] [(2, 3), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1)] [(2, 3), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 6)] [(2, 3), (3, 2)],
  .prime 2 [(2, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1)] [(2, 2), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 6 [(2, 1), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 1)] [(2, 7)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2)] [(2, 4), (5, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits2_ok : checkWitSpan 53 wits2 = true := by rfl

private lemma wits2_len : wits2.length = 25 := by rfl

private def wits3 : List WitEntry := [
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 2)] [(2, 2), (3, 1), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2)] [(2, 3), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 4), (5, 1)] [(2, 2), (3, 1), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (5, 1)] [(2, 3), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (7, 1)] [(2, 3), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1)] [(2, 5), (3, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1)] [(2, 5), (3, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1)] [(2, 5), (3, 1)],
  .prime 4 [(2, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (11, 1)] [(2, 2), (5, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (11, 1)] [(2, 3), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 5), (3, 1)] [(2, 2), (5, 2)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 5), (3, 1)] [(2, 3), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 []
]

private lemma wits3_ok : checkWitSpan 78 wits3 = true := by rfl

private lemma wits3_len : wits3.length = 25 := by rfl

private def wits4 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 2)] [(2, 2), (3, 3)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 3), (13, 1)] [(2, 2), (3, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3)] [(2, 4), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 3), (13, 1)] [(2, 3), (3, 1), (5, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3)] [(2, 3), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (7, 1)] [(2, 3), (3, 1), (5, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 3), (5, 1)] [(2, 2), (7, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (7, 1)] [(2, 7)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (13, 1)] [(2, 2), (5, 1), (7, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (5, 1)] [(2, 7)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (5, 1)] [(2, 2), (3, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits4_ok : checkWitSpan 103 wits4 = true := by rfl

private lemma wits4_len : wits4.length = 25 := by rfl

private def wits5 : List WitEntry := [
  .prac 16 [(2, 4)] [(2, 4), (7, 1)] [(2, 4), (3, 2)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 7)] [(2, 2), (3, 1), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (5, 1)] [(2, 4), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 7)] [(2, 2), (5, 1), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1), (11, 1)] [(2, 2), (5, 1), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (5, 1)] [(2, 5), (5, 1)],
  .prime 32 [(2, 5)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (7, 1)] [(2, 4), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (11, 1)] [(2, 2), (3, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 1)] [(2, 4), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 2), (5, 1), (7, 1)] [(2, 2), (3, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2)] [(2, 5), (5, 1)]
]

private lemma wits5_ok : checkWitSpan 128 wits5 = true := by rfl

private lemma wits5_len : wits5.length = 25 := by rfl

private def wits6 : List WitEntry := [
  .prime 4 [(2, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 4), (7, 1)] [(2, 2), (7, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 2)] [(2, 1), (3, 4)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (13, 1)] [(2, 5), (5, 1)],
  .prime 8 [(2, 3)],
  .prac 16 [(2, 4)] [(2, 4), (3, 2)] [(2, 4), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (13, 1)] [(2, 3), (3, 1), (7, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 5), (5, 1)] [(2, 3), (3, 1), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 4), (7, 1)] [(2, 2), (5, 1), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (5, 1)] [(2, 4), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (7, 1)] [(2, 3), (5, 2)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (7, 1)] [(2, 4), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (7, 1)] [(2, 2), (3, 2), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 5), (5, 1)] [(2, 6), (3, 1)],
  .prime 4 [(2, 2)]
]

private lemma wits6_ok : checkWitSpan 153 wits6 = true := by rfl

private lemma wits6_len : wits6.length = 25 := by rfl

private def wits7 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 4), (11, 1)] [(2, 2), (3, 2), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 1), (7, 1)] [(2, 5), (7, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 4), (11, 1)] [(2, 6), (3, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (5, 1)] [(2, 6), (3, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 2), (3, 2), (5, 1)] [(2, 2), (7, 2)],
  .prime 8 [(2, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 5), (5, 1)] [(2, 2), (5, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 6), (3, 1)] [(2, 2), (7, 2)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 6), (3, 1)] [(2, 3), (5, 2)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 2)] [(2, 2), (3, 1), (17, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (5, 2)] [(2, 2), (3, 1), (17, 1)]
]

private lemma wits7_ok : checkWitSpan 178 wits7 = true := by rfl

private lemma wits7_len : wits7.length = 25 := by rfl

private def wits8 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 2)] [(2, 4), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (17, 1)] [(2, 4), (13, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 3), (5, 2)] [(2, 3), (3, 3)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (17, 1)] [(2, 3), (3, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (13, 1)] [(2, 3), (3, 3)],
  .prime 16 [(2, 4)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (13, 1)] [(2, 2), (5, 1), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (13, 1)] [(2, 5), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 3)] [(2, 2), (5, 1), (11, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 3), (3, 3)] [(2, 5), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (11, 1)] [(2, 5), (7, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (11, 1)] [(2, 2), (3, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 5), (7, 1)] [(2, 2), (3, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits8_ok : checkWitSpan 203 wits8 = true := by rfl

private lemma wits8_len : wits8.length = 25 := by rfl

private def wits9 : List WitEntry := [
  .prime 1 [],
  .prime 48 [(2, 4), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 2)] [(2, 2), (5, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 5), (7, 1)] [(2, 4), (3, 1), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (19, 1)] [(2, 4), (3, 1), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 16 [(2, 4)] [(2, 2), (5, 1), (11, 1)] [(2, 2), (3, 2), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (5, 1), (11, 1)] [(2, 8)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (7, 1)] [(2, 2), (5, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 2), (3, 1), (19, 1)] [(2, 2), (5, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (5, 1)] [(2, 2), (3, 2), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (5, 1)] [(2, 8)],
  .prime 8 [(2, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (11, 1)] [(2, 3), (5, 1), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (5, 1)] [(2, 3), (3, 1), (11, 1)]
]

private lemma wits9_ok : checkWitSpan 228 wits9 = true := by rfl

private lemma wits9_len : wits9.length = 25 := by rfl

private def wits10 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (7, 1)] [(2, 8)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (7, 1)] [(2, 2), (5, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 8)] [(2, 2), (5, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 8)] [(2, 3), (3, 1), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (13, 1)] [(2, 3), (3, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 8)] [(2, 4), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (13, 1)] [(2, 4), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (11, 1)] [(2, 4), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (11, 1)] [(2, 3), (5, 1), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 4), (17, 1)] [(2, 2), (3, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (17, 1)] [(2, 3), (5, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits10_ok : checkWitSpan 253 wits10 = true := by rfl

private lemma wits10_len : wits10.length = 25 := by rfl

private def wits11 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (23, 1)] [(2, 3), (5, 1), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 4), (17, 1)] [(2, 5), (3, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 54 [(2, 1), (3, 3)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (7, 1)] [(2, 5), (3, 2)],
  .prime 8 [(2, 3)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (11, 1)] [(2, 5), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (23, 1)] [(2, 2), (3, 1), (5, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (17, 1)] [(2, 2), (7, 1), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (7, 1)] [(2, 4), (19, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 2)] [(2, 2), (3, 1), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 2)] [(2, 4), (19, 1)],
  .prime 16 [(2, 4)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 8)] [(2, 2), (5, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 2)] [(2, 1), (3, 2), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 2)] [(2, 4), (19, 1)]
]

private lemma wits11_ok : checkWitSpan 278 wits11 = true := by rfl

private lemma wits11_len : wits11.length = 25 := by rfl

private def wits12 : List WitEntry := [
  .prime 64 [(2, 6)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1), (5, 2)] [(2, 2), (7, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 4), (19, 1)] [(2, 2), (7, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (19, 1)] [(2, 3), (3, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (11, 1)] [(2, 3), (3, 1), (13, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (11, 1)] [(2, 6), (5, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (13, 1)] [(2, 6), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (13, 1)] [(2, 2), (3, 4)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (19, 1)] [(2, 4), (3, 1), (7, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 6), (5, 1)] [(2, 2), (3, 4)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (13, 1)] [(2, 4), (3, 1), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 4), (17, 1)] [(2, 2), (5, 1), (19, 1)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits12_ok : checkWitSpan 303 wits12 = true := by rfl

private lemma wits12_len : wits12.length = 25 := by rfl

private def wits13 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 6), (5, 1)] [(2, 4), (3, 1), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 4)] [(2, 4), (3, 1), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 2), (3, 4)] [(2, 2), (5, 1), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (19, 1)] [(2, 2), (7, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (11, 1)] [(2, 1), (3, 2), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 1), (7, 1)] [(2, 2), (5, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 6), (5, 1)] [(2, 3), (3, 2), (5, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (7, 1)] [(2, 2), (3, 1), (29, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (17, 1)] [(2, 2), (3, 1), (29, 1)],
  .prime 8 [(2, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (17, 1)] [(2, 5), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (29, 1)] [(2, 5), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (5, 1), (17, 1)] [(2, 2), (7, 1), (13, 1)]
]

private lemma wits13_ok : checkWitSpan 328 wits13 = true := by rfl

private lemma wits13_len : wits13.length = 25 := by rfl

private def wits14 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (29, 1)] [(2, 3), (3, 2), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 5), (11, 1)] [(2, 3), (3, 2), (5, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (11, 1)] [(2, 2), (7, 1), (13, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 5), (11, 1)] [(2, 4), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 2), (5, 1)] [(2, 2), (7, 1), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (5, 1)] [(2, 4), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (13, 1)] [(2, 4), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 5), (11, 1)] [(2, 7), (3, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (17, 1)] [(2, 4), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 2), (7, 1), (13, 1)] [(2, 2), (5, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (23, 1)] [(2, 2), (5, 1), (19, 1)],
  .prime 8 [(2, 3)],
  .prac 8 [(2, 3)] [(2, 4), (23, 1)] [(2, 7), (3, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits14_ok : checkWitSpan 353 wits14 = true := by rfl

private lemma wits14_len : wits14.length = 25 := by rfl

private def wits15 : List WitEntry := [
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 2), (5, 1)] [(2, 2), (3, 2), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (23, 1)] [(2, 3), (7, 2)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (19, 1)] [(2, 7), (3, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (7, 1)] [(2, 1), (3, 1), (5, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (19, 1)] [(2, 3), (7, 2)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 4 [(2, 2)] [(2, 7), (3, 1)] [(2, 3), (7, 2)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 7), (3, 1)] [(2, 2), (3, 2), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 7), (3, 1)] [(2, 4), (5, 2)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 3), (7, 2)] [(2, 2), (3, 2), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 2)] [(2, 4), (5, 2)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (11, 1)] [(2, 4), (5, 2)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 3), (7, 2)] [(2, 3), (3, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (11, 1)] [(2, 3), (3, 1), (17, 1)]
]

private lemma wits15_ok : checkWitSpan 378 wits15 = true := by rfl

private lemma wits15_len : wits15.length = 25 := by rfl

private def wits16 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (5, 2)] [(2, 3), (3, 1), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (13, 1)] [(2, 6), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (5, 2)] [(2, 5), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (19, 1)] [(2, 3), (5, 1), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (17, 1)] [(2, 5), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (17, 1)] [(2, 2), (3, 1), (5, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (5, 2)] [(2, 4), (3, 3)],
  .prime 16 [(2, 4)],
  .prac 2 [(2, 1)] [(2, 5), (13, 1)] [(2, 2), (3, 1), (5, 1), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 1), (19, 1)] [(2, 4), (29, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (13, 1)] [(2, 4), (3, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (7, 1)] [(2, 4), (3, 3)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits16_ok : checkWitSpan 403 wits16 = true := by rfl

private lemma wits16_len : wits16.length = 25 := by rfl

private def wits17 : List WitEntry := [
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (13, 1)] [(2, 3), (5, 1), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 2)] [(2, 2), (5, 1), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 2)] [(2, 2), (7, 1), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 4), (3, 3)] [(2, 3), (5, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 1), (7, 1)] [(2, 3), (3, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 3)] [(2, 6), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (7, 1), (13, 1)] [(2, 3), (5, 1), (13, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (11, 1)] [(2, 6), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 5), (13, 1)] [(2, 2), (7, 1), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (11, 1)] [(2, 3), (3, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 3)] [(2, 2), (3, 2), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 6), (7, 1)] [(2, 3), (3, 1), (19, 1)]
]

private lemma wits17_ok : checkWitSpan 428 wits17 = true := by rfl

private lemma wits17_len : wits17.length = 25 := by rfl

private def wits18 : List WitEntry := [
  .prime 4 [(2, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (7, 1)] [(2, 2), (5, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (5, 2)] [(2, 1), (3, 1), (7, 1), (11, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 1), (19, 1)] [(2, 2), (5, 1), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (19, 1)] [(2, 4), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (23, 1)] [(2, 2), (3, 2), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 4), (29, 1)] [(2, 2), (3, 2), (13, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 2), (5, 1), (23, 1)] [(2, 2), (7, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (29, 1)] [(2, 2), (7, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (13, 1)] [(2, 2), (7, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (13, 1)] [(2, 5), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (19, 1)] [(2, 4), (31, 1)],
  .prime 80 [(2, 4), (5, 1)]
]

private lemma wits18_ok : checkWitSpan 453 wits18 = true := by rfl

private lemma wits18_len : wits18.length = 25 := by rfl

private def wits19 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (17, 1)] [(2, 5), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (29, 1)] [(2, 4), (31, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (29, 1)] [(2, 2), (5, 3)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 2), (3, 2), (13, 1)] [(2, 2), (5, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (13, 1)] [(2, 3), (3, 2), (7, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 8 [(2, 3)] [(2, 5), (3, 1), (5, 1)] [(2, 4), (31, 1)],
  .prime 2 [(2, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (23, 1)] [(2, 3), (5, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (5, 1)] [(2, 3), (3, 2), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1), (17, 1)] [(2, 9)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (5, 1)] [(2, 9)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 4), (31, 1)] [(2, 2), (5, 3)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 4), (31, 1)] [(2, 3), (3, 2), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 3)] [(2, 3), (3, 2), (7, 1)]
]

private lemma wits19_ok : checkWitSpan 478 wits19 = true := by rfl

private lemma wits19_len : wits19.length = 25 := by rfl

private def wits20 : List WitEntry := [
  .prime 54 [(2, 1), (3, 3)],
  .prac 8 [(2, 3)] [(2, 4), (31, 1)] [(2, 9)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 3)] [(2, 9)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (7, 1)] [(2, 9)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 5), (3, 1), (5, 1)] [(2, 2), (3, 3), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (7, 1)] [(2, 3), (5, 1), (13, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (31, 1)] [(2, 2), (7, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 9)] [(2, 3), (5, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (17, 1)] [(2, 4), (5, 1), (7, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 8 [(2, 3)] [(2, 9)] [(2, 4), (3, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (13, 1)] [(2, 4), (3, 1), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (5, 1), (13, 1)] [(2, 2), (7, 1), (19, 1)],
  .prime 36 [(2, 2), (3, 2)]
]

private lemma wits20_ok : checkWitSpan 503 wits20 = true := by rfl

private lemma wits20_len : wits20.length = 25 := by rfl

private def wits21 : List WitEntry := [
  .prac 16 [(2, 4)] [(2, 9)] [(2, 5), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 1), (11, 1)] [(2, 2), (7, 1), (19, 1)],
  .prime 32 [(2, 5)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (13, 1)] [(2, 5), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (11, 1)] [(2, 2), (3, 3), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 1), (19, 1)] [(2, 2), (3, 3), (5, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (19, 1)] [(2, 5), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (11, 1)] [(2, 3), (3, 1), (23, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3), (5, 1)] [(2, 5), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (11, 1)] [(2, 4), (5, 1), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (5, 1)] [(2, 3), (3, 1), (23, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (17, 1)] [(2, 3), (3, 1), (23, 1)],
  .prime 8 [(2, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (13, 1)] [(2, 2), (5, 1), (29, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (13, 1)] [(2, 1), (3, 2), (31, 1)]
]

private lemma wits21_ok : checkWitSpan 528 wits21 = true := by rfl

private lemma wits21_len : wits21.length = 25 := by rfl

private def wits22 : List WitEntry := [
  .prime 54 [(2, 1), (3, 3)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 3)] [(2, 5), (19, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (23, 1)] [(2, 4), (5, 1), (7, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (7, 1), (13, 1)] [(2, 1), (3, 1), (5, 1), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 5), (17, 1)] [(2, 6), (3, 2)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (17, 1)] [(2, 2), (5, 1), (29, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (31, 1)] [(2, 1), (3, 1), (5, 1), (19, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 9)] [(2, 2), (5, 1), (31, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (7, 1)] [(2, 6), (3, 2)],
  .prime 48 [(2, 4), (3, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 5), (17, 1)] [(2, 3), (3, 1), (5, 2)],
  .prime 4 [(2, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (19, 1)] [(2, 3), (7, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 2), (31, 1)] [(2, 1), (3, 3), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits22_ok : checkWitSpan 553 wits22 = true := by rfl

private lemma wits22_len : wits22.length = 25 := by rfl

private def wits23 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 6), (3, 2)] [(2, 2), (5, 1), (29, 1)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (5, 1), (7, 1)] [(2, 3), (3, 1), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (3, 2)] [(2, 2), (3, 1), (7, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (29, 1)] [(2, 2), (3, 1), (7, 2)],
  .prime 8 [(2, 3)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (7, 1), (19, 1)] [(2, 7), (5, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (3, 2)] [(2, 3), (3, 1), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 1), (7, 1)] [(2, 2), (5, 1), (31, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 16 [(2, 4)] [(2, 6), (3, 2)] [(2, 5), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 2)] [(2, 3), (3, 1), (5, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 2), (5, 1), (29, 1)] [(2, 2), (3, 2), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (5, 1), (29, 1)] [(2, 3), (7, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 4), (5, 1), (7, 1)] [(2, 2), (7, 1), (23, 1)]
]

private lemma wits23_ok : checkWitSpan 578 wits23 = true := by rfl

private lemma wits23_len : wits23.length = 25 := by rfl

private def wits24 : List WitEntry := [
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (5, 2)] [(2, 5), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (5, 2)] [(2, 2), (3, 2), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (5, 2)] [(2, 3), (7, 1), (11, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 5), (19, 1)] [(2, 2), (3, 2), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 5), (19, 1)] [(2, 3), (7, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (17, 1)] [(2, 3), (7, 1), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (17, 1)] [(2, 2), (5, 1), (31, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (11, 1)] [(2, 4), (3, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (31, 1)] [(2, 4), (3, 1), (13, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 5), (19, 1)] [(2, 7), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (19, 1)] [(2, 2), (7, 1), (23, 1)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits24_ok : checkWitSpan 603 wits24 = true := by rfl

private lemma wits24_len : wits24.length = 25 := by rfl

private def wits25 : List WitEntry := [
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (11, 1)] [(2, 7), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (17, 1)] [(2, 3), (3, 4)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (13, 1)] [(2, 7), (5, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 4), (5, 2)] [(2, 2), (7, 1), (31, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (13, 1)] [(2, 3), (3, 4)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (7, 1), (17, 1)] [(2, 5), (5, 2)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 1), (31, 1)] [(2, 2), (3, 1), (5, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 7), (5, 1)] [(2, 3), (3, 4)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (23, 1)] [(2, 3), (3, 4)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 2), (5, 1), (7, 1)] [(2, 1), (3, 2), (37, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (31, 1)] [(2, 3), (5, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 8 [(2, 3)] [(2, 2), (7, 1), (23, 1)] [(2, 2), (3, 1), (5, 1), (11, 1)]
]

private lemma wits25_ok : checkWitSpan 628 wits25 = true := by rfl

private lemma wits25_len : wits25.length = 25 := by rfl

private def wits26 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 4)] [(2, 2), (3, 1), (5, 1), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 16 [(2, 4)] [(2, 7), (5, 1)] [(2, 5), (3, 1), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (11, 1)] [(2, 2), (5, 2), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1), (23, 1)] [(2, 3), (5, 1), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 3), (3, 4)] [(2, 3), (5, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (11, 1)] [(2, 5), (3, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 7), (5, 1)] [(2, 3), (3, 1), (29, 1)],
  .prime 8 [(2, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 7), (5, 1)] [(2, 2), (5, 2), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (5, 1), (11, 1)] [(2, 2), (3, 2), (19, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (7, 1), (23, 1)] [(2, 6), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 5), (3, 1), (7, 1)] [(2, 3), (5, 1), (17, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits26_ok : checkWitSpan 653 wits26 = true := by rfl

private lemma wits26_len : wits26.length = 25 := by rfl

private def wits27 : List WitEntry := [
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (7, 1)] [(2, 2), (3, 2), (19, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (3, 1), (5, 1), (11, 1)] [(2, 2), (5, 2), (7, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 2 [(2, 1)] [(2, 3), (5, 1), (17, 1)] [(2, 2), (3, 2), (19, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (7, 1)] [(2, 3), (3, 1), (29, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (23, 1)] [(2, 3), (7, 1), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (17, 1)] [(2, 3), (3, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (19, 1)] [(2, 3), (3, 1), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 2), (3, 2), (19, 1)] [(2, 2), (5, 2), (7, 1)],
  .prime 16 [(2, 4)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 2), (5, 1), (23, 1)] [(2, 5), (29, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (23, 1)] [(2, 1), (3, 3), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 3), (3, 1), (29, 1)] [(2, 2), (5, 2), (7, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (29, 1)] [(2, 6), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (5, 2), (7, 1)] [(2, 6), (11, 1)]
]

private lemma wits27_ok : checkWitSpan 678 wits27 = true := by rfl

private lemma wits27_len : wits27.length = 25 := by rfl

private def wits28 : List WitEntry := [
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (5, 1), (17, 1)] [(2, 3), (7, 1), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 1), (29, 1)] [(2, 6), (13, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (13, 1)] [(2, 1), (3, 1), (7, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (17, 1)] [(2, 2), (5, 1), (37, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 8 [(2, 3)] [(2, 6), (11, 1)] [(2, 4), (3, 2), (5, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 3), (13, 1)] [(2, 1), (3, 1), (11, 2)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (11, 1)] [(2, 3), (7, 1), (13, 1)],
  .prime 16 [(2, 4)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (5, 2), (7, 1)] [(2, 5), (23, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (17, 1)] [(2, 1), (3, 1), (11, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (11, 1)] [(2, 2), (5, 1), (37, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 4), (3, 2), (5, 1)] [(2, 3), (7, 1), (13, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 1), (3, 3), (13, 1)] [(2, 1), (3, 1), (5, 3)],
  .prime 84 [(2, 2), (3, 1), (7, 1)]
]

private lemma wits28_ok : checkWitSpan 703 wits28 = true := by rfl

private lemma wits28_len : wits28.length = 25 := by rfl

private def wits29 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (5, 1)] [(2, 5), (23, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (7, 1)] [(2, 3), (5, 1), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (13, 1)] [(2, 5), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (7, 1), (13, 1)] [(2, 2), (5, 1), (37, 1)],
  .prime 8 [(2, 3)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1), (13, 1)] [(2, 3), (3, 1), (31, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 5), (23, 1)] [(2, 2), (5, 1), (37, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (23, 1)] [(2, 3), (3, 1), (31, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (37, 1)] [(2, 3), (3, 1), (31, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 16 [(2, 4)] [(2, 3), (7, 1), (13, 1)] [(2, 3), (5, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (5, 1), (17, 1)] [(2, 2), (7, 1), (29, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 2), (5, 1), (37, 1)] [(2, 2), (3, 3), (7, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (31, 1)] [(2, 2), (3, 3), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (31, 1)] [(2, 3), (5, 1), (19, 1)]
]

private lemma wits29_ok : checkWitSpan 728 wits29 = true := by rfl

private lemma wits29_len : wits29.length = 25 := by rfl

private def wits30 : List WitEntry := [
  .prime 20 [(2, 2), (5, 1)],
  .prac 390 [(2, 1), (3, 1), (5, 1), (13, 1)] [(2, 2), (7, 1), (13, 1)] [(2, 3), (11, 1), (13, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (31, 1)] [(2, 8), (3, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3), (7, 1)] [(2, 3), (5, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 1), (37, 1)] [(2, 2), (3, 1), (5, 1), (13, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (7, 1)] [(2, 8), (3, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (19, 1)] [(2, 8), (3, 1)],
  .prime 4 [(2, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 2), (7, 1)] [(2, 6), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 3), (7, 1)] [(2, 2), (3, 1), (5, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (37, 1)] [(2, 5), (5, 2)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (19, 1)] [(2, 4), (7, 2)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 8), (3, 1)] [(2, 2), (3, 1), (5, 1), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 8 [(2, 3)] [(2, 8), (3, 1)] [(2, 4), (7, 2)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits30_ok : checkWitSpan 753 wits30 = true := by rfl

private lemma wits30_len : wits30.length = 25 := by rfl

private def wits31 : List WitEntry := [
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 5), (23, 1)] [(2, 2), (5, 1), (41, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 8), (3, 1)] [(2, 3), (3, 2), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1), (13, 1)] [(2, 4), (7, 2)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 16 [(2, 4)] [(2, 8), (3, 1)] [(2, 5), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (13, 1)] [(2, 3), (3, 2), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 4), (7, 2)] [(2, 3), (3, 2), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (19, 1)] [(2, 2), (5, 1), (41, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (7, 2)] [(2, 5), (5, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (7, 1), (13, 1)] [(2, 2), (5, 1), (43, 1)],
  .prime 112 [(2, 4), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (11, 1)] [(2, 5), (5, 2)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 1), (13, 1)] [(2, 4), (3, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (7, 2)] [(2, 4), (3, 1), (17, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (7, 2)] [(2, 2), (5, 1), (41, 1)]
]

private lemma wits31_ok : checkWitSpan 778 wits31 = true := by rfl

private lemma wits31_len : wits31.length = 25 := by rfl

private def wits32 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (19, 1)] [(2, 1), (3, 4), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (5, 2)] [(2, 2), (7, 1), (29, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (5, 2)] [(2, 4), (3, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 2), (11, 1)] [(2, 6), (13, 1)],
  .prime 16 [(2, 4)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (29, 1)] [(2, 4), (3, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 1), (29, 1)] [(2, 2), (5, 1), (41, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 1), (17, 1)] [(2, 2), (5, 1), (41, 1)],
  .prime 8 [(2, 3)],
  .prac 8 [(2, 3)] [(2, 2), (7, 1), (29, 1)] [(2, 2), (3, 2), (23, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (41, 1)] [(2, 2), (3, 2), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (41, 1)] [(2, 6), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits32_ok : checkWitSpan 803 wits32 = true := by rfl

private lemma wits32_len : wits32.length = 25 := by rfl

private def wits33 : List WitEntry := [
  .prime 1 [],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (23, 1)] [(2, 6), (13, 1)],
  .prime 8 [(2, 3)],
  .prac 32 [(2, 5)] [(2, 5), (5, 2)] [(2, 5), (3, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (23, 1)] [(2, 3), (3, 1), (5, 1), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 6), (13, 1)] [(2, 3), (3, 1), (5, 1), (7, 1)],
  .prime 16 [(2, 4)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 7), (5, 1)] [(2, 2), (7, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 1), (41, 1)] [(2, 2), (5, 1), (43, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 2), (7, 1), (23, 1)] [(2, 4), (5, 1), (13, 1)],
  .prime 16 [(2, 4)],
  .prac 16 [(2, 4)] [(2, 2), (3, 2), (23, 1)] [(2, 2), (5, 1), (43, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (23, 1)] [(2, 5), (3, 3)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 16 [(2, 4)] [(2, 6), (13, 1)] [(2, 5), (3, 3)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (13, 1)] [(2, 2), (7, 1), (31, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (5, 1), (7, 1)] [(2, 5), (3, 3)]
]

private lemma wits33_ok : checkWitSpan 828 wits33 = true := by rfl

private lemma wits33_len : wits33.length = 25 := by rfl

private def wits34 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (29, 1)] [(2, 7), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 6), (13, 1)] [(2, 4), (5, 1), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 48 [(2, 4), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (5, 1), (7, 1)] [(2, 4), (5, 1), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (43, 1)] [(2, 5), (3, 3)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (43, 1)] [(2, 2), (7, 1), (31, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 5), (3, 3)] [(2, 2), (7, 1), (31, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (3, 1), (5, 1), (7, 1)] [(2, 7), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (11, 1), (13, 1)] [(2, 1), (3, 2), (7, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 3)] [(2, 4), (5, 1), (11, 1)],
  .prime 64 [(2, 6)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (31, 1)] [(2, 4), (5, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (29, 1)] [(2, 1), (3, 2), (7, 2)],
  .prime 90 [(2, 1), (3, 2), (5, 1)]
]

private lemma wits34_ok : checkWitSpan 853 wits34 = true := by rfl

private lemma wits34_len : wits34.length = 25 := by rfl

private def wits35 : List WitEntry := [
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (5, 1), (43, 1)] [(2, 7), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 5), (3, 3)] [(2, 7), (7, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (5, 1), (11, 1)] [(2, 3), (3, 1), (37, 1)],
  .prime 2 [(2, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (41, 1)] [(2, 3), (7, 1), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (11, 1)] [(2, 7), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (43, 1)] [(2, 3), (5, 1), (23, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (37, 1)] [(2, 7), (7, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (37, 1)] [(2, 2), (3, 2), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (5, 1), (11, 1)] [(2, 4), (3, 1), (19, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 2 [(2, 1)] [(2, 7), (7, 1)] [(2, 2), (3, 2), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (37, 1)] [(2, 4), (3, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (7, 1), (29, 1)] [(2, 5), (31, 1)]
]

private lemma wits35_ok : checkWitSpan 878 wits35 = true := by rfl

private lemma wits35_len : wits35.length = 25 := by rfl

private def wits36 : List WitEntry := [
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 7), (7, 1)] [(2, 4), (3, 1), (19, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (5, 2)] [(2, 4), (3, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 7), (7, 1)] [(2, 3), (5, 1), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (31, 1)] [(2, 3), (7, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 2), (5, 2)] [(2, 2), (3, 1), (7, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 1), (43, 1)] [(2, 3), (11, 2)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (19, 1)] [(2, 3), (5, 1), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (19, 1)] [(2, 2), (3, 1), (7, 1), (11, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (19, 1)] [(2, 5), (29, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 2 [(2, 1)] [(2, 3), (5, 1), (23, 1)] [(2, 2), (3, 1), (7, 1), (11, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (23, 1)] [(2, 5), (29, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (7, 1), (11, 1)] [(2, 5), (29, 1)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits36_ok : checkWitSpan 903 wits36 = true := by rfl

private lemma wits36_len : wits36.length = 25 := by rfl

private def wits37 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (23, 1)] [(2, 3), (3, 2), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1), (11, 1)] [(2, 3), (3, 2), (13, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 4 [(2, 2)] [(2, 5), (29, 1)] [(2, 3), (3, 2), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (7, 1), (31, 1)] [(2, 3), (5, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 16 [(2, 4)] [(2, 3), (5, 1), (23, 1)] [(2, 3), (7, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 7), (7, 1)] [(2, 2), (5, 1), (7, 2)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (29, 1)] [(2, 3), (7, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (7, 1), (11, 1)] [(2, 6), (3, 1), (5, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (13, 1)] [(2, 3), (7, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (7, 1), (31, 1)] [(2, 10)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (13, 1)] [(2, 6), (3, 1), (5, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (23, 1)] [(2, 2), (5, 1), (7, 2)],
  .prime 32 [(2, 5)],
  .prac 16 [(2, 4)] [(2, 3), (3, 2), (13, 1)] [(2, 3), (11, 2)]
]

private lemma wits37_ok : checkWitSpan 928 wits37 = true := by rfl

private lemma wits37_len : wits37.length = 25 := by rfl

private def wits38 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 2), (13, 1)] [(2, 2), (3, 5)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (17, 1)] [(2, 6), (3, 1), (5, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 4), (5, 1), (11, 1)] [(2, 2), (7, 1), (37, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1), (17, 1)] [(2, 3), (11, 2)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 522 [(2, 1), (3, 2), (29, 1)] [(2, 3), (5, 1), (11, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 4 [(2, 2)] [(2, 6), (3, 1), (5, 1)] [(2, 3), (11, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (3, 1), (5, 1)] [(2, 2), (3, 5)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 3), (7, 1), (17, 1)] [(2, 3), (3, 1), (41, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 3), (11, 2)] [(2, 2), (3, 5)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (3, 1), (5, 1)] [(2, 3), (3, 1), (41, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (11, 2)] [(2, 2), (5, 1), (7, 2)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 2), (3, 5)] [(2, 2), (5, 1), (7, 2)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits38_ok : checkWitSpan 953 wits38 = true := by rfl

private lemma wits38_len : wits38.length = 25 := by rfl

private def wits39 : List WitEntry := [
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 5)] [(2, 3), (3, 1), (41, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (11, 2)] [(2, 5), (31, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (7, 2)] [(2, 3), (3, 1), (41, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 3), (11, 2)] [(2, 3), (5, 3)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (7, 2)] [(2, 5), (31, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (41, 1)] [(2, 5), (31, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 5)] [(2, 4), (3, 2), (7, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (41, 1)] [(2, 3), (5, 3)],
  .prime 16 [(2, 4)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (17, 1)] [(2, 2), (7, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 5), (31, 1)] [(2, 3), (5, 3)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 378 [(2, 1), (3, 3), (7, 1)] [(2, 2), (5, 1), (31, 1)] [(2, 5), (43, 1)],
  .prime 32 [(2, 5)],
  .prac 8 [(2, 3)] [(2, 5), (31, 1)] [(2, 4), (3, 2), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 2), (5, 1), (11, 1)] [(2, 1), (3, 1), (13, 2)]
]

private lemma wits39_ok : checkWitSpan 978 wits39 = true := by rfl

private lemma wits39_len : wits39.length = 25 := by rfl

private def wits40 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 3)] [(2, 4), (3, 2), (7, 1)],
  .prime 8 [(2, 3)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 2), (5, 2), (7, 1)] [(2, 5), (41, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 5), (31, 1)] [(2, 10)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (7, 2)] [(2, 4), (5, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 3)] [(2, 10)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 2), (7, 1)] [(2, 2), (3, 1), (5, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (7, 1)] [(2, 10)],
  .prime 4 [(2, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (5, 3)] [(2, 2), (7, 1), (37, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1), (17, 1)] [(2, 10)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 2), (7, 1)] [(2, 4), (5, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (17, 1)] [(2, 3), (3, 1), (43, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits40_ok : checkWitSpan 1003 wits40 = true := by rfl

private lemma wits40_len : wits40.length = 25 := by rfl

private def wits41 : List WitEntry := [
  .prac 4 [(2, 2)] [(2, 10)] [(2, 3), (3, 1), (43, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 10)] [(2, 2), (7, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 3), (3, 1), (43, 1)] [(2, 2), (7, 1), (37, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (43, 1)] [(2, 4), (5, 1), (13, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (37, 1)] [(2, 4), (5, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 1), (37, 1)] [(2, 2), (3, 2), (29, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 4), (5, 1), (13, 1)] [(2, 2), (3, 2), (29, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (43, 1)] [(2, 5), (3, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 5), (31, 1)] [(2, 2), (5, 2), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (13, 1)] [(2, 5), (3, 1), (11, 1)],
  .prime 168 [(2, 3), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (5, 1), (13, 1)] [(2, 3), (7, 1), (19, 1)]
]

private lemma wits41_ok : checkWitSpan 1028 wits41 = true := by rfl

private lemma wits41_len : wits41.length = 25 := by rfl

private def wits42 : List WitEntry := [
  .prime 40 [(2, 3), (5, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 2), (5, 1), (41, 1)] [(2, 3), (7, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (3, 1), (43, 1)] [(2, 3), (3, 3), (5, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (11, 2)] [(2, 2), (7, 1), (41, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 5), (3, 1), (11, 1)] [(2, 3), (7, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (5, 1), (13, 1)] [(2, 6), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 6), (13, 1)] [(2, 2), (5, 2), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (11, 1)] [(2, 3), (3, 3), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 1), (13, 1)] [(2, 2), (5, 2), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1), (19, 1)] [(2, 3), (3, 3), (5, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (3, 1), (11, 1)] [(2, 2), (3, 1), (7, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (19, 1)] [(2, 6), (17, 1)],
  .prime 16 [(2, 4)]
]

private lemma wits42_ok : checkWitSpan 1053 wits42 = true := by rfl

private lemma wits42_len : wits42.length = 25 := by rfl

private def wits43 : List WitEntry := [
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (37, 1)] [(2, 5), (5, 1), (7, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 5), (3, 1), (11, 1)] [(2, 4), (3, 1), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (7, 1), (19, 1)] [(2, 2), (5, 2), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 3), (5, 1)] [(2, 6), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 3), (5, 1)] [(2, 2), (3, 1), (7, 1), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 32 [(2, 5)] [(2, 5), (3, 1), (11, 1)] [(2, 5), (5, 1), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 6), (17, 1)] [(2, 2), (3, 1), (7, 1), (13, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (17, 1)] [(2, 2), (5, 2), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1), (7, 1), (13, 1)] [(2, 2), (5, 2), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1), (13, 1)] [(2, 4), (3, 1), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 3), (5, 1)] [(2, 5), (5, 1), (7, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 2), (5, 2), (11, 1)] [(2, 4), (3, 1), (23, 1)]
]

private lemma wits43_ok : checkWitSpan 1078 wits43 = true := by rfl

private lemma wits43_len : wits43.length = 25 := by rfl

private def wits44 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (7, 1), (13, 1)] [(2, 2), (3, 2), (31, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (19, 1)] [(2, 2), (7, 1), (41, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 2), (5, 2), (11, 1)] [(2, 2), (3, 2), (31, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (23, 1)] [(2, 2), (3, 2), (31, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (23, 1)] [(2, 5), (5, 1), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 10)] [(2, 2), (7, 1), (43, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (37, 1)] [(2, 1), (3, 1), (11, 1), (17, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (31, 1)] [(2, 5), (5, 1), (7, 1)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 2), (11, 1)] [(2, 2), (3, 1), (5, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (31, 1)] [(2, 3), (3, 1), (47, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (5, 1), (7, 1)] [(2, 3), (3, 1), (47, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (7, 1), (37, 1)] [(2, 6), (19, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits44_ok : checkWitSpan 1103 wits44 = true := by rfl

private lemma wits44_len : wits44.length = 25 := by rfl

private def wits45 : List WitEntry := [
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (11, 1), (17, 1)] [(2, 1), (3, 4), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (11, 1)] [(2, 3), (5, 1), (29, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (5, 1), (7, 1)] [(2, 3), (11, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (47, 1)] [(2, 2), (3, 1), (5, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (47, 1)] [(2, 3), (11, 1), (13, 1)],
  .prime 140 [(2, 2), (5, 1), (7, 1)],
  .prac 270 [(2, 1), (3, 3), (5, 1)] [(2, 2), (7, 1), (31, 1)] [(2, 7), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (47, 1)] [(2, 7), (3, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1), (19, 1)] [(2, 3), (11, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1), (5, 1), (19, 1)] [(2, 2), (7, 1), (41, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 3), (11, 1), (13, 1)] [(2, 2), (7, 1), (41, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1), (13, 1)] [(2, 7), (3, 2)],
  .prime 32 [(2, 5)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (41, 1)] [(2, 7), (3, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 []
]

private lemma wits45_ok : checkWitSpan 1128 wits45 = true := by rfl

private lemma wits45_len : wits45.length = 25 := by rfl

private def wits46 : List WitEntry := [
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (41, 1)] [(2, 3), (5, 1), (29, 1)],
  .prime 32 [(2, 5)],
  .prac 4 [(2, 2)] [(2, 7), (3, 2)] [(2, 3), (5, 1), (29, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 1), (19, 1)] [(2, 3), (3, 1), (7, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 3), (11, 1), (13, 1)] [(2, 3), (3, 1), (7, 2)],
  .prime 32 [(2, 5)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 5), (5, 1), (7, 1)] [(2, 2), (7, 1), (43, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 12 [(2, 2), (3, 1)] [(2, 7), (3, 2)] [(2, 3), (3, 1), (7, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1), (41, 1)] [(2, 5), (37, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (29, 1)] [(2, 3), (3, 1), (7, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 7), (3, 2)] [(2, 2), (3, 3), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (29, 1)] [(2, 5), (37, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (11, 1), (13, 1)] [(2, 2), (7, 1), (43, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 7), (3, 2)] [(2, 4), (3, 1), (5, 2)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits46_ok : checkWitSpan 1153 wits46 = true := by rfl

private lemma wits46_len : wits46.length = 25 := by rfl

private def wits47 : List WitEntry := [
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 2), (5, 1), (7, 2)] [(2, 5), (43, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (7, 2)] [(2, 5), (37, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (7, 2)] [(2, 2), (3, 3), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 32 [(2, 5)] [(2, 7), (3, 2)] [(2, 6), (19, 1)],
  .prime 32 [(2, 5)],
  .prac 2 [(2, 1)] [(2, 5), (37, 1)] [(2, 2), (3, 3), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (7, 2)] [(2, 4), (3, 1), (5, 2)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (41, 1)] [(2, 4), (7, 1), (11, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (37, 1)] [(2, 4), (3, 1), (5, 2)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (11, 1)] [(2, 4), (3, 1), (5, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 2), (3, 3), (11, 1)] [(2, 2), (7, 1), (43, 1)],
  .prime 4 [(2, 2)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (7, 1), (37, 1)] [(2, 4), (5, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 5), (37, 1)] [(2, 6), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 1), (5, 2)] [(2, 2), (7, 1), (43, 1)]
]

private lemma wits47_ok : checkWitSpan 1178 wits47 = true := by rfl

private lemma wits47_len : wits47.length = 25 := by rfl

private def wits48 : List WitEntry := [
  .prime 80 [(2, 4), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 5), (37, 1)] [(2, 3), (3, 2), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 3), (11, 1)] [(2, 3), (3, 2), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (5, 2)] [(2, 6), (19, 1)],
  .prime 8 [(2, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 6), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (5, 2)] [(2, 3), (3, 2), (17, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (7, 1), (41, 1)] [(2, 8), (5, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (5, 2)] [(2, 4), (7, 1), (11, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (3, 3), (11, 1)] [(2, 5), (3, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 6), (19, 1)] [(2, 3), (3, 2), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1), (43, 1)] [(2, 3), (5, 1), (31, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (29, 1)] [(2, 1), (3, 1), (5, 1), (41, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 2), (11, 1)] [(2, 3), (13, 2)],
  .prime 4 [(2, 2)]
]

private lemma wits48_ok : checkWitSpan 1203 wits48 = true := by rfl

private lemma wits48_len : wits48.length = 25 := by rfl

private def wits49 : List WitEntry := [
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (17, 1)] [(2, 4), (7, 1), (11, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (17, 1)] [(2, 3), (5, 1), (31, 1)],
  .prime 4 [(2, 2)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 5), (29, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 4), (7, 1), (11, 1)] [(2, 3), (5, 1), (31, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 3), (5, 1), (29, 1)] [(2, 2), (7, 1), (47, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 8 [(2, 3)] [(2, 4), (7, 1), (11, 1)] [(2, 5), (3, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 1), (41, 1)] [(2, 1), (3, 1), (11, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (31, 1)] [(2, 5), (3, 1), (13, 1)],
  .prime 32 [(2, 5)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 3), (7, 1), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (23, 1)] [(2, 1), (3, 1), (11, 1), (19, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 5), (37, 1)] [(2, 2), (7, 1), (47, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (7, 1), (11, 1)] [(2, 3), (3, 1), (53, 1)]
]

private lemma wits49_ok : checkWitSpan 1228 wits49 = true := by rfl

private lemma wits49_len : wits49.length = 25 := by rfl

private def wits50 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (13, 1)] [(2, 2), (3, 2), (5, 1), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 3), (5, 1), (31, 1)] [(2, 3), (3, 1), (53, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 6), (19, 1)] [(2, 2), (5, 2), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (13, 1)] [(2, 3), (3, 1), (53, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 558 [(2, 1), (3, 2), (31, 1)] [(2, 6), (11, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (13, 1)] [(2, 8), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (5, 1), (7, 1)] [(2, 3), (3, 1), (53, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 5), (3, 1), (13, 1)] [(2, 3), (7, 1), (23, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (31, 1)] [(2, 2), (5, 2), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 1), (11, 1), (19, 1)] [(2, 1), (3, 1), (5, 1), (43, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 4), (7, 1), (11, 1)] [(2, 2), (7, 1), (47, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (53, 1)] [(2, 8), (5, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)]
]

private lemma wits50_ok : checkWitSpan 1253 wits50 = true := by rfl

private lemma wits50_len : wits50.length = 25 := by rfl

private def wits51 : List WitEntry := [
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (53, 1)] [(2, 3), (7, 1), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 4), (5, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 8), (5, 1)] [(2, 3), (7, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 6), (17, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 8), (5, 1)] [(2, 4), (3, 4)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (23, 1)] [(2, 4), (3, 4)],
  .prime 4 [(2, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (7, 1), (23, 1)] [(2, 2), (5, 2), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (43, 1)] [(2, 1), (3, 1), (7, 1), (31, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 4)] [(2, 2), (5, 2), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (23, 1)] [(2, 5), (41, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 []
]

private lemma wits51_ok : checkWitSpan 1278 wits51 = true := by rfl

private lemma wits51_len : wits51.length = 25 := by rfl

private def wits52 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 4)] [(2, 5), (41, 1)],
  .prime 2 [(2, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 2), (13, 1)] [(2, 5), (41, 1)],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 2), (5, 2), (13, 1)] [(2, 2), (7, 1), (47, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (7, 1), (41, 1)] [(2, 6), (23, 1)],
  .prime 8 [(2, 3)],
  .prac 32 [(2, 5)] [(2, 8), (5, 1)] [(2, 6), (3, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 5), (41, 1)] [(2, 2), (7, 1), (47, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (41, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)],
  .prime 304 [(2, 4), (19, 1)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 108 [(2, 2), (3, 3)],
  .prac 162 [(2, 1), (3, 4)] [(2, 3), (5, 1), (29, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 2), (7, 1), (47, 1)] [(2, 2), (3, 2), (37, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)] [(2, 2), (3, 2), (37, 1)],
  .prime 96 [(2, 5), (3, 1)]
]

private lemma wits52_ok : checkWitSpan 1303 wits52 = true := by rfl

private lemma wits52_len : wits52.length = 25 := by rfl

private def wits53 : List WitEntry := [
  .prac 16 [(2, 4)] [(2, 5), (41, 1)] [(2, 6), (3, 1), (7, 1)],
  .prime 32 [(2, 5)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (13, 1)] [(2, 4), (5, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)] [(2, 6), (3, 1), (7, 1)],
  .prime 96 [(2, 5), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 1), (47, 1)] [(2, 3), (13, 2)],
  .prime 32 [(2, 5)],
  .prac 16 [(2, 4)] [(2, 3), (3, 1), (5, 1), (11, 1)] [(2, 3), (13, 2)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (37, 1)] [(2, 6), (3, 1), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)] [(2, 4), (5, 1), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 5), (41, 1)] [(2, 2), (7, 3)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (3, 1), (5, 1), (11, 1)] [(2, 3), (3, 2), (19, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 5), (43, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 6), (3, 1), (7, 1)] [(2, 3), (13, 2)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (37, 1)] [(2, 3), (3, 2), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 6), (3, 1), (7, 1)] [(2, 4), (5, 1), (17, 1)]
]

private lemma wits53_ok : checkWitSpan 1328 wits53 = true := by rfl

private lemma wits53_len : wits53.length = 25 := by rfl

private def wits54 : List WitEntry := [
  .prime 56 [(2, 3), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 2), (13, 1)] [(2, 7), (11, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 4 [(2, 2)] [(2, 3), (13, 2)] [(2, 4), (5, 1), (17, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 3), (5, 2), (7, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (13, 2)] [(2, 3), (3, 2), (19, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (3, 1), (7, 1)] [(2, 2), (3, 1), (5, 1), (23, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 4), (5, 1), (17, 1)] [(2, 3), (3, 2), (19, 1)],
  .prime 64 [(2, 6)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (5, 1), (17, 1)] [(2, 2), (7, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (17, 1)] [(2, 5), (43, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 2), (19, 1)] [(2, 2), (7, 3)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (19, 1)] [(2, 5), (43, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 2 [(2, 1)] [(2, 2), (7, 3)] [(2, 5), (43, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 4 [(2, 2)] [(2, 2), (7, 3)] [(2, 2), (3, 1), (5, 1), (23, 1)],
  .prime 4 [(2, 2)]
]

private lemma wits54_ok : checkWitSpan 1353 wits54 = true := by rfl

private lemma wits54_len : wits54.length = 25 := by rfl

private def wits55 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 5), (43, 1)] [(2, 2), (3, 1), (5, 1), (23, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (19, 1)] [(2, 4), (3, 1), (29, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 522 [(2, 1), (3, 2), (29, 1)] [(2, 2), (5, 1), (43, 1)] [(2, 4), (7, 1), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 5), (43, 1)] [(2, 4), (3, 1), (29, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (23, 1)] [(2, 4), (3, 1), (29, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (43, 1)] [(2, 3), (5, 2), (7, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (7, 3)] [(2, 7), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (5, 1), (23, 1)] [(2, 2), (3, 3), (13, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 6), (23, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (29, 1)] [(2, 3), (5, 2), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (29, 1)] [(2, 2), (3, 3), (13, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (29, 1)] [(2, 7), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (5, 2), (7, 1)] [(2, 2), (3, 3), (13, 1)]
]

private lemma wits55_ok : checkWitSpan 1378 wits55 = true := by rfl

private lemma wits55_len : wits55.length = 25 := by rfl

private def wits56 : List WitEntry := [
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 2), (7, 1)] [(2, 7), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3), (13, 1)] [(2, 7), (11, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (5, 2), (7, 1)] [(2, 3), (3, 1), (59, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (13, 1)] [(2, 3), (3, 1), (59, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 7), (11, 1)] [(2, 3), (3, 1), (59, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 3)] [(2, 4), (7, 1), (13, 1)],
  .prime 96 [(2, 5), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 3), (13, 1)] [(2, 2), (3, 1), (7, 1), (17, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (13, 2)] [(2, 2), (7, 1), (53, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 2), (7, 1)] [(2, 5), (3, 2), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (59, 1)] [(2, 2), (3, 1), (7, 1), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 7), (11, 1)] [(2, 5), (3, 2), (5, 1)],
  .prime 2 [(2, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (7, 3)] [(2, 3), (5, 1), (37, 1)],
  .prime 54 [(2, 1), (3, 3)]
]

private lemma wits56_ok : checkWitSpan 1403 wits56 = true := by rfl

private lemma wits56_len : wits56.length = 25 := by rfl

private def wits57 : List WitEntry := [
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 5), (43, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 2 [(2, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 7), (11, 1)] [(2, 4), (7, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1), (17, 1)] [(2, 5), (3, 2), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (59, 1)] [(2, 4), (7, 1), (13, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (7, 3)] [(2, 5), (47, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (7, 1), (17, 1)] [(2, 2), (3, 1), (11, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (5, 2), (7, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 4 [(2, 2)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (3, 1), (59, 1)] [(2, 6), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 2), (5, 1)] [(2, 2), (3, 1), (11, 2)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 2), (5, 1)] [(2, 4), (7, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 4), (5, 1), (17, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 []
]

private lemma wits57_ok : checkWitSpan 1428 wits57 = true := by rfl

private lemma wits57_len : wits57.length = 25 := by rfl

private def wits58 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (11, 2)] [(2, 4), (7, 1), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 5), (3, 2), (5, 1)] [(2, 6), (23, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (11, 2)] [(2, 3), (3, 1), (61, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (7, 1), (13, 1)] [(2, 3), (3, 1), (61, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (5, 2), (13, 1)] [(2, 3), (7, 1), (29, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 6)] [(2, 1), (3, 1), (5, 1), (7, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 4), (7, 1), (11, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (61, 1)] [(2, 6), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (61, 1)] [(2, 2), (3, 2), (41, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (61, 1)] [(2, 3), (5, 1), (37, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 2 [(2, 1)] [(2, 6), (23, 1)] [(2, 2), (3, 2), (41, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 6), (23, 1)] [(2, 3), (5, 1), (37, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits58_ok : checkWitSpan 1453 wits58 = true := by rfl

private lemma wits58_len : wits58.length = 25 := by rfl

private def wits59 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (41, 1)] [(2, 3), (5, 1), (37, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (41, 1)] [(2, 2), (7, 1), (53, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (37, 1)] [(2, 4), (3, 1), (31, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 4), (3, 1), (31, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 3), (11, 1), (17, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (31, 1)] [(2, 3), (11, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (31, 1)] [(2, 2), (3, 1), (5, 3)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (31, 1)] [(2, 5), (47, 1)],
  .prime 196 [(2, 2), (7, 2)],
  .prac 2 [(2, 1)] [(2, 3), (11, 1), (17, 1)] [(2, 2), (3, 1), (5, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1), (17, 1)] [(2, 5), (47, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 3)] [(2, 5), (47, 1)]
]

private lemma wits59_ok : checkWitSpan 1478 wits59 = true := by rfl

private lemma wits59_len : wits59.length = 25 := by rfl

private def wits60 : List WitEntry := [
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (11, 1), (17, 1)] [(2, 3), (3, 3), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 3)] [(2, 3), (3, 3), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (47, 1)] [(2, 3), (3, 3), (7, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (37, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 5), (47, 1)] [(2, 4), (5, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 1386 [(2, 1), (3, 2), (7, 1), (11, 1)] [(2, 7)] [(2, 2), (5, 2), (29, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 3), (3, 3), (7, 1)] [(2, 4), (5, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 3)] [(2, 9), (3, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 5), (47, 1)] [(2, 9), (3, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (47, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (11, 1), (23, 1)] [(2, 1), (3, 2), (5, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 5), (7, 2)],
  .prime 4 [(2, 2)]
]

private lemma wits60_ok : checkWitSpan 1503 wits60 = true := by rfl

private lemma wits60_len : wits60.length = 25 := by rfl

private def wits61 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (19, 1)] [(2, 9), (3, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 3), (7, 1)] [(2, 2), (3, 2), (43, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 5), (47, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (7, 3)] [(2, 5), (53, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 1), (11, 1), (23, 1)] [(2, 1), (3, 1), (7, 1), (37, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 9), (3, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (5, 1), (19, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 9), (3, 1)] [(2, 2), (3, 2), (43, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 4 [(2, 2)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 2), (3, 2), (43, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 5), (59, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 9), (3, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 3), (5, 2), (7, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 9), (3, 1)] [(2, 5), (7, 2)]
]

private lemma wits61_ok : checkWitSpan 1528 wits61 = true := by rfl

private lemma wits61_len : wits61.length = 25 := by rfl

private def wits62 : List WitEntry := [
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (43, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 84 [(2, 2), (3, 1), (7, 1)] [(2, 6), (23, 1)] [(2, 3), (5, 1), (41, 1)],
  .prime 64 [(2, 6)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 6), (19, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (37, 1)] [(2, 1), (3, 3), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 3), (5, 1), (41, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (5, 1), (13, 1)] [(2, 5), (7, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (43, 1)] [(2, 4), (3, 2), (11, 1)],
  .prime 96 [(2, 5), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 2), (3, 1), (7, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 6), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)] [(2, 4), (3, 2), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 7), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 5), (7, 2)] [(2, 4), (3, 2), (11, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits62_ok : checkWitSpan 1553 wits62 = true := by rfl

private lemma wits62_len : wits62.length = 25 := by rfl

private def wits63 : List WitEntry := [
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 3), (29, 1)] [(2, 1), (3, 1), (5, 1), (53, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (5, 1), (13, 1)] [(2, 6), (5, 2)],
  .prime 2 [(2, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 3), (7, 1), (29, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 5), (7, 2)] [(2, 6), (5, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 3), (13, 2)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 84 [(2, 2), (3, 1), (7, 1)] [(2, 5), (47, 1)] [(2, 3), (11, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 2), (11, 1)] [(2, 2), (3, 1), (7, 1), (19, 1)],
  .prime 108 [(2, 2), (3, 3)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (11, 1)] [(2, 6), (5, 2)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 294 [(2, 1), (3, 1), (7, 2)] [(2, 2), (5, 2), (13, 1)] [(2, 5), (59, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 5), (7, 2)] [(2, 3), (7, 1), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (7, 1), (19, 1)] [(2, 6), (5, 2)],
  .prime 2 [(2, 1)],
  .prac 32 [(2, 5)] [(2, 5), (7, 2)] [(2, 5), (3, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 2), (11, 1)] [(2, 2), (3, 4), (5, 1)]
]

private lemma wits63_ok : checkWitSpan 1578 wits63 = true := by rfl

private lemma wits63_len : wits63.length = 25 := by rfl

private def wits64 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (3, 2), (11, 1)] [(2, 3), (7, 1), (29, 1)],
  .prime 4 [(2, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 3), (11, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 4), (5, 1), (19, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (5, 2)] [(2, 3), (7, 1), (29, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (7, 1), (19, 1)] [(2, 5), (3, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 16 [(2, 4)] [(2, 6), (5, 2)] [(2, 5), (3, 1), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 5), (53, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 4), (5, 1)] [(2, 3), (7, 1), (29, 1)],
  .prime 4 [(2, 2)],
  .prac 40 [(2, 3), (5, 1)] [(2, 4), (3, 2), (11, 1)] [(2, 7), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 4), (5, 1)] [(2, 5), (3, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits64_ok : checkWitSpan 1603 wits64 = true := by rfl

private lemma wits64_len : wits64.length = 25 := by rfl

private def wits65 : List WitEntry := [
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (29, 1)] [(2, 5), (3, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 3), (5, 1), (43, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1), (29, 1)] [(2, 3), (5, 1), (41, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 5), (7, 2)] [(2, 2), (5, 2), (17, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 5), (3, 1), (17, 1)] [(2, 3), (5, 1), (41, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 4), (5, 1)] [(2, 3), (3, 2), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 3), (7, 1), (29, 1)] [(2, 3), (3, 2), (23, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 2), (5, 2), (13, 1)] [(2, 6), (31, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (7, 1), (13, 1)] [(2, 1), (3, 1), (5, 2), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 330 [(2, 1), (3, 1), (5, 1), (11, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 3), (13, 1), (19, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (41, 1)] [(2, 3), (3, 2), (23, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (3, 4), (5, 1)] [(2, 4), (3, 1), (5, 1), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (41, 1)] [(2, 7), (13, 1)]
]

private lemma wits65_ok : checkWitSpan 1628 wits65 = true := by rfl

private lemma wits65_len : wits65.length = 25 := by rfl

private def wits66 : List WitEntry := [
  .prime 16 [(2, 4)],
  .prac 726 [(2, 1), (3, 1), (11, 2)] [(2, 5), (29, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 3), (5, 1), (41, 1)] [(2, 3), (11, 1), (19, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 162 [(2, 1), (3, 4)] [(2, 3), (11, 1), (17, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (23, 1)] [(2, 7), (13, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 2), (11, 1)] [(2, 1), (3, 3), (31, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (23, 1)] [(2, 3), (11, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 8), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 72 [(2, 3), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (41, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 8 [(2, 3)] [(2, 7), (13, 1)] [(2, 4), (3, 1), (5, 1), (7, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 2), (23, 1)] [(2, 2), (3, 2), (47, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1), (19, 1)] [(2, 4), (3, 1), (5, 1), (7, 1)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits66_ok : checkWitSpan 1653 wits66 = true := by rfl

private lemma wits66_len : wits66.length = 25 := by rfl

private def wits67 : List WitEntry := [
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 2), (7, 3)] [(2, 6), (31, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 7), (13, 1)] [(2, 5), (53, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 7), (13, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (11, 1), (19, 1)] [(2, 5), (53, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (5, 1), (7, 1)] [(2, 2), (3, 2), (47, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (5, 1), (7, 1)] [(2, 5), (53, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 4), (5, 1), (23, 1)],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 3), (31, 1)] [(2, 1), (3, 2), (5, 1), (19, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (47, 1)] [(2, 5), (53, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (47, 1)] [(2, 2), (5, 2), (17, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (3, 1), (5, 1), (7, 1)] [(2, 3), (5, 1), (43, 1)],
  .prime 8 [(2, 3)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 5), (47, 1)] [(2, 2), (5, 2), (19, 1)]
]

private lemma wits67_ok : checkWitSpan 1678 wits67 = true := by rfl

private lemma wits67_len : wits67.length = 25 := by rfl

private def wits68 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 2), (47, 1)] [(2, 2), (3, 1), (11, 1), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 714 [(2, 1), (3, 1), (7, 1), (17, 1)] [(2, 5), (31, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 2), (5, 2), (17, 1)] [(2, 2), (3, 1), (11, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (47, 1)] [(2, 6), (3, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 5), (53, 1)] [(2, 6), (3, 3)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 414 [(2, 1), (3, 2), (23, 1)] [(2, 2), (5, 2), (13, 1)] [(2, 4), (7, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (5, 1), (19, 1)] [(2, 1), (3, 1), (7, 1), (41, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (11, 1), (13, 1)] [(2, 3), (5, 1), (43, 1)],
  .prime 112 [(2, 4), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 2), (3, 1), (5, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (43, 1)] [(2, 6), (3, 3)],
  .prime 16 [(2, 4)],
  .prac 1026 [(2, 1), (3, 3), (19, 1)] [(2, 2), (5, 2), (7, 1)] [(2, 6), (43, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits68_ok : checkWitSpan 1703 wits68 = true := by rfl

private lemma wits68_len : wits68.length = 25 := by rfl

private def wits69 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (43, 1)] [(2, 3), (7, 1), (31, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 5), (5, 1), (11, 1)],
  .prime 200 [(2, 3), (5, 2)],
  .prac 4 [(2, 2)] [(2, 6), (3, 3)] [(2, 3), (7, 1), (31, 1)],
  .prime 180 [(2, 2), (3, 2), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (3, 3)] [(2, 2), (3, 1), (5, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 40 [(2, 3), (5, 1)] [(2, 5), (53, 1)] [(2, 4), (3, 1), (37, 1)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 3), (7, 1), (31, 1)] [(2, 2), (3, 1), (5, 1), (29, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 1), (43, 1)] [(2, 5), (5, 1), (11, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 7), (13, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 16 [(2, 4)] [(2, 6), (3, 3)] [(2, 5), (5, 1), (11, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (3, 3)] [(2, 2), (3, 2), (7, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (31, 1)] [(2, 5), (5, 1), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 6), (5, 2)] [(2, 2), (5, 2), (19, 1)],
  .prime 150 [(2, 1), (3, 1), (5, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (5, 1), (29, 1)] [(2, 2), (3, 2), (7, 2)]
]

private lemma wits69_ok : checkWitSpan 1728 wits69 = true := by rfl

private lemma wits69_len : wits69.length = 25 := by rfl

private def wits70 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 270 [(2, 1), (3, 3), (5, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 3), (11, 1), (23, 1)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (7, 1), (31, 1)] [(2, 4), (3, 1), (37, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 1), (29, 1)] [(2, 4), (3, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 32 [(2, 5)] [(2, 6), (3, 3)] [(2, 8), (7, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 5), (5, 1), (11, 1)] [(2, 2), (3, 2), (7, 2)],
  .prime 126 [(2, 1), (3, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 5), (5, 1), (11, 1)] [(2, 3), (13, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (7, 2)] [(2, 3), (13, 1), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (5, 1), (11, 1)] [(2, 4), (3, 1), (37, 1)],
  .prime 132 [(2, 2), (3, 1), (11, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (7, 2)] [(2, 4), (3, 1), (37, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (13, 1), (17, 1)] [(2, 4), (3, 1), (37, 1)],
  .prime 104 [(2, 3), (13, 1)],
  .prac 1242 [(2, 1), (3, 3), (23, 1)] [(2, 2), (7, 1), (19, 1)] [(2, 3), (13, 1), (29, 1)],
  .prime 156 [(2, 2), (3, 1), (13, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (59, 1)] [(2, 1), (3, 4), (11, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits70_ok : checkWitSpan 1753 wits70 = true := by rfl

private lemma wits70_len : wits70.length = 25 := by rfl

private def wits71 : List WitEntry := [
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (31, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 32 [(2, 5)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (13, 1), (17, 1)] [(2, 8), (7, 1)],
  .prime 168 [(2, 3), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 1), (59, 1)] [(2, 1), (3, 1), (13, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (37, 1)] [(2, 8), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 414 [(2, 1), (3, 2), (23, 1)] [(2, 2), (7, 3)] [(2, 3), (5, 2), (11, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 5), (5, 1), (11, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 32 [(2, 5)],
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (3, 2), (7, 2)] [(2, 2), (5, 1), (7, 1), (13, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 4), (11, 1)] [(2, 1), (3, 1), (7, 1), (43, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 8), (7, 1)] [(2, 3), (3, 2), (5, 2)],
  .prime 64 [(2, 6)],
  .prac 594 [(2, 1), (3, 3), (11, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 3), (13, 1), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (13, 1), (23, 1)] [(2, 1), (3, 1), (7, 1), (43, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 486 [(2, 1), (3, 5)] [(2, 2), (7, 1), (47, 1)] [(2, 4), (11, 1), (13, 1)]
]

private lemma wits71_ok : checkWitSpan 1778 wits71 = true := by rfl

private lemma wits71_len : wits71.length = 25 := by rfl

private def wits72 : List WitEntry := [
  .prime 20 [(2, 2), (5, 1)],
  .prac 36 [(2, 2), (3, 2)] [(2, 3), (13, 1), (17, 1)] [(2, 4), (5, 1), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 1), (3, 4), (11, 1)] [(2, 1), (3, 1), (5, 1), (61, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 8), (7, 1)] [(2, 5), (3, 1), (19, 1)],
  .prime 140 [(2, 2), (5, 1), (7, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (5, 1), (43, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (5, 2)] [(2, 5), (3, 1), (19, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 6), (23, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 32 [(2, 5)],
  .prac 24 [(2, 3), (3, 1)] [(2, 8), (7, 1)] [(2, 4), (5, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (7, 1), (43, 1)] [(2, 1), (3, 1), (5, 1), (61, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 2), (5, 2)] [(2, 4), (5, 1), (23, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 5), (3, 1), (19, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (3, 2), (5, 2)] [(2, 3), (3, 1), (7, 1), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 5), (61, 1)],
  .prime 4 [(2, 2)]
]

private lemma wits72_ok : checkWitSpan 1803 wits72 = true := by rfl

private lemma wits72_len : wits72.length = 25 := by rfl

private def wits73 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 2), (3, 3), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (19, 1)] [(2, 2), (3, 3), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 1), (19, 1)] [(2, 4), (5, 1), (23, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (13, 1), (17, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (19, 1)] [(2, 3), (3, 1), (7, 1), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3), (17, 1)] [(2, 4), (5, 1), (23, 1)],
  .prime 8 [(2, 3)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (19, 1)] [(2, 6), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (17, 1)] [(2, 3), (3, 1), (7, 1), (11, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 4), (5, 1), (23, 1)] [(2, 3), (3, 1), (7, 1), (11, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 8), (7, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (23, 1)] [(2, 6), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 3), (5, 1), (47, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (7, 1), (11, 1)] [(2, 6), (29, 1)]
]

private lemma wits73_ok : checkWitSpan 1828 wits73 = true := by rfl

private lemma wits73_len : wits73.length = 25 := by rfl

private def wits74 : List WitEntry := [
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (7, 1), (11, 1)] [(2, 2), (3, 1), (5, 1), (31, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (5, 1), (23, 1)] [(2, 4), (3, 2), (13, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 2 [(2, 1)] [(2, 6), (29, 1)] [(2, 2), (3, 1), (5, 1), (31, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (7, 1), (11, 1)] [(2, 4), (3, 2), (13, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 4), (7, 1), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 6), (29, 1)] [(2, 4), (3, 2), (13, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (31, 1)] [(2, 4), (3, 2), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (29, 1)] [(2, 3), (5, 1), (47, 1)],
  .prime 2 [(2, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 1), (23, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 6 [(2, 1), (3, 1)],
  .prac 558 [(2, 1), (3, 2), (31, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 7), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 2), (13, 1)] [(2, 3), (5, 1), (47, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits74_ok : checkWitSpan 1853 wits74 = true := by rfl

private lemma wits74_len : wits74.length = 25 := by rfl

private def wits75 : List WitEntry := [
  .prime 1 [],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (13, 1)] [(2, 5), (59, 1)],
  .prime 8 [(2, 3)],
  .prac 510 [(2, 1), (3, 1), (5, 1), (17, 1)] [(2, 2), (7, 3)] [(2, 3), (13, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (47, 1)] [(2, 5), (59, 1)],
  .prime 108 [(2, 2), (3, 3)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 5), (61, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 2), (13, 1)] [(2, 4), (7, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 2), (13, 1)] [(2, 2), (3, 2), (53, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (47, 1)] [(2, 4), (7, 1), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (59, 1)] [(2, 2), (5, 2), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 5), (59, 1)] [(2, 4), (7, 1), (17, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 3), (13, 1), (19, 1)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 1), (47, 1)] [(2, 7), (3, 1), (5, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 4), (7, 1), (17, 1)]
]

private lemma wits75_ok : checkWitSpan 1878 wits75 = true := by rfl

private lemma wits75_len : wits75.length = 25 := by rfl

private def wits76 : List WitEntry := [
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 2), (5, 2), (19, 1)] [(2, 2), (3, 2), (53, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 4), (7, 1), (17, 1)] [(2, 2), (3, 2), (53, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (5, 1), (47, 1)] [(2, 4), (11, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 4), (5, 3)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (7, 1), (17, 1)] [(2, 7), (3, 1), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (53, 1)] [(2, 7), (3, 1), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 16 [(2, 4)] [(2, 2), (5, 2), (19, 1)] [(2, 2), (3, 1), (7, 1), (23, 1)],
  .prime 16 [(2, 4)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (5, 2), (19, 1)] [(2, 4), (11, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 2), (53, 1)] [(2, 2), (3, 1), (7, 1), (23, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 1302 [(2, 1), (3, 1), (7, 1), (31, 1)] [(2, 2), (5, 1), (31, 1)] [(2, 3), (13, 1), (31, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (7, 1), (17, 1)] [(2, 3), (3, 5)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 7), (3, 1), (5, 1)] [(2, 2), (3, 1), (7, 1), (23, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)]
]

private lemma wits76_ok : checkWitSpan 1903 wits76 = true := by rfl

private lemma wits76_len : wits76.length = 25 := by rfl

private def wits77 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 7), (3, 1), (5, 1)] [(2, 4), (11, 2)],
  .prime 140 [(2, 2), (5, 1), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 3), (5, 1), (7, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 54 [(2, 1), (3, 3)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (7, 1), (23, 1)] [(2, 4), (11, 2)],
  .prime 64 [(2, 6)],
  .prac 16 [(2, 4)] [(2, 7), (3, 1), (5, 1)] [(2, 5), (61, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1), (23, 1)] [(2, 3), (3, 5)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 4), (11, 2)] [(2, 3), (3, 5)],
  .prime 8 [(2, 3)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 6), (31, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (11, 2)] [(2, 5), (61, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 3), (7, 1), (37, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 5)] [(2, 5), (61, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prime 1 [],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 5)] [(2, 3), (5, 1), (7, 2)]
]

private lemma wits77_ok : checkWitSpan 1928 wits77 = true := by rfl

private lemma wits77_len : wits77.length = 25 := by rfl

private def wits78 : List WitEntry := [
  .prime 20 [(2, 2), (5, 1)],
  .prac 414 [(2, 1), (3, 2), (23, 1)] [(2, 2), (5, 1), (7, 1), (11, 1)] [(2, 6), (37, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (61, 1)] [(2, 3), (5, 1), (7, 2)],
  .prime 96 [(2, 5), (3, 1)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 5), (5, 1), (11, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 8 [(2, 3)] [(2, 5), (61, 1)] [(2, 4), (3, 1), (41, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 2), (13, 1)] [(2, 1), (3, 1), (7, 1), (47, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (7, 2)] [(2, 4), (3, 1), (41, 1)],
  .prime 32 [(2, 5)],
  .prac 594 [(2, 1), (3, 3), (11, 1)] [(2, 2), (7, 3)] [(2, 9), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (7, 2)] [(2, 3), (13, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 3), (5, 1), (53, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (41, 1)] [(2, 3), (13, 1), (19, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (41, 1)] [(2, 2), (3, 2), (5, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (41, 1)] [(2, 6), (31, 1)],
  .prime 104 [(2, 3), (13, 1)]
]

private lemma wits78_ok : checkWitSpan 1953 wits78 = true := by rfl

private lemma wits78_len : wits78.length = 25 := by rfl

private def wits79 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 3), (13, 1), (19, 1)] [(2, 2), (3, 2), (5, 1), (11, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (13, 1), (19, 1)] [(2, 6), (31, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (5, 1), (11, 1)] [(2, 6), (31, 1)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (41, 1)] [(2, 4), (5, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (7, 1), (47, 1)] [(2, 1), (3, 3), (37, 1)],
  .prime 126 [(2, 1), (3, 2), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (13, 1), (19, 1)] [(2, 4), (5, 3)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 5), (5, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 6), (31, 1)] [(2, 4), (5, 3)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 294 [(2, 1), (3, 1), (7, 2)] [(2, 2), (5, 2), (17, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (13, 1), (19, 1)] [(2, 5), (3, 2), (7, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 6), (31, 1)] [(2, 5), (3, 2), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 378 [(2, 1), (3, 3), (7, 1)] [(2, 3), (7, 1), (29, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)]
]

private lemma wits79_ok : checkWitSpan 1978 wits79 = true := by rfl

private lemma wits79_len : wits79.length = 25 := by rfl

private def wits80 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (37, 1)] [(2, 1), (3, 1), (5, 1), (67, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 6), (29, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 4), (5, 3)] [(2, 5), (3, 2), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (3, 2), (5, 1), (11, 1)] [(2, 3), (3, 1), (5, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (5, 3)] [(2, 3), (11, 1), (23, 1)],
  .prime 16 [(2, 4)],
  .prac 714 [(2, 1), (3, 1), (7, 1), (17, 1)] [(2, 2), (5, 2), (13, 1)] [(2, 3), (11, 1), (31, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 32 [(2, 5)] [(2, 6), (31, 1)] [(2, 11)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 702 [(2, 1), (3, 3), (13, 1)] [(2, 2), (7, 1), (47, 1)] [(2, 5), (5, 1), (17, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 5), (3, 2), (7, 1)] [(2, 3), (11, 1), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 2), (7, 1)] [(2, 2), (3, 1), (13, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (5, 3)] [(2, 11)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (11, 1), (23, 1)] [(2, 2), (3, 1), (13, 2)],
  .prime 54 [(2, 1), (3, 3)]
]

private lemma wits80_ok : checkWitSpan 2003 wits80 = true := by rfl

private lemma wits80_len : wits80.length = 25 := by rfl

private def wits81 : List WitEntry := [
  .prime 1 [],
  .prime 150 [(2, 1), (3, 1), (5, 2)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 4), (7, 1), (17, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 32 [(2, 5)],
  .prac 8 [(2, 3)] [(2, 3), (11, 1), (23, 1)] [(2, 3), (3, 1), (5, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (13, 2)] [(2, 3), (3, 1), (5, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (11, 1), (23, 1)] [(2, 11)],
  .prime 104 [(2, 3), (13, 1)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 5), (53, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (13, 2)] [(2, 2), (3, 3), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 378 [(2, 1), (3, 3), (7, 1)] [(2, 7), (13, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (5, 1), (17, 1)] [(2, 11)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (5, 1), (17, 1)] [(2, 2), (3, 3), (19, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (11, 1), (23, 1)] [(2, 3), (7, 1), (37, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 2 [(2, 1)] [(2, 11)] [(2, 2), (3, 3), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (11, 1), (31, 1)] [(2, 1), (3, 1), (7, 3)]
]

private lemma wits81_ok : checkWitSpan 2028 wits81 = true := by rfl

private lemma wits81_len : wits81.length = 25 := by rfl

private def wits82 : List WitEntry := [
  .prime 36 [(2, 2), (3, 2)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 8 [(2, 3)] [(2, 11)] [(2, 4), (3, 1), (43, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (19, 1)] [(2, 4), (3, 1), (43, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 11)] [(2, 3), (7, 1), (37, 1)],
  .prime 8 [(2, 3)],
  .prac 690 [(2, 1), (3, 1), (5, 1), (23, 1)] [(2, 2), (7, 3)] [(2, 6), (43, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 3)] [(2, 1), (3, 2), (5, 1), (23, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (13, 1), (19, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 64 [(2, 6)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (43, 1)] [(2, 3), (7, 1), (37, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 3), (19, 1)] [(2, 3), (3, 2), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (43, 1)] [(2, 5), (5, 1), (13, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 3), (13, 1), (17, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (37, 1)] [(2, 5), (5, 1), (13, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)]
]

private lemma wits82_ok : checkWitSpan 2053 wits82 = true := by rfl

private lemma wits82_len : wits82.length = 25 := by rfl

private def wits83 : List WitEntry := [
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 4), (5, 3)] [(2, 2), (7, 2), (11, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 8 [(2, 3)] [(2, 3), (7, 1), (37, 1)] [(2, 3), (3, 2), (29, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 5), (5, 1), (13, 1)] [(2, 3), (3, 2), (29, 1)],
  .prime 2 [(2, 1)],
  .prac 294 [(2, 1), (3, 1), (7, 2)] [(2, 8), (7, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prime 1 [],
  .prime 72 [(2, 3), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (11, 1), (23, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (7, 1), (37, 1)] [(2, 6), (3, 1), (11, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 2), (29, 1)] [(2, 2), (3, 1), (5, 2), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 5), (5, 1), (13, 1)] [(2, 6), (3, 1), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 3), (7, 1), (41, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (29, 1)] [(2, 6), (3, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 11)] [(2, 2), (7, 2), (11, 1)]
]

private lemma wits83_ok : checkWitSpan 2078 wits83 = true := by rfl

private lemma wits83_len : wits83.length = 25 := by rfl

private def wits84 : List WitEntry := [
  .prime 40 [(2, 3), (5, 1)],
  .prac 16 [(2, 4)] [(2, 3), (3, 2), (29, 1)] [(2, 3), (5, 1), (53, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 2), (7, 1)] [(2, 6), (3, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 2), (29, 1)] [(2, 4), (7, 1), (19, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 210 [(2, 1), (3, 1), (5, 1), (7, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 4), (5, 1), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 24 [(2, 3), (3, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (37, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 6), (3, 1), (11, 1)] [(2, 3), (5, 1), (53, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (3, 1), (11, 1)] [(2, 2), (3, 2), (59, 1)],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 6), (3, 1), (11, 1)] [(2, 4), (7, 1), (19, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 3), (5, 1), (53, 1)] [(2, 2), (3, 2), (59, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (53, 1)] [(2, 4), (7, 1), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (59, 1)] [(2, 4), (7, 1), (19, 1)],
  .prime 16 [(2, 4)]
]

private lemma wits84_ok : checkWitSpan 2103 wits84 = true := by rfl

private lemma wits84_len : wits84.length = 25 := by rfl

private def wits85 : List WitEntry := [
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (3, 1), (5, 2), (7, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 180 [(2, 2), (3, 2), (5, 1)],
  .prime 1 [],
  .prime 48 [(2, 4), (3, 1)],
  .prac 108 [(2, 2), (3, 3)] [(2, 3), (11, 1), (23, 1)] [(2, 6), (5, 1), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 2), (5, 2), (19, 1)] [(2, 6), (37, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (71, 1)] [(2, 1), (3, 2), (7, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (5, 1), (53, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 2), (3, 2), (59, 1)] [(2, 2), (7, 2), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 4), (7, 1), (19, 1)] [(2, 4), (3, 3), (5, 1)],
  .prime 8 [(2, 3)],
  .prac 1110 [(2, 1), (3, 1), (5, 1), (37, 1)] [(2, 2), (7, 1), (37, 1)] [(2, 3), (11, 1), (37, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (5, 1), (53, 1)] [(2, 7), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 4), (5, 3)] [(2, 2), (5, 2), (23, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (7, 1), (19, 1)] [(2, 7), (17, 1)]
]

private lemma wits85_ok : checkWitSpan 2128 wits85 = true := by rfl

private lemma wits85_len : wits85.length = 25 := by rfl

private def wits86 : List WitEntry := [
  .prime 54 [(2, 1), (3, 3)],
  .prac 24 [(2, 3), (3, 1)] [(2, 1), (3, 1), (5, 1), (71, 1)] [(2, 1), (3, 2), (11, 2)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 4), (7, 1), (19, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 2), (7, 2), (11, 1)] [(2, 4), (3, 3), (5, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 2), (7, 1), (17, 1)] [(2, 1), (3, 2), (11, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 462 [(2, 1), (3, 1), (7, 1), (11, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 6), (41, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 36 [(2, 2), (3, 2)] [(2, 4), (7, 1), (19, 1)] [(2, 3), (5, 2), (11, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 1), (3, 2), (7, 1), (17, 1)] [(2, 1), (3, 1), (5, 1), (73, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 3), (5, 1)] [(2, 7), (17, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 210 [(2, 1), (3, 1), (5, 1), (7, 1)] [(2, 3), (5, 1), (7, 2)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 3), (5, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 11)] [(2, 2), (5, 2), (23, 1)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (7, 2), (11, 1)] [(2, 2), (3, 2), (61, 1)],
  .prime 36 [(2, 2), (3, 2)]
]

private lemma wits86_ok : checkWitSpan 2153 wits86 = true := by rfl

private lemma wits86_len : wits86.length = 25 := by rfl

private def wits87 : List WitEntry := [
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 3), (5, 1)] [(2, 2), (3, 2), (61, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 7), (17, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 6), (31, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (11, 2)] [(2, 1), (3, 1), (5, 1), (73, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 5), (61, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 7), (17, 1)] [(2, 3), (5, 2), (11, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)] [(2, 2), (3, 2), (61, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (7, 1), (13, 1)] [(2, 3), (5, 2), (11, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 5), (59, 1)] [(2, 2), (5, 4)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)] [(2, 5), (3, 1), (23, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (61, 1)] [(2, 3), (5, 2), (11, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 40 [(2, 3), (5, 1)] [(2, 4), (3, 3), (5, 1)] [(2, 6), (5, 1), (7, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (61, 1)] [(2, 5), (3, 1), (23, 1)]
]

private lemma wits87_ok : checkWitSpan 2178 wits87 = true := by rfl

private lemma wits87_len : wits87.length = 25 := by rfl

private def wits88 : List WitEntry := [
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 2), (11, 1)] [(2, 5), (3, 1), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 2106 [(2, 1), (3, 4), (13, 1)] [(2, 2), (5, 2)] [(2, 3), (7, 2), (11, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 2), (61, 1)] [(2, 2), (3, 1), (5, 1), (37, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (5, 1), (53, 1)] [(2, 2), (5, 2), (23, 1)],
  .prime 32 [(2, 5)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (3, 1), (7, 1), (13, 1)] [(2, 6), (5, 1), (7, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (23, 1)] [(2, 2), (3, 1), (5, 1), (37, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 16 [(2, 4)] [(2, 3), (5, 2), (11, 1)] [(2, 3), (3, 2), (31, 1)],
  .prime 4 [(2, 2)],
  .prac 330 [(2, 1), (3, 1), (5, 1), (11, 1)] [(2, 5), (59, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (41, 1)] [(2, 1), (3, 1), (7, 1), (53, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (7, 2), (11, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 16 [(2, 4)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (23, 1)] [(2, 6), (5, 1), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (37, 1)] [(2, 3), (3, 2), (31, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits88_ok : checkWitSpan 2203 wits88 = true := by rfl

private lemma wits88_len : wits88.length = 25 := by rfl

private def wits89 : List WitEntry := [
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (5, 2), (11, 1)] [(2, 4), (3, 1), (47, 1)],
  .prime 8 [(2, 3)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 5), (5, 1), (13, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (5, 1), (37, 1)] [(2, 2), (3, 1), (11, 1), (17, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 666 [(2, 1), (3, 2), (37, 1)] [(2, 5), (7, 2)] [(2, 2), (5, 2), (29, 1)],
  .prime 32 [(2, 5)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (31, 1)] [(2, 6), (5, 1), (7, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 108 [(2, 2), (3, 3)],
  .prac 40 [(2, 3), (5, 1)] [(2, 3), (5, 2), (11, 1)] [(2, 3), (3, 1), (5, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 6), (5, 1), (7, 1)] [(2, 2), (3, 1), (11, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (31, 1)] [(2, 4), (3, 1), (47, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 1254 [(2, 1), (3, 1), (11, 1), (19, 1)] [(2, 5), (31, 1)] [(2, 2), (5, 3), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 6), (5, 1), (7, 1)] [(2, 4), (3, 1), (47, 1)],
  .prime 108 [(2, 2), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (11, 1), (17, 1)] [(2, 4), (3, 1), (47, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 128 [(2, 7)] [(2, 2), (3, 2), (59, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)]
]

private lemma wits89_ok : checkWitSpan 2228 wits89 = true := by rfl

private lemma wits89_len : wits89.length = 25 := by rfl

private def wits90 : List WitEntry := [
  .prime 16 [(2, 4)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 4), (7, 1), (19, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 2), (5, 3)] [(2, 1), (3, 1), (13, 1), (29, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 558 [(2, 1), (3, 2), (31, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 8), (11, 1)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 6), (5, 1), (7, 1)] [(2, 3), (3, 1), (5, 1), (19, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (47, 1)] [(2, 2), (3, 4), (7, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 6), (5, 1), (7, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 594 [(2, 1), (3, 3), (11, 1)] [(2, 3), (11, 1), (19, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 6), (5, 1), (7, 1)] [(2, 2), (5, 2), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (47, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 4), (7, 1)] [(2, 3), (3, 1), (5, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (3, 1), (47, 1)] [(2, 3), (7, 1), (41, 1)],
  .prime 4 [(2, 2)]
]

private lemma wits90_ok : checkWitSpan 2253 wits90 = true := by rfl

private lemma wits90_len : wits90.length = 25 := by rfl

private def wits91 : List WitEntry := [
  .prac 1242 [(2, 1), (3, 3), (23, 1)] [(2, 2), (7, 1), (37, 1)] [(2, 6), (5, 1), (11, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (3, 1), (47, 1)] [(2, 8), (3, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (7, 2), (11, 1)] [(2, 3), (7, 1), (43, 1)],
  .prime 140 [(2, 2), (5, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (5, 1), (19, 1)] [(2, 4), (11, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 4), (7, 1)] [(2, 8), (3, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (5, 1), (19, 1)] [(2, 3), (7, 1), (41, 1)],
  .prime 8 [(2, 3)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (5, 2), (11, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 4), (11, 1), (13, 1)] [(2, 3), (7, 1), (41, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (11, 1), (13, 1)] [(2, 2), (5, 2), (23, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 4), (11, 1), (13, 1)] [(2, 8), (3, 2)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 2 [(2, 1)] [(2, 3), (7, 1), (41, 1)] [(2, 2), (5, 2), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (41, 1)] [(2, 8), (3, 2)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 2), (5, 2), (23, 1)] [(2, 8), (3, 2)]
]

private lemma wits91_ok : checkWitSpan 2278 wits91 = true := by rfl

private lemma wits91_len : wits91.length = 25 := by rfl

private def wits92 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (11, 1), (13, 1)] [(2, 4), (5, 1), (29, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 1026 [(2, 1), (3, 3), (19, 1)] [(2, 8), (5, 1)] [(2, 2), (7, 2), (17, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (41, 1)] [(2, 4), (5, 1), (29, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 8), (3, 2)] [(2, 4), (5, 1), (29, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 5), (5, 1), (13, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] [(2, 1), (3, 3), (43, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (7, 2), (11, 1)] [(2, 4), (5, 1), (31, 1)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 2), (23, 1)] [(2, 2), (3, 2), (5, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 8), (3, 2)] [(2, 2), (3, 2), (5, 1), (13, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (7, 1), (41, 1)] [(2, 4), (3, 1), (7, 2)],
  .prime 16 [(2, 4)],
  .prac 1458 [(2, 1), (3, 6)] [(2, 2), (7, 1), (31, 1)] [(2, 3), (11, 1), (43, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits92_ok : checkWitSpan 2303 wits92 = true := by rfl

private lemma wits92_len : wits92.length = 25 := by rfl

private def wits93 : List WitEntry := [
  .prac 24 [(2, 3), (3, 1)] [(2, 8), (3, 2)] [(2, 4), (3, 1), (7, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (23, 1)] [(2, 3), (5, 1), (59, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 8), (3, 2)] [(2, 3), (5, 1), (59, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (3, 4), (7, 1)] [(2, 5), (3, 1), (5, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 4), (5, 1), (29, 1)] [(2, 4), (3, 1), (7, 2)],
  .prime 4 [(2, 2)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 3), (7, 1), (41, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 858 [(2, 1), (3, 1), (11, 1), (13, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 7), (5, 2)],
  .prime 4 [(2, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (5, 1), (29, 1)] [(2, 6), (37, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (5, 1), (13, 1)] [(2, 4), (3, 1), (7, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 28 [(2, 2), (7, 1)] [(2, 4), (5, 1), (29, 1)] [(2, 3), (3, 3), (11, 1)],
  .prime 2 [(2, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 1), (29, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] [(2, 1), (3, 2), (7, 1), (19, 1)]
]

private lemma wits93_ok : checkWitSpan 2328 wits93 = true := by rfl

private lemma wits93_len : wits93.length = 25 := by rfl

private def wits94 : List WitEntry := [
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 2), (23, 1)] [(2, 3), (7, 1), (43, 1)],
  .prime 16 [(2, 4)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (7, 2)] [(2, 3), (5, 1), (59, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (5, 1), (13, 1)] [(2, 3), (3, 3), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (7, 2)] [(2, 6), (37, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 858 [(2, 1), (3, 1), (11, 1), (13, 1)] [(2, 5), (47, 1)] [(2, 2), (5, 1), (7, 1), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (59, 1)] [(2, 6), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 2), (23, 1)] [(2, 7), (19, 1)],
  .prime 16 [(2, 4)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (59, 1)] [(2, 3), (3, 3), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (3, 2), (5, 1), (13, 1)] [(2, 5), (3, 1), (5, 2)],
  .prime 132 [(2, 2), (3, 1), (11, 1)],
  .prac 4 [(2, 2)] [(2, 6), (37, 1)] [(2, 3), (3, 3), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (37, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 3), (5, 1), (59, 1)] [(2, 3), (13, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits94_ok : checkWitSpan 2353 wits94 = true := by rfl

private lemma wits94_len : wits94.length = 25 := by rfl

private def wits95 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 3), (3, 3), (11, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (37, 1)] [(2, 3), (13, 1), (23, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 3), (11, 1)] [(2, 3), (13, 1), (23, 1)],
  .prime 4 [(2, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)] [(2, 3), (13, 1), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 3), (11, 1)] [(2, 5), (3, 1), (5, 2)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (59, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 3), (3, 3), (11, 1)] [(2, 3), (7, 1), (43, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 3), (11, 1)] [(2, 2), (3, 2), (67, 1)],
  .prime 108 [(2, 2), (3, 3)],
  .prac 4 [(2, 2)] [(2, 3), (13, 1), (23, 1)] [(2, 5), (3, 1), (5, 2)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 462 [(2, 1), (3, 1), (7, 1), (11, 1)] [(2, 4), (11, 2)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 3), (13, 1), (23, 1)] [(2, 3), (7, 1), (43, 1)],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 918 [(2, 1), (3, 3), (17, 1)] [(2, 2), (7, 1), (53, 1)] [(2, 3), (5, 1), (83, 1)]
]

private lemma wits95_ok : checkWitSpan 2378 wits95 = true := by rfl

private lemma wits95_len : wits95.length = 25 := by rfl

private def wits96 : List WitEntry := [
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 5), (3, 1), (5, 2)] [(2, 3), (7, 1), (43, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (5, 2)] [(2, 2), (3, 2), (67, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)] [(2, 2), (3, 1), (7, 1), (29, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (7, 1), (43, 1)] [(2, 2), (3, 2), (67, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 2), (7, 1), (19, 1)] [(2, 1), (3, 5), (5, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (7, 1), (43, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 32 [(2, 5)],
  .prac 4 [(2, 2)] [(2, 2), (3, 2), (67, 1)] [(2, 2), (5, 1), (11, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (3, 1), (5, 2)] [(2, 2), (3, 1), (7, 1), (29, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (43, 1)] [(2, 7), (19, 1)],
  .prime 128 [(2, 7)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)] [(2, 5), (7, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (13, 1), (31, 1)] [(2, 1), (3, 5), (5, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 7), (19, 1)],
  .prime 220 [(2, 2), (5, 1), (11, 1)]
]

private lemma wits96_ok : checkWitSpan 2403 wits96 = true := by rfl

private lemma wits96_len : wits96.length = 25 := by rfl

private def wits97 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 2), (5, 1), (11, 2)] [(2, 2), (3, 1), (7, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (13, 1), (31, 1)] [(2, 1), (3, 1), (11, 1), (37, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 32 [(2, 5)] [(2, 5), (3, 1), (5, 2)] [(2, 5), (7, 1), (11, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 2 [(2, 1)] [(2, 7), (19, 1)] [(2, 2), (3, 1), (7, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 7), (19, 1)] [(2, 3), (5, 1), (61, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (7, 1), (29, 1)] [(2, 3), (5, 1), (61, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 7), (19, 1)] [(2, 4), (3, 2), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (7, 1), (29, 1)] [(2, 4), (3, 2), (17, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (61, 1)] [(2, 4), (3, 2), (17, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 3), (13, 1), (23, 1)] [(2, 2), (5, 4)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (7, 1), (29, 1)] [(2, 2), (3, 1), (5, 1), (41, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 4), (5, 1), (31, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (61, 1)] [(2, 5), (7, 1), (11, 1)]
]

private lemma wits97_ok : checkWitSpan 2428 wits97 = true := by rfl

private lemma wits97_len : wits97.length = 25 := by rfl

private def wits98 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 2), (17, 1)] [(2, 2), (3, 1), (5, 1), (41, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (17, 1)] [(2, 5), (7, 1), (11, 1)],
  .prime 16 [(2, 4)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 6), (37, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 1), (11, 1), (37, 1)] [(2, 1), (3, 1), (7, 1), (59, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1), (41, 1)] [(2, 5), (7, 1), (11, 1)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 4), (3, 2), (17, 1)] [(2, 4), (5, 1), (31, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 2), (17, 1)] [(2, 2), (3, 3), (23, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (5, 1), (61, 1)] [(2, 6), (3, 1), (13, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (61, 1)] [(2, 2), (5, 4)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 5), (7, 1), (11, 1)] [(2, 4), (5, 1), (31, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 1326 [(2, 1), (3, 1), (13, 1), (17, 1)] [(2, 2), (7, 1), (41, 1)] [(2, 3), (5, 2), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 84 [(2, 2), (3, 1), (7, 1)] [(2, 3), (13, 1), (23, 1)] [(2, 9), (5, 1)],
  .prime 54 [(2, 1), (3, 3)]
]

private lemma wits98_ok : checkWitSpan 2453 wits98 = true := by rfl

private lemma wits98_len : wits98.length = 25 := by rfl

private def wits99 : List WitEntry := [
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (5, 1), (41, 1)] [(2, 6), (3, 1), (13, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 16 [(2, 4)] [(2, 5), (7, 1), (11, 1)] [(2, 6), (3, 1), (13, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 2 [(2, 1)] [(2, 4), (5, 1), (31, 1)] [(2, 2), (3, 3), (23, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 2), (3, 1), (5, 1), (41, 1)] [(2, 2), (3, 1), (11, 1), (19, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 3), (11, 1), (29, 1)],
  .prime 64 [(2, 6)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (31, 1)] [(2, 6), (3, 1), (13, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 3), (23, 1)] [(2, 6), (3, 1), (13, 1)],
  .prime 180 [(2, 2), (3, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 2), (3, 3), (23, 1)] [(2, 2), (5, 4)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 3), (5, 1), (61, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 3), (23, 1)] [(2, 2), (3, 1), (11, 1), (19, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 2 [(2, 1)] [(2, 6), (3, 1), (13, 1)] [(2, 2), (5, 4)],
  .prime 32 [(2, 5)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (5, 1), (31, 1)] [(2, 3), (3, 2), (5, 1), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 6), (3, 1), (13, 1)] [(2, 2), (3, 1), (11, 1), (19, 1)]
]

private lemma wits99_ok : checkWitSpan 2478 wits99 = true := by rfl

private lemma wits99_len : wits99.length = 25 := by rfl

private def wits100 : List WitEntry := [
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 2), (5, 4)] [(2, 2), (3, 1), (11, 1), (19, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 5), (7, 1), (11, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 6), (3, 1), (13, 1)] [(2, 3), (3, 2), (5, 1), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 3), (5, 2), (13, 1)],
  .prime 160 [(2, 5), (5, 1)],
  .prac 32 [(2, 5)] [(2, 4), (5, 1), (31, 1)] [(2, 4), (3, 1), (53, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (11, 1), (19, 1)] [(2, 3), (3, 2), (5, 1), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 32 [(2, 5)] [(2, 2), (3, 3), (23, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 342 [(2, 1), (3, 2), (19, 1)] [(2, 7), (17, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 6), (3, 1), (13, 1)] [(2, 4), (3, 1), (53, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 702 [(2, 1), (3, 3), (13, 1)] [(2, 2), (5, 1), (7, 1), (13, 1)] [(2, 3), (13, 1), (31, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 2), (5, 4)] [(2, 2), (7, 2), (13, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (11, 1), (19, 1)] [(2, 4), (3, 1), (53, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits100_ok : checkWitSpan 2503 wits100 = true := by rfl

private lemma wits100_len : wits100.length = 25 := by rfl

private def wits101 : List WitEntry := [
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (3, 1), (11, 1), (19, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 4)] [(2, 9), (5, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (5, 1), (7, 1)] [(2, 4), (3, 1), (53, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 3), (7, 1), (43, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 3), (3, 2), (5, 1), (7, 1)] [(2, 3), (11, 1), (29, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 2), (5, 1), (7, 1)] [(2, 2), (3, 2), (71, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 2), (5, 1), (7, 1)] [(2, 9), (5, 1)],
  .prime 2 [(2, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (5, 1), (7, 1), (17, 1)] [(2, 4), (13, 2)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (47, 1)] [(2, 1), (3, 1), (5, 2), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 2 [(2, 1)] [(2, 4), (3, 1), (53, 1)] [(2, 2), (7, 2), (13, 1)],
  .prime 4 [(2, 2)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (53, 1)] [(2, 3), (11, 1), (29, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prime 1 [],
  .prime 162 [(2, 1), (3, 4)],
  .prac 4 [(2, 2)] [(2, 2), (7, 2), (13, 1)] [(2, 2), (3, 2), (71, 1)]
]

private lemma wits101_ok : checkWitSpan 2528 wits101 = true := by rfl

private lemma wits101_len : wits101.length = 25 := by rfl

private def wits102 : List WitEntry := [
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 3), (11, 1), (29, 1)] [(2, 2), (3, 2), (71, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1), (29, 1)] [(2, 9), (5, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (71, 1)] [(2, 9), (5, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (53, 1)] [(2, 4), (7, 1), (23, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 2), (17, 1)] [(2, 1), (3, 2), (11, 1), (13, 1)],
  .prime 96 [(2, 5), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (11, 1), (29, 1)] [(2, 4), (7, 1), (23, 1)],
  .prime 128 [(2, 7)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 4)] [(2, 3), (7, 1), (47, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (7, 1), (61, 1)] [(2, 1), (3, 2), (11, 1), (13, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 4), (5, 1), (31, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (11, 1), (29, 1)] [(2, 5), (3, 4)],
  .prime 126 [(2, 1), (3, 2), (7, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (71, 1)] [(2, 5), (3, 4)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 9), (5, 1)] [(2, 5), (3, 4)],
  .prime 56 [(2, 3), (7, 1)]
]

private lemma wits102_ok : checkWitSpan 2553 wits102 = true := by rfl

private lemma wits102_len : wits102.length = 25 := by rfl

private def wits103 : List WitEntry := [
  .prac 2 [(2, 1)] [(2, 4), (7, 1), (23, 1)] [(2, 2), (3, 1), (5, 1), (43, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 9), (5, 1)] [(2, 3), (5, 2), (13, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 162 [(2, 1), (3, 4)] [(2, 2), (5, 1), (11, 2)] [(2, 3), (7, 3)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (7, 1), (23, 1)] [(2, 5), (3, 4)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (43, 1)] [(2, 5), (3, 4)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (7, 1), (23, 1)] [(2, 3), (5, 2), (13, 1)],
  .prime 32 [(2, 5)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 3), (7, 1), (47, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 [],
  .prime 54 [(2, 1), (3, 3)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 4), (11, 1), (13, 1)] [(2, 2), (5, 2), (29, 1)],
  .prime 64 [(2, 6)],
  .prac 4 [(2, 2)] [(2, 5), (3, 4)] [(2, 3), (5, 2), (13, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 4)] [(2, 2), (3, 1), (7, 1), (31, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (7, 1), (23, 1)] [(2, 6), (41, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 3), (5, 2), (13, 1)] [(2, 2), (3, 1), (7, 1), (31, 1)]
]

private lemma wits103_ok : checkWitSpan 2578 wits103 = true := by rfl

private lemma wits103_len : wits103.length = 25 := by rfl

private def wits104 : List WitEntry := [
  .prime 54 [(2, 1), (3, 3)],
  .prac 24 [(2, 3), (3, 1)] [(2, 2), (3, 1), (5, 1), (43, 1)] [(2, 2), (3, 2), (73, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 3), (11, 1), (29, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 16 [(2, 4)] [(2, 5), (3, 4)] [(2, 6), (41, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 5), (3, 4)] [(2, 2), (3, 2), (73, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 2), (13, 1)] [(2, 6), (41, 1)],
  .prime 4 [(2, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 3), (5, 1), (67, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (7, 1), (31, 1)] [(2, 2), (3, 2), (73, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 42 [(2, 1), (3, 1), (7, 1)] [(2, 4), (7, 1), (23, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 2 [(2, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 2), (13, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (7, 1), (31, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 64 [(2, 6)] [(2, 9), (5, 1)] [(2, 7), (3, 1), (7, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 6), (41, 1)] [(2, 2), (3, 2), (73, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits104_ok : checkWitSpan 2603 wits104 = true := by rfl

private lemma wits104_len : wits104.length = 25 := by rfl

private def wits105 : List WitEntry := [
  .prac 4 [(2, 2)] [(2, 6), (41, 1)] [(2, 3), (7, 1), (47, 1)],
  .prime 78 [(2, 1), (3, 1), (13, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (73, 1)] [(2, 3), (7, 1), (47, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 8 [(2, 3)] [(2, 6), (41, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (73, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (47, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 3), (11, 1), (31, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 2), (73, 1)] [(2, 2), (3, 1), (13, 1), (17, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (41, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 64 [(2, 6)],
  .prac 16 [(2, 4)] [(2, 2), (3, 2), (73, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)] [(2, 2), (3, 1), (13, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 16 [(2, 4)] [(2, 3), (7, 1), (47, 1)] [(2, 3), (3, 2), (37, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 2), (5, 4)] [(2, 4), (5, 2), (7, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)] [(2, 3), (3, 2), (37, 1)]
]

private lemma wits105_ok : checkWitSpan 2628 wits105 = true := by rfl

private lemma wits105_len : wits105.length = 25 := by rfl

private def wits106 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 2010 [(2, 1), (3, 1), (5, 1), (67, 1)] [(2, 2), (7, 1), (23, 1)] [(2, 3), (11, 1), (53, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 2), (3, 1), (13, 1), (17, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prime 1 [],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)] [(2, 3), (5, 1), (67, 1)],
  .prime 2 [(2, 1)],
  .prac 2 [(2, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 3), (3, 2), (37, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (3, 1), (5, 1), (11, 1)] [(2, 7), (3, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 7), (19, 1)] [(2, 2), (5, 2), (29, 1)],
  .prime 4 [(2, 2)],
  .prac 36 [(2, 2), (3, 2)] [(2, 3), (7, 1), (47, 1)] [(2, 4), (13, 2)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 1), (13, 1), (17, 1)] [(2, 7), (3, 1), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (37, 1)] [(2, 3), (5, 1), (67, 1)],
  .prime 16 [(2, 4)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 4), (5, 2), (7, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 2), (37, 1)] [(2, 7), (3, 1), (7, 1)],
  .prime 6 [(2, 1), (3, 1)]
]

private lemma wits106_ok : checkWitSpan 2653 wits106 = true := by rfl

private lemma wits106_len : wits106.length = 25 := by rfl

private def wits107 : List WitEntry := [
  .prac 522 [(2, 1), (3, 2), (29, 1)] [(2, 2), (7, 2), (11, 1)] [(2, 7), (5, 2)],
  .prime 8 [(2, 3)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 2), (3, 3), (5, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 3), (3, 2), (37, 1)] [(2, 2), (3, 3), (5, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (67, 1)] [(2, 7), (3, 1), (7, 1)],
  .prime 2 [(2, 1)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 2), (5, 1), (7, 1), (17, 1)] [(2, 4), (11, 1), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 5), (5, 1), (17, 1)],
  .prime 2 [(2, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (67, 1)] [(2, 4), (13, 2)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 7), (3, 1), (7, 1)] [(2, 2), (3, 3), (5, 2)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 7), (3, 1), (7, 1)] [(2, 4), (13, 2)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 522 [(2, 1), (3, 2), (29, 1)] [(2, 7), (17, 1)] [(2, 2), (5, 1), (7, 1), (23, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 1), (67, 1)] [(2, 5), (5, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 3), (5, 2)] [(2, 4), (13, 2)]
]

private lemma wits107_ok : checkWitSpan 2678 wits107 = true := by rfl

private lemma wits107_len : wits107.length = 25 := by rfl

private def wits108 : List WitEntry := [
  .prime 4 [(2, 2)],
  .prac 16 [(2, 4)] [(2, 7), (3, 1), (7, 1)] [(2, 5), (5, 1), (17, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (3, 1), (13, 1), (17, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 7), (3, 1), (7, 1)] [(2, 3), (11, 1), (31, 1)],
  .prime 2 [(2, 1)],
  .prac 150 [(2, 1), (3, 1), (5, 2)] [(2, 9), (5, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prime 1 [],
  .prime 6 [(2, 1), (3, 1)],
  .prac 294 [(2, 1), (3, 1), (7, 2)] [(2, 2), (5, 1), (11, 2)] [(2, 6), (47, 1)],
  .prime 4 [(2, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (13, 2)] [(2, 3), (11, 1), (31, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (11, 1), (41, 1)] [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 16 [(2, 4)] [(2, 4), (13, 2)] [(2, 4), (3, 2), (19, 1)],
  .prime 8 [(2, 3)],
  .prac 1518 [(2, 1), (3, 1), (11, 1), (23, 1)] [(2, 2), (7, 1), (43, 1)] [(2, 4), (5, 1), (53, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 4 [(2, 2)] [(2, 5), (5, 1), (17, 1)] [(2, 3), (11, 1), (31, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 1026 [(2, 1), (3, 3), (19, 1)] [(2, 2), (5, 2), (17, 1)] [(2, 3), (7, 1), (67, 1)],
  .prime 40 [(2, 3), (5, 1)]
]

private lemma wits108_ok : checkWitSpan 2703 wits108 = true := by rfl

private lemma wits108_len : wits108.length = 25 := by rfl

private def wits109 : List WitEntry := [
  .prac 8 [(2, 3)] [(2, 5), (5, 1), (17, 1)] [(2, 4), (3, 2), (19, 1)],
  .prime 72 [(2, 3), (3, 2)],
  .prime 1 [],
  .prime 18 [(2, 1), (3, 2)],
  .prac 4 [(2, 2)] [(2, 3), (11, 1), (31, 1)] [(2, 4), (3, 2), (19, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 2), (5, 4)] [(2, 3), (7, 1), (53, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 8 [(2, 3)] [(2, 3), (11, 1), (31, 1)] [(2, 3), (7, 3)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 8), (11, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 2), (19, 1)] [(2, 3), (7, 3)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] [(2, 1), (3, 4), (17, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 8 [(2, 3)] [(2, 4), (3, 2), (19, 1)] [(2, 6), (43, 1)],
  .prime 4 [(2, 2)],
  .prac 198 [(2, 1), (3, 2), (11, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 7), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 3), (7, 3)] [(2, 6), (43, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 3), (5, 1), (71, 1)],
  .prime 2 [(2, 1)],
  .prac 8 [(2, 3)] [(2, 3), (7, 3)] [(2, 3), (3, 1), (5, 1), (23, 1)]
]

private lemma wits109_ok : checkWitSpan 2728 wits109 = true := by rfl

private lemma wits109_len : wits109.length = 25 := by rfl

private def wits110 : List WitEntry := [
  .prime 24 [(2, 3), (3, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 4), (3, 2), (19, 1)] [(2, 2), (3, 2), (7, 1), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 4 [(2, 2)] [(2, 6), (43, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 210 [(2, 1), (3, 1), (5, 1), (7, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 3), (7, 1), (53, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 24 [(2, 3), (3, 1)] [(2, 4), (3, 2), (19, 1)] [(2, 5), (3, 1), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 462 [(2, 1), (3, 1), (7, 1), (11, 1)] [(2, 2), (5, 2), (23, 1)] [(2, 3), (13, 1), (31, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (7, 3)] [(2, 5), (3, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)] [(2, 2), (3, 2), (7, 1), (11, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 16 [(2, 4)] [(2, 6), (43, 1)] [(2, 5), (3, 1), (29, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 3), (5, 1), (67, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)] [(2, 5), (3, 1), (29, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 726 [(2, 1), (3, 1), (11, 2)] [(2, 11)] [(2, 2), (5, 3), (7, 1)],
  .prime 104 [(2, 3), (13, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 6), (43, 1)] [(2, 4), (5, 2), (7, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits110_ok : checkWitSpan 2753 wits110 = true := by rfl

private lemma wits110_len : wits110.length = 25 := by rfl

private def wits111 : List WitEntry := [
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (7, 1), (11, 1)] [(2, 5), (3, 1), (29, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)] [(2, 4), (5, 2), (7, 1)],
  .prime 260 [(2, 2), (5, 1), (13, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 4), (13, 2)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)] [(2, 3), (3, 3), (13, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 126 [(2, 1), (3, 2), (7, 1)] [(2, 2), (5, 1), (7, 1), (19, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (3, 1), (5, 1), (23, 1)] [(2, 8), (11, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prime 1 [],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 1), (29, 1)] [(2, 4), (5, 2), (7, 1)],
  .prime 4 [(2, 2)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 3), (11, 1), (31, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (29, 1)] [(2, 3), (3, 3), (13, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 1302 [(2, 1), (3, 1), (7, 1), (31, 1)] [(2, 3), (11, 1), (17, 1)] [(2, 2), (5, 2), (41, 1)],
  .prime 2 [(2, 1)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (29, 1)] [(2, 8), (11, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prime 1 []
]

private lemma wits111_ok : checkWitSpan 2778 wits111 = true := by rfl

private lemma wits111_len : wits111.length = 25 := by rfl

private def wits112 : List WitEntry := [
  .prime 54 [(2, 1), (3, 3)],
  .prac 4 [(2, 2)] [(2, 4), (5, 2), (7, 1)] [(2, 3), (3, 3), (13, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 6), (43, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 4), (5, 2), (7, 1)] [(2, 8), (11, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 5), (5, 1), (17, 1)] [(2, 2), (5, 2), (29, 1)],
  .prime 8 [(2, 3)],
  .prac 4 [(2, 2)] [(2, 3), (3, 3), (13, 1)] [(2, 8), (11, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 3), (13, 1)] [(2, 2), (3, 1), (5, 1), (47, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 16 [(2, 4)] [(2, 4), (5, 2), (7, 1)] [(2, 4), (3, 1), (59, 1)],
  .prime 16 [(2, 4)],
  .prac 2 [(2, 1)] [(2, 8), (11, 1)] [(2, 2), (3, 1), (5, 1), (47, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 3), (13, 1)] [(2, 4), (3, 1), (59, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 3), (7, 3)] [(2, 2), (5, 2), (29, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 8 [(2, 3)] [(2, 8), (11, 1)] [(2, 4), (3, 1), (59, 1)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (47, 1)] [(2, 4), (3, 1), (59, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits112_ok : checkWitSpan 2803 wits112 = true := by rfl

private lemma wits112_len : wits112.length = 25 := by rfl

private def wits113 : List WitEntry := [
  .prac 12 [(2, 2), (3, 1)] [(2, 8), (11, 1)] [(2, 3), (5, 1), (71, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 4), (5, 2), (7, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 1), (5, 1), (47, 1)] [(2, 2), (3, 2), (79, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 414 [(2, 1), (3, 2), (23, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 4), (7, 1), (29, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 4), (3, 1), (59, 1)] [(2, 3), (5, 1), (71, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (59, 1)] [(2, 2), (3, 2), (79, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 2), (3, 1), (5, 1), (47, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 112 [(2, 4), (7, 1)],
  .prac 2 [(2, 1)] [(2, 3), (5, 1), (71, 1)] [(2, 2), (3, 2), (79, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (11, 1), (43, 1)] [(2, 1), (3, 1), (5, 2), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 486 [(2, 1), (3, 5)] [(2, 3), (5, 1), (59, 1)] [(2, 2), (7, 2), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 3), (5, 1), (71, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (79, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)],
  .prime 120 [(2, 3), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 2), (3, 2), (79, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)]
]

private lemma wits113_ok : checkWitSpan 2828 wits113 = true := by rfl

private lemma wits113_len : wits113.length = 25 := by rfl

private def wits114 : List WitEntry := [
  .prime 56 [(2, 3), (7, 1)],
  .prac 306 [(2, 1), (3, 2), (17, 1)] [(2, 2), (7, 2), (13, 1)] [(2, 3), (5, 1), (79, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (5, 2), (19, 1)] [(2, 1), (3, 3), (53, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 2 [(2, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)],
  .prime 2 [(2, 1)],
  .prac 20 [(2, 2), (5, 1)] [(2, 3), (5, 1), (71, 1)] [(2, 6), (3, 2), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 2), (3, 2), (79, 1)] [(2, 6), (3, 2), (5, 1)],
  .prime 156 [(2, 2), (3, 1), (13, 1)],
  .prac 48 [(2, 4), (3, 1)] [(2, 8), (11, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 32 [(2, 5)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 3), (7, 1), (47, 1)] [(2, 2), (5, 2), (31, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)] [(2, 6), (3, 2), (5, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (5, 1), (71, 1)] [(2, 2), (5, 2), (29, 1)],
  .prime 140 [(2, 2), (5, 1), (7, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (3, 2), (79, 1)] [(2, 2), (5, 2), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 1), (3, 3), (53, 1)] [(2, 1), (3, 1), (13, 1), (37, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 36 [(2, 2), (3, 2)] [(2, 3), (5, 1), (71, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)]
]

private lemma wits114_ok : checkWitSpan 2853 wits114 = true := by rfl

private lemma wits114_len : wits114.length = 25 := by rfl

private def wits115 : List WitEntry := [
  .prac 378 [(2, 1), (3, 3), (7, 1)] [(2, 2), (5, 4)] [(2, 3), (11, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 18 [(2, 1), (3, 2)] [(2, 1), (3, 3), (53, 1)] [(2, 1), (3, 2), (7, 1), (23, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 450 [(2, 1), (3, 2), (5, 2)] [(2, 7), (19, 1)] [(2, 2), (7, 2), (17, 1)],
  .prime 4 [(2, 2)],
  .prac 28 [(2, 2), (7, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 3), (3, 1), (7, 1), (17, 1)] [(2, 2), (3, 6)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 28 [(2, 2), (7, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)] [(2, 2), (3, 6)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)] [(2, 3), (5, 1), (73, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 1), (13, 1), (37, 1)] [(2, 1), (3, 2), (7, 1), (23, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 486 [(2, 1), (3, 5)] [(2, 3), (7, 1), (43, 1)] [(2, 2), (5, 1), (13, 2)],
  .prime 8 [(2, 3)],
  .prac 16 [(2, 4)] [(2, 6), (3, 2), (5, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 18 [(2, 1), (3, 2)] [(2, 6), (3, 2), (5, 1)] [(2, 2), (3, 6)],
  .prime 150 [(2, 1), (3, 1), (5, 2)],
  .prac 20 [(2, 2), (5, 1)] [(2, 6), (3, 2), (5, 1)] [(2, 3), (5, 1), (73, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 2 [(2, 1)] [(2, 2), (5, 2), (29, 1)] [(2, 3), (3, 1), (11, 2)]
]

private lemma wits115_ok : checkWitSpan 2878 wits115 = true := by rfl

private lemma wits115_len : wits115.length = 25 := by rfl

private def wits116 : List WitEntry := [
  .prime 6 [(2, 1), (3, 1)],
  .prac 24 [(2, 3), (3, 1)] [(2, 6), (3, 2), (5, 1)] [(2, 4), (3, 1), (61, 1)],
  .prime 48 [(2, 4), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (5, 2), (29, 1)] [(2, 5), (7, 1), (13, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 1), (11, 2)] [(2, 5), (7, 1), (13, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 1), (11, 2)] [(2, 2), (3, 6)],
  .prime 60 [(2, 2), (3, 1), (5, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 1), (11, 2)] [(2, 3), (5, 1), (73, 1)],
  .prime 4 [(2, 2)],
  .prac 2 [(2, 1)] [(2, 5), (7, 1), (13, 1)] [(2, 2), (3, 6)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 4 [(2, 2)] [(2, 5), (7, 1), (13, 1)] [(2, 3), (5, 1), (73, 1)],
  .prime 84 [(2, 2), (3, 1), (7, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 6)] [(2, 3), (5, 1), (73, 1)],
  .prime 100 [(2, 2), (5, 2)],
  .prac 8 [(2, 3)] [(2, 5), (7, 1), (13, 1)] [(2, 4), (3, 1), (61, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 6)] [(2, 4), (3, 1), (61, 1)],
  .prime 126 [(2, 1), (3, 2), (7, 1)],
  .prac 4 [(2, 2)] [(2, 3), (5, 1), (73, 1)] [(2, 4), (3, 1), (61, 1)],
  .prime 28 [(2, 2), (7, 1)],
  .prac 66 [(2, 1), (3, 1), (11, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)] [(2, 4), (11, 1), (17, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)]
]

private lemma wits116_ok : checkWitSpan 2903 wits116 = true := by rfl

private lemma wits116_len : wits116.length = 25 := by rfl

private def wits117 : List WitEntry := [
  .prac 12 [(2, 2), (3, 1)] [(2, 2), (3, 6)] [(2, 2), (3, 1), (5, 1), (7, 2)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 30 [(2, 1), (3, 1), (5, 1)] [(2, 2), (5, 2), (29, 1)] [(2, 4), (5, 1), (37, 1)],
  .prime 80 [(2, 4), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (5, 1), (73, 1)] [(2, 7), (23, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 4), (3, 1), (61, 1)] [(2, 2), (3, 1), (5, 1), (7, 2)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 8 [(2, 3)] [(2, 4), (3, 1), (61, 1)] [(2, 7), (23, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 78 [(2, 1), (3, 1), (13, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)] [(2, 3), (13, 1), (29, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 4), (3, 1), (61, 1)] [(2, 3), (3, 2), (41, 1)],
  .prime 108 [(2, 2), (3, 3)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (5, 1), (7, 2)] [(2, 7), (23, 1)],
  .prime 56 [(2, 3), (7, 1)],
  .prac 16 [(2, 4)] [(2, 4), (3, 1), (61, 1)] [(2, 4), (5, 1), (37, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 1), (5, 1), (7, 2)] [(2, 3), (3, 2), (41, 1)],
  .prime 90 [(2, 1), (3, 2), (5, 1)],
  .prac 4 [(2, 2)] [(2, 7), (23, 1)] [(2, 3), (3, 2), (41, 1)],
  .prime 88 [(2, 3), (11, 1)],
  .prac 90 [(2, 1), (3, 2), (5, 1)] [(2, 2), (5, 1), (11, 1), (13, 1)] [(2, 5), (5, 1), (19, 1)],
  .prime 12 [(2, 2), (3, 1)],
  .prac 8 [(2, 3)] [(2, 7), (23, 1)] [(2, 4), (5, 1), (37, 1)]
]

private lemma wits117_ok : checkWitSpan 2928 wits117 = true := by rfl

private lemma wits117_len : wits117.length = 25 := by rfl

private def wits118 : List WitEntry := [
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 54 [(2, 1), (3, 3)] [(2, 2), (5, 2), (29, 1)] [(2, 6), (47, 1)],
  .prime 2 [(2, 1)],
  .prac 4 [(2, 2)] [(2, 3), (3, 2), (41, 1)] [(2, 4), (5, 1), (37, 1)],
  .prime 54 [(2, 1), (3, 3)],
  .prac 6 [(2, 1), (3, 1)] [(2, 3), (3, 2), (41, 1)] [(2, 2), (3, 1), (13, 1), (19, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prac 8 [(2, 3)] [(2, 3), (3, 2), (41, 1)] [(2, 3), (7, 1), (53, 1)],
  .prime 8 [(2, 3)],
  .prac 2 [(2, 1)] [(2, 4), (5, 1), (37, 1)] [(2, 2), (3, 1), (13, 1), (19, 1)],
  .prime 6 [(2, 1), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (5, 1), (37, 1)] [(2, 3), (7, 1), (53, 1)],
  .prime 198 [(2, 1), (3, 2), (11, 1)],
  .prac 2 [(2, 1)] [(2, 2), (3, 1), (13, 1), (19, 1)] [(2, 3), (7, 1), (53, 1)],
  .prime 4 [(2, 2)],
  .prac 8 [(2, 3)] [(2, 4), (5, 1), (37, 1)] [(2, 5), (3, 1), (31, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prime 1 [],
  .prime 288 [(2, 5), (3, 2)],
  .prac 4 [(2, 2)] [(2, 3), (7, 1), (53, 1)] [(2, 5), (3, 1), (31, 1)],
  .prime 64 [(2, 6)],
  .prac 414 [(2, 1), (3, 2), (23, 1)] [(2, 9), (5, 1)] [(2, 2), (7, 1), (11, 2)],
  .prime 36 [(2, 2), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 1), (3, 3), (5, 1), (11, 1)] [(2, 1), (3, 1), (7, 1), (71, 1)],
  .prime 24 [(2, 3), (3, 1)]
]

private lemma wits118_ok : checkWitSpan 2953 wits118 = true := by rfl

private lemma wits118_len : wits118.length = 25 := by rfl

private def wits119 : List WitEntry := [
  .prac 558 [(2, 1), (3, 2), (31, 1)] [(2, 2), (5, 1), (11, 2)] [(2, 4), (13, 1), (17, 1)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 3), (7, 1), (53, 1)] [(2, 4), (11, 1), (17, 1)],
  .prime 18 [(2, 1), (3, 2)],
  .prac 6 [(2, 1), (3, 1)] [(2, 5), (3, 1), (31, 1)] [(2, 2), (3, 2), (83, 1)],
  .prime 66 [(2, 1), (3, 1), (11, 1)],
  .prac 8 [(2, 3)] [(2, 5), (3, 1), (31, 1)] [(2, 4), (11, 1), (17, 1)],
  .prime 16 [(2, 4)],
  .prac 234 [(2, 1), (3, 2), (13, 1)] [(2, 6), (43, 1)] [(2, 2), (5, 1), (7, 1), (23, 1)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 12 [(2, 2), (3, 1)] [(2, 5), (3, 1), (31, 1)] [(2, 3), (3, 1), (5, 3)],
  .prime 72 [(2, 3), (3, 2)],
  .prac 2 [(2, 1)] [(2, 2), (3, 2), (83, 1)] [(2, 4), (11, 1), (17, 1)],
  .prime 20 [(2, 2), (5, 1)],
  .prac 16 [(2, 4)] [(2, 5), (3, 1), (31, 1)] [(2, 6), (47, 1)],
  .prime 30 [(2, 1), (3, 1), (5, 1)],
  .prac 6 [(2, 1), (3, 1)] [(2, 2), (3, 2), (83, 1)] [(2, 3), (3, 1), (5, 3)],
  .prime 24 [(2, 3), (3, 1)],
  .prac 4 [(2, 2)] [(2, 4), (11, 1), (17, 1)] [(2, 3), (3, 1), (5, 3)],
  .prime 40 [(2, 3), (5, 1)],
  .prac 702 [(2, 1), (3, 3), (13, 1)] [(2, 3), (7, 1), (41, 1)] [(2, 2), (5, 2), (37, 1)],
  .prime 42 [(2, 1), (3, 1), (7, 1)],
  .prime 1 []
]

private lemma wits119_ok : checkWitSpan 2978 wits119 = true := by rfl

private lemma wits119_len : wits119.length = 23 := by rfl

private lemma group0_ok : ∀ n : ℕ, 3 ≤ n → n < 253 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 28
  · exact checkWitSpan_sound 3 wits0 wits0_ok n (by omega) (by rw [wits0_len]; omega)
  by_cases h1 : n < 53
  · exact checkWitSpan_sound 28 wits1 wits1_ok n (by omega) (by rw [wits1_len]; omega)
  by_cases h2 : n < 78
  · exact checkWitSpan_sound 53 wits2 wits2_ok n (by omega) (by rw [wits2_len]; omega)
  by_cases h3 : n < 103
  · exact checkWitSpan_sound 78 wits3 wits3_ok n (by omega) (by rw [wits3_len]; omega)
  by_cases h4 : n < 128
  · exact checkWitSpan_sound 103 wits4 wits4_ok n (by omega) (by rw [wits4_len]; omega)
  by_cases h5 : n < 153
  · exact checkWitSpan_sound 128 wits5 wits5_ok n (by omega) (by rw [wits5_len]; omega)
  by_cases h6 : n < 178
  · exact checkWitSpan_sound 153 wits6 wits6_ok n (by omega) (by rw [wits6_len]; omega)
  by_cases h7 : n < 203
  · exact checkWitSpan_sound 178 wits7 wits7_ok n (by omega) (by rw [wits7_len]; omega)
  by_cases h8 : n < 228
  · exact checkWitSpan_sound 203 wits8 wits8_ok n (by omega) (by rw [wits8_len]; omega)
  exact checkWitSpan_sound 228 wits9 wits9_ok n (by omega) (by rw [wits9_len]; omega)

private lemma group1_ok : ∀ n : ℕ, 253 ≤ n → n < 503 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 278
  · exact checkWitSpan_sound 253 wits10 wits10_ok n (by omega) (by rw [wits10_len]; omega)
  by_cases h1 : n < 303
  · exact checkWitSpan_sound 278 wits11 wits11_ok n (by omega) (by rw [wits11_len]; omega)
  by_cases h2 : n < 328
  · exact checkWitSpan_sound 303 wits12 wits12_ok n (by omega) (by rw [wits12_len]; omega)
  by_cases h3 : n < 353
  · exact checkWitSpan_sound 328 wits13 wits13_ok n (by omega) (by rw [wits13_len]; omega)
  by_cases h4 : n < 378
  · exact checkWitSpan_sound 353 wits14 wits14_ok n (by omega) (by rw [wits14_len]; omega)
  by_cases h5 : n < 403
  · exact checkWitSpan_sound 378 wits15 wits15_ok n (by omega) (by rw [wits15_len]; omega)
  by_cases h6 : n < 428
  · exact checkWitSpan_sound 403 wits16 wits16_ok n (by omega) (by rw [wits16_len]; omega)
  by_cases h7 : n < 453
  · exact checkWitSpan_sound 428 wits17 wits17_ok n (by omega) (by rw [wits17_len]; omega)
  by_cases h8 : n < 478
  · exact checkWitSpan_sound 453 wits18 wits18_ok n (by omega) (by rw [wits18_len]; omega)
  exact checkWitSpan_sound 478 wits19 wits19_ok n (by omega) (by rw [wits19_len]; omega)

private lemma group2_ok : ∀ n : ℕ, 503 ≤ n → n < 753 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 528
  · exact checkWitSpan_sound 503 wits20 wits20_ok n (by omega) (by rw [wits20_len]; omega)
  by_cases h1 : n < 553
  · exact checkWitSpan_sound 528 wits21 wits21_ok n (by omega) (by rw [wits21_len]; omega)
  by_cases h2 : n < 578
  · exact checkWitSpan_sound 553 wits22 wits22_ok n (by omega) (by rw [wits22_len]; omega)
  by_cases h3 : n < 603
  · exact checkWitSpan_sound 578 wits23 wits23_ok n (by omega) (by rw [wits23_len]; omega)
  by_cases h4 : n < 628
  · exact checkWitSpan_sound 603 wits24 wits24_ok n (by omega) (by rw [wits24_len]; omega)
  by_cases h5 : n < 653
  · exact checkWitSpan_sound 628 wits25 wits25_ok n (by omega) (by rw [wits25_len]; omega)
  by_cases h6 : n < 678
  · exact checkWitSpan_sound 653 wits26 wits26_ok n (by omega) (by rw [wits26_len]; omega)
  by_cases h7 : n < 703
  · exact checkWitSpan_sound 678 wits27 wits27_ok n (by omega) (by rw [wits27_len]; omega)
  by_cases h8 : n < 728
  · exact checkWitSpan_sound 703 wits28 wits28_ok n (by omega) (by rw [wits28_len]; omega)
  exact checkWitSpan_sound 728 wits29 wits29_ok n (by omega) (by rw [wits29_len]; omega)

private lemma group3_ok : ∀ n : ℕ, 753 ≤ n → n < 1003 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 778
  · exact checkWitSpan_sound 753 wits30 wits30_ok n (by omega) (by rw [wits30_len]; omega)
  by_cases h1 : n < 803
  · exact checkWitSpan_sound 778 wits31 wits31_ok n (by omega) (by rw [wits31_len]; omega)
  by_cases h2 : n < 828
  · exact checkWitSpan_sound 803 wits32 wits32_ok n (by omega) (by rw [wits32_len]; omega)
  by_cases h3 : n < 853
  · exact checkWitSpan_sound 828 wits33 wits33_ok n (by omega) (by rw [wits33_len]; omega)
  by_cases h4 : n < 878
  · exact checkWitSpan_sound 853 wits34 wits34_ok n (by omega) (by rw [wits34_len]; omega)
  by_cases h5 : n < 903
  · exact checkWitSpan_sound 878 wits35 wits35_ok n (by omega) (by rw [wits35_len]; omega)
  by_cases h6 : n < 928
  · exact checkWitSpan_sound 903 wits36 wits36_ok n (by omega) (by rw [wits36_len]; omega)
  by_cases h7 : n < 953
  · exact checkWitSpan_sound 928 wits37 wits37_ok n (by omega) (by rw [wits37_len]; omega)
  by_cases h8 : n < 978
  · exact checkWitSpan_sound 953 wits38 wits38_ok n (by omega) (by rw [wits38_len]; omega)
  exact checkWitSpan_sound 978 wits39 wits39_ok n (by omega) (by rw [wits39_len]; omega)

private lemma group4_ok : ∀ n : ℕ, 1003 ≤ n → n < 1253 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1028
  · exact checkWitSpan_sound 1003 wits40 wits40_ok n (by omega) (by rw [wits40_len]; omega)
  by_cases h1 : n < 1053
  · exact checkWitSpan_sound 1028 wits41 wits41_ok n (by omega) (by rw [wits41_len]; omega)
  by_cases h2 : n < 1078
  · exact checkWitSpan_sound 1053 wits42 wits42_ok n (by omega) (by rw [wits42_len]; omega)
  by_cases h3 : n < 1103
  · exact checkWitSpan_sound 1078 wits43 wits43_ok n (by omega) (by rw [wits43_len]; omega)
  by_cases h4 : n < 1128
  · exact checkWitSpan_sound 1103 wits44 wits44_ok n (by omega) (by rw [wits44_len]; omega)
  by_cases h5 : n < 1153
  · exact checkWitSpan_sound 1128 wits45 wits45_ok n (by omega) (by rw [wits45_len]; omega)
  by_cases h6 : n < 1178
  · exact checkWitSpan_sound 1153 wits46 wits46_ok n (by omega) (by rw [wits46_len]; omega)
  by_cases h7 : n < 1203
  · exact checkWitSpan_sound 1178 wits47 wits47_ok n (by omega) (by rw [wits47_len]; omega)
  by_cases h8 : n < 1228
  · exact checkWitSpan_sound 1203 wits48 wits48_ok n (by omega) (by rw [wits48_len]; omega)
  exact checkWitSpan_sound 1228 wits49 wits49_ok n (by omega) (by rw [wits49_len]; omega)

private lemma group5_ok : ∀ n : ℕ, 1253 ≤ n → n < 1503 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1278
  · exact checkWitSpan_sound 1253 wits50 wits50_ok n (by omega) (by rw [wits50_len]; omega)
  by_cases h1 : n < 1303
  · exact checkWitSpan_sound 1278 wits51 wits51_ok n (by omega) (by rw [wits51_len]; omega)
  by_cases h2 : n < 1328
  · exact checkWitSpan_sound 1303 wits52 wits52_ok n (by omega) (by rw [wits52_len]; omega)
  by_cases h3 : n < 1353
  · exact checkWitSpan_sound 1328 wits53 wits53_ok n (by omega) (by rw [wits53_len]; omega)
  by_cases h4 : n < 1378
  · exact checkWitSpan_sound 1353 wits54 wits54_ok n (by omega) (by rw [wits54_len]; omega)
  by_cases h5 : n < 1403
  · exact checkWitSpan_sound 1378 wits55 wits55_ok n (by omega) (by rw [wits55_len]; omega)
  by_cases h6 : n < 1428
  · exact checkWitSpan_sound 1403 wits56 wits56_ok n (by omega) (by rw [wits56_len]; omega)
  by_cases h7 : n < 1453
  · exact checkWitSpan_sound 1428 wits57 wits57_ok n (by omega) (by rw [wits57_len]; omega)
  by_cases h8 : n < 1478
  · exact checkWitSpan_sound 1453 wits58 wits58_ok n (by omega) (by rw [wits58_len]; omega)
  exact checkWitSpan_sound 1478 wits59 wits59_ok n (by omega) (by rw [wits59_len]; omega)

private lemma group6_ok : ∀ n : ℕ, 1503 ≤ n → n < 1753 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1528
  · exact checkWitSpan_sound 1503 wits60 wits60_ok n (by omega) (by rw [wits60_len]; omega)
  by_cases h1 : n < 1553
  · exact checkWitSpan_sound 1528 wits61 wits61_ok n (by omega) (by rw [wits61_len]; omega)
  by_cases h2 : n < 1578
  · exact checkWitSpan_sound 1553 wits62 wits62_ok n (by omega) (by rw [wits62_len]; omega)
  by_cases h3 : n < 1603
  · exact checkWitSpan_sound 1578 wits63 wits63_ok n (by omega) (by rw [wits63_len]; omega)
  by_cases h4 : n < 1628
  · exact checkWitSpan_sound 1603 wits64 wits64_ok n (by omega) (by rw [wits64_len]; omega)
  by_cases h5 : n < 1653
  · exact checkWitSpan_sound 1628 wits65 wits65_ok n (by omega) (by rw [wits65_len]; omega)
  by_cases h6 : n < 1678
  · exact checkWitSpan_sound 1653 wits66 wits66_ok n (by omega) (by rw [wits66_len]; omega)
  by_cases h7 : n < 1703
  · exact checkWitSpan_sound 1678 wits67 wits67_ok n (by omega) (by rw [wits67_len]; omega)
  by_cases h8 : n < 1728
  · exact checkWitSpan_sound 1703 wits68 wits68_ok n (by omega) (by rw [wits68_len]; omega)
  exact checkWitSpan_sound 1728 wits69 wits69_ok n (by omega) (by rw [wits69_len]; omega)

private lemma group7_ok : ∀ n : ℕ, 1753 ≤ n → n < 2003 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1778
  · exact checkWitSpan_sound 1753 wits70 wits70_ok n (by omega) (by rw [wits70_len]; omega)
  by_cases h1 : n < 1803
  · exact checkWitSpan_sound 1778 wits71 wits71_ok n (by omega) (by rw [wits71_len]; omega)
  by_cases h2 : n < 1828
  · exact checkWitSpan_sound 1803 wits72 wits72_ok n (by omega) (by rw [wits72_len]; omega)
  by_cases h3 : n < 1853
  · exact checkWitSpan_sound 1828 wits73 wits73_ok n (by omega) (by rw [wits73_len]; omega)
  by_cases h4 : n < 1878
  · exact checkWitSpan_sound 1853 wits74 wits74_ok n (by omega) (by rw [wits74_len]; omega)
  by_cases h5 : n < 1903
  · exact checkWitSpan_sound 1878 wits75 wits75_ok n (by omega) (by rw [wits75_len]; omega)
  by_cases h6 : n < 1928
  · exact checkWitSpan_sound 1903 wits76 wits76_ok n (by omega) (by rw [wits76_len]; omega)
  by_cases h7 : n < 1953
  · exact checkWitSpan_sound 1928 wits77 wits77_ok n (by omega) (by rw [wits77_len]; omega)
  by_cases h8 : n < 1978
  · exact checkWitSpan_sound 1953 wits78 wits78_ok n (by omega) (by rw [wits78_len]; omega)
  exact checkWitSpan_sound 1978 wits79 wits79_ok n (by omega) (by rw [wits79_len]; omega)

private lemma group8_ok : ∀ n : ℕ, 2003 ≤ n → n < 2253 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2028
  · exact checkWitSpan_sound 2003 wits80 wits80_ok n (by omega) (by rw [wits80_len]; omega)
  by_cases h1 : n < 2053
  · exact checkWitSpan_sound 2028 wits81 wits81_ok n (by omega) (by rw [wits81_len]; omega)
  by_cases h2 : n < 2078
  · exact checkWitSpan_sound 2053 wits82 wits82_ok n (by omega) (by rw [wits82_len]; omega)
  by_cases h3 : n < 2103
  · exact checkWitSpan_sound 2078 wits83 wits83_ok n (by omega) (by rw [wits83_len]; omega)
  by_cases h4 : n < 2128
  · exact checkWitSpan_sound 2103 wits84 wits84_ok n (by omega) (by rw [wits84_len]; omega)
  by_cases h5 : n < 2153
  · exact checkWitSpan_sound 2128 wits85 wits85_ok n (by omega) (by rw [wits85_len]; omega)
  by_cases h6 : n < 2178
  · exact checkWitSpan_sound 2153 wits86 wits86_ok n (by omega) (by rw [wits86_len]; omega)
  by_cases h7 : n < 2203
  · exact checkWitSpan_sound 2178 wits87 wits87_ok n (by omega) (by rw [wits87_len]; omega)
  by_cases h8 : n < 2228
  · exact checkWitSpan_sound 2203 wits88 wits88_ok n (by omega) (by rw [wits88_len]; omega)
  exact checkWitSpan_sound 2228 wits89 wits89_ok n (by omega) (by rw [wits89_len]; omega)

private lemma group9_ok : ∀ n : ℕ, 2253 ≤ n → n < 2503 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2278
  · exact checkWitSpan_sound 2253 wits90 wits90_ok n (by omega) (by rw [wits90_len]; omega)
  by_cases h1 : n < 2303
  · exact checkWitSpan_sound 2278 wits91 wits91_ok n (by omega) (by rw [wits91_len]; omega)
  by_cases h2 : n < 2328
  · exact checkWitSpan_sound 2303 wits92 wits92_ok n (by omega) (by rw [wits92_len]; omega)
  by_cases h3 : n < 2353
  · exact checkWitSpan_sound 2328 wits93 wits93_ok n (by omega) (by rw [wits93_len]; omega)
  by_cases h4 : n < 2378
  · exact checkWitSpan_sound 2353 wits94 wits94_ok n (by omega) (by rw [wits94_len]; omega)
  by_cases h5 : n < 2403
  · exact checkWitSpan_sound 2378 wits95 wits95_ok n (by omega) (by rw [wits95_len]; omega)
  by_cases h6 : n < 2428
  · exact checkWitSpan_sound 2403 wits96 wits96_ok n (by omega) (by rw [wits96_len]; omega)
  by_cases h7 : n < 2453
  · exact checkWitSpan_sound 2428 wits97 wits97_ok n (by omega) (by rw [wits97_len]; omega)
  by_cases h8 : n < 2478
  · exact checkWitSpan_sound 2453 wits98 wits98_ok n (by omega) (by rw [wits98_len]; omega)
  exact checkWitSpan_sound 2478 wits99 wits99_ok n (by omega) (by rw [wits99_len]; omega)

private lemma group10_ok : ∀ n : ℕ, 2503 ≤ n → n < 2753 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2528
  · exact checkWitSpan_sound 2503 wits100 wits100_ok n (by omega) (by rw [wits100_len]; omega)
  by_cases h1 : n < 2553
  · exact checkWitSpan_sound 2528 wits101 wits101_ok n (by omega) (by rw [wits101_len]; omega)
  by_cases h2 : n < 2578
  · exact checkWitSpan_sound 2553 wits102 wits102_ok n (by omega) (by rw [wits102_len]; omega)
  by_cases h3 : n < 2603
  · exact checkWitSpan_sound 2578 wits103 wits103_ok n (by omega) (by rw [wits103_len]; omega)
  by_cases h4 : n < 2628
  · exact checkWitSpan_sound 2603 wits104 wits104_ok n (by omega) (by rw [wits104_len]; omega)
  by_cases h5 : n < 2653
  · exact checkWitSpan_sound 2628 wits105 wits105_ok n (by omega) (by rw [wits105_len]; omega)
  by_cases h6 : n < 2678
  · exact checkWitSpan_sound 2653 wits106 wits106_ok n (by omega) (by rw [wits106_len]; omega)
  by_cases h7 : n < 2703
  · exact checkWitSpan_sound 2678 wits107 wits107_ok n (by omega) (by rw [wits107_len]; omega)
  by_cases h8 : n < 2728
  · exact checkWitSpan_sound 2703 wits108 wits108_ok n (by omega) (by rw [wits108_len]; omega)
  exact checkWitSpan_sound 2728 wits109 wits109_ok n (by omega) (by rw [wits109_len]; omega)

private lemma group11_ok : ∀ n : ℕ, 2753 ≤ n → n < 3001 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2778
  · exact checkWitSpan_sound 2753 wits110 wits110_ok n (by omega) (by rw [wits110_len]; omega)
  by_cases h1 : n < 2803
  · exact checkWitSpan_sound 2778 wits111 wits111_ok n (by omega) (by rw [wits111_len]; omega)
  by_cases h2 : n < 2828
  · exact checkWitSpan_sound 2803 wits112 wits112_ok n (by omega) (by rw [wits112_len]; omega)
  by_cases h3 : n < 2853
  · exact checkWitSpan_sound 2828 wits113 wits113_ok n (by omega) (by rw [wits113_len]; omega)
  by_cases h4 : n < 2878
  · exact checkWitSpan_sound 2853 wits114 wits114_ok n (by omega) (by rw [wits114_len]; omega)
  by_cases h5 : n < 2903
  · exact checkWitSpan_sound 2878 wits115 wits115_ok n (by omega) (by rw [wits115_len]; omega)
  by_cases h6 : n < 2928
  · exact checkWitSpan_sound 2903 wits116 wits116_ok n (by omega) (by rw [wits116_len]; omega)
  by_cases h7 : n < 2953
  · exact checkWitSpan_sound 2928 wits117 wits117_ok n (by omega) (by rw [wits117_len]; omega)
  by_cases h8 : n < 2978
  · exact checkWitSpan_sound 2953 wits118 wits118_ok n (by omega) (by rw [wits118_len]; omega)
  exact checkWitSpan_sound 2978 wits119 wits119_ok n (by omega) (by rw [wits119_len]; omega)

end OeisA209312H1

open OeisA209312H1 OMA.S_oeis_a209312 in
/-- Certified proof of `OMA.R_oeis_a209312_R1.H1` (`2 < n ≤ 3000`). -/
theorem OMA.solution : OMA.R_oeis_a209312_R1.H1 := by
  intro n hn3 hn3000
  by_cases hg0 : n < 253
  · exact group0_ok n (by omega) hg0
  by_cases hg1 : n < 503
  · exact group1_ok n (by omega) hg1
  by_cases hg2 : n < 753
  · exact group2_ok n (by omega) hg2
  by_cases hg3 : n < 1003
  · exact group3_ok n (by omega) hg3
  by_cases hg4 : n < 1253
  · exact group4_ok n (by omega) hg4
  by_cases hg5 : n < 1503
  · exact group5_ok n (by omega) hg5
  by_cases hg6 : n < 1753
  · exact group6_ok n (by omega) hg6
  by_cases hg7 : n < 2003
  · exact group7_ok n (by omega) hg7
  by_cases hg8 : n < 2253
  · exact group8_ok n (by omega) hg8
  by_cases hg9 : n < 2503
  · exact group9_ok n (by omega) hg9
  by_cases hg10 : n < 2753
  · exact group10_ok n (by omega) hg10
  exact group11_ok n (by omega) (by omega)
