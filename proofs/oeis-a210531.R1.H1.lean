import OMAReductions.R_oeis_a210531_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a210531_R1.H1` (`0 < n ≤ 3000` case of OEIS A210531).

For each `1 ≤ n ≤ 3000`, we exhibit `k < n` such that `n + k^3` is certified practical via
Stewart's prime-power criterion (`practical_mul_prime_pow`), with all prime factors `≤ 839`
certified by trial division up to `29` (`31^2 = 961 > 960`).
-/

namespace OeisA210531H1

open OMA.S_oeis_a210531

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
private def smallPrimes : List ℕ := sp0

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

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide

private def checkSmallSpan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let d := lo + n
    (!(firstDiv [2, 3, 5, 7, 11] d).isNone || (d ∈ smallPrimes)) && checkSmallSpan lo n

private lemma smallSpan0 : checkSmallSpan 12 19 = true := by rfl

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

private lemma smallPrimes_complete : ∀ d : ℕ, 2 ≤ d → d ≤ 30 → Nat.Prime d → d ∈ smallPrimes := by
  intro d hd2 hd30 hp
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
    exact checkSmallSpan_spec 12 19 d smallSpan0 (by omega) (by omega) hnone

private lemma isPrimeFast_sound {m : ℕ} (hm : m ≤ 960) (h : isPrimeFast m = true) :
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
      have hle : m.minFac ≤ 30 := by
        by_contra hgt
        have h31 : 31 ≤ m.minFac := by omega
        have : 31 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h31 2
        omega
      exact hno m.minFac (smallPrimes_complete m.minFac hp.two_le hle hp) (Nat.minFac_dvd m)
    | some p =>
      rw [hfd] at h
      simp only [beq_iff_eq] at h
      obtain ⟨hmem, _⟩ := firstDiv_some hfd
      rw [← h]
      exact smallPrimes_prime p hmem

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
    Nat.ble p 960 && isPrimeFast p && Nat.ble 1 e && !(m % p == 0) && Nat.ble p (S + 1) &&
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
    rcases h with ⟨⟨⟨⟨⟨hpbd, hpf⟩, he1⟩, hmod⟩, hple⟩, hrest⟩
    have hp : p.Prime := isPrimeFast_sound hpbd hpf
    have hndvd : ¬ p ∣ m := fun hd => by simp [Nat.dvd_iff_mod_eq_zero.mp hd] at hmod
    obtain ⟨hm', hS'⟩ := practical_mul_prime_pow hm hS hp hndvd hple (e := e)
    exact ih (m * p ^ e) (S * geomSum p e) target hm' hS' hrest

private lemma checkPrac_sound (target : ℕ) (cs : List (ℕ × ℕ))
    (h : checkPrac target cs = true) : Practical target :=
  checkPracAux_sound cs 1 1 target practical_one (by decide) h

private def checkWitSpan (lo : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (k, ck) :: ws => Nat.blt k lo && checkPrac (lo + k ^ 3) ck && checkWitSpan (lo + 1) ws

private lemma checkWitSpan_sound (lo : ℕ) (ws : List (ℕ × List (ℕ × ℕ)))
    (h : checkWitSpan lo ws = true) :
    ∀ n, lo ≤ n → n < lo + ws.length → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  induction ws generalizing lo with
  | nil => intro n h1 h2; simp at h2; omega
  | cons w ws ih =>
    rcases w with ⟨k, ck⟩
    intro n h1 h2
    simp only [checkWitSpan, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [List.length_cons] at h2
    by_cases hcur : n = lo
    · subst hcur
      exact ⟨k, h.1.1, checkPrac_sound (n + k ^ 3) ck h.1.2⟩
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private def wits0 : List (ℕ × List (ℕ × ℕ)) := [
  (0, []),
  (0, [(2, 1)]),
  (1, [(2, 2)]),
  (0, [(2, 2)]),
  (1, [(2, 1), (3, 1)]),
  (0, [(2, 1), (3, 1)]),
  (1, [(2, 3)]),
  (0, [(2, 3)]),
  (3, [(2, 2), (3, 2)]),
  (2, [(2, 1), (3, 2)]),
  (1, [(2, 2), (3, 1)]),
  (0, [(2, 2), (3, 1)]),
  (3, [(2, 3), (5, 1)]),
  (4, [(2, 1), (3, 1), (13, 1)]),
  (1, [(2, 4)]),
  (0, [(2, 4)]),
  (1, [(2, 1), (3, 2)]),
  (0, [(2, 1), (3, 2)]),
  (1, [(2, 2), (5, 1)]),
  (0, [(2, 2), (5, 1)]),
  (3, [(2, 4), (3, 1)]),
  (2, [(2, 1), (3, 1), (5, 1)]),
  (1, [(2, 3), (3, 1)]),
  (0, [(2, 3), (3, 1)]),
  (5, [(2, 1), (3, 1), (5, 2)])
]

private lemma wits0_ok : checkWitSpan 1 wits0 = true := by rfl

private lemma wits0_len : wits0.length = 25 := by rfl

private def wits1 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 2), (5, 1)]),
  (1, [(2, 2), (7, 1)]),
  (0, [(2, 2), (7, 1)]),
  (1, [(2, 1), (3, 1), (5, 1)]),
  (0, [(2, 1), (3, 1), (5, 1)]),
  (1, [(2, 5)]),
  (0, [(2, 5)]),
  (3, [(2, 2), (3, 1), (5, 1)]),
  (2, [(2, 1), (3, 1), (7, 1)]),
  (1, [(2, 2), (3, 2)]),
  (0, [(2, 2), (3, 2)]),
  (3, [(2, 6)]),
  (16, [(2, 1), (3, 1), (13, 1), (53, 1)]),
  (1, [(2, 3), (5, 1)]),
  (0, [(2, 3), (5, 1)]),
  (1, [(2, 1), (3, 1), (7, 1)]),
  (0, [(2, 1), (3, 1), (7, 1)]),
  (5, [(2, 3), (3, 1), (7, 1)]),
  (4, [(2, 2), (3, 3)]),
  (3, [(2, 3), (3, 2)]),
  (2, [(2, 1), (3, 3)]),
  (1, [(2, 4), (3, 1)]),
  (0, [(2, 4), (3, 1)]),
  (7, [(2, 3), (7, 2)]),
  (10, [(2, 1), (3, 1), (5, 2), (7, 1)])
]

private lemma wits1_ok : checkWitSpan 26 wits1 = true := by rfl

private lemma wits1_len : wits1.length = 25 := by rfl

private def wits2 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 1), (3, 1), (13, 1)]),
  (2, [(2, 2), (3, 1), (5, 1)]),
  (1, [(2, 1), (3, 3)]),
  (0, [(2, 1), (3, 3)]),
  (1, [(2, 3), (7, 1)]),
  (0, [(2, 3), (7, 1)]),
  (3, [(2, 2), (3, 1), (7, 1)]),
  (2, [(2, 1), (3, 1), (11, 1)]),
  (1, [(2, 2), (3, 1), (5, 1)]),
  (0, [(2, 2), (3, 1), (5, 1)]),
  (3, [(2, 3), (11, 1)]),
  (4, [(2, 1), (3, 2), (7, 1)]),
  (1, [(2, 6)]),
  (0, [(2, 6)]),
  (1, [(2, 1), (3, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (11, 1)]),
  (5, [(2, 6), (3, 1)]),
  (4, [(2, 2), (3, 1), (11, 1)]),
  (3, [(2, 5), (3, 1)]),
  (2, [(2, 1), (3, 1), (13, 1)]),
  (1, [(2, 3), (3, 2)]),
  (0, [(2, 3), (3, 2)]),
  (3, [(2, 2), (5, 2)]),
  (64, [(2, 1), (3, 1), (11, 1), (29, 1), (137, 1)]),
  (5, [(2, 3), (5, 2)])
]

private lemma wits2_ok : checkWitSpan 51 wits2 = true := by rfl

private lemma wits2_len : wits2.length = 25 := by rfl

private def wits3 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 2), (3, 1), (7, 1)]),
  (1, [(2, 1), (3, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (13, 1)]),
  (1, [(2, 4), (5, 1)]),
  (0, [(2, 4), (5, 1)]),
  (3, [(2, 2), (3, 3)]),
  (2, [(2, 1), (3, 2), (5, 1)]),
  (1, [(2, 2), (3, 1), (7, 1)]),
  (0, [(2, 2), (3, 1), (7, 1)]),
  (3, [(2, 4), (7, 1)]),
  (4, [(2, 1), (3, 1), (5, 2)]),
  (1, [(2, 3), (11, 1)]),
  (0, [(2, 3), (11, 1)]),
  (1, [(2, 1), (3, 2), (5, 1)]),
  (0, [(2, 1), (3, 2), (5, 1)]),
  (5, [(2, 3), (3, 3)]),
  (2, [(2, 2), (5, 2)]),
  (3, [(2, 3), (3, 1), (5, 1)]),
  (26, [(2, 1), (3, 1), (5, 1), (19, 1), (31, 1)]),
  (1, [(2, 5), (3, 1)]),
  (0, [(2, 5), (3, 1)]),
  (7, [(2, 3), (5, 1), (11, 1)]),
  (4, [(2, 1), (3, 4)]),
  (1, [(2, 2), (5, 2)]),
  (0, [(2, 2), (5, 2)])
]

private lemma wits3_ok : checkWitSpan 76 wits3 = true := by rfl

private lemma wits3_len : wits3.length = 25 := by rfl

private def wits4 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 7)]),
  (12, [(2, 1), (3, 1), (5, 1), (61, 1)]),
  (1, [(2, 3), (13, 1)]),
  (0, [(2, 3), (13, 1)]),
  (3, [(2, 2), (3, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (7, 2), (11, 1), (17, 1)]),
  (1, [(2, 2), (3, 3)]),
  (0, [(2, 2), (3, 3)]),
  (5, [(2, 1), (3, 2), (13, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (1, [(2, 4), (7, 1)]),
  (0, [(2, 4), (7, 1)]),
  (3, [(2, 2), (5, 1), (7, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (5, [(2, 4), (3, 1), (5, 1)]),
  (4, [(2, 2), (3, 2), (5, 1)]),
  (3, [(2, 4), (3, 2)]),
  (2, [(2, 1), (3, 2), (7, 1)]),
  (1, [(2, 3), (3, 1), (5, 1)]),
  (0, [(2, 3), (3, 1), (5, 1)]),
  (11, [(2, 2), (3, 1), (11, 2)]),
  (10, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (3, [(2, 1), (3, 1), (5, 2)]),
  (2, [(2, 2), (3, 1), (11, 1)]),
  (1, [(2, 1), (3, 2), (7, 1)])
]

private lemma wits4_ok : checkWitSpan 101 wits4 = true := by rfl

private lemma wits4_len : wits4.length = 25 := by rfl

private def wits5 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 1), (3, 2), (7, 1)]),
  (1, [(2, 7)]),
  (0, [(2, 7)]),
  (3, [(2, 2), (3, 1), (13, 1)]),
  (50, [(2, 1), (3, 1), (5, 1), (43, 1), (97, 1)]),
  (1, [(2, 2), (3, 1), (11, 1)]),
  (0, [(2, 2), (3, 1), (11, 1)]),
  (3, [(2, 5), (5, 1)]),
  (4, [(2, 1), (3, 2), (11, 1)]),
  (3, [(2, 1), (3, 4)]),
  (2, [(2, 4), (3, 2)]),
  (7, [(2, 5), (3, 1), (5, 1)]),
  (60, [(2, 1), (3, 1), (13, 1), (17, 1), (163, 1)]),
  (1, [(2, 2), (5, 1), (7, 1)]),
  (0, [(2, 2), (5, 1), (7, 1)]),
  (3, [(2, 3), (3, 1), (7, 1)]),
  (2, [(2, 1), (3, 1), (5, 2)]),
  (1, [(2, 4), (3, 2)]),
  (0, [(2, 4), (3, 2)]),
  (5, [(2, 1), (3, 3), (5, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (21, [(2, 6), (3, 1), (7, 2)]),
  (2, [(2, 2), (3, 1), (13, 1)]),
  (1, [(2, 1), (3, 1), (5, 2)]),
  (0, [(2, 1), (3, 1), (5, 2)])
]

private lemma wits5_ok : checkWitSpan 126 wits5 = true := by rfl

private lemma wits5_len : wits5.length = 25 := by rfl

private def wits6 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 4), (5, 1), (11, 1)]),
  (2, [(2, 5), (5, 1)]),
  (3, [(2, 2), (3, 2), (5, 1)]),
  (2, [(2, 1), (3, 4)]),
  (1, [(2, 2), (3, 1), (13, 1)]),
  (0, [(2, 2), (3, 1), (13, 1)]),
  (7, [(2, 2), (5, 3)]),
  (28, [(2, 1), (3, 1), (5, 1), (11, 1), (67, 1)]),
  (1, [(2, 5), (5, 1)]),
  (0, [(2, 5), (5, 1)]),
  (1, [(2, 1), (3, 4)]),
  (0, [(2, 1), (3, 4)]),
  (5, [(2, 5), (3, 2)]),
  (46, [(2, 2), (3, 1), (5, 4), (13, 1)]),
  (3, [(2, 6), (3, 1)]),
  (98, [(2, 1), (3, 1), (11, 1), (17, 1), (839, 1)]),
  (1, [(2, 3), (3, 1), (7, 1)]),
  (0, [(2, 3), (3, 1), (7, 1)]),
  (3, [(2, 2), (7, 2)]),
  (4, [(2, 1), (3, 2), (13, 1)]),
  (3, [(2, 1), (3, 2), (11, 1)]),
  (2, [(2, 2), (3, 2), (5, 1)]),
  (3, [(2, 3), (5, 2)]),
  (6, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (1, [(2, 4), (11, 1)])
]

private lemma wits6_ok : checkWitSpan 151 wits6 = true := by rfl

private lemma wits6_len : wits6.length = 25 := by rfl

private def wits7 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 4), (11, 1)]),
  (7, [(2, 3), (5, 1), (13, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (1, [(2, 2), (3, 2), (5, 1)]),
  (0, [(2, 2), (3, 2), (5, 1)]),
  (3, [(2, 4), (13, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (19, 2)]),
  (3, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (2, [(2, 6), (3, 1)]),
  (7, [(2, 4), (3, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (11, 1), (29, 1)]),
  (5, [(2, 3), (3, 1), (13, 1)]),
  (2, [(2, 2), (7, 2)]),
  (3, [(2, 3), (3, 3)]),
  (2, [(2, 1), (3, 2), (11, 1)]),
  (1, [(2, 6), (3, 1)]),
  (0, [(2, 6), (3, 1)]),
  (3, [(2, 2), (5, 1), (11, 1)]),
  (16, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (1, [(2, 2), (7, 2)]),
  (0, [(2, 2), (7, 2)]),
  (1, [(2, 1), (3, 2), (11, 1)]),
  (0, [(2, 1), (3, 2), (11, 1)]),
  (1, [(2, 3), (5, 2)]),
  (0, [(2, 3), (5, 2)])
]

private lemma wits7_ok : checkWitSpan 176 wits7 = true := by rfl

private lemma wits7_len : wits7.length = 25 := by rfl

private def wits8 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 5), (17, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (7, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (5, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (4, [(2, 1), (3, 3), (5, 1)]),
  (1, [(2, 4), (13, 1)]),
  (0, [(2, 4), (13, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (7, 1)]),
  (5, [(2, 4), (3, 1), (7, 1)]),
  (2, [(2, 2), (5, 1), (11, 1)]),
  (3, [(2, 4), (3, 1), (5, 1)]),
  (8, [(2, 1), (3, 1), (11, 2)]),
  (1, [(2, 3), (3, 3)]),
  (0, [(2, 3), (3, 3)]),
  (7, [(2, 4), (5, 1), (7, 1)]),
  (10, [(2, 1), (3, 1), (7, 1), (29, 1)]),
  (1, [(2, 2), (5, 1), (11, 1)]),
  (0, [(2, 2), (5, 1), (11, 1)]),
  (13, [(2, 1), (3, 1), (13, 1), (31, 1)]),
  (12, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (1, [(2, 5), (7, 1)]),
  (0, [(2, 5), (7, 1)]),
  (3, [(2, 2), (3, 2), (7, 1)])
]

private lemma wits8_ok : checkWitSpan 201 wits8 = true := by rfl

private lemma wits8_len : wits8.length = 25 := by rfl

private def wits9 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 1), (3, 2), (13, 1)]),
  (5, [(2, 5), (11, 1)]),
  (0, [(2, 2), (3, 1), (19, 1)]),
  (3, [(2, 8)]),
  (4, [(2, 1), (3, 1), (7, 2)]),
  (9, [(2, 6), (3, 1), (5, 1)]),
  (2, [(2, 4), (3, 1), (5, 1)]),
  (1, [(2, 1), (3, 2), (13, 1)]),
  (0, [(2, 1), (3, 2), (13, 1)]),
  (5, [(2, 3), (3, 2), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 2)]),
  (3, [(2, 3), (3, 1), (11, 1)]),
  (8, [(2, 1), (3, 1), (5, 3)]),
  (1, [(2, 4), (3, 1), (5, 1)]),
  (0, [(2, 4), (3, 1), (5, 1)]),
  (23, [(2, 3), (3, 1), (11, 1), (47, 1)]),
  (22, [(2, 1), (3, 2), (5, 1), (11, 2)]),
  (3, [(2, 1), (3, 3), (5, 1)]),
  (2, [(2, 2), (3, 2), (7, 1)]),
  (7, [(2, 2), (3, 1), (7, 2)]),
  (6, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (25, [(2, 9), (31, 1)]),
  (2, [(2, 8)]),
  (3, [(2, 2), (3, 1), (23, 1)]),
  (20, [(2, 1), (3, 1), (5, 3), (11, 1)])
]

private lemma wits9_ok : checkWitSpan 226 wits9 = true := by rfl

private lemma wits9_len : wits9.length = 25 := by rfl

private def wits10 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 2), (3, 2), (7, 1)]),
  (0, [(2, 2), (3, 2), (7, 1)]),
  (3, [(2, 3), (5, 1), (7, 1)]),
  (76, [(2, 1), (3, 1), (5, 1), (11, 4)]),
  (1, [(2, 8)]),
  (0, [(2, 8)]),
  (7, [(2, 3), (3, 1), (5, 2)]),
  (78, [(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (19, 1)]),
  (1, [(2, 2), (5, 1), (13, 1)]),
  (0, [(2, 2), (5, 1), (13, 1)]),
  (3, [(2, 5), (3, 2)]),
  (2, [(2, 1), (3, 3), (5, 1)]),
  (1, [(2, 3), (3, 1), (11, 1)]),
  (0, [(2, 3), (3, 1), (11, 1)]),
  (5, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (3, [(2, 1), (3, 1), (7, 2)]),
  (8, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (1, [(2, 1), (3, 3), (5, 1)]),
  (0, [(2, 1), (3, 3), (5, 1)]),
  (5, [(2, 2), (3, 2), (11, 1)]),
  (2, [(2, 3), (5, 1), (7, 1)]),
  (3, [(2, 2), (3, 1), (5, 2)]),
  (26, [(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]),
  (5, [(2, 4), (5, 2)])
]

private lemma wits10_ok : checkWitSpan 251 wits10 = true := by rfl

private lemma wits10_len : wits10.length = 25 := by rfl

private def wits11 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (5, 1), (17, 1)]),
  (3, [(2, 4), (19, 1)]),
  (16, [(2, 1), (3, 7)]),
  (1, [(2, 3), (5, 1), (7, 1)]),
  (0, [(2, 3), (5, 1), (7, 1)]),
  (3, [(2, 2), (7, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (5, 1), (67, 1)]),
  (5, [(2, 3), (3, 1), (17, 1)]),
  (6, [(2, 2), (5, 3)]),
  (3, [(2, 3), (3, 1), (13, 1)]),
  (2, [(2, 1), (3, 1), (7, 2)]),
  (1, [(2, 5), (3, 2)]),
  (0, [(2, 5), (3, 2)]),
  (11, [(2, 2), (3, 4), (5, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (43, 1)]),
  (5, [(2, 5), (13, 1)]),
  (2, [(2, 2), (3, 1), (5, 2)]),
  (1, [(2, 1), (3, 1), (7, 2)]),
  (0, [(2, 1), (3, 1), (7, 2)]),
  (5, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (4, [(2, 3), (3, 2), (5, 1)]),
  (3, [(2, 2), (3, 4)]),
  (8, [(2, 1), (3, 4), (5, 1)]),
  (1, [(2, 2), (3, 1), (5, 2)]),
  (0, [(2, 2), (3, 1), (5, 2)])
]

private lemma wits11_ok : checkWitSpan 276 wits11 = true := by rfl

private lemma wits11_len : wits11.length = 25 := by rfl

private def wits12 : List (ℕ × List (ℕ × ℕ)) := [
  (11, [(2, 5), (3, 1), (17, 1)]),
  (10, [(2, 1), (3, 1), (7, 1), (31, 1)]),
  (3, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (2, [(2, 3), (3, 1), (13, 1)]),
  (7, [(2, 3), (3, 4)]),
  (0, [(2, 1), (3, 2), (17, 1)]),
  (1, [(2, 2), (7, 1), (11, 1)]),
  (0, [(2, 2), (7, 1), (11, 1)]),
  (3, [(2, 4), (3, 1), (7, 1)]),
  (92, [(2, 1), (3, 1), (11, 2), (29, 1), (37, 1)]),
  (1, [(2, 3), (3, 1), (13, 1)]),
  (0, [(2, 3), (3, 1), (13, 1)]),
  (23, [(2, 6), (3, 1), (5, 1), (13, 1)]),
  (4, [(2, 1), (3, 3), (7, 1)]),
  (5, [(2, 3), (5, 1), (11, 1)]),
  (2, [(2, 2), (3, 4)]),
  (7, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (1, [(2, 6), (5, 1)]),
  (0, [(2, 6), (5, 1)]),
  (9, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (1, [(2, 2), (3, 4)]),
  (0, [(2, 2), (3, 4)]),
  (3, [(2, 5), (11, 1)])
]

private lemma wits12_ok : checkWitSpan 301 wits12 = true := by rfl

private lemma wits12_len : wits12.length = 25 := by rfl

private def wits13 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (9, [(2, 5), (3, 1), (11, 1)]),
  (2, [(2, 4), (3, 1), (7, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (11, 1)]),
  (5, [(2, 3), (3, 1), (19, 1)]),
  (4, [(2, 2), (3, 2), (11, 1)]),
  (3, [(2, 3), (3, 2), (5, 1)]),
  (2, [(2, 1), (3, 2), (19, 1)]),
  (1, [(2, 4), (3, 1), (7, 1)]),
  (0, [(2, 4), (3, 1), (7, 1)]),
  (3, [(2, 2), (7, 1), (13, 1)]),
  (208, [(2, 1), (3, 1), (5, 3), (13, 2), (71, 1)]),
  (21, [(2, 7), (3, 1), (5, 2)]),
  (0, [(2, 2), (5, 1), (17, 1)]),
  (19, [(2, 5), (3, 2), (5, 2)]),
  (18, [(2, 1), (3, 2), (7, 3)]),
  (5, [(2, 2), (3, 2), (13, 1)]),
  (2, [(2, 5), (11, 1)]),
  (23, [(2, 5), (17, 1), (23, 1)]),
  (8, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (25, [(2, 2), (3, 1), (11, 3)]),
  (0, [(2, 2), (3, 1), (29, 1)]),
  (11, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (10, [(2, 1), (3, 3), (5, 2)])
]

private lemma wits13_ok : checkWitSpan 326 wits13 = true := by rfl

private lemma wits13_len : wits13.length = 25 := by rfl

private def wits14 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 5), (11, 1)]),
  (0, [(2, 5), (11, 1)]),
  (43, [(2, 2), (3, 1), (5, 1), (11, 3)]),
  (6, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (5, [(2, 5), (3, 1), (5, 1)]),
  (2, [(2, 2), (7, 1), (13, 1)]),
  (3, [(2, 7), (3, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (29, 1)]),
  (1, [(2, 3), (3, 2), (5, 1)]),
  (0, [(2, 3), (3, 2), (5, 1)]),
  (5, [(2, 1), (3, 5)]),
  (52, [(2, 1), (3, 1), (5, 1), (37, 1), (127, 1)]),
  (1, [(2, 2), (7, 1), (13, 1)]),
  (0, [(2, 2), (7, 1), (13, 1)]),
  (3, [(2, 3), (7, 2)]),
  (24, [(2, 1), (3, 1), (5, 1), (11, 1), (43, 1)]),
  (17, [(2, 5), (3, 1), (5, 1), (11, 1)]),
  (4, [(2, 4), (3, 3)]),
  (3, [(2, 2), (3, 2), (11, 1)]),
  (2, [(2, 1), (3, 3), (7, 1)]),
  (9, [(2, 2), (5, 2), (11, 1)]),
  (6, [(2, 2), (3, 1), (7, 2)]),
  (3, [(2, 4), (5, 2)]),
  (76, [(2, 1), (3, 1), (5, 2), (29, 1), (101, 1)]),
  (5, [(2, 2), (5, 3)])
]

private lemma wits14_ok : checkWitSpan 351 wits14 = true := by rfl

private lemma wits14_len : wits14.length = 25 := by rfl

private def wits15 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 7), (3, 1)]),
  (1, [(2, 1), (3, 3), (7, 1)]),
  (0, [(2, 1), (3, 3), (7, 1)]),
  (5, [(2, 3), (3, 2), (7, 1)]),
  (0, [(2, 2), (5, 1), (19, 1)]),
  (3, [(2, 3), (3, 1), (17, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (1, [(2, 7), (3, 1)]),
  (0, [(2, 7), (3, 1)]),
  (7, [(2, 3), (7, 1), (13, 1)]),
  (4, [(2, 1), (3, 2), (5, 2)]),
  (5, [(2, 9)]),
  (2, [(2, 2), (3, 2), (11, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (13, 1)]),
  (1, [(2, 3), (7, 2)]),
  (0, [(2, 3), (7, 2)]),
  (3, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (146, [(2, 1), (3, 1), (5, 1), (17, 2), (359, 1)]),
  (1, [(2, 2), (3, 2), (11, 1)]),
  (0, [(2, 2), (3, 2), (11, 1)]),
  (11, [(2, 6), (3, 3)]),
  (4, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (1, [(2, 4), (5, 2)]),
  (0, [(2, 4), (5, 2)])
]

private lemma wits15_ok : checkWitSpan 376 wits15 = true := by rfl

private lemma wits15_len : wits15.length = 25 := by rfl

private def wits16 : List (ℕ × List (ℕ × ℕ)) := [
  (19, [(2, 2), (3, 1), (5, 1), (11, 2)]),
  (36, [(2, 1), (3, 1), (11, 1), (23, 1), (31, 1)]),
  (5, [(2, 4), (3, 1), (11, 1)]),
  (4, [(2, 2), (3, 2), (13, 1)]),
  (3, [(2, 4), (3, 3)]),
  (14, [(2, 1), (3, 2), (5, 2), (7, 1)]),
  (7, [(2, 1), (3, 1), (5, 3)]),
  (2, [(2, 5), (13, 1)]),
  (11, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (47, 1)]),
  (9, [(2, 2), (3, 1), (5, 1), (19, 1)]),
  (2, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (3, [(2, 3), (5, 1), (11, 1)]),
  (6, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (1, [(2, 5), (13, 1)]),
  (0, [(2, 5), (13, 1)]),
  (23, [(2, 3), (11, 2), (13, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (31, 1)]),
  (1, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (0, [(2, 2), (3, 1), (5, 1), (7, 1)]),
  (3, [(2, 6), (7, 1)]),
  (4, [(2, 1), (3, 5)]),
  (3, [(2, 1), (3, 2), (5, 2)]),
  (2, [(2, 4), (3, 3)]),
  (7, [(2, 8), (3, 1)])
]

private lemma wits16_ok : checkWitSpan 401 wits16 = true := by rfl

private lemma wits16_len : wits16.length = 25 := by rfl

private def wits17 : List (ℕ × List (ℕ × ℕ)) := [
  (24, [(2, 1), (3, 1), (5, 3), (19, 1)]),
  (77, [(2, 8), (3, 1), (5, 1), (7, 1), (17, 1)]),
  (12, [(2, 2), (7, 2), (11, 1)]),
  (11, [(2, 5), (5, 1), (11, 1)]),
  (80, [(2, 1), (3, 1), (5, 1), (19, 1), (29, 1), (31, 1)]),
  (1, [(2, 4), (3, 3)]),
  (0, [(2, 4), (3, 3)]),
  (11, [(2, 2), (3, 2), (7, 2)]),
  (70, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (37, 1)]),
  (3, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (4, [(2, 2), (5, 3)]),
  (7, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (18, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]),
  (1, [(2, 3), (5, 1), (11, 1)]),
  (0, [(2, 3), (5, 1), (11, 1)]),
  (3, [(2, 2), (3, 2), (13, 1)]),
  (2, [(2, 1), (3, 2), (5, 2)]),
  (13, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (5, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (17, 1)]),
  (1, [(2, 6), (7, 1)]),
  (0, [(2, 6), (7, 1)]),
  (1, [(2, 1), (3, 2), (5, 2)]),
  (0, [(2, 1), (3, 2), (5, 2)])
]

private lemma wits17_ok : checkWitSpan 426 wits17 = true := by rfl

private lemma wits17_len : wits17.length = 25 := by rfl

private def wits18 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 6), (3, 2)]),
  (10, [(2, 2), (3, 1), (11, 2)]),
  (3, [(2, 5), (3, 1), (5, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (13, [(2, 2), (3, 1), (13, 1), (17, 1)]),
  (4, [(2, 3), (5, 1), (13, 1)]),
  (7, [(2, 5), (5, 2)]),
  (10, [(2, 1), (3, 6)]),
  (3, [(2, 1), (3, 5)]),
  (2, [(2, 2), (3, 2), (13, 1)]),
  (1, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (7, 1), (11, 1)]),
  (5, [(2, 2), (3, 1), (7, 2)]),
  (4, [(2, 4), (3, 1), (11, 1)]),
  (15, [(2, 8), (3, 1), (5, 1)]),
  (254, [(2, 1), (3, 1), (5, 1), (31, 1), (67, 1), (263, 1)]),
  (1, [(2, 2), (3, 2), (13, 1)]),
  (0, [(2, 2), (3, 2), (13, 1)]),
  (5, [(2, 1), (3, 3), (11, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (9, [(2, 4), (3, 1), (5, 2)]),
  (2, [(2, 5), (3, 1), (5, 1)]),
  (3, [(2, 2), (5, 3)]),
  (6, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (5, [(2, 3), (3, 1), (5, 2)])
]

private lemma wits18_ok : checkWitSpan 451 wits18 = true := by rfl

private lemma wits18_len : wits18.length = 25 := by rfl

private def wits19 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (3, 3), (5, 1)]),
  (3, [(2, 3), (3, 2), (7, 1)]),
  (2, [(2, 1), (3, 5)]),
  (1, [(2, 5), (3, 1), (5, 1)]),
  (0, [(2, 5), (3, 1), (5, 1)]),
  (39, [(2, 3), (5, 2), (13, 1), (23, 1)]),
  (4, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (3, [(2, 1), (3, 1), (5, 1), (17, 1)]),
  (6, [(2, 2), (5, 2), (7, 1)]),
  (1, [(2, 1), (3, 5)]),
  (0, [(2, 1), (3, 5)]),
  (17, [(2, 3), (3, 3), (5, 2)]),
  (6, [(2, 6), (11, 1)]),
  (7, [(2, 6), (13, 1)]),
  (14, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (5, [(2, 3), (7, 1), (11, 1)]),
  (2, [(2, 2), (5, 3)]),
  (3, [(2, 3), (5, 1), (13, 1)]),
  (16, [(2, 1), (3, 3), (5, 1), (17, 1)]),
  (17, [(2, 5), (13, 2)]),
  (2, [(2, 3), (3, 2), (7, 1)]),
  (7, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (6, [(2, 1), (3, 1), (7, 1), (17, 1)]),
  (1, [(2, 2), (5, 3)]),
  (0, [(2, 2), (5, 3)])
]

private lemma wits19_ok : checkWitSpan 476 wits19 = true := by rfl

private lemma wits19_len : wits19.length = 25 := by rfl

private def wits20 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 4), (3, 1), (11, 1)]),
  (8, [(2, 1), (3, 1), (13, 2)]),
  (1, [(2, 3), (3, 2), (7, 1)]),
  (0, [(2, 3), (3, 2), (7, 1)]),
  (5, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (22, [(2, 1), (3, 1), (11, 1), (13, 2)]),
  (13, [(2, 4), (13, 2)]),
  (8, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (17, 1)]),
  (6, [(2, 1), (3, 1), (11, 2)]),
  (1, [(2, 9)]),
  (0, [(2, 9)]),
  (3, [(2, 2), (3, 3), (5, 1)]),
  (8, [(2, 1), (3, 3), (19, 1)]),
  (5, [(2, 7), (5, 1)]),
  (12, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (11, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (1, [(2, 3), (5, 1), (13, 1)]),
  (0, [(2, 3), (5, 1), (13, 1)]),
  (7, [(2, 5), (3, 3)]),
  (12, [(2, 1), (3, 2), (5, 3)]),
  (5, [(2, 3), (3, 4)]),
  (4, [(2, 2), (3, 1), (7, 2)]),
  (15, [(2, 2), (3, 1), (5, 2), (13, 1)])
]

private lemma wits20_ok : checkWitSpan 501 wits20 = true := by rfl

private lemma wits20_len : wits20.length = 25 := by rfl

private def wits21 : List (ℕ × List (ℕ × ℕ)) := [
  (20, [(2, 1), (3, 1), (7, 2), (29, 1)]),
  (1, [(2, 4), (3, 1), (11, 1)]),
  (0, [(2, 4), (3, 1), (11, 1)]),
  (23, [(2, 3), (3, 1), (23, 2)]),
  (4, [(2, 1), (3, 3), (11, 1)]),
  (9, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (2, [(2, 2), (3, 3), (5, 1)]),
  (3, [(2, 4), (5, 1), (7, 1)]),
  (6, [(2, 1), (3, 1), (5, 3)]),
  (5, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (4, [(2, 3), (3, 1), (5, 2)]),
  (7, [(2, 4), (5, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (1, [(2, 2), (3, 3), (5, 1)]),
  (0, [(2, 2), (3, 3), (5, 1)]),
  (11, [(2, 4), (3, 2), (13, 1)]),
  (202, [(2, 1), (3, 1), (5, 2), (179, 1), (307, 1)]),
  (1, [(2, 5), (17, 1)]),
  (8, [(2, 5), (3, 1), (11, 1)]),
  (1, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (7, 1), (13, 1)]),
  (5, [(2, 5), (3, 1), (7, 1)]),
  (28, [(2, 2), (3, 2), (5, 4)]),
  (3, [(2, 6), (3, 2)]),
  (20, [(2, 1), (3, 2), (5, 2), (19, 1)])
]

private lemma wits21_ok : checkWitSpan 526 wits21 = true := by rfl

private lemma wits21_len : wits21.length = 25 := by rfl

private def wits22 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 8), (5, 1)]),
  (2, [(2, 4), (5, 1), (7, 1)]),
  (7, [(2, 7), (7, 1)]),
  (76, [(2, 1), (3, 1), (5, 1), (7, 2), (13, 1), (23, 1)]),
  (5, [(2, 3), (5, 1), (17, 1)]),
  (14, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (7, [(2, 2), (3, 2), (5, 2)]),
  (48, [(2, 1), (3, 2), (5, 2), (13, 1), (19, 1)]),
  (1, [(2, 4), (5, 1), (7, 1)]),
  (0, [(2, 4), (5, 1), (7, 1)]),
  (3, [(2, 2), (3, 1), (7, 2)]),
  (2, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (213, [(2, 5), (5, 1), (11, 1), (17, 2), (19, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (5, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (4, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (3, [(2, 1), (3, 3), (11, 1)]),
  (2, [(2, 6), (3, 2)]),
  (1, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (19, 1)]),
  (9, [(2, 2), (5, 2), (13, 1)]),
  (22, [(2, 2), (3, 1), (5, 1), (11, 1), (17, 1)]),
  (3, [(2, 3), (3, 1), (5, 2)]),
  (26, [(2, 1), (3, 1), (5, 2), (11, 2)]),
  (1, [(2, 6), (3, 2)])
]

private lemma wits22_ok : checkWitSpan 551 wits22 = true := by rfl

private lemma wits22_len : wits22.length = 25 := by rfl

private def wits23 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 6), (3, 2)]),
  (5, [(2, 1), (3, 3), (13, 1)]),
  (190, [(2, 1), (3, 1), (11, 1), (37, 1), (53, 2)]),
  (5, [(2, 6), (11, 1)]),
  (2, [(2, 2), (3, 1), (7, 2)]),
  (7, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (23, [(2, 1), (3, 1), (5, 3), (17, 1)]),
  (4, [(2, 3), (3, 4)]),
  (15, [(2, 3), (3, 2), (5, 1), (11, 1)]),
  (2, [(2, 1), (3, 3), (11, 1)]),
  (1, [(2, 2), (3, 1), (7, 2)]),
  (0, [(2, 2), (3, 1), (7, 2)]),
  (3, [(2, 3), (7, 1), (11, 1)]),
  (28, [(2, 1), (3, 1), (13, 1), (17, 2)]),
  (9, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (2, [(2, 3), (3, 1), (5, 2)]),
  (1, [(2, 1), (3, 3), (11, 1)]),
  (0, [(2, 1), (3, 3), (11, 1)]),
  (5, [(2, 4), (3, 2), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (3, [(2, 4), (3, 1), (13, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (1, [(2, 3), (3, 1), (5, 2)]),
  (0, [(2, 3), (3, 1), (5, 2)])
]

private lemma wits23_ok : checkWitSpan 576 wits23 = true := by rfl

private lemma wits23_len : wits23.length = 25 := by rfl

private def wits24 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 1), (3, 1), (11, 2)]),
  (22, [(2, 1), (3, 2), (5, 4)]),
  (3, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (2, [(2, 2), (3, 2), (17, 1)]),
  (11, [(2, 4), (11, 2)]),
  (24, [(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]),
  (1, [(2, 5), (19, 1)]),
  (2, [(2, 3), (7, 1), (11, 1)]),
  (7, [(2, 3), (7, 1), (17, 1)]),
  (8, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (13, [(2, 3), (3, 3), (13, 1)]),
  (12, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (3, [(2, 7), (5, 1)]),
  (40, [(2, 1), (3, 1), (11, 2), (89, 1)]),
  (1, [(2, 3), (7, 1), (11, 1)]),
  (0, [(2, 3), (7, 1), (11, 1)]),
  (7, [(2, 6), (3, 1), (5, 1)]),
  (18, [(2, 1), (3, 1), (5, 2), (43, 1)]),
  (11, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (10, [(2, 2), (3, 4), (5, 1)]),
  (3, [(2, 3), (3, 4)]),
  (2, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (1, [(2, 4), (3, 1), (13, 1)]),
  (0, [(2, 4), (3, 1), (13, 1)]),
  (5, [(2, 1), (3, 1), (5, 3)])
]

private lemma wits24_ok : checkWitSpan 601 wits24 = true := by rfl

private lemma wits24_len : wits24.length = 25 := by rfl

private def wits25 : List (ℕ × List (ℕ × ℕ)) := [
  (34, [(2, 1), (3, 1), (5, 1), (11, 3)]),
  (53, [(2, 11), (73, 1)]),
  (8, [(2, 2), (3, 1), (5, 1), (19, 1)]),
  (1, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (0, [(2, 1), (3, 2), (5, 1), (7, 1)]),
  (5, [(2, 2), (3, 3), (7, 1)]),
  (2, [(2, 7), (5, 1)]),
  (3, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (11, 1), (29, 2)]),
  (5, [(2, 3), (5, 1), (19, 1)]),
  (4, [(2, 2), (5, 2), (7, 1)]),
  (7, [(2, 2), (5, 1), (7, 2)]),
  (4, [(2, 1), (3, 3), (13, 1)]),
  (1, [(2, 7), (5, 1)]),
  (0, [(2, 7), (5, 1)]),
  (19, [(2, 2), (3, 1), (5, 4)]),
  (6, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (5, [(2, 8), (3, 1)]),
  (14, [(2, 2), (7, 1), (11, 2)]),
  (3, [(2, 5), (3, 1), (7, 1)]),
  (20, [(2, 1), (3, 1), (11, 1), (131, 1)]),
  (1, [(2, 3), (3, 4)]),
  (0, [(2, 3), (3, 4)]),
  (11, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (10, [(2, 1), (3, 1), (5, 2), (11, 1)])
]

private lemma wits25_ok : checkWitSpan 626 wits25 = true := by rfl

private lemma wits25_len : wits25.length = 25 := by rfl

private def wits26 : List (ℕ × List (ℕ × ℕ)) := [
  (49, [(2, 2), (5, 2), (7, 1), (13, 2)]),
  (2, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (3, [(2, 3), (5, 1), (17, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (29, 1)]),
  (5, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (4, [(2, 4), (3, 2), (5, 1)]),
  (7, [(2, 3), (5, 3)]),
  (8, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (1, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (0, [(2, 2), (3, 1), (5, 1), (11, 1)]),
  (19, [(2, 5), (5, 1), (47, 1)]),
  (4, [(2, 1), (3, 1), (11, 2)]),
  (13, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (2, [(2, 5), (3, 1), (7, 1)]),
  (7, [(2, 4), (3, 2), (7, 1)]),
  (6, [(2, 1), (3, 2), (7, 2)]),
  (5, [(2, 3), (3, 2), (11, 1)]),
  (18, [(2, 2), (5, 3), (13, 1)]),
  (11, [(2, 4), (5, 3)]),
  (20, [(2, 1), (3, 1), (5, 1), (17, 2)]),
  (1, [(2, 5), (3, 1), (7, 1)]),
  (0, [(2, 5), (3, 1), (7, 1)]),
  (3, [(2, 2), (5, 2), (7, 1)]),
  (46, [(2, 1), (3, 4), (5, 1), (11, 2)]),
  (3, [(2, 1), (3, 3), (13, 1)])
]

private lemma wits26_ok : checkWitSpan 651 wits26 = true := by rfl

private lemma wits26_len : wits26.length = 25 := by rfl

private def wits27 : List (ℕ × List (ℕ × ℕ)) := [
  (8, [(2, 2), (3, 3), (11, 1)]),
  (3, [(2, 6), (11, 1)]),
  (36, [(2, 1), (3, 1), (7, 3), (23, 1)]),
  (9, [(2, 7), (11, 1)]),
  (6, [(2, 7), (7, 1)]),
  (7, [(2, 10)]),
  (2, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (13, [(2, 6), (3, 2), (5, 1)]),
  (6, [(2, 2), (3, 2), (5, 2)]),
  (5, [(2, 1), (3, 4), (5, 1)]),
  (4, [(2, 1), (3, 1), (5, 3)]),
  (17, [(2, 5), (5, 2), (7, 1)]),
  (8, [(2, 4), (3, 1), (5, 2)]),
  (1, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (23, 1)]),
  (5, [(2, 4), (3, 1), (17, 1)]),
  (2, [(2, 2), (5, 2), (7, 1)]),
  (3, [(2, 4), (3, 2), (5, 1)]),
  (2, [(2, 1), (3, 3), (13, 1)]),
  (25, [(2, 6), (3, 1), (5, 1), (17, 1)]),
  (2, [(2, 6), (11, 1)]),
  (7, [(2, 4), (5, 1), (13, 1)]),
  (58, [(2, 1), (3, 1), (5, 1), (61, 1), (107, 1)]),
  (1, [(2, 2), (5, 2), (7, 1)]),
  (0, [(2, 2), (5, 2), (7, 1)])
]

private lemma wits27_ok : checkWitSpan 676 wits27 = true := by rfl

private lemma wits27_len : wits27.length = 25 := by rfl

private def wits28 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 1), (3, 3), (13, 1)]),
  (0, [(2, 1), (3, 3), (13, 1)]),
  (1, [(2, 6), (11, 1)]),
  (0, [(2, 6), (11, 1)]),
  (15, [(2, 4), (3, 1), (5, 1), (17, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (17, 1)]),
  (5, [(2, 6), (13, 1)]),
  (6, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (11, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (10, [(2, 1), (3, 2), (5, 1), (19, 1)]),
  (9, [(2, 5), (3, 2), (5, 1)]),
  (2, [(2, 4), (3, 2), (5, 1)]),
  (7, [(2, 5), (3, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (7, 1), (17, 1)]),
  (5, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (11, [(2, 11)]),
  (2, [(2, 1), (3, 1), (11, 2)]),
  (1, [(2, 4), (3, 2), (5, 1)]),
  (0, [(2, 4), (3, 2), (5, 1)]),
  (15, [(2, 12)]),
  (76, [(2, 1), (3, 1), (7, 1), (19, 2), (29, 1)]),
  (3, [(2, 1), (3, 1), (5, 3)]),
  (14, [(2, 2), (3, 1), (17, 2)]),
  (1, [(2, 1), (3, 1), (11, 2)])
]

private lemma wits28_ok : checkWitSpan 701 wits28 = true := by rfl

private lemma wits28_len : wits28.length = 25 := by rfl

private def wits29 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 1), (3, 1), (11, 2)]),
  (1, [(2, 3), (7, 1), (13, 1)]),
  (0, [(2, 3), (7, 1), (13, 1)]),
  (3, [(2, 2), (3, 3), (7, 1)]),
  (8, [(2, 1), (3, 3), (23, 1)]),
  (19, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]),
  (2, [(2, 2), (5, 1), (37, 1)]),
  (5, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (4, [(2, 1), (3, 1), (7, 1), (19, 1)]),
  (161, [(2, 6), (7, 2), (11, 3)]),
  (4, [(2, 5), (5, 2)]),
  (7, [(2, 3), (3, 3), (5, 1)]),
  (54, [(2, 1), (3, 2), (11, 1), (17, 1), (47, 1)]),
  (5, [(2, 5), (3, 3)]),
  (20, [(2, 2), (5, 1), (19, 1), (23, 1)]),
  (3, [(2, 8), (3, 1)]),
  (2, [(2, 1), (3, 1), (5, 3)]),
  (13, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (6, [(2, 6), (3, 1), (5, 1)]),
  (7, [(2, 6), (17, 1)]),
  (4, [(2, 1), (3, 4), (5, 1)]),
  (13, [(2, 7), (23, 1)]),
  (2, [(2, 2), (3, 3), (7, 1)]),
  (1, [(2, 1), (3, 1), (5, 3)]),
  (0, [(2, 1), (3, 1), (5, 3)])
]

private lemma wits29_ok : checkWitSpan 726 wits29 = true := by rfl

private lemma wits29_len : wits29.length = 25 := by rfl

private def wits30 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 3), (5, 1), (37, 1)]),
  (6, [(2, 3), (11, 2)]),
  (3, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (26, [(2, 1), (3, 1), (5, 1), (13, 1), (47, 1)]),
  (1, [(2, 2), (3, 3), (7, 1)]),
  (0, [(2, 2), (3, 3), (7, 1)]),
  (3, [(2, 4), (7, 2)]),
  (238, [(2, 1), (3, 1), (5, 1), (41, 1), (97, 1), (113, 1)]),
  (25, [(2, 14)]),
  (2, [(2, 8), (3, 1)]),
  (7, [(2, 4), (3, 1), (23, 1)]),
  (24, [(2, 1), (3, 1), (11, 1), (13, 1), (17, 1)]),
  (5, [(2, 3), (3, 1), (37, 1)]),
  (6, [(2, 2), (5, 1), (7, 2)]),
  (3, [(2, 3), (3, 2), (11, 1)]),
  (14, [(2, 1), (3, 3), (5, 1), (13, 1)]),
  (1, [(2, 8), (3, 1)]),
  (0, [(2, 8), (3, 1)]),
  (11, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (59, 1)]),
  (5, [(2, 7), (7, 1)]),
  (2, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (3, [(2, 5), (5, 2)]),
  (6, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (5, [(2, 2), (3, 2), (5, 2)])
]

private lemma wits30_ok : checkWitSpan 751 wits30 = true := by rfl

private lemma wits30_len : wits30.length = 25 := by rfl

private def wits31 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 4), (7, 2)]),
  (7, [(2, 5), (5, 1), (7, 1)]),
  (20, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
  (1, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (0, [(2, 2), (3, 1), (5, 1), (13, 1)]),
  (11, [(2, 6), (3, 1), (11, 1)]),
  (10, [(2, 1), (3, 4), (11, 1)]),
  (1, [(2, 4), (7, 2)]),
  (0, [(2, 4), (7, 2)]),
  (15, [(2, 6), (5, 1), (13, 1)]),
  (204, [(2, 1), (3, 1), (5, 2), (23, 2), (107, 1)]),
  (5, [(2, 4), (3, 1), (19, 1)]),
  (8, [(2, 2), (5, 2), (13, 1)]),
  (3, [(2, 4), (3, 1), (17, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (19, 1)]),
  (1, [(2, 3), (3, 2), (11, 1)]),
  (0, [(2, 3), (3, 2), (11, 1)]),
  (23, [(2, 5), (3, 4), (5, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (13, [(2, 4), (11, 1), (17, 1)]),
  (4, [(2, 2), (5, 1), (43, 1)]),
  (27, [(2, 12), (5, 1)]),
  (6, [(2, 1), (3, 1), (13, 2)]),
  (1, [(2, 5), (5, 2)]),
  (0, [(2, 5), (5, 2)])
]

private lemma wits31_ok : checkWitSpan 776 wits31 = true := by rfl

private lemma wits31_len : wits31.length = 25 := by rfl

private def wits32 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 3), (11, 1), (13, 1)]),
  (2, [(2, 1), (3, 4), (5, 1)]),
  (13, [(2, 3), (3, 1), (5, 3)]),
  (16, [(2, 2), (5, 2), (7, 2)]),
  (3, [(2, 6), (13, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (29, 1)]),
  (9, [(2, 9), (3, 1)]),
  (6, [(2, 10)]),
  (1, [(2, 1), (3, 4), (5, 1)]),
  (0, [(2, 1), (3, 4), (5, 1)]),
  (5, [(2, 3), (3, 2), (13, 1)]),
  (0, [(2, 2), (7, 1), (29, 1)]),
  (3, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (8, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (1, [(2, 4), (3, 1), (17, 1)]),
  (4, [(2, 4), (5, 1), (11, 1)]),
  (7, [(2, 3), (5, 1), (29, 1)]),
  (4, [(2, 1), (3, 2), (7, 2)]),
  (21, [(2, 5), (3, 2), (5, 1), (7, 1)]),
  (10, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (19, [(2, 9), (3, 1), (5, 1)]),
  (12, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (203, [(2, 1), (3, 1), (5, 4), (23, 1), (97, 1)]),
  (2, [(2, 6), (13, 1)]),
  (11, [(2, 2), (7, 2), (11, 1)])
]

private lemma wits32_ok : checkWitSpan 801 wits32 = true := by rfl

private lemma wits32_len : wits32.length = 25 := by rfl

private def wits33 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]),
  (7, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (0, [(2, 2), (3, 2), (23, 1)]),
  (11, [(2, 4), (3, 3), (5, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (61, 1)]),
  (1, [(2, 6), (13, 1)]),
  (0, [(2, 6), (13, 1)]),
  (7, [(2, 3), (3, 1), (7, 2)]),
  (6, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (5, [(2, 6), (3, 1), (5, 1)]),
  (4, [(2, 2), (3, 2), (5, 2)]),
  (3, [(2, 5), (3, 3)]),
  (8, [(2, 1), (3, 3), (5, 2)]),
  (1, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (0, [(2, 3), (3, 1), (5, 1), (7, 1)]),
  (19, [(2, 2), (5, 2), (7, 1), (11, 1)]),
  (52, [(2, 1), (3, 1), (5, 2), (23, 1), (41, 1)]),
  (5, [(2, 3), (11, 2)]),
  (16, [(2, 2), (5, 1), (13, 1), (19, 1)]),
  (7, [(2, 2), (3, 3), (11, 1)]),
  (12, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (5, [(2, 2), (3, 5)]),
  (10, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (15, [(2, 7), (3, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (11, 1), (13, 1)])
]

private lemma wits33_ok : checkWitSpan 826 wits33 = true := by rfl

private lemma wits33_len : wits33.length = 25 := by rfl

private def wits34 : List (ℕ × List (ℕ × ℕ)) := [
  (37, [(2, 4), (3, 1), (29, 1), (37, 1)]),
  (22, [(2, 2), (5, 3), (23, 1)]),
  (3, [(2, 4), (5, 1), (11, 1)]),
  (16, [(2, 1), (3, 2), (5, 2), (11, 1)]),
  (3, [(2, 1), (3, 2), (7, 2)]),
  (2, [(2, 5), (3, 3)]),
  (1, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (11, 1), (13, 1)]),
  (21, [(2, 3), (5, 1), (11, 1), (23, 1)]),
  (4, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (3, [(2, 3), (3, 1), (37, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (29, 1)]),
  (1, [(2, 5), (3, 3)]),
  (0, [(2, 5), (3, 3)]),
  (5, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (154, [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (19, 1), (29, 1)]),
  (17, [(2, 2), (5, 1), (17, 2)]),
  (8, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (3, [(2, 7), (7, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (29, 1)]),
  (9, [(2, 6), (5, 2)]),
  (2, [(2, 4), (5, 1), (11, 1)]),
  (3, [(2, 2), (3, 2), (5, 2)]),
  (2, [(2, 1), (3, 2), (7, 2)]),
  (5, [(2, 3), (5, 3)])
]

private lemma wits34_ok : checkWitSpan 851 wits34 = true := by rfl

private lemma wits34_len : wits34.length = 25 := by rfl

private def wits35 : List (ℕ × List (ℕ × ℕ)) := [
  (6, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (11, [(2, 5), (3, 1), (23, 1)]),
  (58, [(2, 1), (3, 1), (5, 1), (47, 1), (139, 1)]),
  (1, [(2, 4), (5, 1), (11, 1)]),
  (0, [(2, 4), (5, 1), (11, 1)]),
  (1, [(2, 1), (3, 2), (7, 2)]),
  (0, [(2, 1), (3, 2), (7, 2)]),
  (5, [(2, 4), (3, 2), (7, 1)]),
  (6, [(2, 2), (5, 2), (11, 1)]),
  (19, [(2, 6), (11, 2)]),
  (14, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (17, [(2, 3), (5, 2), (29, 1)]),
  (2, [(2, 7), (7, 1)]),
  (5, [(2, 1), (3, 1), (13, 2)]),
  (10, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (9, [(2, 2), (3, 4), (5, 1)]),
  (2, [(2, 2), (3, 2), (5, 2)]),
  (19, [(2, 3), (3, 1), (17, 1), (19, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (1, [(2, 7), (7, 1)]),
  (0, [(2, 7), (7, 1)]),
  (3, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 2)]),
  (1, [(2, 2), (3, 2), (5, 2)]),
  (0, [(2, 2), (3, 2), (5, 2)])
]

private lemma wits35_ok : checkWitSpan 876 wits35 = true := by rfl

private lemma wits35_len : wits35.length = 25 := by rfl

private def wits36 : List (ℕ × List (ℕ × ℕ)) := [
  (23, [(2, 2), (3, 3), (11, 2)]),
  (22, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]),
  (21, [(2, 2), (3, 1), (7, 1), (11, 2)]),
  (4, [(2, 3), (11, 2)]),
  (7, [(2, 5), (3, 1), (13, 1)]),
  (6, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (41, [(2, 2), (3, 1), (11, 1), (23, 2)]),
  (4, [(2, 2), (3, 5)]),
  (3, [(2, 3), (3, 2), (13, 1)]),
  (20, [(2, 1), (3, 4), (5, 1), (11, 1)]),
  (17, [(2, 6), (7, 1), (13, 1)]),
  (12, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (11, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (29, 1)]),
  (5, [(2, 4), (5, 1), (13, 1)]),
  (2, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (7, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (6, [(2, 1), (3, 4), (7, 1)]),
  (11, [(2, 1), (3, 2), (5, 3)]),
  (10, [(2, 7), (3, 1), (5, 1)]),
  (9, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (62, [(2, 1), (3, 1), (5, 3), (11, 1), (29, 1)]),
  (1, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (0, [(2, 2), (3, 1), (7, 1), (11, 1)]),
  (5, [(2, 1), (3, 1), (5, 2), (7, 1)])
]

private lemma wits36_ok : checkWitSpan 901 wits36 = true := by rfl

private lemma wits36_len : wits36.length = 25 := by rfl

private def wits37 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (33, [(2, 12), (3, 2)]),
  (2, [(2, 3), (3, 2), (13, 1)]),
  (31, [(2, 11), (3, 1), (5, 1)]),
  (30, [(2, 1), (3, 1), (5, 1), (7, 2), (19, 1)]),
  (5, [(2, 5), (3, 1), (11, 1)]),
  (12, [(2, 2), (5, 1), (7, 1), (19, 1)]),
  (3, [(2, 6), (3, 1), (5, 1)]),
  (56, [(2, 1), (3, 1), (5, 2), (11, 1), (107, 1)]),
  (1, [(2, 3), (3, 2), (13, 1)]),
  (0, [(2, 3), (3, 2), (13, 1)]),
  (7, [(2, 8), (5, 1)]),
  (88, [(2, 1), (3, 1), (5, 1), (23, 2), (43, 1)]),
  (13, [(2, 6), (7, 2)]),
  (8, [(2, 2), (3, 1), (11, 2)]),
  (3, [(2, 3), (11, 2)]),
  (42, [(2, 1), (3, 1), (5, 1), (41, 1), (61, 1)]),
  (9, [(2, 3), (11, 1), (19, 1)]),
  (4, [(2, 4), (3, 2), (7, 1)]),
  (3, [(2, 2), (3, 5)]),
  (8, [(2, 1), (3, 6)]),
  (21, [(2, 5), (11, 1), (29, 1)]),
  (48, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 2)]),
  (101, [(2, 1), (3, 1), (5, 6), (11, 1)]),
  (4, [(2, 1), (3, 1), (13, 2)])
]

private lemma wits37_ok : checkWitSpan 926 wits37 = true := by rfl

private lemma wits37_len : wits37.length = 25 := by rfl

private def wits38 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (2, [(2, 6), (3, 1), (5, 1)]),
  (3, [(2, 2), (5, 1), (7, 2)]),
  (6, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (5, [(2, 3), (3, 3), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (7, [(2, 2), (5, 2), (13, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (1, [(2, 6), (3, 1), (5, 1)]),
  (0, [(2, 6), (3, 1), (5, 1)]),
  (29, [(2, 1), (3, 1), (5, 2), (13, 2)]),
  (52, [(2, 1), (3, 2), (5, 1), (11, 2), (13, 1)]),
  (3, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (2, [(2, 2), (3, 5)]),
  (1, [(2, 1), (3, 1), (7, 1), (23, 1)]),
  (0, [(2, 1), (3, 1), (7, 1), (23, 1)]),
  (1, [(2, 3), (11, 2)]),
  (0, [(2, 3), (11, 2)]),
  (11, [(2, 2), (5, 2), (23, 1)]),
  (8, [(2, 1), (3, 1), (13, 1), (19, 1)]),
  (1, [(2, 2), (3, 5)]),
  (0, [(2, 2), (3, 5)]),
  (3, [(2, 3), (5, 3)]),
  (16, [(2, 1), (3, 1), (5, 1), (13, 2)]),
  (5, [(2, 2), (5, 2), (11, 1)])
]

private lemma wits38_ok : checkWitSpan 951 wits38 = true := by rfl

private lemma wits38_len : wits38.length = 25 := by rfl

private def wits39 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 4), (5, 1), (13, 1)]),
  (7, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (11, 1), (41, 1)]),
  (1, [(2, 2), (5, 1), (7, 2)]),
  (0, [(2, 2), (5, 1), (7, 2)]),
  (3, [(2, 4), (3, 2), (7, 1)]),
  (2, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (73, [(2, 4), (3, 1), (5, 4), (13, 1)]),
  (6, [(2, 4), (3, 1), (5, 2)]),
  (5, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (4, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (3, [(2, 1), (3, 1), (13, 2)]),
  (8, [(2, 2), (3, 1), (5, 3)]),
  (1, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (0, [(2, 1), (3, 2), (5, 1), (11, 1)]),
  (65, [(2, 5), (3, 3), (11, 1), (29, 1)]),
  (2, [(2, 3), (5, 3)]),
  (15, [(2, 4), (3, 1), (7, 1), (13, 1)]),
  (56, [(2, 1), (3, 1), (5, 1), (7, 1), (29, 2)]),
  (5, [(2, 5), (5, 1), (7, 1)]),
  (14, [(2, 2), (5, 1), (11, 1), (17, 1)]),
  (3, [(2, 10)]),
  (28, [(2, 1), (3, 3), (5, 2), (17, 1)]),
  (1, [(2, 3), (5, 3)]),
  (0, [(2, 3), (5, 3)])
]

private lemma wits39_ok : checkWitSpan 976 wits39 = true := by rfl

private lemma wits39_len : wits39.length = 25 := by rfl

private def wits40 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 6), (3, 1), (7, 1)]),
  (12, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (13, [(2, 7), (5, 2)]),
  (16, [(2, 2), (3, 1), (5, 2), (17, 1)]),
  (43, [(2, 7), (17, 1), (37, 1)]),
  (2, [(2, 1), (3, 1), (13, 2)]),
  (1, [(2, 4), (3, 2), (7, 1)]),
  (0, [(2, 4), (3, 2), (7, 1)]),
  (5, [(2, 1), (3, 4), (7, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (67, 1)]),
  (9, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (2, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (1, [(2, 1), (3, 1), (13, 2)]),
  (0, [(2, 1), (3, 1), (13, 2)]),
  (23, [(2, 1), (3, 1), (13, 3)]),
  (2, [(2, 10)]),
  (7, [(2, 4), (5, 1), (17, 1)]),
  (8, [(2, 1), (3, 2), (5, 1), (17, 1)]),
  (5, [(2, 3), (11, 1), (13, 1)]),
  (0, [(2, 2), (3, 1), (5, 1), (17, 1)]),
  (11, [(2, 4), (3, 1), (7, 2)]),
  (34, [(2, 1), (3, 1), (11, 1), (13, 1), (47, 1)]),
  (1, [(2, 10)]),
  (0, [(2, 10)]),
  (15, [(2, 4), (5, 2), (11, 1)])
]

private lemma wits40_ok : checkWitSpan 1001 wits40 = true := by rfl

private lemma wits40_len : wits40.length = 25 := by rfl

private def wits41 : List (ℕ × List (ℕ × ℕ)) := [
  (24, [(2, 1), (3, 3), (5, 2), (11, 1)]),
  (5, [(2, 7), (3, 2)]),
  (4, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (3, [(2, 5), (3, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (7, 1), (11, 3)]),
  (9, [(2, 5), (5, 1), (11, 1)]),
  (2, [(2, 4), (5, 1), (13, 1)]),
  (23, [(2, 4), (3, 1), (5, 2), (11, 1)]),
  (16, [(2, 1), (3, 3), (5, 1), (19, 1)]),
  (9, [(2, 2), (3, 2), (7, 2)]),
  (4, [(2, 2), (5, 2), (11, 1)]),
  (13, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (6, [(2, 1), (3, 1), (11, 1), (19, 1)]),
  (1, [(2, 4), (5, 1), (13, 1)]),
  (0, [(2, 4), (5, 1), (13, 1)]),
  (69, [(2, 1), (3, 1), (5, 2), (13, 3)]),
  (2, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (7, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (6, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (5, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (9, [(2, 4), (3, 1), (37, 1)]),
  (2, [(2, 5), (3, 1), (11, 1)]),
  (1, [(2, 1), (3, 1), (5, 2), (7, 1)]),
  (0, [(2, 1), (3, 1), (5, 2), (7, 1)])
]

private lemma wits41_ok : checkWitSpan 1026 wits41 = true := by rfl

private lemma wits41_len : wits41.length = 25 := by rfl

private def wits42 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 3), (3, 1), (7, 2)]),
  (16, [(2, 2), (3, 2), (11, 1), (13, 1)]),
  (3, [(2, 3), (3, 3), (5, 1)]),
  (26, [(2, 1), (3, 4), (5, 1), (23, 1)]),
  (1, [(2, 5), (3, 1), (11, 1)]),
  (0, [(2, 5), (3, 1), (11, 1)]),
  (7, [(2, 3), (5, 2), (7, 1)]),
  (10, [(2, 1), (3, 1), (7, 3)]),
  (5, [(2, 5), (37, 1)]),
  (30, [(2, 2), (5, 1), (23, 1), (61, 1)]),
  (7, [(2, 2), (3, 3), (13, 1)]),
  (12, [(2, 1), (3, 2), (5, 1), (31, 1)]),
  (5, [(2, 2), (3, 3), (11, 1)]),
  (6, [(2, 8), (5, 1)]),
  (3, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (44, [(2, 1), (3, 1), (5, 4), (23, 1)]),
  (77, [(2, 7), (5, 2), (11, 1), (13, 1)]),
  (18, [(2, 2), (3, 1), (5, 2), (23, 1)]),
  (11, [(2, 5), (3, 1), (5, 2)]),
  (4, [(2, 1), (3, 4), (7, 1)]),
  (9, [(2, 3), (3, 2), (5, 2)]),
  (2, [(2, 3), (3, 3), (5, 1)]),
  (3, [(2, 2), (5, 2), (11, 1)]),
  (60, [(2, 1), (3, 1), (11, 2), (13, 1), (23, 1)]),
  (5, [(2, 4), (3, 1), (5, 2)])
]

private lemma wits42_ok : checkWitSpan 1051 wits42 = true := by rfl

private lemma wits42_len : wits42.length = 25 := by rfl

private def wits43 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (3, 1), (5, 1), (19, 1)]),
  (67, [(2, 4), (5, 1), (7, 3), (11, 1)]),
  (14, [(2, 1), (3, 1), (7, 2), (13, 1)]),
  (1, [(2, 3), (3, 3), (5, 1)]),
  (0, [(2, 3), (3, 3), (5, 1)]),
  (23, [(2, 6), (3, 2), (23, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]),
  (3, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (2, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (7, [(2, 2), (3, 1), (7, 1), (17, 1)]),
  (6, [(2, 1), (3, 1), (7, 1), (31, 1)]),
  (17, [(2, 4), (3, 1), (5, 3)]),
  (4, [(2, 7), (3, 2)]),
  (11, [(2, 2), (5, 1), (11, 2)]),
  (32, [(2, 1), (3, 4), (11, 1), (19, 1)]),
  (1, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (0, [(2, 2), (3, 1), (7, 1), (13, 1)]),
  (3, [(2, 5), (5, 1), (7, 1)]),
  (52, [(2, 1), (3, 1), (11, 1), (19, 1), (113, 1)]),
  (3, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (14, [(2, 8), (3, 1), (5, 1)]),
  (7, [(2, 5), (3, 2), (5, 1)]),
  (18, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1)]),
  (1, [(2, 2), (5, 2), (11, 1)]),
  (0, [(2, 2), (5, 2), (11, 1)])
]

private lemma wits43_ok : checkWitSpan 1076 wits43 = true := by rfl

private lemma wits43_len : wits43.length = 25 := by rfl

private def wits44 : List (ℕ × List (ℕ × ℕ)) := [
  (11, [(2, 7), (19, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (37, 1)]),
  (13, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (6, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (15, [(2, 7), (5, 1), (7, 1)]),
  (4, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (3, [(2, 1), (3, 4), (7, 1)]),
  (8, [(2, 2), (3, 4), (5, 1)]),
  (7, [(2, 2), (3, 1), (11, 2)]),
  (6, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (29, [(2, 2), (3, 1), (5, 3), (17, 1)]),
  (2, [(2, 5), (5, 1), (7, 1)]),
  (7, [(2, 4), (7, 1), (13, 1)]),
  (2, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (7, [(2, 1), (3, 6)]),
  (0, [(2, 2), (3, 2), (31, 1)]),
  (3, [(2, 3), (11, 1), (13, 1)]),
  (16, [(2, 1), (3, 1), (11, 1), (79, 1)]),
  (1, [(2, 5), (5, 1), (7, 1)]),
  (0, [(2, 5), (5, 1), (7, 1)]),
  (1, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (0, [(2, 1), (3, 1), (11, 1), (17, 1)]),
  (5, [(2, 5), (3, 1), (13, 1)]),
  (4, [(2, 2), (3, 3), (11, 1)]),
  (3, [(2, 7), (3, 2)])
]

private lemma wits44_ok : checkWitSpan 1101 wits44 = true := by rfl

private lemma wits44_len : wits44.length = 25 := by rfl

private def wits45 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 1), (3, 4), (7, 1)]),
  (7, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (6, [(2, 6), (3, 1), (7, 1)]),
  (71, [(2, 7), (3, 1), (5, 1), (11, 1), (17, 1)]),
  (16, [(2, 1), (3, 1), (13, 1), (67, 1)]),
  (13, [(2, 8), (13, 1)]),
  (12, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (1, [(2, 1), (3, 4), (7, 1)]),
  (0, [(2, 1), (3, 4), (7, 1)]),
  (5, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (2, [(2, 3), (11, 1), (13, 1)]),
  (7, [(2, 3), (5, 1), (37, 1)]),
  (8, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (21, [(2, 5), (5, 2), (13, 1)]),
  (16, [(2, 2), (7, 1), (11, 1), (17, 1)]),
  (19, [(2, 6), (5, 3)]),
  (52, [(2, 1), (3, 4), (5, 3), (7, 1)]),
  (1, [(2, 3), (11, 1), (13, 1)]),
  (0, [(2, 3), (11, 1), (13, 1)]),
  (23, [(2, 10), (13, 1)]),
  (174, [(2, 1), (3, 1), (5, 1), (37, 1), (47, 1), (101, 1)]),
  (57, [(2, 2), (5, 1), (7, 1), (11, 3)]),
  (28, [(2, 2), (3, 1), (5, 2), (7, 1), (11, 1)]),
  (3, [(2, 3), (3, 1), (7, 2)]),
  (50, [(2, 1), (3, 1), (5, 2), (29, 2)])
]

private lemma wits45_ok : checkWitSpan 1126 wits45 = true := by rfl

private lemma wits45_len : wits45.length = 25 := by rfl

private def wits46 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 7), (3, 2)]),
  (0, [(2, 7), (3, 2)]),
  (47, [(2, 4), (3, 8)]),
  (16, [(2, 1), (3, 1), (5, 3), (7, 1)]),
  (5, [(2, 8), (5, 1)]),
  (6, [(2, 2), (7, 3)]),
  (7, [(2, 2), (3, 1), (5, 3)]),
  (30, [(2, 1), (3, 1), (13, 1), (19, 2)]),
  (17, [(2, 3), (3, 1), (11, 1), (23, 1)]),
  (10, [(2, 4), (3, 3), (5, 1)]),
  (3, [(2, 2), (3, 3), (11, 1)]),
  (2, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (13, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (11, [(2, 6), (3, 1), (13, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (17, [(2, 6), (5, 1), (19, 1)]),
  (2, [(2, 3), (3, 1), (7, 2)]),
  (1, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (0, [(2, 1), (3, 2), (5, 1), (13, 1)]),
  (5, [(2, 4), (3, 4)]),
  (12, [(2, 2), (5, 2), (29, 1)]),
  (3, [(2, 4), (3, 1), (5, 2)]),
  (26, [(2, 1), (3, 1), (5, 5)]),
  (1, [(2, 3), (3, 1), (7, 2)])
]

private lemma wits46_ok : checkWitSpan 1151 wits46 = true := by rfl

private lemma wits46_len : wits46.length = 25 := by rfl

private def wits47 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 3), (3, 1), (7, 2)]),
  (47, [(2, 3), (3, 1), (5, 4), (7, 1)]),
  (10, [(2, 1), (3, 2), (11, 2)]),
  (15, [(2, 1), (3, 2), (11, 1), (23, 1)]),
  (2, [(2, 2), (3, 3), (11, 1)]),
  (39, [(2, 2), (5, 3), (11, 2)]),
  (132, [(2, 1), (3, 1), (5, 2), (23, 2), (29, 1)]),
  (13, [(2, 2), (5, 1), (13, 2)]),
  (4, [(2, 5), (3, 1), (13, 1)]),
  (31, [(2, 8), (11, 2)]),
  (74, [(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (31, 1)]),
  (1, [(2, 2), (3, 3), (11, 1)]),
  (0, [(2, 2), (3, 3), (11, 1)]),
  (11, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (19, 1)]),
  (9, [(2, 7), (3, 1), (5, 1)]),
  (2, [(2, 4), (3, 1), (5, 2)]),
  (7, [(2, 9), (3, 1)]),
  (36, [(2, 1), (3, 1), (5, 2), (11, 1), (29, 1)]),
  (5, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (4, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (7, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (8, [(2, 1), (3, 2), (5, 1), (19, 1)]),
  (1, [(2, 4), (3, 1), (5, 2)]),
  (0, [(2, 4), (3, 1), (5, 2)])
]

private lemma wits47_ok : checkWitSpan 1176 wits47 = true := by rfl

private lemma wits47_len : wits47.length = 25 := by rfl

private def wits48 : List (ℕ × List (ℕ × ℕ)) := [
  (15, [(2, 5), (11, 1), (13, 1)]),
  (22, [(2, 1), (3, 1), (5, 2), (79, 1)]),
  (13, [(2, 3), (5, 2), (17, 1)]),
  (8, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (3, [(2, 4), (7, 1), (11, 1)]),
  (18, [(2, 1), (3, 2), (17, 1), (23, 1)]),
  (9, [(2, 4), (11, 2)]),
  (18, [(2, 7), (5, 1), (11, 1)]),
  (23, [(2, 6), (11, 1), (19, 1)]),
  (44, [(2, 1), (3, 1), (7, 1), (11, 2), (17, 1)]),
  (29, [(2, 10), (5, 2)]),
  (12, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (123, [(2, 6), (5, 1), (11, 1), (23, 2)]),
  (28, [(2, 1), (3, 4), (11, 1), (13, 1)]),
  (9, [(2, 3), (3, 5)]),
  (4, [(2, 8), (5, 1)]),
  (7, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (7, 1), (29, 1)]),
  (5, [(2, 6), (3, 1), (7, 1)]),
  (10, [(2, 2), (3, 1), (5, 1), (37, 1)]),
  (3, [(2, 5), (3, 1), (13, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (25, [(2, 4), (3, 4), (13, 1)]),
  (2, [(2, 4), (7, 1), (11, 1)]),
  (5, [(2, 1), (3, 3), (5, 2)])
]

private lemma wits48_ok : checkWitSpan 1201 wits48 = true := by rfl

private lemma wits48_len : wits48.length = 25 := by rfl

private def wits49 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 1), (5, 1), (43, 1)]),
  (5, [(2, 3), (13, 2)]),
  (38, [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1)]),
  (11, [(2, 9), (5, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (41, 1)]),
  (1, [(2, 4), (7, 1), (11, 1)]),
  (0, [(2, 4), (7, 1), (11, 1)]),
  (3, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (14, [(2, 1), (3, 2), (13, 1), (17, 1)]),
  (13, [(2, 3), (3, 1), (11, 1), (13, 1)]),
  (4, [(2, 2), (5, 2), (13, 1)]),
  (19, [(2, 5), (11, 1), (23, 1)]),
  (58, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (17, 1)]),
  (21, [(2, 2), (3, 1), (5, 3), (7, 1)]),
  (2, [(2, 5), (3, 1), (13, 1)]),
  (7, [(2, 4), (3, 2), (11, 1)]),
  (6, [(2, 1), (3, 6)]),
  (11, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (10, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (15, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (11, 1), (19, 1)]),
  (1, [(2, 5), (3, 1), (13, 1)]),
  (0, [(2, 5), (3, 1), (13, 1)]),
  (15, [(2, 4), (17, 2)]),
  (10, [(2, 1), (3, 2), (5, 3)])
]

private lemma wits49_ok : checkWitSpan 1226 wits49 = true := by rfl

private lemma wits49_len : wits49.length = 25 := by rfl

private def wits50 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (2, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (3, [(2, 8), (5, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (65, [(2, 3), (3, 1), (5, 1), (11, 2), (19, 1)]),
  (4, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (7, [(2, 6), (5, 2)]),
  (248, [(2, 1), (3, 1), (5, 3), (11, 1), (43, 2)]),
  (1, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (0, [(2, 2), (3, 2), (5, 1), (7, 1)]),
  (5, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (4, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (33, [(2, 4), (3, 1), (5, 2), (31, 1)]),
  (12, [(2, 4), (11, 1), (17, 1)]),
  (15, [(2, 5), (5, 1), (29, 1)]),
  (18, [(2, 1), (3, 1), (7, 1), (13, 2)]),
  (53, [(2, 7), (3, 1), (17, 1), (23, 1)]),
  (10, [(2, 2), (3, 4), (7, 1)]),
  (3, [(2, 4), (3, 4)]),
  (8, [(2, 1), (3, 4), (11, 1)]),
  (9, [(2, 4), (5, 3)]),
  (2, [(2, 8), (5, 1)]),
  (3, [(2, 2), (5, 2), (13, 1)]),
  (40, [(2, 1), (3, 1), (11, 1), (23, 1), (43, 1)]),
  (5, [(2, 3), (5, 2), (7, 1)])
]

private lemma wits50_ok : checkWitSpan 1251 wits50 = true := by rfl

private lemma wits50_len : wits50.length = 25 := by rfl

private def wits51 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 2), (3, 1), (5, 1), (67, 1)]),
  (7, [(2, 2), (3, 4), (5, 1)]),
  (18, [(2, 1), (3, 2), (5, 1), (79, 1)]),
  (1, [(2, 8), (5, 1)]),
  (0, [(2, 8), (5, 1)]),
  (63, [(2, 6), (3, 1), (7, 1), (11, 1), (17, 1)]),
  (20, [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]),
  (5, [(2, 7), (11, 1)]),
  (6, [(2, 2), (3, 1), (5, 3)]),
  (35, [(2, 7), (3, 1), (5, 1), (23, 1)]),
  (4, [(2, 1), (3, 3), (5, 2)]),
  (9, [(2, 5), (3, 2), (7, 1)]),
  (2, [(2, 4), (3, 4)]),
  (7, [(2, 5), (3, 1), (17, 1)]),
  (30, [(2, 1), (3, 1), (5, 1), (23, 1), (41, 1)]),
  (45, [(2, 8), (19, 2)]),
  (2, [(2, 2), (5, 2), (13, 1)]),
  (3, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (31, 1)]),
  (1, [(2, 4), (3, 4)]),
  (0, [(2, 4), (3, 4)]),
  (23, [(2, 3), (3, 2), (11, 1), (17, 1)]),
  (28, [(2, 1), (3, 1), (5, 3), (31, 1)]),
  (1, [(2, 2), (5, 2), (13, 1)]),
  (0, [(2, 2), (5, 2), (13, 1)])
]

private lemma wits51_ok : checkWitSpan 1276 wits51 = true := by rfl

private lemma wits51_len : wits51.length = 25 := by rfl

private def wits52 : List (ℕ × List (ℕ × ℕ)) := [
  (19, [(2, 5), (3, 1), (5, 1), (17, 1)]),
  (6, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (13, [(2, 2), (5, 3), (7, 1)]),
  (10, [(2, 8), (3, 2)]),
  (15, [(2, 3), (3, 2), (5, 1), (13, 1)]),
  (14, [(2, 1), (3, 4), (5, 2)]),
  (7, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (4, [(2, 2), (7, 3)]),
  (11, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (9, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (2, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (13, [(2, 1), (3, 3), (5, 1), (13, 1)]),
  (12, [(2, 1), (3, 2), (13, 2)]),
  (5, [(2, 5), (3, 2), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (23, 1)]),
  (3, [(2, 6), (3, 1), (7, 1)]),
  (2, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (1, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (0, [(2, 3), (3, 1), (5, 1), (11, 1)]),
  (7, [(2, 7), (13, 1)]),
  (4, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (3, [(2, 1), (3, 3), (5, 2)]),
  (6, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (3, [(2, 3), (13, 2)])
]

private lemma wits52_ok : checkWitSpan 1301 wits52 = true := by rfl

private lemma wits52_len : wits52.length = 25 := by rfl

private def wits53 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 1), (3, 1), (13, 1), (17, 1)]),
  (5, [(2, 2), (3, 1), (11, 2)]),
  (8, [(2, 4), (5, 1), (23, 1)]),
  (9, [(2, 1), (3, 1), (7, 3)]),
  (14, [(2, 1), (3, 1), (7, 1), (97, 1)]),
  (5, [(2, 4), (7, 1), (13, 1)]),
  (12, [(2, 2), (3, 2), (5, 1), (17, 1)]),
  (5, [(2, 1), (3, 6)]),
  (46, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (23, 1)]),
  (9, [(2, 4), (3, 1), (43, 1)]),
  (2, [(2, 6), (3, 1), (7, 1)]),
  (7, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (24, [(2, 1), (3, 1), (7, 1), (19, 2)]),
  (13, [(2, 4), (13, 1), (17, 1)]),
  (4, [(2, 2), (3, 3), (13, 1)]),
  (3, [(2, 3), (3, 2), (19, 1)]),
  (2, [(2, 1), (3, 3), (5, 2)]),
  (1, [(2, 6), (3, 1), (7, 1)]),
  (0, [(2, 6), (3, 1), (7, 1)]),
  (3, [(2, 2), (7, 3)]),
  (4, [(2, 1), (3, 1), (5, 1), (47, 1)]),
  (37, [(2, 5), (5, 3), (13, 1)]),
  (8, [(2, 2), (3, 1), (5, 1), (31, 1)]),
  (1, [(2, 1), (3, 3), (5, 2)]),
  (0, [(2, 1), (3, 3), (5, 2)])
]

private lemma wits53_ok : checkWitSpan 1326 wits53 = true := by rfl

private lemma wits53_len : wits53.length = 25 := by rfl

private def wits54 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 3), (13, 2)]),
  (0, [(2, 3), (13, 2)]),
  (23, [(2, 4), (5, 1), (13, 2)]),
  (32, [(2, 1), (3, 1), (11, 2), (47, 1)]),
  (45, [(2, 6), (5, 1), (17, 2)]),
  (24, [(2, 2), (3, 1), (5, 1), (11, 1), (23, 1)]),
  (11, [(2, 7), (3, 1), (7, 1)]),
  (22, [(2, 1), (3, 2), (23, 1), (29, 1)]),
  (3, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (8, [(2, 4), (3, 2), (13, 1)]),
  (15, [(2, 7), (37, 1)]),
  (18, [(2, 1), (3, 1), (11, 1), (109, 1)]),
  (5, [(2, 4), (3, 1), (31, 1)]),
  (2, [(2, 2), (7, 3)]),
  (21, [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]),
  (26, [(2, 1), (3, 1), (7, 1), (11, 1), (41, 1)]),
  (13, [(2, 2), (3, 4), (11, 1)]),
  (6, [(2, 4), (3, 2), (11, 1)]),
  (11, [(2, 2), (3, 3), (5, 2)]),
  (28, [(2, 1), (3, 1), (13, 2), (23, 1)]),
  (1, [(2, 2), (7, 3)]),
  (0, [(2, 2), (7, 3)]),
  (3, [(2, 3), (5, 2), (7, 1)]),
  (12, [(2, 1), (3, 1), (11, 1), (47, 1)]),
  (5, [(2, 2), (3, 1), (5, 3)])
]

private lemma wits54_ok : checkWitSpan 1351 wits54 = true := by rfl

private lemma wits54_len : wits54.length = 25 := by rfl

private def wits55 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 5), (3, 2), (5, 1)]),
  (3, [(2, 2), (3, 3), (13, 1)]),
  (2, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (21, [(2, 4), (5, 1), (7, 1), (19, 1)]),
  (10, [(2, 2), (5, 1), (7, 1), (17, 1)]),
  (3, [(2, 7), (11, 1)]),
  (82, [(2, 1), (3, 1), (5, 3), (11, 1), (67, 1)]),
  (9, [(2, 6), (3, 1), (11, 1)]),
  (6, [(2, 6), (5, 2)]),
  (1, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (0, [(2, 1), (3, 2), (7, 1), (11, 1)]),
  (5, [(2, 3), (3, 3), (7, 1)]),
  (4, [(2, 2), (3, 1), (11, 2)]),
  (11, [(2, 5), (5, 1), (17, 1)]),
  (14, [(2, 1), (3, 1), (13, 1), (53, 1)]),
  (19, [(2, 1), (3, 1), (5, 3), (11, 1)]),
  (2, [(2, 3), (5, 2), (7, 1)]),
  (5, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (4, [(2, 1), (3, 6)]),
  (5, [(2, 4), (5, 1), (19, 1)]),
  (2, [(2, 2), (3, 3), (13, 1)]),
  (7, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (54, [(2, 1), (3, 1), (11, 1), (29, 1), (83, 1)]),
  (1, [(2, 3), (5, 2), (7, 1)]),
  (0, [(2, 3), (5, 2), (7, 1)])
]

private lemma wits55_ok : checkWitSpan 1376 wits55 = true := by rfl

private lemma wits55_len : wits55.length = 25 := by rfl

private def wits56 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 2), (3, 1), (7, 1), (17, 1)]),
  (8, [(2, 1), (3, 1), (11, 1), (29, 1)]),
  (1, [(2, 2), (3, 3), (13, 1)]),
  (0, [(2, 2), (3, 3), (13, 1)]),
  (17, [(2, 1), (3, 5), (13, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (1, [(2, 7), (11, 1)]),
  (0, [(2, 7), (11, 1)]),
  (31, [(2, 5), (3, 1), (5, 2), (13, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (47, 1)]),
  (5, [(2, 9), (3, 1)]),
  (16, [(2, 2), (3, 4), (17, 1)]),
  (3, [(2, 5), (3, 2), (5, 1)]),
  (14, [(2, 1), (3, 3), (7, 1), (11, 1)]),
  (5, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (14, [(2, 6), (5, 1), (13, 1)]),
  (7, [(2, 5), (5, 1), (11, 1)]),
  (4, [(2, 1), (3, 1), (13, 1), (19, 1)]),
  (21, [(2, 3), (3, 1), (5, 1), (89, 1)]),
  (10, [(2, 2), (5, 1), (11, 2)]),
  (7, [(2, 2), (3, 2), (7, 2)]),
  (6, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (17, [(2, 6), (3, 2), (11, 1)]),
  (8, [(2, 4), (11, 2)]),
  (3, [(2, 2), (3, 1), (11, 2)])
]

private lemma wits56_ok : checkWitSpan 1401 wits56 = true := by rfl

private lemma wits56_len : wits56.length = 25 := by rfl

private def wits57 : List (ℕ × List (ℕ × ℕ)) := [
  (224, [(2, 1), (3, 1), (5, 2), (137, 1), (547, 1)]),
  (9, [(2, 2), (7, 2), (11, 1)]),
  (18, [(2, 2), (3, 1), (5, 1), (11, 2)]),
  (3, [(2, 4), (7, 1), (13, 1)]),
  (10, [(2, 1), (3, 5), (5, 1)]),
  (3, [(2, 1), (3, 6)]),
  (2, [(2, 5), (3, 2), (5, 1)]),
  (13, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (6, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (5, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (4, [(2, 2), (3, 1), (5, 3)]),
  (27, [(2, 7), (3, 1), (5, 1), (11, 1)]),
  (8, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (1, [(2, 5), (3, 2), (5, 1)]),
  (0, [(2, 5), (3, 2), (5, 1)]),
  (11, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (13, 1), (31, 1)]),
  (3, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (2, [(2, 2), (3, 1), (11, 2)]),
  (3, [(2, 6), (23, 1)]),
  (84, [(2, 1), (3, 1), (5, 2), (17, 1), (233, 1)]),
  (9, [(2, 7), (17, 1)]),
  (2, [(2, 4), (7, 1), (13, 1)]),
  (7, [(2, 8), (7, 1)]),
  (2, [(2, 1), (3, 6)])
]

private lemma wits57_ok : checkWitSpan 1426 wits57 = true := by rfl

private lemma wits57_len : wits57.length = 25 := by rfl

private def wits58 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 2), (3, 1), (11, 2)]),
  (0, [(2, 2), (3, 1), (11, 2)]),
  (43, [(2, 6), (5, 1), (11, 1), (23, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (1, [(2, 4), (7, 1), (13, 1)]),
  (0, [(2, 4), (7, 1), (13, 1)]),
  (1, [(2, 1), (3, 6)]),
  (0, [(2, 1), (3, 6)]),
  (5, [(2, 4), (3, 2), (11, 1)]),
  (10, [(2, 2), (3, 1), (5, 1), (41, 1)]),
  (19, [(2, 7), (5, 1), (13, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (33, [(2, 3), (5, 2), (11, 1), (17, 1)]),
  (6, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (15, [(2, 3), (5, 1), (11, 2)]),
  (4, [(2, 1), (3, 2), (5, 1), (17, 1)]),
  (17, [(2, 2), (5, 1), (11, 1), (29, 1)]),
  (8, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (0, [(2, 1), (3, 1), (5, 1), (7, 2)]),
  (9, [(2, 3), (5, 2), (11, 1)]),
  (4, [(2, 9), (3, 1)]),
  (3, [(2, 2), (3, 1), (5, 3)]),
  (2, [(2, 1), (3, 1), (13, 1), (19, 1)]),
  (5, [(2, 6), (5, 2)])
]

private lemma wits58_ok : checkWitSpan 1451 wits58 = true := by rfl

private lemma wits58_len : wits58.length = 25 := by rfl

private def wits59 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (7, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (10, [(2, 1), (3, 1), (7, 1), (59, 1)]),
  (41, [(2, 8), (5, 2), (11, 1)]),
  (14, [(2, 7), (3, 1), (11, 1)]),
  (1, [(2, 1), (3, 1), (13, 1), (19, 1)]),
  (0, [(2, 1), (3, 1), (13, 1), (19, 1)]),
  (23, [(2, 1), (3, 1), (5, 2), (7, 1), (13, 1)]),
  (6, [(2, 2), (5, 2), (17, 1)]),
  (3, [(2, 3), (3, 3), (7, 1)]),
  (98, [(2, 1), (3, 4), (11, 1), (23, 2)]),
  (17, [(2, 8), (5, 2)]),
  (8, [(2, 4), (5, 3)]),
  (15, [(2, 8), (19, 1)]),
  (22, [(2, 1), (3, 1), (7, 1), (17, 2)]),
  (21, [(2, 9), (3, 1), (7, 1)]),
  (2, [(2, 2), (3, 1), (5, 3)]),
  (43, [(2, 3), (3, 4), (5, 3)]),
  (6, [(2, 1), (3, 2), (5, 1), (19, 1)]),
  (5, [(2, 2), (3, 4), (5, 1)]),
  (4, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (87, [(2, 5), (3, 1), (5, 4), (11, 1)]),
  (26, [(2, 1), (3, 1), (11, 1), (17, 2)]),
  (1, [(2, 2), (3, 1), (5, 3)]),
  (0, [(2, 2), (3, 1), (5, 3)])
]

private lemma wits59_ok : checkWitSpan 1476 wits59 = true := by rfl

private lemma wits59_len : wits59.length = 25 := by rfl

private def wits60 : List (ℕ × List (ℕ × ℕ)) := [
  (19, [(2, 3), (5, 1), (11, 1), (19, 1)]),
  (22, [(2, 1), (3, 5), (5, 2)]),
  (33, [(2, 6), (3, 2), (5, 1), (13, 1)]),
  (2, [(2, 3), (3, 3), (7, 1)]),
  (7, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (12, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (61, [(2, 3), (13, 4)]),
  (10, [(2, 2), (3, 1), (11, 1), (19, 1)]),
  (3, [(2, 9), (3, 1)]),
  (2, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (1, [(2, 3), (3, 3), (7, 1)]),
  (0, [(2, 3), (3, 3), (7, 1)]),
  (3, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (16, [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1)]),
  (9, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (8, [(2, 2), (3, 1), (13, 2)]),
  (1, [(2, 1), (3, 1), (11, 1), (23, 1)]),
  (18, [(2, 1), (3, 1), (5, 2), (7, 2)]),
  (21, [(2, 2), (5, 1), (7, 2), (11, 1)]),
  (4, [(2, 4), (3, 2), (11, 1)]),
  (9, [(2, 1), (3, 2), (5, 3)]),
  (2, [(2, 1), (3, 2), (5, 1), (17, 1)]),
  (13, [(2, 3), (3, 1), (5, 1), (31, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (5, [(2, 1), (3, 1), (5, 2), (11, 1)])
]

private lemma wits60_ok : checkWitSpan 1501 wits60 = true := by rfl

private lemma wits60_len : wits60.length = 25 := by rfl

private def wits61 : List (ℕ × List (ℕ × ℕ)) := [
  (28, [(2, 1), (3, 1), (7, 1), (13, 1), (43, 1)]),
  (13, [(2, 2), (7, 2), (19, 1)]),
  (2, [(2, 9), (3, 1)]),
  (7, [(2, 4), (3, 2), (13, 1)]),
  (0, [(2, 1), (3, 2), (5, 1), (17, 1)]),
  (29, [(2, 6), (3, 4), (5, 1)]),
  (2, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (3, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (26, [(2, 1), (3, 1), (5, 1), (7, 2), (13, 1)]),
  (1, [(2, 9), (3, 1)]),
  (0, [(2, 9), (3, 1)]),
  (17, [(2, 1), (3, 1), (5, 2), (43, 1)]),
  (58, [(2, 1), (3, 2), (5, 2), (19, 1), (23, 1)]),
  (1, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (0, [(2, 2), (5, 1), (7, 1), (11, 1)]),
  (3, [(2, 5), (7, 2)]),
  (72, [(2, 1), (3, 1), (5, 1), (13, 1), (31, 2)]),
  (13, [(2, 2), (5, 1), (11, 1), (17, 1)]),
  (6, [(2, 5), (5, 1), (11, 1)]),
  (15, [(2, 3), (3, 1), (5, 1), (41, 1)]),
  (8, [(2, 1), (3, 1), (7, 3)]),
  (7, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (6, [(2, 2), (3, 2), (7, 2)]),
  (11, [(2, 6), (3, 2), (5, 1)]),
  (10, [(2, 1), (3, 1), (5, 2), (17, 1)])
]

private lemma wits61_ok : checkWitSpan 1526 wits61 = true := by rfl

private lemma wits61_len : wits61.length = 25 := by rfl

private def wits62 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 3), (3, 1), (5, 1), (19, 1)]),
  (2, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (13, [(2, 1), (3, 1), (5, 4)]),
  (0, [(2, 1), (3, 1), (7, 1), (37, 1)]),
  (5, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (4, [(2, 2), (3, 4), (5, 1)]),
  (3, [(2, 4), (3, 2), (11, 1)]),
  (38, [(2, 1), (3, 3), (5, 1), (11, 1), (19, 1)]),
  (1, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (0, [(2, 3), (3, 1), (5, 1), (13, 1)]),
  (23, [(2, 5), (3, 1), (11, 1), (13, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]),
  (33, [(2, 2), (3, 1), (5, 5)]),
  (26, [(2, 2), (3, 1), (5, 1), (11, 1), (29, 1)]),
  (19, [(2, 3), (3, 4), (13, 1)]),
  (6, [(2, 1), (3, 4), (11, 1)]),
  (1, [(2, 5), (7, 2)]),
  (0, [(2, 5), (7, 2)]),
  (31, [(2, 7), (5, 1), (7, 2)]),
  (20, [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1)]),
  (37, [(2, 10), (3, 1), (17, 1)]),
  (12, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (3, [(2, 6), (5, 2)]),
  (4, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (9, [(2, 8), (3, 2)])
]

private lemma wits62_ok : checkWitSpan 1551 wits62 = true := by rfl

private lemma wits62_len : wits62.length = 25 := by rfl

private def wits63 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 4), (3, 2), (11, 1)]),
  (7, [(2, 7), (3, 1), (5, 1)]),
  (18, [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]),
  (69, [(2, 3), (11, 3), (31, 1)]),
  (52, [(2, 2), (3, 1), (17, 2), (41, 1)]),
  (9, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (53, 1)]),
  (1, [(2, 4), (3, 2), (11, 1)]),
  (0, [(2, 4), (3, 2), (11, 1)]),
  (11, [(2, 2), (3, 6)]),
  (4, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (17, [(2, 2), (5, 3), (13, 1)]),
  (8, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (19, [(2, 8), (3, 1), (11, 1)]),
  (6, [(2, 1), (3, 1), (7, 1), (43, 1)]),
  (5, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (2, [(2, 6), (5, 2)]),
  (3, [(2, 2), (3, 4), (5, 1)]),
  (8, [(2, 1), (3, 4), (13, 1)]),
  (1, [(2, 2), (3, 1), (7, 1), (19, 1)]),
  (0, [(2, 2), (3, 1), (7, 1), (19, 1)]),
  (59, [(2, 7), (3, 1), (7, 2), (11, 1)]),
  (40, [(2, 1), (3, 1), (13, 1), (29, 2)]),
  (1, [(2, 6), (5, 2)]),
  (0, [(2, 6), (5, 2)])
]

private lemma wits63_ok : checkWitSpan 1576 wits63 = true := by rfl

private lemma wits63_len : wits63.length = 25 := by rfl

private def wits64 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 3), (3, 5)]),
  (72, [(2, 1), (3, 2), (5, 2), (7, 2), (17, 1)]),
  (5, [(2, 6), (3, 3)]),
  (6, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (3, [(2, 5), (3, 1), (17, 1)]),
  (14, [(2, 1), (3, 1), (5, 2), (29, 1)]),
  (7, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (14, [(2, 8), (17, 1)]),
  (11, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (40, [(2, 1), (3, 8), (5, 1)]),
  (3, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (2, [(2, 2), (3, 4), (5, 1)]),
  (27, [(2, 4), (11, 3)]),
  (42, [(2, 1), (3, 1), (11, 1), (31, 1), (37, 1)]),
  (17, [(2, 7), (3, 1), (17, 1)]),
  (4, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (7, [(2, 3), (5, 1), (7, 2)]),
  (68, [(2, 1), (3, 1), (5, 2), (7, 2), (43, 1)]),
  (1, [(2, 2), (3, 4), (5, 1)]),
  (0, [(2, 2), (3, 4), (5, 1)]),
  (17, [(2, 1), (3, 3), (11, 2)]),
  (142, [(2, 1), (3, 1), (5, 1), (29, 1), (37, 1), (89, 1)]),
  (3, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (14, [(2, 4), (3, 1), (7, 1), (13, 1)]),
  (13, [(2, 1), (3, 1), (7, 2), (13, 1)])
]

private lemma wits64_ok : checkWitSpan 1601 wits64 = true := by rfl

private lemma wits64_len : wits64.length = 25 := by rfl

private def wits65 : List (ℕ × List (ℕ × ℕ)) := [
  (90, [(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (29, 1)]),
  (23, [(2, 1), (3, 1), (11, 2), (19, 1)]),
  (88, [(2, 2), (3, 3), (5, 2), (11, 1), (23, 1)]),
  (21, [(2, 1), (3, 2), (5, 1), (11, 2)]),
  (2, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (1, [(2, 5), (3, 1), (17, 1)]),
  (6, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (47, [(2, 4), (3, 1), (13, 3)]),
  (58, [(2, 1), (3, 1), (11, 2), (271, 1)]),
  (5, [(2, 5), (5, 1), (11, 1)]),
  (4, [(2, 2), (5, 2), (17, 1)]),
  (1, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (0, [(2, 1), (3, 2), (7, 1), (13, 1)]),
  (5, [(2, 2), (3, 2), (7, 2)]),
  (10, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (19, [(2, 2), (5, 3), (17, 1)]),
  (2, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (13, [(2, 8), (3, 1), (5, 1)]),
  (8, [(2, 2), (7, 2), (11, 1)]),
  (3, [(2, 3), (11, 1), (19, 1)]),
  (10, [(2, 1), (3, 3), (7, 2)]),
  (9, [(2, 3), (3, 3), (11, 1)]),
  (8, [(2, 4), (3, 3), (5, 1)]),
  (1, [(2, 1), (3, 1), (5, 2), (11, 1)]),
  (0, [(2, 1), (3, 1), (5, 2), (11, 1)])
]

private lemma wits65_ok : checkWitSpan 1626 wits65 = true := by rfl

private lemma wits65_len : wits65.length = 25 := by rfl

private def wits66 : List (ℕ × List (ℕ × ℕ)) := [
  (53, [(2, 10), (3, 1), (7, 2)]),
  (4, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (3, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (176, [(2, 1), (3, 1), (5, 1), (17, 3), (37, 1)]),
  (25, [(2, 7), (3, 3), (5, 1)]),
  (2, [(2, 7), (13, 1)]),
  (5, [(2, 1), (3, 4), (11, 1)]),
  (4, [(2, 1), (3, 1), (7, 1), (41, 1)]),
  (21, [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (12, [(2, 2), (7, 1), (11, 2)]),
  (11, [(2, 4), (11, 1), (17, 1)]),
  (42, [(2, 1), (3, 1), (5, 3), (101, 1)]),
  (1, [(2, 7), (13, 1)]),
  (0, [(2, 7), (13, 1)]),
  (15, [(2, 4), (3, 2), (5, 1), (7, 1)]),
  (8, [(2, 1), (3, 2), (11, 2)]),
  (5, [(2, 8), (7, 1)]),
  (18, [(2, 2), (3, 1), (5, 4)]),
  (11, [(2, 3), (3, 1), (5, 3)]),
  (190, [(2, 1), (3, 1), (5, 1), (23, 1), (61, 1), (163, 1)]),
  (9, [(2, 5), (3, 1), (5, 2)]),
  (2, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (7, [(2, 5), (3, 2), (7, 1)]),
  (6, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (5, [(2, 3), (3, 2), (5, 2)])
]

private lemma wits66_ok : checkWitSpan 1651 wits66 = true := by rfl

private lemma wits66_len : wits66.length = 25 := by rfl

private def wits67 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 2), (5, 1), (13, 1), (17, 1)]),
  (39, [(2, 2), (3, 1), (13, 1), (17, 1), (23, 1)]),
  (38, [(2, 1), (3, 1), (5, 2), (13, 1), (29, 1)]),
  (1, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (0, [(2, 4), (3, 1), (5, 1), (7, 1)]),
  (7, [(2, 3), (11, 1), (23, 1)]),
  (34, [(2, 1), (3, 4), (11, 1), (23, 1)]),
  (3, [(2, 1), (3, 2), (5, 1), (19, 1)]),
  (16, [(2, 2), (5, 1), (17, 2)]),
  (7, [(2, 2), (3, 1), (13, 2)]),
  (78, [(2, 1), (3, 1), (7, 1), (17, 1), (23, 1), (29, 1)]),
  (17, [(2, 3), (3, 1), (5, 2), (11, 1)]),
  (8, [(2, 3), (5, 2), (11, 1)]),
  (3, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (20, [(2, 1), (3, 1), (5, 1), (17, 1), (19, 1)]),
  (9, [(2, 2), (5, 1), (11, 2)]),
  (2, [(2, 2), (5, 2), (17, 1)]),
  (11, [(2, 4), (3, 3), (7, 1)]),
  (22, [(2, 1), (3, 1), (11, 2), (17, 1)]),
  (5, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (4, [(2, 5), (5, 1), (11, 1)]),
  (7, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (72, [(2, 1), (3, 1), (11, 1), (13, 1), (19, 1), (23, 1)]),
  (1, [(2, 2), (5, 2), (17, 1)]),
  (4, [(2, 2), (3, 2), (7, 2)])
]

private lemma wits67_ok : checkWitSpan 1676 wits67 = true := by rfl

private lemma wits67_len : wits67.length = 25 := by rfl

private def wits68 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 6), (3, 3)]),
  (20, [(2, 1), (3, 2), (7, 2), (11, 1)]),
  (13, [(2, 2), (3, 1), (5, 2), (13, 1)]),
  (6, [(2, 7), (3, 1), (5, 1)]),
  (7, [(2, 11)]),
  (10, [(2, 1), (3, 1), (11, 1), (41, 1)]),
  (15, [(2, 1), (3, 1), (7, 1), (11, 2)]),
  (2, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (31, [(2, 2), (3, 2), (5, 3), (7, 1)]),
  (0, [(2, 1), (3, 2), (5, 1), (19, 1)]),
  (11, [(2, 1), (3, 2), (13, 2)]),
  (16, [(2, 4), (3, 1), (11, 2)]),
  (3, [(2, 2), (3, 1), (5, 1), (29, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (41, 1)]),
  (1, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (0, [(2, 2), (3, 1), (11, 1), (13, 1)]),
  (17, [(2, 1), (3, 1), (5, 1), (13, 1), (17, 1)]),
  (4, [(2, 1), (3, 4), (11, 1)]),
  (9, [(2, 4), (3, 2), (17, 1)]),
  (2, [(2, 6), (3, 3)]),
  (15, [(2, 3), (7, 2), (13, 1)]),
  (42, [(2, 1), (3, 1), (5, 1), (7, 1), (19, 2)]),
  (5, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (36, [(2, 2), (5, 1), (41, 1), (59, 1)]),
  (15, [(2, 2), (3, 1), (5, 2), (17, 1)])
]

private lemma wits68_ok : checkWitSpan 1701 wits68 = true := by rfl

private lemma wits68_len : wits68.length = 25 := by rfl

private def wits69 : List (ℕ × List (ℕ × ℕ)) := [
  (104, [(2, 1), (3, 1), (5, 1), (17, 1), (47, 2)]),
  (1, [(2, 6), (3, 3)]),
  (0, [(2, 6), (3, 3)]),
  (191, [(2, 8), (3, 2), (5, 2), (11, 2)]),
  (10, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (5, [(2, 6), (29, 1)]),
  (8, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (3, [(2, 5), (5, 1), (11, 1)]),
  (6, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (9, [(2, 5), (7, 1), (11, 1)]),
  (4, [(2, 3), (3, 2), (5, 2)]),
  (3, [(2, 2), (3, 2), (7, 2)]),
  (8, [(2, 1), (3, 2), (5, 3)]),
  (21, [(2, 3), (5, 3), (11, 1)]),
  (12, [(2, 2), (3, 1), (17, 2)]),
  (11, [(2, 10), (3, 1)]),
  (4, [(2, 1), (3, 1), (7, 1), (43, 1)]),
  (17, [(2, 9), (13, 1)]),
  (6, [(2, 3), (5, 1), (7, 2)]),
  (15, [(2, 10), (5, 1)]),
  (54, [(2, 1), (3, 2), (5, 1), (29, 1), (61, 1)]),
  (5, [(2, 4), (3, 2), (13, 1)]),
  (28, [(2, 2), (3, 1), (5, 2), (79, 1)]),
  (11, [(2, 3), (5, 1), (7, 1), (11, 1)]),
  (20, [(2, 1), (3, 1), (5, 3), (13, 1)])
]

private lemma wits69_ok : checkWitSpan 1726 wits69 = true := by rfl

private lemma wits69_len : wits69.length = 25 := by rfl

private def wits70 : List (ℕ × List (ℕ × ℕ)) := [
  (17, [(2, 3), (7, 2), (17, 1)]),
  (2, [(2, 5), (5, 1), (11, 1)]),
  (23, [(2, 5), (3, 1), (5, 1), (29, 1)]),
  (16, [(2, 1), (3, 2), (5, 2), (13, 1)]),
  (3, [(2, 1), (3, 4), (11, 1)]),
  (2, [(2, 2), (3, 2), (7, 2)]),
  (7, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (18, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]),
  (1, [(2, 5), (5, 1), (11, 1)]),
  (0, [(2, 5), (5, 1), (11, 1)]),
  (31, [(2, 6), (17, 1), (29, 1)]),
  (92, [(2, 1), (3, 1), (5, 2), (11, 2), (43, 1)]),
  (1, [(2, 2), (3, 2), (7, 2)]),
  (0, [(2, 2), (3, 2), (7, 2)]),
  (3, [(2, 8), (7, 1)]),
  (34, [(2, 1), (3, 1), (5, 1), (37, 2)]),
  (9, [(2, 6), (3, 1), (13, 1)]),
  (0, [(2, 3), (13, 1), (17, 1)]),
  (7, [(2, 6), (3, 1), (11, 1)]),
  (162, [(2, 1), (3, 1), (7, 2), (17, 1), (23, 1), (37, 1)]),
  (9, [(2, 2), (5, 4)]),
  (10, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (3, [(2, 3), (3, 2), (5, 2)]),
  (2, [(2, 1), (3, 4), (11, 1)]),
  (5, [(2, 2), (5, 2), (19, 1)])
]

private lemma wits70_ok : checkWitSpan 1751 wits70 = true := by rfl

private lemma wits70_len : wits70.length = 25 := by rfl

private def wits71 : List (ℕ × List (ℕ × ℕ)) := [
  (8, [(2, 4), (11, 1), (13, 1)]),
  (47, [(2, 7), (3, 1), (5, 2), (11, 1)]),
  (82, [(2, 1), (3, 1), (11, 1), (17, 2), (29, 1)]),
  (5, [(2, 4), (7, 1), (17, 1)]),
  (40, [(2, 2), (5, 1), (11, 1), (13, 1), (23, 1)]),
  (1, [(2, 1), (3, 4), (11, 1)]),
  (0, [(2, 1), (3, 4), (11, 1)]),
  (25, [(2, 10), (17, 1)]),
  (2, [(2, 8), (7, 1)]),
  (7, [(2, 4), (7, 1), (19, 1)]),
  (2, [(2, 1), (3, 1), (13, 1), (23, 1)]),
  (37, [(2, 3), (3, 1), (5, 1), (19, 1), (23, 1)]),
  (8, [(2, 2), (5, 2), (23, 1)]),
  (11, [(2, 4), (3, 1), (5, 1), (13, 1)]),
  (10, [(2, 1), (3, 2), (5, 1), (31, 1)]),
  (1, [(2, 8), (7, 1)]),
  (0, [(2, 8), (7, 1)]),
  (3, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (36, [(2, 1), (3, 1), (5, 2), (17, 1), (19, 1)]),
  (5, [(2, 7), (3, 1), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (31, 1)]),
  (3, [(2, 5), (3, 1), (19, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (1, [(2, 3), (3, 2), (5, 2)]),
  (0, [(2, 3), (3, 2), (5, 2)])
]

private lemma wits71_ok : checkWitSpan 1776 wits71 = true := by rfl

private lemma wits71_len : wits71.length = 25 := by rfl

private def wits72 : List (ℕ × List (ℕ × ℕ)) := [
  (11, [(2, 2), (3, 3), (29, 1)]),
  (34, [(2, 1), (3, 1), (13, 1), (17, 1), (31, 1)]),
  (13, [(2, 5), (5, 3)]),
  (26, [(2, 2), (3, 1), (5, 1), (17, 1), (19, 1)]),
  (11, [(2, 6), (7, 2)]),
  (114, [(2, 1), (3, 1), (5, 2), (11, 1), (29, 1), (31, 1)]),
  (13, [(2, 2), (7, 1), (11, 1), (13, 1)]),
  (4, [(2, 4), (3, 2), (13, 1)]),
  (15, [(2, 6), (3, 4)]),
  (14, [(2, 1), (3, 2), (11, 1), (23, 1)]),
  (5, [(2, 4), (11, 2)]),
  (2, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (7, [(2, 2), (7, 2), (11, 1)]),
  (196, [(2, 1), (3, 1), (5, 2), (23, 1), (37, 1), (59, 1)]),
  (33, [(2, 3), (3, 1), (11, 2), (13, 1)]),
  (10, [(2, 8), (11, 1)]),
  (7, [(2, 4), (3, 3), (5, 1)]),
  (18, [(2, 1), (3, 2), (5, 2), (17, 1)]),
  (1, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (0, [(2, 2), (5, 1), (7, 1), (13, 1)]),
  (3, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (61, 1)]),
  (1, [(2, 5), (3, 1), (19, 1)]),
  (6, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (5, [(2, 1), (3, 1), (5, 2), (13, 1)])
]

private lemma wits72_ok : checkWitSpan 1801 wits72 = true := by rfl

private lemma wits72_len : wits72.length = 25 := by rfl

private def wits73 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (21, [(2, 4), (3, 2), (7, 1), (11, 1)]),
  (8, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (3, [(2, 6), (29, 1)]),
  (6, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (9, [(2, 9), (5, 1)]),
  (6, [(2, 11)]),
  (23, [(2, 4), (5, 3), (7, 1)]),
  (56, [(2, 1), (3, 1), (5, 2), (7, 1), (13, 2)]),
  (5, [(2, 3), (5, 1), (7, 2)]),
  (12, [(2, 2), (3, 4), (11, 1)]),
  (11, [(2, 5), (3, 2), (11, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (43, 1)]),
  (1, [(2, 4), (5, 1), (23, 1)]),
  (2, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (7, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (6, [(2, 1), (3, 1), (7, 3)]),
  (5, [(2, 4), (3, 1), (41, 1)]),
  (16, [(2, 2), (3, 3), (5, 1), (11, 1)]),
  (3, [(2, 4), (3, 2), (13, 1)]),
  (14, [(2, 1), (3, 3), (5, 1), (17, 1)]),
  (1, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (0, [(2, 3), (3, 1), (7, 1), (11, 1)]),
  (17, [(2, 1), (3, 1), (7, 2), (23, 1)]),
  (10, [(2, 1), (3, 1), (5, 2), (19, 1)])
]

private lemma wits73_ok : checkWitSpan 1826 wits73 = true := by rfl

private lemma wits73_len : wits73.length = 25 := by rfl

private def wits74 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 3), (13, 1), (19, 1)]),
  (22, [(2, 2), (5, 5)]),
  (13, [(2, 1), (3, 4), (5, 2)]),
  (36, [(2, 1), (3, 2), (5, 1), (7, 2), (11, 1)]),
  (5, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (4, [(2, 7), (3, 1), (5, 1)]),
  (7, [(2, 3), (5, 2), (11, 1)]),
  (14, [(2, 1), (3, 1), (13, 1), (59, 1)]),
  (13, [(2, 3), (3, 1), (13, 2)]),
  (10, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (29, [(2, 1), (3, 1), (5, 4), (7, 1)]),
  (28, [(2, 1), (3, 5), (7, 2)]),
  (3, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (2, [(2, 4), (3, 2), (13, 1)]),
  (7, [(2, 5), (3, 1), (23, 1)]),
  (54, [(2, 1), (3, 1), (5, 1), (47, 1), (113, 1)]),
  (11, [(2, 1), (3, 1), (13, 1), (41, 1)]),
  (18, [(2, 2), (5, 2), (7, 1), (11, 1)]),
  (11, [(2, 7), (5, 2)]),
  (62, [(2, 1), (3, 1), (7, 2), (19, 1), (43, 1)]),
  (1, [(2, 4), (3, 2), (13, 1)]),
  (0, [(2, 4), (3, 2), (13, 1)]),
  (23, [(2, 3), (3, 3), (5, 1), (13, 1)]),
  (28, [(2, 1), (3, 1), (11, 1), (19, 2)]),
  (5, [(2, 4), (5, 3)])
]

private lemma wits74_ok : checkWitSpan 1851 wits74 = true := by rfl

private lemma wits74_len : wits74.length = 25 := by rfl

private def wits75 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (19, [(2, 5), (3, 1), (7, 1), (13, 1)]),
  (168, [(2, 1), (3, 1), (5, 1), (17, 1), (71, 1), (131, 1)]),
  (1, [(2, 3), (5, 1), (47, 1)]),
  (4, [(2, 3), (3, 5)]),
  (39, [(2, 4), (3, 2), (5, 2), (17, 1)]),
  (2, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (13, [(2, 4), (3, 1), (5, 1), (17, 1)]),
  (6, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (83, [(2, 3), (3, 1), (11, 1), (41, 1), (53, 1)]),
  (4, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (17, [(2, 4), (5, 2), (17, 1)]),
  (8, [(2, 5), (3, 1), (5, 2)]),
  (1, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (0, [(2, 1), (3, 3), (5, 1), (7, 1)]),
  (5, [(2, 5), (3, 2), (7, 1)]),
  (2, [(2, 2), (5, 2), (19, 1)]),
  (3, [(2, 7), (3, 1), (5, 1)]),
  (26, [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]),
  (13, [(2, 2), (3, 1), (11, 1), (31, 1)]),
  (4, [(2, 3), (5, 1), (7, 2)]),
  (7, [(2, 6), (5, 1), (7, 1)]),
  (124, [(2, 1), (3, 6), (7, 1), (11, 1), (17, 1)]),
  (13, [(2, 12)]),
  (20, [(2, 2), (3, 2), (5, 2), (11, 1)])
]

private lemma wits75_ok : checkWitSpan 1876 wits75 = true := by rfl

private lemma wits75_len : wits75.length = 25 := by rfl

private def wits76 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (12, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (5, [(2, 2), (3, 1), (13, 2)]),
  (10, [(2, 3), (3, 1), (11, 2)]),
  (15, [(2, 5), (3, 1), (5, 1), (11, 1)]),
  (2, [(2, 1), (3, 1), (11, 1), (29, 1)]),
  (7, [(2, 1), (3, 2), (5, 3)]),
  (8, [(2, 2), (5, 1), (11, 2)]),
  (3, [(2, 4), (11, 2)]),
  (16, [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]),
  (9, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (2, [(2, 7), (3, 1), (5, 1)]),
  (23, [(2, 8), (5, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (11, 1), (29, 1)]),
  (5, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (4, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (3, [(2, 3), (3, 5)]),
  (8, [(2, 1), (3, 5), (5, 1)]),
  (1, [(2, 7), (3, 1), (5, 1)]),
  (0, [(2, 7), (3, 1), (5, 1)]),
  (5, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (112, [(2, 1), (3, 1), (5, 2), (83, 1), (113, 1)]),
  (3, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (26, [(2, 2), (3, 1), (5, 3), (13, 1)]),
  (7, [(2, 2), (3, 4), (7, 1)])
]

private lemma wits76_ok : checkWitSpan 1901 wits76 = true := by rfl

private lemma wits76_len : wits76.length = 25 := by rfl

private def wits77 : List (ℕ × List (ℕ × ℕ)) := [
  (24, [(2, 1), (3, 2), (5, 3), (7, 1)]),
  (5, [(2, 2), (3, 3), (19, 1)]),
  (2, [(2, 4), (11, 2)]),
  (15, [(2, 3), (3, 1), (13, 1), (17, 1)]),
  (8, [(2, 1), (3, 1), (11, 1), (37, 1)]),
  (9, [(2, 2), (5, 1), (7, 1), (19, 1)]),
  (0, [(2, 2), (3, 1), (7, 1), (23, 1)]),
  (3, [(2, 3), (5, 1), (7, 2)]),
  (4, [(2, 1), (3, 3), (37, 1)]),
  (1, [(2, 4), (11, 2)]),
  (0, [(2, 4), (11, 2)]),
  (7, [(2, 3), (3, 1), (5, 1), (19, 1)]),
  (114, [(2, 1), (3, 1), (7, 1), (11, 1), (13, 2), (19, 1)]),
  (21, [(2, 6), (5, 2), (7, 1)]),
  (6, [(2, 2), (7, 2), (11, 1)]),
  (19, [(2, 5), (5, 2), (11, 1)]),
  (2, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (1, [(2, 3), (3, 5)]),
  (0, [(2, 3), (3, 5)]),
  (7, [(2, 4), (11, 1), (13, 1)]),
  (34, [(2, 1), (3, 1), (5, 4), (11, 1)]),
  (17, [(2, 2), (5, 1), (7, 3)]),
  (14, [(2, 2), (3, 1), (17, 1), (23, 1)]),
  (1, [(2, 1), (3, 1), (5, 2), (13, 1)]),
  (0, [(2, 1), (3, 1), (5, 2), (13, 1)])
]

private lemma wits77_ok : checkWitSpan 1926 wits77 = true := by rfl

private lemma wits77_len : wits77.length = 25 := by rfl

private def wits78 : List (ℕ × List (ℕ × ℕ)) := [
  (17, [(2, 4), (3, 1), (11, 1), (13, 1)]),
  (2, [(2, 3), (5, 1), (7, 2)]),
  (3, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (14, [(2, 1), (3, 4), (29, 1)]),
  (5, [(2, 5), (5, 1), (13, 1)]),
  (114, [(2, 2), (3, 1), (5, 3), (23, 1), (43, 1)]),
  (7, [(2, 2), (5, 2), (23, 1)]),
  (34, [(2, 1), (3, 1), (13, 1), (23, 2)]),
  (1, [(2, 3), (5, 1), (7, 2)]),
  (0, [(2, 3), (5, 1), (7, 2)]),
  (7, [(2, 8), (3, 2)]),
  (6, [(2, 1), (3, 2), (11, 2)]),
  (13, [(2, 6), (5, 1), (13, 1)]),
  (4, [(2, 2), (3, 1), (13, 2)]),
  (27, [(2, 4), (3, 1), (11, 1), (41, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (47, 1)]),
  (7, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (6, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (11, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (10, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (9, [(2, 2), (3, 3), (5, 2)]),
  (2, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (3, [(2, 4), (5, 3)]),
  (0, [(2, 1), (3, 1), (7, 1), (47, 1)]),
  (5, [(2, 2), (3, 1), (5, 2), (7, 1)])
]

private lemma wits78_ok : checkWitSpan 1951 wits78 = true := by rfl

private lemma wits78_len : wits78.length = 25 := by rfl

private def wits79 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (23, [(2, 6), (13, 1), (17, 1)]),
  (68, [(2, 1), (3, 1), (5, 1), (53, 1), (199, 1)]),
  (1, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (0, [(2, 2), (3, 2), (5, 1), (11, 1)]),
  (5, [(2, 1), (3, 4), (13, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (13, [(2, 2), (5, 1), (11, 1), (19, 1)]),
  (4, [(2, 11)]),
  (55, [(2, 3), (3, 1), (5, 1), (23, 1), (61, 1)]),
  (24, [(2, 1), (3, 1), (5, 1), (17, 1), (31, 1)]),
  (5, [(2, 6), (3, 1), (11, 1)]),
  (8, [(2, 2), (5, 4)]),
  (3, [(2, 5), (3, 2), (7, 1)]),
  (38, [(2, 1), (3, 7), (13, 1)]),
  (9, [(2, 5), (5, 1), (17, 1)]),
  (2, [(2, 4), (5, 3)]),
  (23, [(2, 4), (3, 1), (5, 1), (59, 1)]),
  (4, [(2, 1), (3, 1), (7, 3)]),
  (5, [(2, 3), (5, 1), (53, 1)]),
  (20, [(2, 2), (3, 1), (7, 2), (17, 1)]),
  (7, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (12, [(2, 1), (3, 4), (23, 1)]),
  (1, [(2, 4), (5, 3)]),
  (0, [(2, 4), (5, 3)])
]

private lemma wits79_ok : checkWitSpan 1976 wits79 = true := by rfl

private lemma wits79_len : wits79.length = 25 := by rfl

private def wits80 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 2), (3, 1), (13, 2)]),
  (182, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (47, 2)]),
  (13, [(2, 3), (3, 1), (5, 2), (7, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (37, 1)]),
  (35, [(2, 4), (3, 1), (5, 1), (11, 1), (17, 1)]),
  (28, [(2, 1), (3, 2), (11, 3)]),
  (57, [(2, 6), (3, 2), (5, 2), (13, 1)]),
  (2, [(2, 5), (3, 2), (7, 1)]),
  (7, [(2, 4), (3, 1), (7, 2)]),
  (24, [(2, 1), (3, 1), (7, 1), (13, 1), (29, 1)]),
  (29, [(2, 5), (3, 1), (5, 2), (11, 1)]),
  (12, [(2, 2), (5, 1), (11, 1), (17, 1)]),
  (3, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (32, [(2, 1), (3, 1), (11, 1), (17, 1), (31, 1)]),
  (1, [(2, 5), (3, 2), (7, 1)]),
  (0, [(2, 5), (3, 2), (7, 1)]),
  (17, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1)]),
  (28, [(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)]),
  (3, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (2, [(2, 2), (3, 1), (13, 2)]),
  (3, [(2, 11)]),
  (12, [(2, 1), (3, 1), (5, 4)]),
  (17, [(2, 3), (3, 1), (17, 2)]),
  (6, [(2, 6), (5, 1), (7, 1)]),
  (15, [(2, 3), (3, 3), (5, 2)])
]

private lemma wits80_ok : checkWitSpan 2001 wits80 = true := by rfl

private lemma wits80_len : wits80.length = 25 := by rfl

private def wits81 : List (ℕ × List (ℕ × ℕ)) := [
  (26, [(2, 1), (3, 4), (11, 2)]),
  (1, [(2, 2), (3, 1), (13, 2)]),
  (0, [(2, 2), (3, 1), (13, 2)]),
  (11, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (70, [(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (53, 1)]),
  (3, [(2, 1), (3, 1), (7, 3)]),
  (152, [(2, 4), (3, 1), (5, 1), (11, 4)]),
  (7, [(2, 3), (3, 3), (11, 1)]),
  (6, [(2, 1), (3, 2), (5, 3)]),
  (5, [(2, 4), (3, 3), (5, 1)]),
  (4, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (7, [(2, 2), (5, 1), (7, 1), (17, 1)]),
  (8, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (1, [(2, 3), (3, 1), (5, 1), (17, 1)]),
  (2, [(2, 11)]),
  (23, [(2, 7), (3, 1), (37, 1)]),
  (4, [(2, 1), (3, 4), (13, 1)]),
  (9, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (2, [(2, 2), (3, 3), (19, 1)]),
  (1, [(2, 1), (3, 1), (11, 1), (31, 1)]),
  (24, [(2, 1), (3, 1), (5, 1), (23, 2)]),
  (1, [(2, 11)]),
  (0, [(2, 11)]),
  (11, [(2, 2), (5, 1), (13, 2)]),
  (2, [(2, 1), (3, 1), (7, 3)])
]

private lemma wits81_ok : checkWitSpan 2026 wits81 = true := by rfl

private lemma wits81_len : wits81.length = 25 := by rfl

private def wits82 : List (ℕ × List (ℕ × ℕ)) := [
  (19, [(2, 1), (3, 4), (5, 1), (11, 1)]),
  (6, [(2, 2), (3, 4), (7, 1)]),
  (3, [(2, 5), (5, 1), (13, 1)]),
  (16, [(2, 1), (3, 1), (5, 2), (41, 1)]),
  (25, [(2, 4), (5, 1), (13, 1), (17, 1)]),
  (14, [(2, 6), (3, 1), (5, 2)]),
  (1, [(2, 1), (3, 1), (7, 3)]),
  (0, [(2, 1), (3, 1), (7, 3)]),
  (5, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (10, [(2, 2), (3, 2), (5, 1), (17, 1)]),
  (75, [(2, 11), (3, 2), (23, 1)]),
  (8, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (33, [(2, 4), (5, 3), (19, 1)]),
  (16, [(2, 4), (5, 1), (7, 1), (11, 1)]),
  (15, [(2, 6), (5, 1), (17, 1)]),
  (40, [(2, 1), (3, 1), (7, 1), (11, 2), (13, 1)]),
  (27, [(2, 1), (3, 1), (5, 3), (29, 1)]),
  (8, [(2, 2), (3, 1), (5, 1), (43, 1)]),
  (11, [(2, 3), (5, 2), (17, 1)]),
  (30, [(2, 1), (3, 2), (5, 1), (17, 1), (19, 1)]),
  (9, [(2, 4), (5, 2), (7, 1)]),
  (2, [(2, 5), (5, 1), (13, 1)]),
  (3, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (14, [(2, 1), (3, 1), (11, 1), (73, 1)]),
  (5, [(2, 3), (5, 2), (11, 1)])
]

private lemma wits82_ok : checkWitSpan 2051 wits82 = true := by rfl

private lemma wits82_len : wits82.length = 25 := by rfl

private def wits83 : List (ℕ × List (ℕ × ℕ)) := [
  (24, [(2, 2), (3, 1), (5, 2), (53, 1)]),
  (7, [(2, 2), (5, 1), (11, 2)]),
  (16, [(2, 1), (3, 2), (7, 3)]),
  (1, [(2, 5), (5, 1), (13, 1)]),
  (0, [(2, 5), (5, 1), (13, 1)]),
  (103, [(2, 3), (3, 1), (11, 2), (13, 1), (29, 1)]),
  (90, [(2, 1), (3, 1), (11, 2), (19, 1), (53, 1)]),
  (23, [(2, 1), (3, 1), (5, 3), (19, 1)]),
  (6, [(2, 2), (5, 2), (23, 1)]),
  (3, [(2, 6), (3, 1), (11, 1)]),
  (14, [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]),
  (7, [(2, 1), (3, 5), (5, 1)]),
  (6, [(2, 8), (3, 2)]),
  (23, [(2, 4), (3, 4), (11, 1)]),
  (220, [(2, 1), (3, 1), (5, 1), (11, 1), (59, 1), (547, 1)]),
  (69, [(2, 3), (3, 1), (5, 2), (19, 1), (29, 1)]),
  (2, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (13, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (5, [(2, 2), (3, 1), (5, 1), (37, 1)]),
  (4, [(2, 4), (3, 3), (5, 1)]),
  (27, [(2, 2), (3, 2), (5, 1), (11, 2)]),
  (2, [(2, 1), (3, 4), (13, 1)]),
  (1, [(2, 2), (3, 1), (5, 2), (7, 1)]),
  (0, [(2, 2), (3, 1), (5, 2), (7, 1)])
]

private lemma wits83_ok : checkWitSpan 2076 wits83 = true := by rfl

private lemma wits83_len : wits83.length = 25 := by rfl

private def wits84 : List (ℕ × List (ℕ × ℕ)) := [
  (11, [(2, 3), (3, 1), (11, 1), (13, 1)]),
  (22, [(2, 1), (3, 1), (5, 3), (17, 1)]),
  (113, [(2, 3), (5, 4), (17, 2)]),
  (2, [(2, 6), (3, 1), (11, 1)]),
  (1, [(2, 1), (3, 4), (13, 1)]),
  (0, [(2, 1), (3, 4), (13, 1)]),
  (17, [(2, 2), (3, 3), (5, 1), (13, 1)]),
  (20, [(2, 2), (7, 1), (19, 2)]),
  (31, [(2, 2), (5, 2), (11, 1), (29, 1)]),
  (50, [(2, 1), (3, 1), (5, 1), (19, 1), (223, 1)]),
  (1, [(2, 6), (3, 1), (11, 1)]),
  (0, [(2, 6), (3, 1), (11, 1)]),
  (15, [(2, 4), (7, 3)]),
  (4, [(2, 1), (3, 2), (11, 2)]),
  (5, [(2, 6), (5, 1), (7, 1)]),
  (14, [(2, 2), (3, 5), (5, 1)]),
  (19, [(2, 4), (3, 1), (11, 1), (17, 1)]),
  (48, [(2, 1), (3, 1), (5, 1), (13, 1), (17, 2)]),
  (5, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (4, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (7, [(2, 5), (7, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (7, 1), (23, 1), (59, 1)]),
  (13, [(2, 5), (3, 3), (5, 1)]),
  (6, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (5, [(2, 1), (3, 2), (5, 3)])
]

private lemma wits84_ok : checkWitSpan 2101 wits84 = true := by rfl

private lemma wits84_len : wits84.length = 25 := by rfl

private def wits85 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 1), (3, 1), (5, 1), (73, 1)]),
  (17, [(2, 7), (5, 1), (11, 1)]),
  (8, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (3, [(2, 2), (7, 2), (11, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (71, 1)]),
  (9, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (10, [(2, 2), (3, 3), (29, 1)]),
  (3, [(2, 4), (3, 3), (5, 1)]),
  (8, [(2, 1), (3, 3), (7, 2)]),
  (13, [(2, 2), (3, 1), (19, 2)]),
  (4, [(2, 3), (5, 2), (11, 1)]),
  (119, [(2, 8), (3, 1), (13, 3)]),
  (94, [(2, 1), (3, 1), (11, 2), (31, 1), (37, 1)]),
  (21, [(2, 3), (3, 1), (5, 2), (19, 1)]),
  (20, [(2, 2), (3, 1), (5, 1), (13, 2)]),
  (19, [(2, 3), (3, 2), (5, 3)]),
  (42, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 2)]),
  (5, [(2, 2), (3, 4), (7, 1)]),
  (12, [(2, 5), (11, 2)]),
  (15, [(2, 4), (3, 1), (5, 1), (23, 1)]),
  (134, [(2, 1), (3, 1), (5, 3), (13, 2), (19, 1)]),
  (37, [(2, 6), (3, 1), (5, 2), (11, 1)]),
  (2, [(2, 2), (7, 2), (11, 1)]),
  (3, [(2, 7), (17, 1)]),
  (10, [(2, 1), (3, 2), (5, 2), (7, 1)])
]

private lemma wits85_ok : checkWitSpan 2126 wits85 = true := by rfl

private lemma wits85_len : wits85.length = 25 := by rfl

private def wits86 : List (ℕ × List (ℕ × ℕ)) := [
  (3, [(2, 1), (3, 2), (11, 2)]),
  (2, [(2, 4), (3, 3), (5, 1)]),
  (7, [(2, 6), (3, 1), (13, 1)]),
  (18, [(2, 1), (3, 1), (11, 3)]),
  (1, [(2, 2), (7, 2), (11, 1)]),
  (0, [(2, 2), (7, 2), (11, 1)]),
  (3, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (26, [(2, 1), (3, 1), (11, 1), (13, 1), (23, 1)]),
  (1, [(2, 4), (3, 3), (5, 1)]),
  (0, [(2, 4), (3, 3), (5, 1)]),
  (179, [(2, 2), (3, 3), (5, 5), (17, 1)]),
  (64, [(2, 1), (3, 1), (7, 2), (29, 1), (31, 1)]),
  (5, [(2, 4), (11, 1), (13, 1)]),
  (20, [(2, 2), (3, 1), (7, 1), (11, 2)]),
  (7, [(2, 2), (3, 1), (11, 1), (19, 1)]),
  (24, [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]),
  (217, [(2, 6), (5, 1), (19, 1), (41, 2)]),
  (10, [(2, 5), (3, 2), (11, 1)]),
  (11, [(2, 2), (5, 3), (7, 1)]),
  (2, [(2, 1), (3, 2), (11, 2)]),
  (13, [(2, 4), (3, 1), (7, 1), (13, 1)]),
  (12, [(2, 2), (3, 1), (5, 2), (13, 1)]),
  (3, [(2, 3), (5, 2), (11, 1)]),
  (16, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]),
  (9, [(2, 3), (3, 1), (11, 2)])
]

private lemma wits86_ok : checkWitSpan 2151 wits86 = true := by rfl

private lemma wits86_len : wits86.length = 25 := by rfl

private def wits87 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (1, [(2, 1), (3, 2), (11, 2)]),
  (0, [(2, 1), (3, 2), (11, 2)]),
  (5, [(2, 8), (3, 2)]),
  (4, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (35, [(2, 12), (11, 1)]),
  (182, [(2, 1), (3, 1), (5, 3), (11, 1), (17, 1), (43, 1)]),
  (1, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (0, [(2, 3), (3, 1), (7, 1), (13, 1)]),
  (5, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (4, [(2, 1), (3, 2), (5, 3)]),
  (9, [(2, 2), (3, 6)]),
  (8, [(2, 2), (3, 3), (5, 2)]),
  (11, [(2, 6), (5, 1), (11, 1)]),
  (54, [(2, 1), (3, 1), (11, 1), (41, 1), (59, 1)]),
  (17, [(2, 6), (3, 1), (37, 1)]),
  (2, [(2, 3), (5, 2), (11, 1)]),
  (207, [(2, 13), (3, 1), (19, 2)]),
  (86, [(2, 1), (3, 1), (5, 3), (23, 1), (37, 1)]),
  (25, [(2, 2), (3, 4), (5, 1), (11, 1)]),
  (14, [(2, 2), (5, 1), (13, 1), (19, 1)]),
  (11, [(2, 3), (3, 2), (7, 2)]),
  (28, [(2, 1), (3, 1), (5, 2), (7, 1), (23, 1)]),
  (1, [(2, 3), (5, 2), (11, 1)]),
  (0, [(2, 3), (5, 2), (11, 1)])
]

private lemma wits87_ok : checkWitSpan 2176 wits87 = true := by rfl

private lemma wits87_len : wits87.length = 25 := by rfl

private def wits88 : List (ℕ × List (ℕ × ℕ)) := [
  (31, [(2, 3), (3, 1), (31, 1), (43, 1)]),
  (6, [(2, 1), (3, 1), (13, 1), (31, 1)]),
  (13, [(2, 4), (5, 2), (11, 1)]),
  (4, [(2, 2), (3, 4), (7, 1)]),
  (7, [(2, 2), (7, 2), (13, 1)]),
  (14, [(2, 1), (3, 2), (5, 2), (11, 1)]),
  (7, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (8, [(2, 5), (5, 1), (17, 1)]),
  (31, [(2, 8), (5, 3)]),
  (34, [(2, 1), (3, 1), (11, 1), (17, 1), (37, 1)]),
  (9, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (112, [(2, 2), (5, 1), (7, 1), (19, 1), (23, 2)]),
  (3, [(2, 6), (5, 1), (7, 1)]),
  (6, [(2, 1), (3, 5), (5, 1)]),
  (5, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (4, [(2, 3), (3, 1), (5, 1), (19, 1)]),
  (7, [(2, 9), (5, 1)]),
  (8, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (77, [(2, 16), (7, 1)]),
  (10, [(2, 2), (5, 1), (7, 1), (23, 1)]),
  (11, [(2, 5), (3, 1), (37, 1)]),
  (16, [(2, 1), (3, 5), (13, 1)]),
  (3, [(2, 1), (3, 2), (5, 3)]),
  (4, [(2, 4), (11, 1), (13, 1)]),
  (15, [(2, 5), (5, 2), (7, 1)])
]

private lemma wits88_ok : checkWitSpan 2201 wits88 = true := by rfl

private lemma wits88_len : wits88.length = 25 := by rfl

private def wits89 : List (ℕ × List (ℕ × ℕ)) := [
  (6, [(2, 1), (3, 1), (11, 1), (37, 1)]),
  (5, [(2, 4), (3, 1), (7, 2)]),
  (58, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (23, 1)]),
  (3, [(2, 4), (3, 1), (47, 1)]),
  (20, [(2, 1), (3, 1), (5, 1), (11, 1), (31, 1)]),
  (7, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (2, [(2, 6), (5, 1), (7, 1)]),
  (11, [(2, 2), (3, 4), (11, 1)]),
  (10, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (29, [(2, 11), (13, 1)]),
  (2, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (199, [(2, 2), (3, 1), (13, 4), (23, 1)]),
  (96, [(2, 1), (3, 1), (11, 1), (89, 1), (151, 1)]),
  (1, [(2, 6), (5, 1), (7, 1)]),
  (0, [(2, 6), (5, 1), (7, 1)]),
  (3, [(2, 2), (3, 4), (7, 1)]),
  (2, [(2, 1), (3, 2), (5, 3)]),
  (1, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (0, [(2, 2), (3, 1), (11, 1), (17, 1)]),
  (35, [(2, 6), (3, 1), (5, 1), (47, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (37, [(2, 2), (5, 2), (23, 2)]),
  (6, [(2, 5), (7, 1), (11, 1)]),
  (1, [(2, 1), (3, 2), (5, 3)]),
  (0, [(2, 1), (3, 2), (5, 3)])
]

private lemma wits89_ok : checkWitSpan 2226 wits89 = true := by rfl

private lemma wits89_len : wits89.length = 25 := by rfl

private def wits90 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 3), (3, 3), (11, 1)]),
  (100, [(2, 2), (3, 1), (17, 4)]),
  (11, [(2, 9), (7, 1)]),
  (56, [(2, 1), (3, 1), (5, 1), (7, 2), (11, 2)]),
  (17, [(2, 10), (7, 1)]),
  (14, [(2, 3), (5, 4)]),
  (7, [(2, 3), (5, 2), (13, 1)]),
  (4, [(2, 1), (3, 3), (43, 1)]),
  (21, [(2, 8), (3, 2), (5, 1)]),
  (2, [(2, 2), (3, 4), (7, 1)]),
  (3, [(2, 4), (11, 1), (13, 1)]),
  (12, [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1)]),
  (9, [(2, 4), (11, 1), (17, 1)]),
  (10, [(2, 6), (3, 1), (17, 1)]),
  (55, [(2, 6), (5, 1), (17, 1), (31, 1)]),
  (74, [(2, 1), (3, 1), (5, 1), (17, 2), (47, 1)]),
  (1, [(2, 2), (3, 4), (7, 1)]),
  (0, [(2, 2), (3, 4), (7, 1)]),
  (11, [(2, 4), (3, 2), (5, 2)]),
  (34, [(2, 1), (3, 1), (13, 2), (41, 1)]),
  (9, [(2, 3), (3, 1), (5, 3)]),
  (12, [(2, 5), (5, 3)]),
  (23, [(2, 3), (5, 1), (19, 2)]),
  (30, [(2, 1), (3, 1), (7, 1), (17, 1), (41, 1)]),
  (5, [(2, 5), (3, 1), (5, 2)])
]

private lemma wits90_ok : checkWitSpan 2251 wits90 = true := by rfl

private lemma wits90_len : wits90.length = 25 := by rfl

private def wits91 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (3, [(2, 8), (3, 2)]),
  (68, [(2, 1), (3, 4), (5, 1), (17, 1), (23, 1)]),
  (1, [(2, 3), (3, 1), (5, 1), (19, 1)]),
  (2, [(2, 4), (11, 1), (13, 1)]),
  (39, [(2, 5), (5, 2), (7, 1), (11, 1)]),
  (118, [(2, 1), (3, 1), (11, 1), (97, 1), (257, 1)]),
  (3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (6, [(2, 2), (5, 4)]),
  (31, [(2, 2), (3, 6), (11, 1)]),
  (18, [(2, 1), (3, 2), (11, 1), (41, 1)]),
  (1, [(2, 4), (11, 1), (13, 1)]),
  (0, [(2, 4), (11, 1), (13, 1)]),
  (21, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]),
  (20, [(2, 1), (3, 1), (5, 1), (7, 3)]),
  (13, [(2, 3), (3, 1), (11, 1), (17, 1)]),
  (6, [(2, 2), (3, 1), (11, 1), (19, 1)]),
  (19, [(2, 6), (11, 1), (13, 1)]),
  (46, [(2, 1), (3, 5), (5, 1), (41, 1)]),
  (5, [(2, 2), (5, 1), (11, 2)]),
  (2, [(2, 8), (3, 2)]),
  (7, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (78, [(2, 1), (3, 1), (5, 2), (11, 1), (17, 2)]),
  (11, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (10, [(2, 2), (3, 1), (5, 2), (11, 1)])
]

private lemma wits91_ok : checkWitSpan 2276 wits91 = true := by rfl

private lemma wits91_len : wits91.length = 25 := by rfl

private def wits92 : List (ℕ × List (ℕ × ℕ)) := [
  (15, [(2, 2), (3, 1), (11, 1), (43, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (1, [(2, 8), (3, 2)]),
  (0, [(2, 8), (3, 2)]),
  (5, [(2, 1), (3, 5), (5, 1)]),
  (184, [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1), (29, 2)]),
  (57, [(2, 2), (3, 1), (5, 6)]),
  (18, [(2, 2), (5, 1), (11, 1), (37, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (9, [(2, 5), (5, 1), (19, 1)]),
  (4, [(2, 3), (3, 3), (11, 1)]),
  (3, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (26, [(2, 1), (3, 2), (5, 1), (13, 1), (17, 1)]),
  (25, [(2, 2), (3, 1), (5, 1), (13, 1), (23, 1)]),
  (44, [(2, 2), (5, 5), (7, 1)]),
  (27, [(2, 4), (5, 3), (11, 1)]),
  (10, [(2, 1), (3, 1), (7, 1), (79, 1)]),
  (1, [(2, 4), (5, 1), (29, 1)]),
  (12, [(2, 4), (11, 1), (23, 1)]),
  (19, [(2, 2), (3, 3), (5, 1), (17, 1)]),
  (12, [(2, 1), (3, 4), (5, 2)]),
  (53, [(2, 5), (3, 3), (5, 2), (7, 1)]),
  (28, [(2, 2), (3, 1), (7, 1), (17, 2)]),
  (3, [(2, 4), (3, 1), (7, 2)])
]

private lemma wits92_ok : checkWitSpan 2301 wits92 = true := by rfl

private lemma wits92_len : wits92.length = 25 := by rfl

private def wits93 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 1), (3, 1), (5, 1), (13, 2)]),
  (25, [(2, 5), (3, 1), (11, 1), (17, 1)]),
  (10, [(2, 8), (13, 1)]),
  (41, [(2, 1), (3, 1), (5, 4), (19, 1)]),
  (16, [(2, 1), (3, 3), (7, 1), (17, 1)]),
  (9, [(2, 2), (3, 2), (5, 1), (17, 1)]),
  (2, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (23, [(2, 2), (5, 3), (29, 1)]),
  (6, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (33, [(2, 7), (13, 1), (23, 1)]),
  (4, [(2, 5), (3, 1), (5, 2)]),
  (15, [(2, 4), (3, 1), (7, 1), (17, 1)]),
  (14, [(2, 1), (3, 1), (7, 1), (11, 2)]),
  (1, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (0, [(2, 2), (3, 2), (5, 1), (13, 1)]),
  (29, [(2, 1), (3, 5), (5, 1), (11, 1)]),
  (112, [(2, 1), (3, 1), (5, 1), (61, 1), (769, 1)]),
  (9, [(2, 10), (3, 1)]),
  (2, [(2, 4), (3, 1), (7, 2)]),
  (7, [(2, 7), (3, 1), (7, 1)]),
  (24, [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1)]),
  (17, [(2, 2), (3, 1), (5, 1), (11, 2)]),
  (8, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (3, [(2, 3), (3, 3), (11, 1)]),
  (38, [(2, 1), (3, 2), (11, 1), (17, 2)])
]

private lemma wits93_ok : checkWitSpan 2326 wits93 = true := by rfl

private lemma wits93_len : wits93.length = 25 := by rfl

private def wits94 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 4), (3, 1), (7, 2)]),
  (0, [(2, 4), (3, 1), (7, 2)]),
  (23, [(2, 3), (3, 1), (5, 1), (11, 2)]),
  (4, [(2, 1), (3, 1), (13, 1), (31, 1)]),
  (21, [(2, 5), (3, 1), (11, 2)]),
  (4, [(2, 2), (5, 1), (11, 2)]),
  (7, [(2, 2), (3, 3), (5, 2)]),
  (6, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (41, [(2, 4), (3, 4), (5, 1), (11, 1)]),
  (10, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (7, [(2, 4), (13, 2)]),
  (62, [(2, 1), (3, 1), (5, 1), (71, 1), (113, 1)]),
  (13, [(2, 4), (3, 1), (5, 1), (19, 1)]),
  (16, [(2, 2), (5, 1), (17, 1), (19, 1)]),
  (11, [(2, 4), (3, 1), (7, 1), (11, 1)]),
  (4, [(2, 1), (3, 5), (5, 1)]),
  (17, [(2, 4), (5, 1), (7, 1), (13, 1)]),
  (2, [(2, 3), (3, 3), (11, 1)]),
  (63, [(2, 9), (17, 1), (29, 1)]),
  (30, [(2, 1), (3, 1), (5, 1), (11, 1), (89, 1)]),
  (5, [(2, 6), (3, 1), (13, 1)]),
  (16, [(2, 2), (3, 1), (7, 2), (11, 1)]),
  (3, [(2, 5), (3, 1), (5, 2)]),
  (20, [(2, 1), (3, 1), (7, 1), (13, 1), (19, 1)]),
  (1, [(2, 3), (3, 3), (11, 1)])
]

private lemma wits94_ok : checkWitSpan 2351 wits94 = true := by rfl

private lemma wits94_len : wits94.length = 25 := by rfl

private def wits95 : List (ℕ × List (ℕ × ℕ)) := [
  (0, [(2, 3), (3, 3), (11, 1)]),
  (17, [(2, 1), (3, 6), (5, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (37, 1)]),
  (13, [(2, 5), (11, 1), (13, 1)]),
  (10, [(2, 2), (5, 1), (13, 2)]),
  (19, [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (192, [(2, 1), (3, 1), (5, 1), (53, 1), (61, 1), (73, 1)]),
  (5, [(2, 2), (3, 1), (11, 1), (19, 1)]),
  (6, [(2, 3), (5, 2), (13, 1)]),
  (15, [(2, 7), (3, 2), (5, 1)]),
  (2, [(2, 1), (3, 2), (7, 1), (19, 1)]),
  (7, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (10, [(2, 2), (7, 1), (11, 2)]),
  (19, [(2, 5), (17, 2)]),
  (70, [(2, 1), (3, 1), (5, 1), (29, 1), (397, 1)]),
  (9, [(2, 4), (3, 1), (5, 1), (13, 1)]),
  (2, [(2, 5), (3, 1), (5, 2)]),
  (3, [(2, 2), (5, 1), (11, 2)]),
  (126, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (17, 2)]),
  (5, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (4, [(2, 2), (3, 1), (5, 1), (41, 1)]),
  (27, [(2, 6), (3, 1), (5, 1), (23, 1)]),
  (38, [(2, 1), (3, 1), (5, 1), (23, 1), (83, 1)]),
  (1, [(2, 5), (3, 1), (5, 2)]),
  (0, [(2, 5), (3, 1), (5, 2)])
]

private lemma wits95_ok : checkWitSpan 2376 wits95 = true := by rfl

private lemma wits95_len : wits95.length = 25 := by rfl

private def wits96 : List (ℕ × List (ℕ × ℕ)) := [
  (7, [(2, 3), (7, 3)]),
  (10, [(2, 1), (3, 5), (7, 1)]),
  (3, [(2, 1), (3, 5), (5, 1)]),
  (8, [(2, 2), (3, 6)]),
  (15, [(2, 2), (5, 1), (17, 2)]),
  (30, [(2, 1), (3, 1), (13, 2), (29, 1)]),
  (9, [(2, 6), (7, 2)]),
  (22, [(2, 8), (3, 1), (17, 1)]),
  (11, [(2, 2), (5, 1), (11, 1), (17, 1)]),
  (98, [(2, 1), (3, 1), (11, 1), (17, 1), (29, 2)]),
  (13, [(2, 9), (3, 2)]),
  (2, [(2, 2), (5, 1), (11, 2)]),
  (11, [(2, 5), (3, 2), (13, 1)]),
  (46, [(2, 1), (3, 1), (5, 3), (7, 1), (19, 1)]),
  (3, [(2, 1), (3, 1), (11, 1), (37, 1)]),
  (26, [(2, 3), (3, 1), (7, 2), (17, 1)]),
  (27, [(2, 2), (5, 2), (13, 1), (17, 1)]),
  (18, [(2, 1), (3, 1), (5, 3), (11, 1)]),
  (1, [(2, 2), (5, 1), (11, 2)]),
  (0, [(2, 2), (5, 1), (11, 2)]),
  (9, [(2, 1), (3, 2), (5, 2), (7, 1)]),
  (2, [(2, 1), (3, 5), (5, 1)]),
  (5, [(2, 2), (7, 2), (13, 1)]),
  (6, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (5, [(2, 1), (3, 1), (5, 2), (17, 1)])
]

private lemma wits96_ok : checkWitSpan 2401 wits96 = true := by rfl

private lemma wits96_len : wits96.length = 25 := by rfl

private def wits97 : List (ℕ × List (ℕ × ℕ)) := [
  (58, [(2, 1), (3, 1), (11, 1), (41, 1), (73, 1)]),
  (13, [(2, 4), (17, 2)]),
  (8, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (1, [(2, 1), (3, 5), (5, 1)]),
  (0, [(2, 1), (3, 5), (5, 1)]),
  (17, [(2, 4), (3, 3), (17, 1)]),
  (4, [(2, 6), (3, 1), (13, 1)]),
  (15, [(2, 4), (3, 1), (11, 2)]),
  (26, [(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]),
  (5, [(2, 9), (5, 1)]),
  (4, [(2, 2), (5, 4)]),
  (3, [(2, 5), (7, 1), (11, 1)]),
  (16, [(2, 1), (3, 3), (11, 2)]),
  (9, [(2, 5), (3, 2), (11, 1)]),
  (14, [(2, 6), (3, 4)]),
  (7, [(2, 5), (3, 1), (29, 1)]),
  (198, [(2, 1), (3, 1), (7, 6), (11, 1)]),
  (21, [(2, 3), (7, 1), (11, 1), (19, 1)]),
  (26, [(2, 2), (5, 1), (7, 1), (11, 1), (13, 1)]),
  (75, [(2, 7), (3, 1), (5, 1), (13, 1), (17, 1)]),
  (44, [(2, 1), (3, 1), (5, 1), (23, 1), (127, 1)]),
  (1, [(2, 4), (3, 2), (17, 1)]),
  (0, [(2, 4), (3, 2), (17, 1)]),
  (5, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (10, [(2, 1), (3, 1), (5, 2), (23, 1)])
]

private lemma wits97_ok : checkWitSpan 2426 wits97 = true := by rfl

private lemma wits97_len : wits97.length = 25 := by rfl

private def wits98 : List (ℕ × List (ℕ × ℕ)) := [
  (5, [(2, 4), (7, 1), (23, 1)]),
  (72, [(2, 2), (5, 2), (13, 1), (17, 2)]),
  (3, [(2, 4), (5, 1), (31, 1)]),
  (216, [(2, 1), (3, 1), (5, 2), (17, 1), (59, 1), (67, 1)]),
  (5, [(2, 2), (3, 1), (5, 1), (43, 1)]),
  (2, [(2, 5), (7, 1), (11, 1)]),
  (7, [(2, 4), (5, 2), (7, 1)]),
  (8, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (1, [(2, 2), (3, 1), (5, 1), (41, 1)]),
  (0, [(2, 2), (3, 1), (5, 1), (41, 1)]),
  (23, [(2, 2), (3, 1), (23, 1), (53, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (19, 1), (23, 1)]),
  (1, [(2, 5), (7, 1), (11, 1)]),
  (0, [(2, 5), (7, 1), (11, 1)]),
  (7, [(2, 3), (3, 3), (13, 1)]),
  (234, [(2, 1), (3, 2), (5, 1), (23, 1), (41, 1), (151, 1)]),
  (5, [(2, 5), (3, 4)]),
  (10, [(2, 2), (3, 1), (17, 2)]),
  (3, [(2, 6), (3, 1), (13, 1)]),
  (2, [(2, 1), (3, 1), (7, 1), (59, 1)]),
  (9, [(2, 7), (5, 2)]),
  (6, [(2, 7), (3, 1), (7, 1)]),
  (3, [(2, 2), (5, 4)]),
  (22, [(2, 1), (3, 8)]),
  (5, [(2, 3), (5, 2), (13, 1)])
]

private lemma wits98_ok : checkWitSpan 2451 wits98 = true := by rfl

private lemma wits98_len : wits98.length = 25 := by rfl

private def wits99 : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(2, 2), (3, 3), (23, 1)]),
  (11, [(2, 5), (7, 1), (17, 1)]),
  (24, [(2, 1), (3, 1), (11, 1), (13, 1), (19, 1)]),
  (17, [(2, 5), (3, 1), (7, 1), (11, 1)]),
  (8, [(2, 4), (11, 1), (17, 1)]),
  (3, [(2, 2), (3, 1), (11, 1), (19, 1)]),
  (104, [(2, 1), (3, 1), (11, 1), (19, 1), (29, 1), (31, 1)]),
  (13, [(2, 3), (3, 2), (5, 1), (13, 1)]),
  (4, [(2, 2), (7, 2), (13, 1)]),
  (35, [(2, 4), (3, 4), (5, 1), (7, 1)]),
  (4, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (57, [(2, 5), (3, 1), (5, 1), (17, 1), (23, 1)]),
  (2, [(2, 6), (3, 1), (13, 1)]),
  (19, [(2, 2), (3, 1), (19, 1), (41, 1)]),
  (6, [(2, 1), (3, 1), (11, 1), (41, 1)]),
  (11, [(2, 1), (3, 1), (7, 2), (13, 1)]),
  (2, [(2, 2), (5, 4)]),
  (3, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (86, [(2, 1), (3, 3), (5, 2), (11, 1), (43, 1)]),
  (1, [(2, 6), (3, 1), (13, 1)]),
  (0, [(2, 6), (3, 1), (13, 1)]),
  (17, [(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (53, 1)]),
  (1, [(2, 2), (5, 4)]),
  (0, [(2, 2), (5, 4)])
]

private lemma wits99_ok : checkWitSpan 2476 wits99 = true := by rfl

private lemma wits99_len : wits99.length = 25 := by rfl

private def wits100 : List (ℕ × List (ℕ × ℕ)) := [
  (19, [(2, 4), (3, 2), (5, 1), (13, 1)]),
  (42, [(2, 1), (3, 2), (5, 1), (23, 1), (37, 1)]),
  (89, [(2, 4), (3, 2), (17, 3)]),
  (16, [(2, 3), (3, 1), (5, 2), (11, 1)]),
  (9, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (14, [(2, 1), (3, 1), (5, 3), (7, 1)]),
  (13, [(2, 5), (3, 1), (7, 2)]),
  (66, [(2, 2), (3, 1), (11, 1), (13, 3)]),
  (11, [(2, 8), (3, 1), (5, 1)]),
  (4, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (9, [(2, 3), (3, 4), (5, 1)]),
  (2, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (7, [(2, 3), (3, 1), (7, 1), (17, 1)]),
  (6, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (5, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (16, [(2, 2), (3, 1), (19, 1), (29, 1)]),
  (7, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (128, [(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (179, 1)]),
  (1, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (0, [(2, 3), (3, 2), (5, 1), (7, 1)]),
  (3, [(2, 2), (7, 2), (13, 1)]),
  (46, [(2, 1), (3, 1), (11, 1), (17, 1), (89, 1)]),
  (3, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (8, [(2, 2), (3, 1), (11, 1), (23, 1)]),
  (25, [(2, 1), (3, 1), (5, 2), (11, 2)])
]

private lemma wits100_ok : checkWitSpan 2501 wits100 = true := by rfl

private lemma wits100_len : wits100.length = 25 := by rfl

private def wits101 : List (ℕ × List (ℕ × ℕ)) := [
  (30, [(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)]),
  (97, [(2, 8), (5, 2), (11, 1), (13, 1)]),
  (4, [(2, 5), (3, 4)]),
  (47, [(2, 4), (17, 2), (23, 1)]),
  (8, [(2, 1), (3, 2), (13, 2)]),
  (229, [(2, 11), (3, 1), (5, 1), (17, 1), (23, 1)]),
  (18, [(2, 2), (3, 1), (17, 1), (41, 1)]),
  (3, [(2, 9), (5, 1)]),
  (22, [(2, 1), (3, 1), (13, 3)]),
  (13, [(2, 2), (7, 1), (13, 2)]),
  (4, [(2, 3), (5, 2), (13, 1)]),
  (7, [(2, 6), (3, 2), (5, 1)]),
  (6, [(2, 1), (3, 4), (17, 1)]),
  (29, [(2, 4), (3, 2), (11, 1), (17, 1)]),
  (2, [(2, 2), (7, 2), (13, 1)]),
  (11, [(2, 5), (11, 2)]),
  (2, [(2, 1), (3, 1), (5, 2), (17, 1)]),
  (37, [(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]),
  (6, [(2, 3), (3, 1), (5, 1), (23, 1)]),
  (11, [(2, 2), (3, 1), (17, 1), (19, 1)]),
  (4, [(2, 1), (3, 2), (5, 1), (29, 1)]),
  (1, [(2, 2), (7, 2), (13, 1)]),
  (0, [(2, 2), (7, 2), (13, 1)]),
  (19, [(2, 6), (3, 1), (7, 2)]),
  (0, [(2, 1), (3, 1), (5, 2), (17, 1)])
]

private lemma wits101_ok : checkWitSpan 2526 wits101 = true := by rfl

private lemma wits101_len : wits101.length = 25 := by rfl

private def wits102 : List (ℕ × List (ℕ × ℕ)) := [
  (1, [(2, 3), (11, 1), (29, 1)]),
  (2, [(2, 9), (5, 1)]),
  (15, [(2, 3), (3, 1), (13, 1), (19, 1)]),
  (32, [(2, 1), (3, 1), (7, 1), (29, 2)]),
  (13, [(2, 4), (3, 3), (11, 1)]),
  (6, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (11, [(2, 4), (3, 5)]),
  (28, [(2, 1), (3, 1), (5, 1), (19, 1), (43, 1)]),
  (1, [(2, 9), (5, 1)]),
  (0, [(2, 9), (5, 1)]),
  (7, [(2, 3), (3, 1), (11, 2)]),
  (12, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (5, [(2, 7), (3, 1), (7, 1)]),
  (10, [(2, 2), (3, 4), (11, 1)]),
  (3, [(2, 5), (3, 4)]),
  (2, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (17, [(2, 3), (5, 1), (11, 1), (17, 1)]),
  (8, [(2, 3), (5, 1), (7, 1), (11, 1)]),
  (7, [(2, 5), (7, 1), (13, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]),
  (9, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (32, [(2, 2), (3, 1), (5, 1), (19, 1), (31, 1)]),
  (1, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (0, [(2, 1), (3, 2), (11, 1), (13, 1)]),
  (5, [(2, 2), (3, 3), (5, 2)])
]

private lemma wits102_ok : checkWitSpan 2551 wits102 = true := by rfl

private lemma wits102_len : wits102.length = 25 := by rfl

private def wits103 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (79, [(2, 12), (11, 2)]),
  (158, [(2, 1), (3, 1), (5, 1), (17, 1), (71, 1), (109, 1)]),
  (5, [(2, 4), (13, 2)]),
  (20, [(2, 2), (5, 1), (23, 2)]),
  (27, [(2, 3), (11, 2), (23, 1)]),
  (4, [(2, 1), (3, 3), (7, 2)]),
  (9, [(2, 4), (3, 2), (23, 1)]),
  (2, [(2, 5), (3, 4)]),
  (55, [(2, 10), (3, 1), (5, 1), (11, 1)]),
  (204, [(2, 1), (3, 1), (5, 3), (13, 2), (67, 1)]),
  (17, [(2, 2), (3, 1), (5, 4)]),
  (4, [(2, 2), (3, 1), (13, 1), (17, 1)]),
  (11, [(2, 4), (5, 1), (7, 2)]),
  (140, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (41, 1)]),
  (1, [(2, 5), (3, 4)]),
  (0, [(2, 5), (3, 4)]),
  (53, [(2, 1), (3, 4), (5, 1), (11, 1), (17, 1)]),
  (76, [(2, 1), (3, 1), (5, 1), (41, 1), (359, 1)]),
  (37, [(2, 12), (13, 1)]),
  (4, [(2, 2), (5, 1), (7, 1), (19, 1)]),
  (7, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (48, [(2, 1), (3, 1), (5, 1), (7, 3), (11, 1)]),
  (1, [(2, 3), (5, 2), (13, 1)]),
  (0, [(2, 3), (5, 2), (13, 1)])
]

private lemma wits103_ok : checkWitSpan 2576 wits103 = true := by rfl

private lemma wits103_len : wits103.length = 25 := by rfl

private def wits104 : List (ℕ × List (ℕ × ℕ)) := [
  (51, [(2, 2), (3, 2), (13, 1), (17, 2)]),
  (14, [(2, 1), (3, 5), (11, 1)]),
  (13, [(2, 6), (3, 1), (5, 2)]),
  (12, [(2, 2), (3, 1), (19, 2)]),
  (5, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (34, [(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)]),
  (21, [(2, 2), (3, 1), (23, 1), (43, 1)]),
  (8, [(2, 4), (3, 1), (5, 1), (13, 1)]),
  (31, [(2, 4), (3, 4), (5, 2)]),
  (36, [(2, 1), (3, 2), (7, 1), (17, 1), (23, 1)]),
  (29, [(2, 3), (3, 3), (5, 3)]),
  (22, [(2, 2), (3, 1), (5, 1), (13, 1), (17, 1)]),
  (3, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (38, [(2, 1), (3, 1), (11, 1), (13, 1), (67, 1)]),
  (9, [(2, 4), (11, 1), (19, 1)]),
  (18, [(2, 8), (3, 1), (11, 1)]),
  (23, [(2, 6), (3, 1), (7, 1), (11, 1)]),
  (28, [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]),
  (3, [(2, 1), (3, 3), (7, 2)]),
  (26, [(2, 2), (3, 3), (11, 1), (17, 1)]),
  (59, [(2, 7), (5, 3), (13, 1)]),
  (12, [(2, 1), (3, 1), (5, 2), (29, 1)]),
  (65, [(2, 8), (3, 1), (19, 2)]),
  (4, [(2, 7), (3, 1), (7, 1)]),
  (15, [(2, 4), (3, 1), (5, 3)])
]

private lemma wits104_ok : checkWitSpan 2601 wits104 = true := by rfl

private lemma wits104_len : wits104.length = 25 := by rfl

private def wits105 : List (ℕ × List (ℕ × ℕ)) := [
  (20, [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]),
  (7, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (12, [(2, 2), (3, 2), (11, 2)]),
  (11, [(2, 3), (3, 2), (5, 1), (11, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (9, [(2, 5), (3, 1), (5, 1), (7, 1)]),
  (2, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (39, [(2, 9), (11, 2)]),
  (6, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (5, [(2, 3), (3, 1), (5, 1), (23, 1)]),
  (4, [(2, 2), (3, 3), (5, 2)]),
  (9, [(2, 1), (3, 2), (11, 1), (17, 1)]),
  (2, [(2, 1), (3, 3), (7, 2)]),
  (1, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (0, [(2, 4), (3, 1), (5, 1), (11, 1)]),
  (19, [(2, 2), (5, 3), (19, 1)]),
  (4, [(2, 1), (3, 1), (11, 1), (41, 1)]),
  (13, [(2, 3), (5, 1), (11, 2)]),
  (6, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (1, [(2, 1), (3, 3), (7, 2)]),
  (0, [(2, 1), (3, 3), (7, 2)]),
  (5, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (20, [(2, 3), (11, 3)]),
  (7, [(2, 4), (11, 1), (17, 1)]),
  (50, [(2, 1), (3, 1), (5, 2), (23, 1), (37, 1)])
]

private lemma wits105_ok : checkWitSpan 2626 wits105 = true := by rfl

private lemma wits105_len : wits105.length = 25 := by rfl

private def wits106 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 2), (5, 1), (13, 2)]),
  (0, [(2, 2), (3, 1), (13, 1), (17, 1)]),
  (23, [(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)]),
  (16, [(2, 1), (3, 3), (5, 3)]),
  (17, [(2, 4), (11, 1), (43, 1)]),
  (8, [(2, 5), (3, 2), (11, 1)]),
  (7, [(2, 3), (3, 1), (5, 3)]),
  (258, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (31, 1), (73, 1)]),
  (9, [(2, 2), (7, 1), (11, 2)]),
  (0, [(2, 2), (5, 1), (7, 1), (19, 1)]),
  (3, [(2, 7), (3, 1), (7, 1)]),
  (44, [(2, 1), (3, 1), (11, 4)]),
  (13, [(2, 2), (3, 5), (5, 1)]),
  (6, [(2, 6), (3, 2), (5, 1)]),
  (35, [(2, 2), (3, 2), (5, 1), (11, 1), (23, 1)]),
  (4, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (13, [(2, 8), (19, 1)]),
  (18, [(2, 2), (5, 3), (17, 1)]),
  (11, [(2, 5), (5, 3)]),
  (90, [(2, 1), (3, 1), (5, 1), (29, 3)]),
  (9, [(2, 3), (5, 2), (17, 1)]),
  (12, [(2, 4), (5, 2), (11, 1)]),
  (3, [(2, 2), (3, 3), (5, 2)]),
  (26, [(2, 1), (3, 4), (5, 3)]),
  (5, [(2, 4), (5, 2), (7, 1)])
]

private lemma wits106_ok : checkWitSpan 2651 wits106 = true := by rfl

private lemma wits106_len : wits106.length = 25 := by rfl

private def wits107 : List (ℕ × List (ℕ × ℕ)) := [
  (24, [(2, 2), (3, 1), (5, 3), (11, 1)]),
  (3, [(2, 4), (13, 2)]),
  (52, [(2, 1), (3, 1), (11, 1), (13, 1), (167, 1)]),
  (25, [(2, 7), (11, 1), (13, 1)]),
  (2, [(2, 7), (3, 1), (7, 1)]),
  (7, [(2, 4), (3, 3), (7, 1)]),
  (12, [(2, 1), (3, 2), (5, 1), (7, 2)]),
  (5, [(2, 3), (3, 3), (13, 1)]),
  (6, [(2, 2), (5, 2), (29, 1)]),
  (45, [(2, 1), (3, 1), (5, 1), (53, 1), (59, 1)]),
  (8, [(2, 1), (3, 1), (13, 1), (41, 1)]),
  (1, [(2, 7), (3, 1), (7, 1)]),
  (0, [(2, 7), (3, 1), (7, 1)]),
  (31, [(2, 5), (5, 1), (7, 1), (29, 1)]),
  (4, [(2, 1), (3, 4), (17, 1)]),
  (5, [(2, 8), (11, 1)]),
  (2, [(2, 2), (3, 3), (5, 2)]),
  (3, [(2, 5), (5, 1), (17, 1)]),
  (18, [(2, 1), (3, 1), (7, 2), (29, 1)]),
  (35, [(2, 1), (3, 1), (5, 1), (7, 2), (31, 1)]),
  (2, [(2, 4), (13, 2)]),
  (7, [(2, 5), (5, 1), (19, 1)]),
  (68, [(2, 1), (3, 1), (5, 1), (11, 1), (31, 2)]),
  (1, [(2, 2), (3, 3), (5, 2)]),
  (0, [(2, 2), (3, 3), (5, 2)])
]

private lemma wits107_ok : checkWitSpan 2676 wits107 = true := by rfl

private lemma wits107_len : wits107.length = 25 := by rfl

private def wits108 : List (ℕ × List (ℕ × ℕ)) := [
  (11, [(2, 6), (3, 2), (7, 1)]),
  (82, [(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (73, 1)]),
  (1, [(2, 4), (13, 2)]),
  (0, [(2, 4), (13, 2)]),
  (23, [(2, 3), (11, 1), (13, 2)]),
  (24, [(2, 1), (3, 1), (5, 1), (19, 1), (29, 1)]),
  (21, [(2, 6), (11, 1), (17, 1)]),
  (4, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (15, [(2, 2), (3, 2), (13, 2)]),
  (20, [(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]),
  (19, [(2, 1), (3, 1), (5, 1), (11, 1), (29, 1)]),
  (42, [(2, 10), (3, 1), (5, 2)]),
  (23, [(2, 5), (3, 1), (5, 1), (31, 1)]),
  (46, [(2, 1), (3, 1), (5, 2), (23, 1), (29, 1)]),
  (29, [(2, 5), (7, 1), (11, 2)]),
  (14, [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (3, [(2, 3), (7, 3)]),
  (12, [(2, 1), (3, 2), (13, 1), (19, 1)]),
  (11, [(2, 1), (3, 4), (5, 2)]),
  (0, [(2, 5), (5, 1), (17, 1)]),
  (9, [(2, 1), (3, 1), (5, 2), (23, 1)]),
  (2, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (13, [(2, 3), (3, 1), (5, 1), (41, 1)]),
  (6, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (11, [(2, 3), (3, 1), (13, 2)])
]

private lemma wits108_ok : checkWitSpan 2701 wits108 = true := by rfl

private lemma wits108_len : wits108.length = 25 := by rfl

private def wits109 : List (ℕ × List (ℕ × ℕ)) := [
  (10, [(2, 1), (3, 4), (23, 1)]),
  (9, [(2, 7), (3, 3)]),
  (8, [(2, 3), (3, 4), (5, 1)]),
  (1, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
  (13, [(2, 6), (7, 1), (11, 1)]),
  (28, [(2, 2), (3, 1), (11, 2), (17, 1)]),
  (3, [(2, 3), (3, 1), (5, 1), (23, 1)]),
  (56, [(2, 1), (3, 1), (5, 2), (29, 1), (41, 1)]),
  (5, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (2, [(2, 3), (7, 3)]),
  (7, [(2, 3), (5, 1), (7, 1), (11, 1)]),
  (34, [(2, 1), (3, 1), (7, 2), (11, 1), (13, 1)]),
  (21, [(2, 5), (3, 1), (5, 3)]),
  (10, [(2, 2), (5, 1), (11, 1), (17, 1)]),
  (19, [(2, 7), (3, 1), (5, 2)]),
  (66, [(2, 1), (3, 1), (13, 1), (61, 2)]),
  (1, [(2, 3), (7, 3)]),
  (0, [(2, 3), (7, 3)]),
  (3, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (2, [(2, 1), (3, 4), (17, 1)]),
  (31, [(2, 1), (3, 1), (11, 1), (17, 1), (29, 1)]),
  (18, [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (11, [(2, 4), (3, 1), (5, 1), (17, 1)]),
  (10, [(2, 1), (3, 1), (5, 4)])
]

private lemma wits109_ok : checkWitSpan 2726 wits109 = true := by rfl

private lemma wits109_len : wits109.length = 25 := by rfl

private def wits110 : List (ℕ × List (ℕ × ℕ)) := [
  (21, [(2, 2), (3, 1), (7, 1), (11, 1), (13, 1)]),
  (4, [(2, 8), (11, 1)]),
  (13, [(2, 1), (3, 2), (5, 2), (11, 1)]),
  (6, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (5, [(2, 6), (3, 2), (5, 1)]),
  (14, [(2, 2), (5, 3), (11, 1)]),
  (207, [(2, 2), (3, 1), (5, 4), (7, 1), (13, 2)]),
  (98, [(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (31, 1)]),
  (41, [(2, 11), (5, 1), (7, 1)]),
  (12, [(2, 3), (3, 1), (11, 1), (17, 1)]),
  (71, [(2, 5), (3, 1), (13, 1), (17, 2)]),
  (10, [(2, 1), (3, 2), (11, 1), (19, 1)]),
  (3, [(2, 1), (3, 2), (5, 1), (31, 1)]),
  (2, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (11, [(2, 12)]),
  (30, [(2, 1), (3, 1), (11, 2), (41, 1)]),
  (17, [(2, 9), (3, 1), (5, 1)]),
  (16, [(2, 4), (3, 1), (11, 1), (13, 1)]),
  (15, [(2, 11), (3, 1)]),
  (62, [(2, 1), (3, 1), (11, 1), (13, 1), (281, 1)]),
  (1, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (0, [(2, 2), (3, 2), (7, 1), (11, 1)]),
  (3, [(2, 4), (5, 2), (7, 1)]),
  (70, [(2, 1), (3, 1), (11, 1), (13, 2), (31, 1)]),
  (25, [(2, 5), (5, 2), (23, 1)])
]

private lemma wits110_ok : checkWitSpan 2751 wits110 = true := by rfl

private lemma wits110_len : wits110.length = 25 := by rfl

private def wits111 : List (ℕ × List (ℕ × ℕ)) := [
  (50, [(2, 5), (3, 1), (11, 3)]),
  (7, [(2, 4), (3, 1), (5, 1), (13, 1)]),
  (120, [(2, 1), (3, 1), (7, 3), (29, 2)]),
  (5, [(2, 3), (3, 1), (11, 2)]),
  (10, [(2, 2), (3, 3), (5, 1), (7, 1)]),
  (3, [(2, 3), (3, 3), (13, 1)]),
  (26, [(2, 1), (3, 3), (13, 1), (29, 1)]),
  (33, [(2, 6), (5, 1), (11, 2)]),
  (6, [(2, 3), (3, 1), (5, 3)]),
  (11, [(2, 2), (3, 1), (7, 3)]),
  (4, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (5, [(2, 5), (7, 1), (13, 1)]),
  (8, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (3, [(2, 8), (11, 1)]),
  (60, [(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (17, 1)]),
  (5, [(2, 2), (3, 6)]),
  (2, [(2, 4), (5, 2), (7, 1)]),
  (7, [(2, 6), (7, 2)]),
  (44, [(2, 1), (3, 1), (11, 1), (31, 1), (43, 1)]),
  (13, [(2, 7), (3, 1), (13, 1)]),
  (4, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (11, [(2, 5), (3, 1), (43, 1)]),
  (28, [(2, 1), (3, 2), (5, 3), (11, 1)]),
  (1, [(2, 4), (5, 2), (7, 1)]),
  (0, [(2, 4), (5, 2), (7, 1)])
]

private lemma wits111_ok : checkWitSpan 2776 wits111 = true := by rfl

private lemma wits111_len : wits111.length = 25 := by rfl

private def wits112 : List (ℕ × List (ℕ × ℕ)) := [
  (13, [(2, 1), (3, 1), (7, 2), (17, 1)]),
  (108, [(2, 1), (3, 1), (11, 2), (37, 1), (47, 1)]),
  (13, [(2, 3), (5, 4)]),
  (16, [(2, 2), (3, 1), (5, 2), (23, 1)]),
  (11, [(2, 3), (11, 1), (47, 1)]),
  (32, [(2, 1), (3, 1), (7, 2), (11, 2)]),
  (1, [(2, 3), (3, 3), (13, 1)]),
  (0, [(2, 3), (3, 3), (13, 1)]),
  (17, [(2, 1), (3, 3), (11, 1), (13, 1)]),
  (52, [(2, 1), (3, 1), (11, 1), (41, 1), (53, 1)]),
  (29, [(2, 6), (5, 2), (17, 1)]),
  (38, [(2, 2), (3, 1), (11, 1), (19, 1), (23, 1)]),
  (43, [(2, 4), (3, 1), (5, 1), (7, 3)]),
  (0, [(2, 1), (3, 1), (7, 1), (67, 1)]),
  (1, [(2, 8), (11, 1)]),
  (0, [(2, 8), (11, 1)]),
  (27, [(2, 2), (3, 2), (5, 4)]),
  (8, [(2, 1), (3, 2), (5, 1), (37, 1)]),
  (13, [(2, 3), (3, 1), (11, 1), (19, 1)]),
  (8, [(2, 2), (7, 2), (17, 1)]),
  (19, [(2, 4), (5, 1), (11, 2)]),
  (10, [(2, 1), (3, 1), (7, 2), (13, 1)]),
  (3, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (86, [(2, 5), (3, 1), (5, 1), (11, 3)]),
  (7, [(2, 5), (3, 2), (11, 1)])
]

private lemma wits112_ok : checkWitSpan 2801 wits112 = true := by rfl

private lemma wits112_len : wits112.length = 25 := by rfl

private def wits113 : List (ℕ × List (ℕ × ℕ)) := [
  (6, [(2, 1), (3, 2), (13, 2)]),
  (11, [(2, 1), (3, 3), (7, 1), (11, 1)]),
  (10, [(2, 2), (3, 1), (11, 1), (29, 1)]),
  (11, [(2, 6), (5, 1), (13, 1)]),
  (20, [(2, 1), (3, 1), (5, 1), (19, 2)]),
  (17, [(2, 6), (11, 2)]),
  (8, [(2, 4), (11, 1), (19, 1)]),
  (3, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (16, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1)]),
  (9, [(2, 2), (3, 4), (11, 1)]),
  (26, [(2, 2), (3, 6), (7, 1)]),
  (67, [(2, 4), (3, 1), (5, 2), (11, 1), (23, 1)]),
  (18, [(2, 1), (3, 1), (5, 1), (17, 2)]),
  (21, [(2, 2), (5, 2), (11, 2)]),
  (4, [(2, 3), (3, 1), (11, 2)]),
  (9, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]),
  (2, [(2, 1), (3, 1), (5, 2), (19, 1)]),
  (13, [(2, 4), (3, 2), (5, 1), (7, 1)]),
  (36, [(2, 2), (3, 2), (5, 3), (11, 1)]),
  (5, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (100, [(2, 1), (3, 1), (13, 2), (23, 1), (43, 1)]),
  (117, [(2, 2), (3, 1), (5, 1), (11, 2), (13, 1), (17, 1)]),
  (4, [(2, 5), (7, 1), (13, 1)]),
  (31, [(2, 7), (3, 1), (5, 1), (17, 1)]),
  (0, [(2, 1), (3, 1), (5, 2), (19, 1)])
]

private lemma wits113_ok : checkWitSpan 2826 wits113 = true := by rfl

private lemma wits113_len : wits113.length = 25 := by rfl

private def wits114 : List (ℕ × List (ℕ × ℕ)) := [
  (37, [(2, 8), (11, 1), (19, 1)]),
  (2, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (3, [(2, 6), (3, 2), (5, 1)]),
  (8, [(2, 1), (3, 2), (11, 1), (17, 1)]),
  (9, [(2, 9), (7, 1)]),
  (6, [(2, 10), (3, 1)]),
  (7, [(2, 7), (5, 2)]),
  (148, [(2, 1), (3, 1), (5, 2), (97, 1), (223, 1)]),
  (1, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (0, [(2, 2), (5, 1), (11, 1), (13, 1)]),
  (19, [(2, 3), (3, 5), (5, 1)]),
  (12, [(2, 1), (3, 3), (5, 1), (17, 1)]),
  (17, [(2, 5), (3, 5)]),
  (6, [(2, 3), (5, 1), (7, 1), (11, 1)]),
  (15, [(2, 5), (3, 1), (5, 1), (13, 1)]),
  (14, [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1)]),
  (5, [(2, 4), (11, 1), (17, 1)]),
  (8, [(2, 2), (5, 1), (13, 2)]),
  (11, [(2, 3), (3, 1), (5, 2), (7, 1)]),
  (88, [(2, 1), (3, 3), (19, 1), (23, 1), (29, 1)]),
  (9, [(2, 4), (3, 2), (5, 2)]),
  (2, [(2, 6), (3, 2), (5, 1)]),
  (13, [(2, 1), (3, 1), (5, 1), (13, 2)]),
  (24, [(2, 1), (3, 1), (11, 2), (23, 1)]),
  (5, [(2, 3), (3, 1), (5, 3)])
]

private lemma wits114_ok : checkWitSpan 2851 wits114 = true := by rfl

private lemma wits114_len : wits114.length = 25 := by rfl

private def wits115 : List (ℕ × List (ℕ × ℕ)) := [
  (4, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (3, [(2, 3), (3, 1), (11, 2)]),
  (38, [(2, 1), (3, 1), (5, 3), (7, 1), (11, 1)]),
  (1, [(2, 6), (3, 2), (5, 1)]),
  (0, [(2, 6), (3, 2), (5, 1)]),
  (11, [(2, 2), (3, 4), (13, 1)]),
  (22, [(2, 1), (3, 1), (5, 1), (11, 1), (41, 1)]),
  (21, [(2, 4), (3, 1), (11, 1), (23, 1)]),
  (56, [(2, 2), (3, 1), (5, 3), (7, 1), (17, 1)]),
  (3, [(2, 5), (7, 1), (13, 1)]),
  (0, [(2, 1), (3, 1), (13, 1), (37, 1)]),
  (17, [(2, 3), (3, 1), (5, 2), (13, 1)]),
  (10, [(2, 4), (3, 5)]),
  (3, [(2, 2), (3, 6)]),
  (8, [(2, 1), (3, 5), (7, 1)]),
  (7, [(2, 1), (3, 1), (7, 2), (11, 1)]),
  (12, [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]),
  (11, [(2, 7), (3, 1), (11, 1)]),
  (10, [(2, 1), (3, 1), (11, 1), (59, 1)]),
  (15, [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]),
  (2, [(2, 3), (3, 1), (11, 2)]),
  (7, [(2, 3), (3, 4), (5, 1)]),
  (0, [(2, 1), (3, 2), (7, 1), (23, 1)]),
  (5, [(2, 4), (3, 3), (7, 1)]),
  (10, [(2, 2), (3, 1), (5, 2), (13, 1)])
]

private lemma wits115_ok : checkWitSpan 2876 wits115 = true := by rfl

private lemma wits115_len : wits115.length = 25 := by rfl

private def wits116 : List (ℕ × List (ℕ × ℕ)) := [
  (9, [(2, 1), (3, 1), (5, 1), (11, 2)]),
  (32, [(2, 1), (3, 1), (5, 1), (29, 1), (41, 1)]),
  (1, [(2, 3), (3, 1), (11, 2)]),
  (0, [(2, 3), (3, 1), (11, 2)]),
  (55, [(2, 6), (5, 1), (23, 2)]),
  (4, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (21, [(2, 3), (3, 2), (13, 2)]),
  (2, [(2, 2), (3, 6)]),
  (19, [(2, 3), (3, 1), (11, 1), (37, 1)]),
  (180, [(2, 1), (3, 1), (5, 1), (17, 2), (673, 1)]),
  (1, [(2, 5), (7, 1), (13, 1)]),
  (0, [(2, 5), (7, 1), (13, 1)]),
  (3, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (86, [(2, 1), (3, 1), (5, 1), (19, 2), (59, 1)]),
  (1, [(2, 2), (3, 6)]),
  (0, [(2, 2), (3, 6)]),
  (5, [(2, 1), (3, 2), (13, 2)]),
  (22, [(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]),
  (9, [(2, 6), (3, 1), (19, 1)]),
  (6, [(2, 6), (7, 2)]),
  (7, [(2, 6), (3, 1), (17, 1)]),
  (12, [(2, 1), (3, 1), (5, 2), (31, 1)]),
  (13, [(2, 10), (5, 1)]),
  (16, [(2, 2), (3, 3), (5, 1), (13, 1)]),
  (15, [(2, 2), (3, 2), (5, 2), (7, 1)])
]

private lemma wits116_ok : checkWitSpan 2901 wits116 = true := by rfl

private lemma wits116_len : wits116.length = 25 := by rfl

private def wits117 : List (ℕ × List (ℕ × ℕ)) := [
  (14, [(2, 1), (3, 4), (5, 1), (7, 1)]),
  (17, [(2, 5), (5, 1), (7, 2)]),
  (4, [(2, 4), (11, 1), (17, 1)]),
  (23, [(2, 3), (3, 1), (17, 1), (37, 1)]),
  (28, [(2, 1), (3, 1), (11, 1), (13, 1), (29, 1)]),
  (9, [(2, 2), (3, 1), (5, 1), (61, 1)]),
  (2, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (7, [(2, 2), (3, 2), (7, 1), (13, 1)]),
  (6, [(2, 1), (3, 2), (5, 2), (7, 1)]),
  (5, [(2, 2), (3, 2), (5, 1), (17, 1)]),
  (4, [(2, 3), (3, 1), (5, 3)]),
  (183, [(2, 5), (3, 1), (13, 1), (17, 3)]),
  (8, [(2, 1), (3, 1), (5, 2), (23, 1)]),
  (1, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (0, [(2, 2), (3, 1), (5, 1), (7, 2)]),
  (19, [(2, 3), (5, 2), (7, 2)]),
  (16, [(2, 1), (3, 2), (17, 1), (23, 1)]),
  (3, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (8, [(2, 7), (3, 3)]),
  (31, [(2, 5), (3, 1), (11, 1), (31, 1)]),
  (18, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
  (5, [(2, 10), (3, 1)]),
  (20, [(2, 2), (7, 1), (17, 1), (23, 1)]),
  (3, [(2, 5), (3, 1), (31, 1)]),
  (14, [(2, 1), (3, 1), (13, 1), (73, 1)])
]

private lemma wits117_ok : checkWitSpan 2926 wits117 = true := by rfl

private lemma wits117_len : wits117.length = 25 := by rfl

private def wits118 : List (ℕ × List (ℕ × ℕ)) := [
  (13, [(2, 2), (3, 2), (11, 1), (13, 1)]),
  (6, [(2, 5), (3, 2), (11, 1)]),
  (23, [(2, 4), (3, 3), (5, 1), (7, 1)]),
  (16, [(2, 1), (3, 1), (5, 2), (47, 1)]),
  (5, [(2, 3), (5, 1), (7, 1), (11, 1)]),
  (8, [(2, 2), (3, 1), (17, 2)]),
  (7, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (12, [(2, 1), (3, 1), (11, 1), (71, 1)]),
  (11, [(2, 1), (3, 1), (5, 1), (11, 1), (13, 1)]),
  (4, [(2, 4), (3, 3), (7, 1)]),
  (15, [(2, 6), (3, 2), (11, 1)]),
  (2, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (1, [(2, 2), (3, 1), (13, 1), (19, 1)]),
  (0, [(2, 2), (3, 1), (13, 1), (19, 1)]),
  (3, [(2, 4), (11, 1), (17, 1)]),
  (154, [(2, 1), (3, 1), (5, 1), (37, 2), (89, 1)]),
  (9, [(2, 4), (3, 1), (7, 1), (11, 1)]),
  (18, [(2, 5), (5, 2), (11, 1)]),
  (1, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (0, [(2, 1), (3, 3), (5, 1), (11, 1)]),
  (13, [(2, 4), (17, 1), (19, 1)]),
  (92, [(2, 2), (5, 1), (11, 2), (17, 1), (19, 1)]),
  (3, [(2, 3), (3, 1), (5, 3)]),
  (32, [(2, 1), (3, 1), (7, 1), (23, 1), (37, 1)]),
  (85, [(2, 2), (3, 1), (5, 2), (11, 2), (17, 1)])
]

private lemma wits118_ok : checkWitSpan 2951 wits118 = true := by rfl

private lemma wits118_len : wits118.length = 25 := by rfl

private def wits119 : List (ℕ × List (ℕ × ℕ)) := [
  (12, [(2, 5), (3, 1), (7, 2)]),
  (31, [(2, 15)]),
  (4, [(2, 1), (3, 2), (13, 2)]),
  (21, [(2, 4), (3, 2), (5, 1), (17, 1)]),
  (74, [(2, 2), (3, 2), (17, 1), (23, 1), (29, 1)]),
  (11, [(2, 3), (7, 2), (11, 1)]),
  (54, [(2, 1), (3, 1), (11, 2), (13, 1), (17, 1)]),
  (73, [(2, 6), (5, 3), (7, 2)]),
  (6, [(2, 7), (5, 2)]),
  (7, [(2, 8), (13, 1)]),
  (8, [(2, 1), (3, 1), (11, 1), (53, 1)]),
  (13, [(2, 6), (3, 4)]),
  (8, [(2, 2), (5, 3), (7, 1)]),
  (11, [(2, 5), (3, 3), (5, 1)]),
  (10, [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1)]),
  (1, [(2, 4), (11, 1), (17, 1)]),
  (2, [(2, 3), (3, 1), (5, 3)]),
  (43, [(2, 2), (3, 1), (5, 4), (11, 1)]),
  (186, [(2, 1), (3, 1), (5, 2), (167, 1), (257, 1)]),
  (5, [(2, 4), (3, 1), (5, 1), (13, 1)]),
  (28, [(2, 2), (3, 4), (7, 1), (11, 1)]),
  (3, [(2, 4), (3, 3), (7, 1)]),
  (8, [(2, 1), (3, 3), (5, 1), (13, 1)]),
  (1, [(2, 3), (3, 1), (5, 3)]),
  (0, [(2, 3), (3, 1), (5, 3)])
]

private lemma wits119_ok : checkWitSpan 2976 wits119 = true := by rfl

private lemma wits119_len : wits119.length = 25 := by rfl

private lemma group0_ok : ∀ n : ℕ, 1 ≤ n → n < 251 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 26
  · exact checkWitSpan_sound 1 wits0 wits0_ok n (by omega) (by rw [wits0_len]; omega)
  by_cases h1 : n < 51
  · exact checkWitSpan_sound 26 wits1 wits1_ok n (by omega) (by rw [wits1_len]; omega)
  by_cases h2 : n < 76
  · exact checkWitSpan_sound 51 wits2 wits2_ok n (by omega) (by rw [wits2_len]; omega)
  by_cases h3 : n < 101
  · exact checkWitSpan_sound 76 wits3 wits3_ok n (by omega) (by rw [wits3_len]; omega)
  by_cases h4 : n < 126
  · exact checkWitSpan_sound 101 wits4 wits4_ok n (by omega) (by rw [wits4_len]; omega)
  by_cases h5 : n < 151
  · exact checkWitSpan_sound 126 wits5 wits5_ok n (by omega) (by rw [wits5_len]; omega)
  by_cases h6 : n < 176
  · exact checkWitSpan_sound 151 wits6 wits6_ok n (by omega) (by rw [wits6_len]; omega)
  by_cases h7 : n < 201
  · exact checkWitSpan_sound 176 wits7 wits7_ok n (by omega) (by rw [wits7_len]; omega)
  by_cases h8 : n < 226
  · exact checkWitSpan_sound 201 wits8 wits8_ok n (by omega) (by rw [wits8_len]; omega)
  exact checkWitSpan_sound 226 wits9 wits9_ok n (by omega) (by rw [wits9_len]; omega)

private lemma group1_ok : ∀ n : ℕ, 251 ≤ n → n < 501 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 276
  · exact checkWitSpan_sound 251 wits10 wits10_ok n (by omega) (by rw [wits10_len]; omega)
  by_cases h1 : n < 301
  · exact checkWitSpan_sound 276 wits11 wits11_ok n (by omega) (by rw [wits11_len]; omega)
  by_cases h2 : n < 326
  · exact checkWitSpan_sound 301 wits12 wits12_ok n (by omega) (by rw [wits12_len]; omega)
  by_cases h3 : n < 351
  · exact checkWitSpan_sound 326 wits13 wits13_ok n (by omega) (by rw [wits13_len]; omega)
  by_cases h4 : n < 376
  · exact checkWitSpan_sound 351 wits14 wits14_ok n (by omega) (by rw [wits14_len]; omega)
  by_cases h5 : n < 401
  · exact checkWitSpan_sound 376 wits15 wits15_ok n (by omega) (by rw [wits15_len]; omega)
  by_cases h6 : n < 426
  · exact checkWitSpan_sound 401 wits16 wits16_ok n (by omega) (by rw [wits16_len]; omega)
  by_cases h7 : n < 451
  · exact checkWitSpan_sound 426 wits17 wits17_ok n (by omega) (by rw [wits17_len]; omega)
  by_cases h8 : n < 476
  · exact checkWitSpan_sound 451 wits18 wits18_ok n (by omega) (by rw [wits18_len]; omega)
  exact checkWitSpan_sound 476 wits19 wits19_ok n (by omega) (by rw [wits19_len]; omega)

private lemma group2_ok : ∀ n : ℕ, 501 ≤ n → n < 751 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 526
  · exact checkWitSpan_sound 501 wits20 wits20_ok n (by omega) (by rw [wits20_len]; omega)
  by_cases h1 : n < 551
  · exact checkWitSpan_sound 526 wits21 wits21_ok n (by omega) (by rw [wits21_len]; omega)
  by_cases h2 : n < 576
  · exact checkWitSpan_sound 551 wits22 wits22_ok n (by omega) (by rw [wits22_len]; omega)
  by_cases h3 : n < 601
  · exact checkWitSpan_sound 576 wits23 wits23_ok n (by omega) (by rw [wits23_len]; omega)
  by_cases h4 : n < 626
  · exact checkWitSpan_sound 601 wits24 wits24_ok n (by omega) (by rw [wits24_len]; omega)
  by_cases h5 : n < 651
  · exact checkWitSpan_sound 626 wits25 wits25_ok n (by omega) (by rw [wits25_len]; omega)
  by_cases h6 : n < 676
  · exact checkWitSpan_sound 651 wits26 wits26_ok n (by omega) (by rw [wits26_len]; omega)
  by_cases h7 : n < 701
  · exact checkWitSpan_sound 676 wits27 wits27_ok n (by omega) (by rw [wits27_len]; omega)
  by_cases h8 : n < 726
  · exact checkWitSpan_sound 701 wits28 wits28_ok n (by omega) (by rw [wits28_len]; omega)
  exact checkWitSpan_sound 726 wits29 wits29_ok n (by omega) (by rw [wits29_len]; omega)

private lemma group3_ok : ∀ n : ℕ, 751 ≤ n → n < 1001 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 776
  · exact checkWitSpan_sound 751 wits30 wits30_ok n (by omega) (by rw [wits30_len]; omega)
  by_cases h1 : n < 801
  · exact checkWitSpan_sound 776 wits31 wits31_ok n (by omega) (by rw [wits31_len]; omega)
  by_cases h2 : n < 826
  · exact checkWitSpan_sound 801 wits32 wits32_ok n (by omega) (by rw [wits32_len]; omega)
  by_cases h3 : n < 851
  · exact checkWitSpan_sound 826 wits33 wits33_ok n (by omega) (by rw [wits33_len]; omega)
  by_cases h4 : n < 876
  · exact checkWitSpan_sound 851 wits34 wits34_ok n (by omega) (by rw [wits34_len]; omega)
  by_cases h5 : n < 901
  · exact checkWitSpan_sound 876 wits35 wits35_ok n (by omega) (by rw [wits35_len]; omega)
  by_cases h6 : n < 926
  · exact checkWitSpan_sound 901 wits36 wits36_ok n (by omega) (by rw [wits36_len]; omega)
  by_cases h7 : n < 951
  · exact checkWitSpan_sound 926 wits37 wits37_ok n (by omega) (by rw [wits37_len]; omega)
  by_cases h8 : n < 976
  · exact checkWitSpan_sound 951 wits38 wits38_ok n (by omega) (by rw [wits38_len]; omega)
  exact checkWitSpan_sound 976 wits39 wits39_ok n (by omega) (by rw [wits39_len]; omega)

private lemma group4_ok : ∀ n : ℕ, 1001 ≤ n → n < 1251 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 1026
  · exact checkWitSpan_sound 1001 wits40 wits40_ok n (by omega) (by rw [wits40_len]; omega)
  by_cases h1 : n < 1051
  · exact checkWitSpan_sound 1026 wits41 wits41_ok n (by omega) (by rw [wits41_len]; omega)
  by_cases h2 : n < 1076
  · exact checkWitSpan_sound 1051 wits42 wits42_ok n (by omega) (by rw [wits42_len]; omega)
  by_cases h3 : n < 1101
  · exact checkWitSpan_sound 1076 wits43 wits43_ok n (by omega) (by rw [wits43_len]; omega)
  by_cases h4 : n < 1126
  · exact checkWitSpan_sound 1101 wits44 wits44_ok n (by omega) (by rw [wits44_len]; omega)
  by_cases h5 : n < 1151
  · exact checkWitSpan_sound 1126 wits45 wits45_ok n (by omega) (by rw [wits45_len]; omega)
  by_cases h6 : n < 1176
  · exact checkWitSpan_sound 1151 wits46 wits46_ok n (by omega) (by rw [wits46_len]; omega)
  by_cases h7 : n < 1201
  · exact checkWitSpan_sound 1176 wits47 wits47_ok n (by omega) (by rw [wits47_len]; omega)
  by_cases h8 : n < 1226
  · exact checkWitSpan_sound 1201 wits48 wits48_ok n (by omega) (by rw [wits48_len]; omega)
  exact checkWitSpan_sound 1226 wits49 wits49_ok n (by omega) (by rw [wits49_len]; omega)

private lemma group5_ok : ∀ n : ℕ, 1251 ≤ n → n < 1501 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 1276
  · exact checkWitSpan_sound 1251 wits50 wits50_ok n (by omega) (by rw [wits50_len]; omega)
  by_cases h1 : n < 1301
  · exact checkWitSpan_sound 1276 wits51 wits51_ok n (by omega) (by rw [wits51_len]; omega)
  by_cases h2 : n < 1326
  · exact checkWitSpan_sound 1301 wits52 wits52_ok n (by omega) (by rw [wits52_len]; omega)
  by_cases h3 : n < 1351
  · exact checkWitSpan_sound 1326 wits53 wits53_ok n (by omega) (by rw [wits53_len]; omega)
  by_cases h4 : n < 1376
  · exact checkWitSpan_sound 1351 wits54 wits54_ok n (by omega) (by rw [wits54_len]; omega)
  by_cases h5 : n < 1401
  · exact checkWitSpan_sound 1376 wits55 wits55_ok n (by omega) (by rw [wits55_len]; omega)
  by_cases h6 : n < 1426
  · exact checkWitSpan_sound 1401 wits56 wits56_ok n (by omega) (by rw [wits56_len]; omega)
  by_cases h7 : n < 1451
  · exact checkWitSpan_sound 1426 wits57 wits57_ok n (by omega) (by rw [wits57_len]; omega)
  by_cases h8 : n < 1476
  · exact checkWitSpan_sound 1451 wits58 wits58_ok n (by omega) (by rw [wits58_len]; omega)
  exact checkWitSpan_sound 1476 wits59 wits59_ok n (by omega) (by rw [wits59_len]; omega)

private lemma group6_ok : ∀ n : ℕ, 1501 ≤ n → n < 1751 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 1526
  · exact checkWitSpan_sound 1501 wits60 wits60_ok n (by omega) (by rw [wits60_len]; omega)
  by_cases h1 : n < 1551
  · exact checkWitSpan_sound 1526 wits61 wits61_ok n (by omega) (by rw [wits61_len]; omega)
  by_cases h2 : n < 1576
  · exact checkWitSpan_sound 1551 wits62 wits62_ok n (by omega) (by rw [wits62_len]; omega)
  by_cases h3 : n < 1601
  · exact checkWitSpan_sound 1576 wits63 wits63_ok n (by omega) (by rw [wits63_len]; omega)
  by_cases h4 : n < 1626
  · exact checkWitSpan_sound 1601 wits64 wits64_ok n (by omega) (by rw [wits64_len]; omega)
  by_cases h5 : n < 1651
  · exact checkWitSpan_sound 1626 wits65 wits65_ok n (by omega) (by rw [wits65_len]; omega)
  by_cases h6 : n < 1676
  · exact checkWitSpan_sound 1651 wits66 wits66_ok n (by omega) (by rw [wits66_len]; omega)
  by_cases h7 : n < 1701
  · exact checkWitSpan_sound 1676 wits67 wits67_ok n (by omega) (by rw [wits67_len]; omega)
  by_cases h8 : n < 1726
  · exact checkWitSpan_sound 1701 wits68 wits68_ok n (by omega) (by rw [wits68_len]; omega)
  exact checkWitSpan_sound 1726 wits69 wits69_ok n (by omega) (by rw [wits69_len]; omega)

private lemma group7_ok : ∀ n : ℕ, 1751 ≤ n → n < 2001 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 1776
  · exact checkWitSpan_sound 1751 wits70 wits70_ok n (by omega) (by rw [wits70_len]; omega)
  by_cases h1 : n < 1801
  · exact checkWitSpan_sound 1776 wits71 wits71_ok n (by omega) (by rw [wits71_len]; omega)
  by_cases h2 : n < 1826
  · exact checkWitSpan_sound 1801 wits72 wits72_ok n (by omega) (by rw [wits72_len]; omega)
  by_cases h3 : n < 1851
  · exact checkWitSpan_sound 1826 wits73 wits73_ok n (by omega) (by rw [wits73_len]; omega)
  by_cases h4 : n < 1876
  · exact checkWitSpan_sound 1851 wits74 wits74_ok n (by omega) (by rw [wits74_len]; omega)
  by_cases h5 : n < 1901
  · exact checkWitSpan_sound 1876 wits75 wits75_ok n (by omega) (by rw [wits75_len]; omega)
  by_cases h6 : n < 1926
  · exact checkWitSpan_sound 1901 wits76 wits76_ok n (by omega) (by rw [wits76_len]; omega)
  by_cases h7 : n < 1951
  · exact checkWitSpan_sound 1926 wits77 wits77_ok n (by omega) (by rw [wits77_len]; omega)
  by_cases h8 : n < 1976
  · exact checkWitSpan_sound 1951 wits78 wits78_ok n (by omega) (by rw [wits78_len]; omega)
  exact checkWitSpan_sound 1976 wits79 wits79_ok n (by omega) (by rw [wits79_len]; omega)

private lemma group8_ok : ∀ n : ℕ, 2001 ≤ n → n < 2251 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 2026
  · exact checkWitSpan_sound 2001 wits80 wits80_ok n (by omega) (by rw [wits80_len]; omega)
  by_cases h1 : n < 2051
  · exact checkWitSpan_sound 2026 wits81 wits81_ok n (by omega) (by rw [wits81_len]; omega)
  by_cases h2 : n < 2076
  · exact checkWitSpan_sound 2051 wits82 wits82_ok n (by omega) (by rw [wits82_len]; omega)
  by_cases h3 : n < 2101
  · exact checkWitSpan_sound 2076 wits83 wits83_ok n (by omega) (by rw [wits83_len]; omega)
  by_cases h4 : n < 2126
  · exact checkWitSpan_sound 2101 wits84 wits84_ok n (by omega) (by rw [wits84_len]; omega)
  by_cases h5 : n < 2151
  · exact checkWitSpan_sound 2126 wits85 wits85_ok n (by omega) (by rw [wits85_len]; omega)
  by_cases h6 : n < 2176
  · exact checkWitSpan_sound 2151 wits86 wits86_ok n (by omega) (by rw [wits86_len]; omega)
  by_cases h7 : n < 2201
  · exact checkWitSpan_sound 2176 wits87 wits87_ok n (by omega) (by rw [wits87_len]; omega)
  by_cases h8 : n < 2226
  · exact checkWitSpan_sound 2201 wits88 wits88_ok n (by omega) (by rw [wits88_len]; omega)
  exact checkWitSpan_sound 2226 wits89 wits89_ok n (by omega) (by rw [wits89_len]; omega)

private lemma group9_ok : ∀ n : ℕ, 2251 ≤ n → n < 2501 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 2276
  · exact checkWitSpan_sound 2251 wits90 wits90_ok n (by omega) (by rw [wits90_len]; omega)
  by_cases h1 : n < 2301
  · exact checkWitSpan_sound 2276 wits91 wits91_ok n (by omega) (by rw [wits91_len]; omega)
  by_cases h2 : n < 2326
  · exact checkWitSpan_sound 2301 wits92 wits92_ok n (by omega) (by rw [wits92_len]; omega)
  by_cases h3 : n < 2351
  · exact checkWitSpan_sound 2326 wits93 wits93_ok n (by omega) (by rw [wits93_len]; omega)
  by_cases h4 : n < 2376
  · exact checkWitSpan_sound 2351 wits94 wits94_ok n (by omega) (by rw [wits94_len]; omega)
  by_cases h5 : n < 2401
  · exact checkWitSpan_sound 2376 wits95 wits95_ok n (by omega) (by rw [wits95_len]; omega)
  by_cases h6 : n < 2426
  · exact checkWitSpan_sound 2401 wits96 wits96_ok n (by omega) (by rw [wits96_len]; omega)
  by_cases h7 : n < 2451
  · exact checkWitSpan_sound 2426 wits97 wits97_ok n (by omega) (by rw [wits97_len]; omega)
  by_cases h8 : n < 2476
  · exact checkWitSpan_sound 2451 wits98 wits98_ok n (by omega) (by rw [wits98_len]; omega)
  exact checkWitSpan_sound 2476 wits99 wits99_ok n (by omega) (by rw [wits99_len]; omega)

private lemma group10_ok : ∀ n : ℕ, 2501 ≤ n → n < 2751 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 2526
  · exact checkWitSpan_sound 2501 wits100 wits100_ok n (by omega) (by rw [wits100_len]; omega)
  by_cases h1 : n < 2551
  · exact checkWitSpan_sound 2526 wits101 wits101_ok n (by omega) (by rw [wits101_len]; omega)
  by_cases h2 : n < 2576
  · exact checkWitSpan_sound 2551 wits102 wits102_ok n (by omega) (by rw [wits102_len]; omega)
  by_cases h3 : n < 2601
  · exact checkWitSpan_sound 2576 wits103 wits103_ok n (by omega) (by rw [wits103_len]; omega)
  by_cases h4 : n < 2626
  · exact checkWitSpan_sound 2601 wits104 wits104_ok n (by omega) (by rw [wits104_len]; omega)
  by_cases h5 : n < 2651
  · exact checkWitSpan_sound 2626 wits105 wits105_ok n (by omega) (by rw [wits105_len]; omega)
  by_cases h6 : n < 2676
  · exact checkWitSpan_sound 2651 wits106 wits106_ok n (by omega) (by rw [wits106_len]; omega)
  by_cases h7 : n < 2701
  · exact checkWitSpan_sound 2676 wits107 wits107_ok n (by omega) (by rw [wits107_len]; omega)
  by_cases h8 : n < 2726
  · exact checkWitSpan_sound 2701 wits108 wits108_ok n (by omega) (by rw [wits108_len]; omega)
  exact checkWitSpan_sound 2726 wits109 wits109_ok n (by omega) (by rw [wits109_len]; omega)

private lemma group11_ok : ∀ n : ℕ, 2751 ≤ n → n < 3001 → ∃ k : ℕ, k < n ∧ Practical (n + k ^ 3) := by
  intro n hlo hhi
  by_cases h0 : n < 2776
  · exact checkWitSpan_sound 2751 wits110 wits110_ok n (by omega) (by rw [wits110_len]; omega)
  by_cases h1 : n < 2801
  · exact checkWitSpan_sound 2776 wits111 wits111_ok n (by omega) (by rw [wits111_len]; omega)
  by_cases h2 : n < 2826
  · exact checkWitSpan_sound 2801 wits112 wits112_ok n (by omega) (by rw [wits112_len]; omega)
  by_cases h3 : n < 2851
  · exact checkWitSpan_sound 2826 wits113 wits113_ok n (by omega) (by rw [wits113_len]; omega)
  by_cases h4 : n < 2876
  · exact checkWitSpan_sound 2851 wits114 wits114_ok n (by omega) (by rw [wits114_len]; omega)
  by_cases h5 : n < 2901
  · exact checkWitSpan_sound 2876 wits115 wits115_ok n (by omega) (by rw [wits115_len]; omega)
  by_cases h6 : n < 2926
  · exact checkWitSpan_sound 2901 wits116 wits116_ok n (by omega) (by rw [wits116_len]; omega)
  by_cases h7 : n < 2951
  · exact checkWitSpan_sound 2926 wits117 wits117_ok n (by omega) (by rw [wits117_len]; omega)
  by_cases h8 : n < 2976
  · exact checkWitSpan_sound 2951 wits118 wits118_ok n (by omega) (by rw [wits118_len]; omega)
  exact checkWitSpan_sound 2976 wits119 wits119_ok n (by omega) (by rw [wits119_len]; omega)

end OeisA210531H1

open OeisA210531H1 OMA.S_oeis_a210531 in
/-- Certified proof of `OMA.R_oeis_a210531_R1.H1` (`0 < n ≤ 3000`). -/
theorem OMA.solution : OMA.R_oeis_a210531_R1.H1 := by
  intro n hn0 hn3000
  by_cases hg0 : n < 251
  · exact group0_ok n (by omega) hg0
  by_cases hg1 : n < 501
  · exact group1_ok n (by omega) hg1
  by_cases hg2 : n < 751
  · exact group2_ok n (by omega) hg2
  by_cases hg3 : n < 1001
  · exact group3_ok n (by omega) hg3
  by_cases hg4 : n < 1251
  · exact group4_ok n (by omega) hg4
  by_cases hg5 : n < 1501
  · exact group5_ok n (by omega) hg5
  by_cases hg6 : n < 1751
  · exact group6_ok n (by omega) hg6
  by_cases hg7 : n < 2001
  · exact group7_ok n (by omega) hg7
  by_cases hg8 : n < 2251
  · exact group8_ok n (by omega) hg8
  by_cases hg9 : n < 2501
  · exact group9_ok n (by omega) hg9
  by_cases hg10 : n < 2751
  · exact group10_ok n (by omega) hg10
  exact group11_ok n (by omega) (by omega)
