-- Credit: @Qwer2077
import OMAReductions.R_oeis_a262982_R1

/-!
# Proof of oeis-a262982.R1.H1

Shows that for every `1 < n ≤ 100000`, the representation count `a n` (number of triples
`(x, y, z)` with `0 < y`, `0 < z`, and `x ^ 4 + Nat.totient (y ^ 2) + z * (z + 1) / 2 = n`)
satisfies `0 < a n`, and `a n = 1` implies `n` belongs to the 15-element exception set.

Uses `Nat.totient (y ^ 2) = y * Nat.totient y` verified via trial-division totient over the
9 primes below 26 for `1 ≤ y ≤ 630`, together with a pair `(m1, m2)` of 100,001-bit
GMP-native bitmasks tracking sums with at least 1 and at least 2 distinct representations.
-/

namespace OMAProofA262982

open OMA.S_oeis_a262982

private theorem totient_sq (x : ℕ) : Nat.totient (x ^ 2) = x * Nat.totient x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h := Nat.totient_gcd_mul_totient_mul x x
    rw [Nat.gcd_self] at h
    have hpos : 0 < x.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hx)
    rw [sq]
    exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h]; ring)

private def primes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def stripDiv (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, acc => x * acc
  | fuel + 1, x, acc =>
    if x % d == 0 then stripDiv d fuel (x / d) (acc * d) else acc

private def stripRem (d : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
    if x % d == 0 then stripRem d fuel (x / d) else x

private theorem strip_spec {d : ℕ} (hd : d.Prime) :
    ∀ fuel x acc : ℕ, x < 2 ^ fuel → 0 < x →
      ∃ k : ℕ, x = d ^ k * stripRem d fuel x ∧ ¬ d ∣ stripRem d fuel x ∧
        0 < stripRem d fuel x ∧ stripDiv d fuel x acc = acc * d ^ k
  | 0, x, _, hlt, hpos => by omega
  | fuel + 1, x, acc, hlt, hpos => by
    simp only [stripRem, stripDiv]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      have hx2 : x / d < 2 ^ fuel := by
        have hm := Nat.mul_div_cancel' hdx
        have h2 := Nat.mul_le_mul_right (x / d) hd.two_le
        rw [pow_succ'] at hlt; omega
      have hxpos : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hpos hdx) hd.pos
      obtain ⟨k, hxk, hnd, hrpos, hacc⟩ := strip_spec hd fuel (x / d) (acc * d) hx2 hxpos
      refine ⟨k + 1, ?_, hnd, hrpos, ?_⟩
      · have hm : d * (x / d) = x := Nat.mul_div_cancel' hdx
        calc x = d * (x / d) := hm.symm
          _ = d * (d ^ k * _) := by rw [hxk]
          _ = d ^ (k + 1) * _ := by rw [pow_succ']; ring
      · rw [hacc, pow_succ']; ring
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      exact ⟨0, by simp, hnd, hpos, by simp⟩

private def phiLoop : List ℕ → ℕ → ℕ → ℕ
  | [], x, acc => if x == 1 then acc else acc * (x - 1)
  | d :: ds, x, acc =>
    if x % d == 0 then
      let r := stripRem d 10 x
      let pk := stripDiv d 10 x 1
      phiLoop ds r (acc * (pk / d * (d - 1)))
    else phiLoop ds x acc

private theorem phiLoop_sound :
    ∀ (ds : List ℕ) (x acc : ℕ), 0 < x → x ≤ 630 →
      (∀ d ∈ ds, d.Prime) →
      (∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds) →
      phiLoop ds x acc = acc * Nat.totient x
  | [], x, acc, hxpos, _, _, hcov => by
    simp only [phiLoop]
    split_ifs with hx1
    · have : x = 1 := beq_iff_eq.mp hx1; subst this; simp
    · have hne : x ≠ 1 := beq_iff_eq.not.mp hx1
      have hxp : x.Prime := by
        by_contra hnp
        have := hcov x.minFac (Nat.minFac_prime hne)
          (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp) (Nat.minFac_dvd x)
        cases this
      rw [Nat.totient_prime hxp]
  | d :: ds, x, acc, hxpos, hx630, hdsp, hcov => by
    have hdp : d.Prime := hdsp d (List.mem_cons_self ..)
    have hdsp' : ∀ r ∈ ds, r.Prime := fun r hr => hdsp r (List.mem_cons_of_mem _ hr)
    simp only [phiLoop]
    split_ifs with hdiv
    · have hdx : d ∣ x := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdiv)
      obtain ⟨k, hxk, hnd, hrpos, hpk⟩ := strip_spec hdp 10 x 1 (by omega) hxpos
      have hkpos : 0 < k := by
        rcases eq_or_ne k 0 with rfl | hne
        · simp at hxk; exact absurd (hxk ▸ hdx) hnd
        · omega
      have hrl : stripRem d 10 x ≤ x := by
        have h1 : 1 ≤ d ^ k := Nat.one_le_pow k d hdp.pos
        have := Nat.mul_le_mul_right (stripRem d 10 x) h1; omega
      have hcop : Nat.Coprime (d ^ k) (stripRem d 10 x) :=
        (hdp.coprime_iff_not_dvd.mpr hnd).pow_left k
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ stripRem d 10 x → p ∣ stripRem d 10 x → p ∈ ds := by
        intro p hpp hpsq hpdr
        have hmem := hcov p hpp (le_trans hpsq hrl) (hxk ▸ dvd_mul_of_dvd_right hpdr _)
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd hpdr hnd
        · exact hmem'
      rw [phiLoop_sound ds _ _ hrpos (le_trans hrl hx630) hdsp' hcov', hpk, one_mul]
      have htot_pk : Nat.totient (d ^ k) = d ^ k / d * (d - 1) := by
        rw [Nat.totient_prime_pow hdp hkpos]
        rw [show d ^ k = d ^ (k - 1) * d by rw [← pow_succ, Nat.sub_add_cancel hkpos],
          Nat.mul_div_cancel _ hdp.pos]
      rw [← htot_pk, mul_assoc, ← Nat.totient_mul hcop, ← hxk]
    · have hnd : ¬ d ∣ x := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
      have hcov' : ∀ p : ℕ, p.Prime → p * p ≤ x → p ∣ x → p ∈ ds := by
        intro p hpp hpsq hpdx
        rcases List.mem_cons.mp (hcov p hpp hpsq hpdx) with rfl | hmem'
        · exact absurd hpdx hnd
        · exact hmem'
      exact phiLoop_sound ds x acc hxpos hx630 hdsp' hcov'

private theorem prime_lt26_mem : ∀ p < 26, p.Prime → p ∈ primes23 := by decide +kernel

private theorem primes23_prime : ∀ d ∈ primes23, d.Prime := by decide

private def cap : ℕ := (1 <<< 100001) - 1

private def rangeMask : ℕ := ((1 <<< 99999) - 1) <<< 2

private theorem testBit_rangeMask {n : ℕ} (h1 : 1 < n) (h2 : n ≤ 100000) :
    rangeMask.testBit n = true := by
  unfold rangeMask
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private def addLayerAux (m1 m2 : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a1, a2 => (a1, a2)
  | k + 1, a1, a2 =>
    let g := f k
    if g ≤ 100000 then
      let s1 := (m1 <<< g) &&& cap
      let s2 := (m2 <<< g) &&& cap
      addLayerAux m1 m2 f k (a1 ||| s1) (a2 ||| s2 ||| (a1 &&& s1))
    else
      addLayerAux m1 m2 f k a1 a2

private def addLayer (f : ℕ → ℕ) (bound : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  addLayerAux p.1 p.2 f bound 0 0

private def LayerRel {α : Type} (S : ℕ → α → Prop) (f : ℕ → ℕ) (lo hi s : ℕ) (p : ℕ × α) : Prop :=
  lo ≤ p.1 ∧ p.1 < hi ∧ f p.1 ≤ s ∧ S (s - f p.1) p.2

private theorem addLayerAux_sound {α : Type} {S : ℕ → α → Prop} {m1 m2 : ℕ} {f : ℕ → ℕ} {hi : ℕ}
    (hm1 : ∀ s, m1.testBit s = true → ∃ t, S s t)
    (hm2 : ∀ s, m2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S s t₁ ∧ S s t₂) :
    ∀ (k a1 a2 : ℕ), k ≤ hi →
      (∀ s, a1.testBit s = true → ∃ p, LayerRel S f k hi s p) →
      (∀ s, a2.testBit s = true → ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f k hi s p₁ ∧ LayerRel S f k hi s p₂) →
      (∀ s, (addLayerAux m1 m2 f k a1 a2).1.testBit s = true → ∃ p, LayerRel S f 0 hi s p) ∧
      (∀ s, (addLayerAux m1 m2 f k a1 a2).2.testBit s = true →
        ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f 0 hi s p₁ ∧ LayerRel S f 0 hi s p₂)
  | 0, a1, a2, _, ha1, ha2 => ⟨ha1, ha2⟩
  | k + 1, a1, a2, hkh, ha1, ha2 => by
    have hklt : k < hi := by omega
    simp only [addLayerAux]
    split_ifs with hgle
    · have hshift1 : ∀ s, (((m1 <<< f k) &&& cap).testBit s = true) →
          ∃ t, LayerRel S f k hi s (k, t) := by
        intro s hs
        rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨t, ht⟩ := hm1 (s - f k) hs.1.2
        exact ⟨t, le_rfl, hklt, hs.1.1, ht⟩
      have hshift2 : ∀ s, (((m2 <<< f k) &&& cap).testBit s = true) →
          ∃ t₁ t₂, t₁ ≠ t₂ ∧ LayerRel S f k hi s (k, t₁) ∧ LayerRel S f k hi s (k, t₂) := by
        intro s hs
        rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := hm2 (s - f k) hs.1.2
        exact ⟨t₁, t₂, hne, ⟨le_rfl, hklt, hs.1.1, ht₁⟩, ⟨le_rfl, hklt, hs.1.1, ht₂⟩⟩
      have ha1' : ∀ s, (a1 ||| ((m1 <<< f k) &&& cap)).testBit s = true →
          ∃ p, LayerRel S f k hi s p := by
        intro s hs
        rw [Nat.testBit_or, Bool.or_eq_true] at hs
        rcases hs with h | h
        · obtain ⟨p, hlo, hhi, hle, hS⟩ := ha1 s h
          exact ⟨p, by omega, hhi, hle, hS⟩
        · obtain ⟨t, ht⟩ := hshift1 s h
          exact ⟨(k, t), ht⟩
      have ha2' : ∀ s, (a2 ||| ((m2 <<< f k) &&& cap) ||| (a1 &&& ((m1 <<< f k) &&& cap))).testBit s = true →
          ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f k hi s p₁ ∧ LayerRel S f k hi s p₂ := by
        intro s hs
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hs
        rcases hs with (h | h) | h
        · obtain ⟨p₁, p₂, hne, ⟨hlo1, hhi1, hle1, hS1⟩, ⟨hlo2, hhi2, hle2, hS2⟩⟩ := ha2 s h
          exact ⟨p₁, p₂, hne, ⟨by omega, hhi1, hle1, hS1⟩, ⟨by omega, hhi2, hle2, hS2⟩⟩
        · obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := hshift2 s h
          refine ⟨(k, t₁), (k, t₂), ?_, ht₁, ht₂⟩
          intro heq; exact hne (Prod.mk.inj heq).2
        · rw [Nat.testBit_and, Bool.and_eq_true] at h
          obtain ⟨p₁, hlo1, hhi1, hle1, hS1⟩ := ha1 s h.1
          obtain ⟨t₂, ht₂⟩ := hshift1 s h.2
          refine ⟨p₁, (k, t₂), ?_, ⟨by omega, hhi1, hle1, hS1⟩, ht₂⟩
          intro heq
          have : p₁.1 = k := congrArg Prod.fst heq
          omega
      exact addLayerAux_sound hm1 hm2 k _ _ (by omega) ha1' ha2'
    · refine addLayerAux_sound hm1 hm2 k a1 a2 (by omega) ?_ ?_
      · intro s hs; obtain ⟨p, hlo, hhi, hle, hS⟩ := ha1 s hs
        exact ⟨p, by omega, hhi, hle, hS⟩
      · intro s hs
        obtain ⟨p₁, p₂, hne, ⟨hlo1, hhi1, hle1, hS1⟩, ⟨hlo2, hhi2, hle2, hS2⟩⟩ := ha2 s hs
        exact ⟨p₁, p₂, hne, ⟨by omega, hhi1, hle1, hS1⟩, ⟨by omega, hhi2, hle2, hS2⟩⟩

private theorem addLayer_sound {α : Type} {S : ℕ → α → Prop} {p : ℕ × ℕ} {f : ℕ → ℕ} {bound : ℕ}
    (hm1 : ∀ s, p.1.testBit s = true → ∃ t, S s t)
    (hm2 : ∀ s, p.2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S s t₁ ∧ S s t₂) :
    (∀ s, (addLayer f bound p).1.testBit s = true → ∃ q, LayerRel S f 0 bound s q) ∧
    (∀ s, (addLayer f bound p).2.testBit s = true →
      ∃ q₁ q₂, q₁ ≠ q₂ ∧ LayerRel S f 0 bound s q₁ ∧ LayerRel S f 0 bound s q₂) :=
  addLayerAux_sound hm1 hm2 bound 0 0 le_rfl
    (fun s h => by simp at h) (fun s h => by simp at h)

private def fx (x : ℕ) : ℕ := x ^ 4
private def fz (z : ℕ) : ℕ := (z + 1) * (z + 2) / 2
private def fy (y : ℕ) : ℕ := (y + 1) * phiLoop primes23 (y + 1) 1

private theorem fy_eq {y : ℕ} (hy : y < 630) : fy y = Nat.totient ((y + 1) ^ 2) := by
  unfold fy
  have hcov : ∀ p : ℕ, p.Prime → p * p ≤ y + 1 → p ∣ y + 1 → p ∈ primes23 :=
    fun p hpp hpsq _ => prime_lt26_mem p (by nlinarith) hpp
  have hphi := phiLoop_sound primes23 (y + 1) 1 (by omega) (by omega) primes23_prime hcov
  rw [one_mul] at hphi
  rw [hphi, totient_sq]

private def m0 : ℕ × ℕ := (1, 0)
private def m1 : ℕ × ℕ := addLayer fx 18 m0
private def m2 : ℕ × ℕ := addLayer fz 446 m1
private def m3 : ℕ × ℕ := addLayer fy 630 m2

private def S0 (s : ℕ) (_ : Unit) : Prop := s = 0
private def S1 := LayerRel S0 fx 0 18
private def S2 := LayerRel S1 fz 0 446
private def S3 := LayerRel S2 fy 0 630

private theorem m0_sound :
    (∀ s, m0.1.testBit s = true → ∃ t, S0 s t) ∧
    (∀ s, m0.2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S0 s t₁ ∧ S0 s t₂) := by
  refine ⟨fun s hs => ⟨(), ?_⟩, fun s hs => by simp [m0] at hs⟩
  change Nat.testBit 1 s = true at hs
  cases s with
  | zero => rfl
  | succ s => simp [Nat.testBit_succ] at hs

private theorem m3_sound :
    (∀ s, m3.1.testBit s = true → ∃ q, S3 s q) ∧
    (∀ s, m3.2.testBit s = true → ∃ q₁ q₂, q₁ ≠ q₂ ∧ S3 s q₁ ∧ S3 s q₂) := by
  have h1 := addLayer_sound (f := fx) (bound := 18) m0_sound.1 m0_sound.2
  have h2 := addLayer_sound (f := fz) (bound := 446) h1.1 h1.2
  exact addLayer_sound (f := fy) (bound := 630) h2.1 h2.2

private def toTriple : ℕ × ℕ × ℕ × Unit → ℕ × ℕ × ℕ
  | (y, z, x, ()) => (x, y + 1, z + 1)

private theorem toTriple_inj : Function.Injective toTriple := by
  rintro ⟨y1, z1, x1, ⟨⟩⟩ ⟨y2, z2, x2, ⟨⟩⟩ h
  simp only [toTriple, Prod.mk.injEq] at h
  obtain ⟨rfl, hy, hz⟩ := h
  have hy' : y1 = y2 := by omega
  have hz' : z1 = z2 := by omega
  subst hy'; subst hz'; rfl

private def Valid (n : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 ^ 4 + Nat.totient (t.2.1 ^ 2) + t.2.2 * (t.2.2 + 1) / 2 = n

private theorem S3_to_Valid {n : ℕ} {q : ℕ × ℕ × ℕ × Unit} (hq : S3 n q) :
    Valid n (toTriple q) := by
  rcases q with ⟨y, z, x, ⟨⟩⟩
  rcases hq with ⟨_, hy, hley, _, _, hlez, _, _, hlex, hs0⟩
  have hfy : fy y = Nat.totient ((y + 1) ^ 2) := fy_eq hy
  dsimp only [S0, fx, fz, toTriple, Valid] at *
  refine ⟨by omega, by omega, ?_⟩
  rw [← hfy]
  have : z + 1 + 1 = z + 2 := by omega
  rw [this]; omega

private theorem finite_reps (n : ℕ) : {t : ℕ × ℕ × ℕ | Valid n t}.Finite := by
  have hfin : (Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n).Finite :=
    (Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))
  refine hfin.subset ?_
  rintro ⟨x, y, z⟩ ⟨hy, hz, heq⟩
  dsimp only at hy hz heq
  simp only [Set.mem_prod, Set.mem_Iic]
  have hx : x ≤ x ^ 4 := Nat.le_self_pow (by omega) x
  have hy_le : y ≤ Nat.totient (y ^ 2) := by
    rw [totient_sq]
    exact Nat.le_mul_of_pos_right y (Nat.totient_pos.mpr hy)
  have hz_le : z ≤ z * (z + 1) / 2 :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      calc z * 2 ≤ z * (z + 1) := Nat.mul_le_mul_left z (by omega))
  omega

private def excList : List ℕ :=
  [2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285]

private def orBits : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => orBits xs (acc ||| (1 <<< x))

private theorem orBits_testBit :
    ∀ (xs : List ℕ) (acc n : ℕ),
      (orBits xs acc).testBit n = true → acc.testBit n = true ∨ n ∈ xs
  | [], acc, _, h => Or.inl h
  | x :: xs, acc, n, h => by
    simp only [orBits] at h
    rcases orBits_testBit xs _ n h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hx
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        have hzero : n - x = 0 := by
          cases hd : n - x with
          | zero => rfl
          | succ m =>
            rw [hd] at hx
            have := hx.2
            simp [Nat.testBit_succ] at this
        have : n = x := by omega
        exact Or.inr (this ▸ List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private def excMask : ℕ := orBits excList 0

private theorem excMask_mem {n : ℕ} (h : excMask.testBit n = true) :
    n ∈ ({2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285} : Finset ℕ) := by
  rcases orBits_testBit excList 0 n h with h0 | hm
  · simp at h0
  · simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm

set_option maxRecDepth 8192 in
private theorem masks_ok :
    (let p := m3
     (p.1 &&& rangeMask == rangeMask) &&
     ((p.2 ||| excMask) &&& rangeMask == rangeMask)) = true := by
  decide +kernel

end OMAProofA262982

theorem OMA.solution : OMA.R_oeis_a262982_R1.H1 := by
  intro n hn1 hnmax
  have hok := OMAProofA262982.masks_ok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hr := OMAProofA262982.testBit_rangeMask hn1 hnmax
  have hm1n : OMAProofA262982.m3.1.testBit n = true := by
    have := congrArg (fun k => k.testBit n) hok.1
    rw [hr, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1
  have hfin := OMAProofA262982.finite_reps n
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := OMAProofA262982.m3_sound.1 n hm1n
    exact (Set.ncard_pos hfin).mpr ⟨OMAProofA262982.toTriple q, OMAProofA262982.S3_to_Valid hq⟩
  · intro ha1
    have h2or : (OMAProofA262982.m3.2 ||| OMAProofA262982.excMask).testBit n = true := by
      have := congrArg (fun k => k.testBit n) hok.2
      rw [hr, Nat.testBit_and, Bool.and_eq_true] at this
      exact this.1
    rw [Nat.testBit_or, Bool.or_eq_true] at h2or
    rcases h2or with hm2n | hexc
    · exfalso
      obtain ⟨q₁, q₂, hne, hq₁, hq₂⟩ := OMAProofA262982.m3_sound.2 n hm2n
      have htne : OMAProofA262982.toTriple q₁ ≠ OMAProofA262982.toTriple q₂ :=
        fun h => hne (OMAProofA262982.toTriple_inj h)
      have hsub : ({OMAProofA262982.toTriple q₁, OMAProofA262982.toTriple q₂} : Set _) ⊆
          {t : ℕ × ℕ × ℕ | OMAProofA262982.Valid n t} := by
        rintro t (rfl | rfl)
        · exact OMAProofA262982.S3_to_Valid hq₁
        · exact OMAProofA262982.S3_to_Valid hq₂
      have hle : Set.ncard ({OMAProofA262982.toTriple q₁, OMAProofA262982.toTriple q₂} : Set _) ≤
          OMA.S_oeis_a262982.a n := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_pair htne, ha1] at hle
      omega
    · exact OMAProofA262982.excMask_mem hexc
