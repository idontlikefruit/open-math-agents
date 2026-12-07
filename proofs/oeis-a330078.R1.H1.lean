import OMAReductions.R_oeis_a330078_R1
import Mathlib

/-!
# Erdos-Nicolas inequality H(n) < d(n) for 5040 < n <= 20000 (oeis-a330078.R1.H1)

Proves `OMA.R_oeis_a330078_R1.H1`: for every `5040 < n ≤ 20000`, `H n < n.divisors.card`.
Certifies sorted divisor lists via bounded trial division up to `isqrt n` (`divsLoop`),
upper-bounds `10000 * H n` in `ℕ` by `pairSum (divs n)` (`∑ (1 + 9999 / (b - a))`),
and verifies `pairSum (divs n) < 10000 * (divs n).length` across `150` kernel blocks.

Source: https://oeis.org/A330078
-/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def divsLoop (n d rem : ℕ) (small large : List ℕ) : List ℕ :=
  match rem with
  | 0 => small.reverse ++ large
  | rem' + 1 =>
    match Nat.blt n (Nat.mul d d) with
    | true => small.reverse ++ large
    | false =>
      match Nat.beq (Nat.mod n d) 0 with
      | true =>
        let q := Nat.div n d
        match Nat.beq d q with
        | true => small.reverse ++ d :: large
        | false => divsLoop n (Nat.add d 1) rem' (d :: small) (q :: large)
      | false => divsLoop n (Nat.add d 1) rem' small large

private def DivInv (n d : ℕ) (small large : List ℕ) : Prop :=
  small.Pairwise (· > ·) ∧
  large.Pairwise (· < ·) ∧
  (∀ x, x ∈ small ↔ x ∣ n ∧ 1 ≤ x ∧ x < d) ∧
  (∀ x, x ∈ large ↔ x ∣ n ∧ n < d * x ∧ x ≤ n) ∧
  (∀ x ∈ large, d ≤ x)

private lemma divsLoop_finish {n d : ℕ} (hn_pos : 0 < n) (hsq : n < d * d)
    {small large : List ℕ} (hinv : DivInv n d small large) :
    (small.reverse ++ large).Pairwise (· < ·) ∧
      (∀ x, x ∈ small.reverse ++ large ↔ x ∈ n.divisors) := by
  rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_reverse.mpr ?_, hl_pw, ?_⟩
    · simpa [gt_iff_lt] using hs_pw
    · intro a ha b hb
      have ha' := (hs_mem a).mp (List.mem_reverse.mp ha)
      have hb' := hl_ge b hb
      omega
  · intro x
    rw [List.mem_append, List.mem_reverse, hs_mem, hl_mem, Nat.mem_divisors]
    constructor
    · rintro (⟨hdvd, _, _⟩ | ⟨hdvd, _, _⟩) <;> exact ⟨hdvd, hn_pos.ne'⟩
    · rintro ⟨hdvd, _⟩
      have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd hn_pos
      have hx_le : x ≤ n := Nat.le_of_dvd hn_pos hdvd
      by_cases hlt : x < d
      · left; exact ⟨hdvd, hx_pos, hlt⟩
      · right; refine ⟨hdvd, ?_, hx_le⟩
        have hle : d ≤ x := by omega
        calc n < d * d := hsq
          _ ≤ d * x := Nat.mul_le_mul_left d hle

private lemma divsLoop_spec :
    ∀ rem n d small large,
      0 < n → n ≤ 20000 → 1 ≤ d → 143 ≤ d + rem → DivInv n d small large →
      (divsLoop n d rem small large).Pairwise (· < ·) ∧
        (∀ x, x ∈ divsLoop n d rem small large ↔ x ∈ n.divisors)
  | 0, n, d, small, large, hn_pos, hn_le, _, hsum, hinv => by
    have hsq : n < d * d := by nlinarith
    simpa [divsLoop] using divsLoop_finish hn_pos hsq hinv
  | rem' + 1, n, d, small, large, hn_pos, hn_le, hd1, hsum, hinv => by
    dsimp [divsLoop]
    cases hgt : Nat.blt n (Nat.mul d d); swap
    · dsimp only
      have hsq : n < d * d := by simpa [nat_mul_eq] using Nat.blt_eq.mp hgt
      exact divsLoop_finish hn_pos hsq hinv
    dsimp only
    have hd_sq : d * d ≤ n := by
      by_contra hlt
      have ht : Nat.blt n (Nat.mul d d) = true := Nat.blt_eq.mpr (by simpa [nat_mul_eq] using (by omega : n < d * d))
      rw [ht] at hgt; contradiction
    cases hdiv : Nat.beq (Nat.mod n d) 0; swap
    · dsimp only
      have hmod0 : n % d = 0 := by simpa [nat_mod_eq] using Nat.eq_of_beq_eq_true hdiv
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      set q := Nat.div n d
      have hq_eq : d * q = n := by simpa [q, nat_div_eq] using Nat.mul_div_cancel' hdvd
      have hqdvd : q ∣ n := ⟨d, by rw [Nat.mul_comm, hq_eq]⟩
      have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqdvd hn_pos
      have hq_le : q ≤ n := Nat.le_of_dvd hn_pos hqdvd
      have hd_le_q : d ≤ q := by nlinarith
      rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
      cases heq : Nat.beq d q; swap
      · dsimp only
        have hdeq : d = q := Nat.eq_of_beq_eq_true heq
        have hn_sq : n = d * d := by rw [← hq_eq, ← hdeq]
        refine ⟨?_, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨List.pairwise_reverse.mpr (by simpa [gt_iff_lt] using hs_pw), ?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hl_pw⟩
            have hy' := (hl_mem y).mp hy
            nlinarith
          · intro a ha b hb
            have ha' := (hs_mem a).mp (List.mem_reverse.mp ha)
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb_l
            · omega
            · have := hl_ge b hb_l; omega
        · intro x
          rw [List.mem_append, List.mem_reverse, List.mem_cons, hs_mem, hl_mem, Nat.mem_divisors]
          constructor
          · rintro (⟨hx, _, _⟩ | rfl | ⟨hx, _, _⟩) <;> exact ⟨‹_›, hn_pos.ne'⟩
          · rintro ⟨hx, _⟩
            have hx_pos : 1 ≤ x := Nat.pos_of_dvd_of_pos hx hn_pos
            have hx_le : x ≤ n := Nat.le_of_dvd hn_pos hx
            rcases lt_trichotomy x d with hlt | rfl | hgt_d
            · left; exact ⟨hx, hx_pos, hlt⟩
            · right; left; rfl
            · right; right; exact ⟨hx, by nlinarith, hx_le⟩
      · dsimp only
        have hdlq : d < q := by
          have : d ≠ q := by
            intro h; rw [h] at heq
            have ht : Nat.beq q q = true := Nat.beq_refl q
            rw [ht] at heq; contradiction
          omega
        have hinv' : DivInv n (d + 1) (d :: small) (q :: large) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [List.pairwise_cons]
            exact ⟨fun y hy => ((hs_mem y).mp hy).2.2, hs_pw⟩
          · rw [List.pairwise_cons]
            refine ⟨fun y hy => ?_, hl_pw⟩
            have hy' := (hl_mem y).mp hy
            nlinarith
          · intro x
            rw [List.mem_cons, hs_mem]
            constructor
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hdvd, hd1, by omega⟩
              · exact ⟨h1, h2, by omega⟩
            · rintro ⟨h1, h2, h3⟩
              rcases Nat.eq_or_lt_of_le (show x ≤ d by omega) with rfl | hxlt
              · left; rfl
              · right; exact ⟨h1, h2, hxlt⟩
          · intro x
            rw [List.mem_cons, hl_mem]
            constructor
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨hqdvd, by nlinarith, hq_le⟩
              · exact ⟨h1, by nlinarith, h3⟩
            · rintro ⟨hx, hlt_dx, hx_le⟩
              by_cases hdx : n < d * x
              · right; exact ⟨hx, hdx, hx_le⟩
              · left
                rcases hx with ⟨t, rfl⟩
                have ht_ge : d ≤ t := by
                  by_contra hlt_t
                  apply hdx
                  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos ⟨t, rfl⟩ hn_pos
                  rw [Nat.mul_comm] at *
                  nlinarith
                have ht_le : t ≤ d := by
                  by_contra hgt_t
                  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos ⟨t, rfl⟩ hn_pos
                  nlinarith
                have hteq : t = d := by omega
                subst hteq
                nlinarith
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx_l
            · omega
            · have hxd : d ≤ x := hl_ge x hx_l
              have hx' := (hl_mem x).mp hx_l
              have hxne : x ≠ d := by intro h; subst h; nlinarith
              omega
        simpa [nat_add_eq] using divsLoop_spec rem' n (d + 1) (d :: small) (q :: large) hn_pos hn_le (by omega) (by omega) hinv'
    · dsimp only
      have hndvd : ¬ (d ∣ n) := by
        intro hd
        have ht : Nat.beq (Nat.mod n d) 0 = true := by simpa [nat_mod_eq] using Nat.mod_eq_zero_of_dvd hd
        rw [ht] at hdiv; contradiction
      rcases hinv with ⟨hs_pw, hl_pw, hs_mem, hl_mem, hl_ge⟩
      have hinv' : DivInv n (d + 1) small large := by
        refine ⟨hs_pw, hl_pw, ?_, ?_, ?_⟩
        · intro x
          rw [hs_mem]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
          · rintro ⟨h1, h2, h3⟩
            have hxne : x ≠ d := by intro h; subst h; exact hndvd h1
            exact ⟨h1, h2, by omega⟩
        · intro x
          rw [hl_mem]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by nlinarith, h3⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            by_contra hle_dx
            rcases h1 with ⟨t, ht⟩
            have hx_pos : 0 < x := by
              by_contra h0
              have hx0 : x = 0 := by omega
              subst hx0; simp at ht; omega
            have hteq : t = d := by nlinarith
            subst hteq
            exact hndvd ⟨x, by simpa [Nat.mul_comm] using ht⟩
        · intro x hx
          have hxd := hl_ge x hx
          have hxne : x ≠ d := by intro h; rw [h] at hx; exact hndvd ((hl_mem d).mp hx).1
          omega
      simpa [nat_add_eq] using divsLoop_spec rem' n (d + 1) small large hn_pos hn_le (by omega) (by omega) hinv'

private def divsOf (n : ℕ) : List ℕ := divsLoop n 1 142 [] []

private lemma divsOf_spec {n : ℕ} (hn_pos : 0 < n) (hn_le : n ≤ 20000) :
    (divsOf n).Pairwise (· < ·) ∧ (∀ x, x ∈ divsOf n ↔ x ∈ n.divisors) := by
  have hinv0 : DivInv n 1 [] [] := by
    refine ⟨List.Pairwise.nil, List.Pairwise.nil, ?_, ?_, ?_⟩
    · intro x; simp; omega
    · intro x; simp
    · intro x hx; simp at hx
  exact divsLoop_spec 142 n 1 [] [] hn_pos hn_le le_rfl (by omega) hinv0

private def pairsList : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsList xs

private lemma pairsList_mem (l : List ℕ) (hl : l.Pairwise (· < ·)) (a b : ℕ) :
    (a, b) ∈ pairsList l ↔ a ∈ l ∧ b ∈ l ∧ a < b := by
  induction l with
  | nil => simp [pairsList]
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl
    simp only [pairsList, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons]
    constructor
    · rintro (⟨y, hy, rfl, rfl⟩ | hrec)
      · exact ⟨Or.inl rfl, Or.inr hy, hpw.1 y hy⟩
      · rcases (ih hpw.2).mp hrec with ⟨ha, hb, hab⟩
        exact ⟨Or.inr ha, Or.inr hb, hab⟩
    · rintro ⟨ha, hb, hab⟩
      rcases ha with rfl | ha_xs <;> rcases hb with rfl | hb_xs
      · omega
      · left; exact ⟨b, hb_xs, rfl, rfl⟩
      · have := hpw.1 a ha_xs; omega
      · right; exact (ih hpw.2).mpr ⟨ha_xs, hb_xs, hab⟩

private lemma pairsList_nodup (l : List ℕ) (hl : l.Pairwise (· < ·)) :
    (pairsList l).Nodup := by
  induction l with
  | nil => simp [pairsList]
  | cons x xs ih =>
    have hpw := List.pairwise_cons.mp hl
    rw [pairsList, List.nodup_append]
    refine ⟨?_, ih hpw.2, ?_⟩
    · exact (List.nodup_map_iff (by intro u v huv; exact (Prod.mk.inj huv).2)).mpr hpw.2.nodup
    · intro p hp1 q hq heq
      subst heq
      rcases List.mem_map.mp hp1 with ⟨y, _, rfl⟩
      have hmem := ((pairsList_mem xs hpw.2 x y).mp hq).1
      have := hpw.1 x hmem
      omega

private def pairSumWith (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => Nat.add (Nat.add 1 (Nat.div 9999 (Nat.sub y x))) (pairSumWith x ys)

private lemma pairSumWith_eq (x : ℕ) (l : List ℕ) :
    pairSumWith x l = (l.map (fun y => 1 + 9999 / (y - x))).sum := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp [pairSumWith, nat_div_eq, ih]

private def pairSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add (pairSumWith x xs) (pairSum xs)

private lemma pairSum_eq (l : List ℕ) :
    pairSum l = ((pairsList l).map (fun p => 1 + 9999 / (p.2 - p.1))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [pairSum, pairsList, List.map_append, List.sum_append, pairSumWith_eq, ih, List.map_map, Function.comp_def]

private def checkOne (n : ℕ) : Bool :=
  let ds := divsOf n
  Nat.blt (pairSum ds) (Nat.mul 10000 ds.length)

private lemma checkOne_sound {n : ℕ} (hn_lo : 5040 < n) (hn_hi : n ≤ 20000) (h : checkOne n = true) :
    OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ) := by
  have hsp := divsOf_spec (by omega) hn_hi
  have hpw : (divsOf n).Pairwise (· < ·) := hsp.1
  have hnd_ds : (divsOf n).Nodup := hpw.nodup
  have hcard : n.divisors.card = (divsOf n).length := by
    have hfin : n.divisors = (divsOf n).toFinset := by
      ext x; rw [List.mem_toFinset, hsp.2]
    rw [hfin, List.toFinset_card_of_nodup hnd_ds]
  have hblt : pairSum (divsOf n) < 10000 * (divsOf n).length := by
    simpa [checkOne, nat_mul_eq] using Nat.blt_eq.mp h
  have hnd_pairs : (pairsList (divsOf n)).Nodup := pairsList_nodup (divsOf n) hpw
  have hfin_pairs : (n.divisors ×ˢ n.divisors).filter (fun p => p.1 < p.2) = (pairsList (divsOf n)).toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, pairsList_mem (divsOf n) hpw, hsp.2, and_assoc]
  have hnsum : pairSum (divsOf n) =
      ∑ p ∈ (pairsList (divsOf n)).toFinset, (1 + 9999 / (p.2 - p.1)) := by
    rw [pairSum_eq]
    exact (List.sum_toFinset (l := pairsList (divsOf n)) (f := fun p => 1 + 9999 / (p.2 - p.1)) hnd_pairs).symm
  have hsum_cast : (pairSum (divsOf n) : ℚ) =
      ∑ p ∈ (pairsList (divsOf n)).toFinset, ((1 + 9999 / (p.2 - p.1) : ℕ) : ℚ) := by
    rw [hnsum, Nat.cast_sum]
  have hbound : (10000 : ℚ) * OMA.S_oeis_a330078.H n ≤ (pairSum (divsOf n) : ℚ) := by
    dsimp [OMA.S_oeis_a330078.H]
    rw [hfin_pairs, Finset.mul_sum, hsum_cast]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [List.mem_toFinset, pairsList_mem (divsOf n) hpw] at hp
    have hg : 1 ≤ p.2 - p.1 := by omega
    have hdiv_le : 10000 ≤ (1 + 9999 / (p.2 - p.1)) * (p.2 - p.1) := by
      have hdm := Nat.div_add_mod 9999 (p.2 - p.1)
      have hmod_lt := Nat.mod_lt 9999 hg
      nlinarith
    have hdiff_pos : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) := by
      have hlt_q : (p.1 : ℚ) < (p.2 : ℚ) := Nat.cast_lt.mpr hp.2.2
      linarith
    rw [mul_one_div, div_le_iff₀ hdiff_pos]
    have hcast : ((p.2 - p.1 : ℕ) : ℚ) = (p.2 : ℚ) - (p.1 : ℚ) := Nat.cast_sub hp.2.2.le
    rw [← hcast]
    exact_mod_cast hdiv_le
  have hlt_q : (pairSum (divsOf n) : ℚ) < 10000 * ((n.divisors.card : ℕ) : ℚ) := by
    rw [hcard]
    exact_mod_cast hblt
  linarith

private def checkRange (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => checkOne lo && checkRange (lo + 1) len'

private lemma checkRange_sound :
    ∀ len lo, checkRange lo len = true → ∀ n, lo ≤ n → n < lo + len → 5040 < n → n ≤ 20000 →
      OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ)
  | 0, _, _, _, hn1, hn2, _, _ => by omega
  | len' + 1, lo, h, n, hn1, hn2, h5040, h20000 => by
    dsimp [checkRange] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hn1 with rfl | hlt
    · exact checkOne_sound h5040 h20000 h.1
    · exact checkRange_sound len' (lo + 1) h.2 n hlt (by omega) h5040 h20000

private lemma chk0 : checkRange 5041 100 = true := by decide +kernel
private lemma chk1 : checkRange 5141 100 = true := by decide +kernel
private lemma chk2 : checkRange 5241 100 = true := by decide +kernel
private lemma chk3 : checkRange 5341 100 = true := by decide +kernel
private lemma chk4 : checkRange 5441 100 = true := by decide +kernel
private lemma chk5 : checkRange 5541 100 = true := by decide +kernel
private lemma chk6 : checkRange 5641 100 = true := by decide +kernel
private lemma chk7 : checkRange 5741 100 = true := by decide +kernel
private lemma chk8 : checkRange 5841 100 = true := by decide +kernel
private lemma chk9 : checkRange 5941 100 = true := by decide +kernel
private lemma chk10 : checkRange 6041 100 = true := by decide +kernel
private lemma chk11 : checkRange 6141 100 = true := by decide +kernel
private lemma chk12 : checkRange 6241 100 = true := by decide +kernel
private lemma chk13 : checkRange 6341 100 = true := by decide +kernel
private lemma chk14 : checkRange 6441 100 = true := by decide +kernel
private lemma chk15 : checkRange 6541 100 = true := by decide +kernel
private lemma chk16 : checkRange 6641 100 = true := by decide +kernel
private lemma chk17 : checkRange 6741 100 = true := by decide +kernel
private lemma chk18 : checkRange 6841 100 = true := by decide +kernel
private lemma chk19 : checkRange 6941 100 = true := by decide +kernel
private lemma chk20 : checkRange 7041 100 = true := by decide +kernel
private lemma chk21 : checkRange 7141 100 = true := by decide +kernel
private lemma chk22 : checkRange 7241 100 = true := by decide +kernel
private lemma chk23 : checkRange 7341 100 = true := by decide +kernel
private lemma chk24 : checkRange 7441 100 = true := by decide +kernel
private lemma chk25 : checkRange 7541 100 = true := by decide +kernel
private lemma chk26 : checkRange 7641 100 = true := by decide +kernel
private lemma chk27 : checkRange 7741 100 = true := by decide +kernel
private lemma chk28 : checkRange 7841 100 = true := by decide +kernel
private lemma chk29 : checkRange 7941 100 = true := by decide +kernel
private lemma chk30 : checkRange 8041 100 = true := by decide +kernel
private lemma chk31 : checkRange 8141 100 = true := by decide +kernel
private lemma chk32 : checkRange 8241 100 = true := by decide +kernel
private lemma chk33 : checkRange 8341 100 = true := by decide +kernel
private lemma chk34 : checkRange 8441 100 = true := by decide +kernel
private lemma chk35 : checkRange 8541 100 = true := by decide +kernel
private lemma chk36 : checkRange 8641 100 = true := by decide +kernel
private lemma chk37 : checkRange 8741 100 = true := by decide +kernel
private lemma chk38 : checkRange 8841 100 = true := by decide +kernel
private lemma chk39 : checkRange 8941 100 = true := by decide +kernel
private lemma chk40 : checkRange 9041 100 = true := by decide +kernel
private lemma chk41 : checkRange 9141 100 = true := by decide +kernel
private lemma chk42 : checkRange 9241 100 = true := by decide +kernel
private lemma chk43 : checkRange 9341 100 = true := by decide +kernel
private lemma chk44 : checkRange 9441 100 = true := by decide +kernel
private lemma chk45 : checkRange 9541 100 = true := by decide +kernel
private lemma chk46 : checkRange 9641 100 = true := by decide +kernel
private lemma chk47 : checkRange 9741 100 = true := by decide +kernel
private lemma chk48 : checkRange 9841 100 = true := by decide +kernel
private lemma chk49 : checkRange 9941 100 = true := by decide +kernel
private lemma chk50 : checkRange 10041 100 = true := by decide +kernel
private lemma chk51 : checkRange 10141 100 = true := by decide +kernel
private lemma chk52 : checkRange 10241 100 = true := by decide +kernel
private lemma chk53 : checkRange 10341 100 = true := by decide +kernel
private lemma chk54 : checkRange 10441 100 = true := by decide +kernel
private lemma chk55 : checkRange 10541 100 = true := by decide +kernel
private lemma chk56 : checkRange 10641 100 = true := by decide +kernel
private lemma chk57 : checkRange 10741 100 = true := by decide +kernel
private lemma chk58 : checkRange 10841 100 = true := by decide +kernel
private lemma chk59 : checkRange 10941 100 = true := by decide +kernel
private lemma chk60 : checkRange 11041 100 = true := by decide +kernel
private lemma chk61 : checkRange 11141 100 = true := by decide +kernel
private lemma chk62 : checkRange 11241 100 = true := by decide +kernel
private lemma chk63 : checkRange 11341 100 = true := by decide +kernel
private lemma chk64 : checkRange 11441 100 = true := by decide +kernel
private lemma chk65 : checkRange 11541 100 = true := by decide +kernel
private lemma chk66 : checkRange 11641 100 = true := by decide +kernel
private lemma chk67 : checkRange 11741 100 = true := by decide +kernel
private lemma chk68 : checkRange 11841 100 = true := by decide +kernel
private lemma chk69 : checkRange 11941 100 = true := by decide +kernel
private lemma chk70 : checkRange 12041 100 = true := by decide +kernel
private lemma chk71 : checkRange 12141 100 = true := by decide +kernel
private lemma chk72 : checkRange 12241 100 = true := by decide +kernel
private lemma chk73 : checkRange 12341 100 = true := by decide +kernel
private lemma chk74 : checkRange 12441 100 = true := by decide +kernel
private lemma chk75 : checkRange 12541 100 = true := by decide +kernel
private lemma chk76 : checkRange 12641 100 = true := by decide +kernel
private lemma chk77 : checkRange 12741 100 = true := by decide +kernel
private lemma chk78 : checkRange 12841 100 = true := by decide +kernel
private lemma chk79 : checkRange 12941 100 = true := by decide +kernel
private lemma chk80 : checkRange 13041 100 = true := by decide +kernel
private lemma chk81 : checkRange 13141 100 = true := by decide +kernel
private lemma chk82 : checkRange 13241 100 = true := by decide +kernel
private lemma chk83 : checkRange 13341 100 = true := by decide +kernel
private lemma chk84 : checkRange 13441 100 = true := by decide +kernel
private lemma chk85 : checkRange 13541 100 = true := by decide +kernel
private lemma chk86 : checkRange 13641 100 = true := by decide +kernel
private lemma chk87 : checkRange 13741 100 = true := by decide +kernel
private lemma chk88 : checkRange 13841 100 = true := by decide +kernel
private lemma chk89 : checkRange 13941 100 = true := by decide +kernel
private lemma chk90 : checkRange 14041 100 = true := by decide +kernel
private lemma chk91 : checkRange 14141 100 = true := by decide +kernel
private lemma chk92 : checkRange 14241 100 = true := by decide +kernel
private lemma chk93 : checkRange 14341 100 = true := by decide +kernel
private lemma chk94 : checkRange 14441 100 = true := by decide +kernel
private lemma chk95 : checkRange 14541 100 = true := by decide +kernel
private lemma chk96 : checkRange 14641 100 = true := by decide +kernel
private lemma chk97 : checkRange 14741 100 = true := by decide +kernel
private lemma chk98 : checkRange 14841 100 = true := by decide +kernel
private lemma chk99 : checkRange 14941 100 = true := by decide +kernel
private lemma chk100 : checkRange 15041 100 = true := by decide +kernel
private lemma chk101 : checkRange 15141 100 = true := by decide +kernel
private lemma chk102 : checkRange 15241 100 = true := by decide +kernel
private lemma chk103 : checkRange 15341 100 = true := by decide +kernel
private lemma chk104 : checkRange 15441 100 = true := by decide +kernel
private lemma chk105 : checkRange 15541 100 = true := by decide +kernel
private lemma chk106 : checkRange 15641 100 = true := by decide +kernel
private lemma chk107 : checkRange 15741 100 = true := by decide +kernel
private lemma chk108 : checkRange 15841 100 = true := by decide +kernel
private lemma chk109 : checkRange 15941 100 = true := by decide +kernel
private lemma chk110 : checkRange 16041 100 = true := by decide +kernel
private lemma chk111 : checkRange 16141 100 = true := by decide +kernel
private lemma chk112 : checkRange 16241 100 = true := by decide +kernel
private lemma chk113 : checkRange 16341 100 = true := by decide +kernel
private lemma chk114 : checkRange 16441 100 = true := by decide +kernel
private lemma chk115 : checkRange 16541 100 = true := by decide +kernel
private lemma chk116 : checkRange 16641 100 = true := by decide +kernel
private lemma chk117 : checkRange 16741 100 = true := by decide +kernel
private lemma chk118 : checkRange 16841 100 = true := by decide +kernel
private lemma chk119 : checkRange 16941 100 = true := by decide +kernel
private lemma chk120 : checkRange 17041 100 = true := by decide +kernel
private lemma chk121 : checkRange 17141 100 = true := by decide +kernel
private lemma chk122 : checkRange 17241 100 = true := by decide +kernel
private lemma chk123 : checkRange 17341 100 = true := by decide +kernel
private lemma chk124 : checkRange 17441 100 = true := by decide +kernel
private lemma chk125 : checkRange 17541 100 = true := by decide +kernel
private lemma chk126 : checkRange 17641 100 = true := by decide +kernel
private lemma chk127 : checkRange 17741 100 = true := by decide +kernel
private lemma chk128 : checkRange 17841 100 = true := by decide +kernel
private lemma chk129 : checkRange 17941 100 = true := by decide +kernel
private lemma chk130 : checkRange 18041 100 = true := by decide +kernel
private lemma chk131 : checkRange 18141 100 = true := by decide +kernel
private lemma chk132 : checkRange 18241 100 = true := by decide +kernel
private lemma chk133 : checkRange 18341 100 = true := by decide +kernel
private lemma chk134 : checkRange 18441 100 = true := by decide +kernel
private lemma chk135 : checkRange 18541 100 = true := by decide +kernel
private lemma chk136 : checkRange 18641 100 = true := by decide +kernel
private lemma chk137 : checkRange 18741 100 = true := by decide +kernel
private lemma chk138 : checkRange 18841 100 = true := by decide +kernel
private lemma chk139 : checkRange 18941 100 = true := by decide +kernel
private lemma chk140 : checkRange 19041 100 = true := by decide +kernel
private lemma chk141 : checkRange 19141 100 = true := by decide +kernel
private lemma chk142 : checkRange 19241 100 = true := by decide +kernel
private lemma chk143 : checkRange 19341 100 = true := by decide +kernel
private lemma chk144 : checkRange 19441 100 = true := by decide +kernel
private lemma chk145 : checkRange 19541 100 = true := by decide +kernel
private lemma chk146 : checkRange 19641 100 = true := by decide +kernel
private lemma chk147 : checkRange 19741 100 = true := by decide +kernel
private lemma chk148 : checkRange 19841 100 = true := by decide +kernel
private lemma chk149 : checkRange 19941 60 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a330078_R1.H1 := by
  intro n hn1 hn2
  by_cases h_12541 : n < 12541
  · by_cases h_8741 : n < 8741
    · by_cases h_6841 : n < 6841
      · by_cases h_5941 : n < 5941
        · by_cases h_5441 : n < 5441
          · by_cases h_5241 : n < 5241
            · by_cases h_5141 : n < 5141
              · exact checkRange_sound 100 5041 chk0 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 5141 chk1 n (by omega) (by omega) hn1 hn2
            · by_cases h_5341 : n < 5341
              · exact checkRange_sound 100 5241 chk2 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 5341 chk3 n (by omega) (by omega) hn1 hn2
          · by_cases h_5641 : n < 5641
            · by_cases h_5541 : n < 5541
              · exact checkRange_sound 100 5441 chk4 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 5541 chk5 n (by omega) (by omega) hn1 hn2
            · by_cases h_5741 : n < 5741
              · exact checkRange_sound 100 5641 chk6 n (by omega) (by omega) hn1 hn2
              · by_cases h_5841 : n < 5841
                · exact checkRange_sound 100 5741 chk7 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 5841 chk8 n (by omega) (by omega) hn1 hn2
        · by_cases h_6341 : n < 6341
          · by_cases h_6141 : n < 6141
            · by_cases h_6041 : n < 6041
              · exact checkRange_sound 100 5941 chk9 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 6041 chk10 n (by omega) (by omega) hn1 hn2
            · by_cases h_6241 : n < 6241
              · exact checkRange_sound 100 6141 chk11 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 6241 chk12 n (by omega) (by omega) hn1 hn2
          · by_cases h_6541 : n < 6541
            · by_cases h_6441 : n < 6441
              · exact checkRange_sound 100 6341 chk13 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 6441 chk14 n (by omega) (by omega) hn1 hn2
            · by_cases h_6641 : n < 6641
              · exact checkRange_sound 100 6541 chk15 n (by omega) (by omega) hn1 hn2
              · by_cases h_6741 : n < 6741
                · exact checkRange_sound 100 6641 chk16 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 6741 chk17 n (by omega) (by omega) hn1 hn2
      · by_cases h_7741 : n < 7741
        · by_cases h_7241 : n < 7241
          · by_cases h_7041 : n < 7041
            · by_cases h_6941 : n < 6941
              · exact checkRange_sound 100 6841 chk18 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 6941 chk19 n (by omega) (by omega) hn1 hn2
            · by_cases h_7141 : n < 7141
              · exact checkRange_sound 100 7041 chk20 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 7141 chk21 n (by omega) (by omega) hn1 hn2
          · by_cases h_7441 : n < 7441
            · by_cases h_7341 : n < 7341
              · exact checkRange_sound 100 7241 chk22 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 7341 chk23 n (by omega) (by omega) hn1 hn2
            · by_cases h_7541 : n < 7541
              · exact checkRange_sound 100 7441 chk24 n (by omega) (by omega) hn1 hn2
              · by_cases h_7641 : n < 7641
                · exact checkRange_sound 100 7541 chk25 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 7641 chk26 n (by omega) (by omega) hn1 hn2
        · by_cases h_8241 : n < 8241
          · by_cases h_7941 : n < 7941
            · by_cases h_7841 : n < 7841
              · exact checkRange_sound 100 7741 chk27 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 7841 chk28 n (by omega) (by omega) hn1 hn2
            · by_cases h_8041 : n < 8041
              · exact checkRange_sound 100 7941 chk29 n (by omega) (by omega) hn1 hn2
              · by_cases h_8141 : n < 8141
                · exact checkRange_sound 100 8041 chk30 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 8141 chk31 n (by omega) (by omega) hn1 hn2
          · by_cases h_8441 : n < 8441
            · by_cases h_8341 : n < 8341
              · exact checkRange_sound 100 8241 chk32 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 8341 chk33 n (by omega) (by omega) hn1 hn2
            · by_cases h_8541 : n < 8541
              · exact checkRange_sound 100 8441 chk34 n (by omega) (by omega) hn1 hn2
              · by_cases h_8641 : n < 8641
                · exact checkRange_sound 100 8541 chk35 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 8641 chk36 n (by omega) (by omega) hn1 hn2
    · by_cases h_10641 : n < 10641
      · by_cases h_9641 : n < 9641
        · by_cases h_9141 : n < 9141
          · by_cases h_8941 : n < 8941
            · by_cases h_8841 : n < 8841
              · exact checkRange_sound 100 8741 chk37 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 8841 chk38 n (by omega) (by omega) hn1 hn2
            · by_cases h_9041 : n < 9041
              · exact checkRange_sound 100 8941 chk39 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 9041 chk40 n (by omega) (by omega) hn1 hn2
          · by_cases h_9341 : n < 9341
            · by_cases h_9241 : n < 9241
              · exact checkRange_sound 100 9141 chk41 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 9241 chk42 n (by omega) (by omega) hn1 hn2
            · by_cases h_9441 : n < 9441
              · exact checkRange_sound 100 9341 chk43 n (by omega) (by omega) hn1 hn2
              · by_cases h_9541 : n < 9541
                · exact checkRange_sound 100 9441 chk44 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 9541 chk45 n (by omega) (by omega) hn1 hn2
        · by_cases h_10141 : n < 10141
          · by_cases h_9841 : n < 9841
            · by_cases h_9741 : n < 9741
              · exact checkRange_sound 100 9641 chk46 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 9741 chk47 n (by omega) (by omega) hn1 hn2
            · by_cases h_9941 : n < 9941
              · exact checkRange_sound 100 9841 chk48 n (by omega) (by omega) hn1 hn2
              · by_cases h_10041 : n < 10041
                · exact checkRange_sound 100 9941 chk49 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 10041 chk50 n (by omega) (by omega) hn1 hn2
          · by_cases h_10341 : n < 10341
            · by_cases h_10241 : n < 10241
              · exact checkRange_sound 100 10141 chk51 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 10241 chk52 n (by omega) (by omega) hn1 hn2
            · by_cases h_10441 : n < 10441
              · exact checkRange_sound 100 10341 chk53 n (by omega) (by omega) hn1 hn2
              · by_cases h_10541 : n < 10541
                · exact checkRange_sound 100 10441 chk54 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 10541 chk55 n (by omega) (by omega) hn1 hn2
      · by_cases h_11541 : n < 11541
        · by_cases h_11041 : n < 11041
          · by_cases h_10841 : n < 10841
            · by_cases h_10741 : n < 10741
              · exact checkRange_sound 100 10641 chk56 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 10741 chk57 n (by omega) (by omega) hn1 hn2
            · by_cases h_10941 : n < 10941
              · exact checkRange_sound 100 10841 chk58 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 10941 chk59 n (by omega) (by omega) hn1 hn2
          · by_cases h_11241 : n < 11241
            · by_cases h_11141 : n < 11141
              · exact checkRange_sound 100 11041 chk60 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 11141 chk61 n (by omega) (by omega) hn1 hn2
            · by_cases h_11341 : n < 11341
              · exact checkRange_sound 100 11241 chk62 n (by omega) (by omega) hn1 hn2
              · by_cases h_11441 : n < 11441
                · exact checkRange_sound 100 11341 chk63 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 11441 chk64 n (by omega) (by omega) hn1 hn2
        · by_cases h_12041 : n < 12041
          · by_cases h_11741 : n < 11741
            · by_cases h_11641 : n < 11641
              · exact checkRange_sound 100 11541 chk65 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 11641 chk66 n (by omega) (by omega) hn1 hn2
            · by_cases h_11841 : n < 11841
              · exact checkRange_sound 100 11741 chk67 n (by omega) (by omega) hn1 hn2
              · by_cases h_11941 : n < 11941
                · exact checkRange_sound 100 11841 chk68 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 11941 chk69 n (by omega) (by omega) hn1 hn2
          · by_cases h_12241 : n < 12241
            · by_cases h_12141 : n < 12141
              · exact checkRange_sound 100 12041 chk70 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 12141 chk71 n (by omega) (by omega) hn1 hn2
            · by_cases h_12341 : n < 12341
              · exact checkRange_sound 100 12241 chk72 n (by omega) (by omega) hn1 hn2
              · by_cases h_12441 : n < 12441
                · exact checkRange_sound 100 12341 chk73 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 12441 chk74 n (by omega) (by omega) hn1 hn2
  · by_cases h_16241 : n < 16241
    · by_cases h_14341 : n < 14341
      · by_cases h_13441 : n < 13441
        · by_cases h_12941 : n < 12941
          · by_cases h_12741 : n < 12741
            · by_cases h_12641 : n < 12641
              · exact checkRange_sound 100 12541 chk75 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 12641 chk76 n (by omega) (by omega) hn1 hn2
            · by_cases h_12841 : n < 12841
              · exact checkRange_sound 100 12741 chk77 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 12841 chk78 n (by omega) (by omega) hn1 hn2
          · by_cases h_13141 : n < 13141
            · by_cases h_13041 : n < 13041
              · exact checkRange_sound 100 12941 chk79 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 13041 chk80 n (by omega) (by omega) hn1 hn2
            · by_cases h_13241 : n < 13241
              · exact checkRange_sound 100 13141 chk81 n (by omega) (by omega) hn1 hn2
              · by_cases h_13341 : n < 13341
                · exact checkRange_sound 100 13241 chk82 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 13341 chk83 n (by omega) (by omega) hn1 hn2
        · by_cases h_13841 : n < 13841
          · by_cases h_13641 : n < 13641
            · by_cases h_13541 : n < 13541
              · exact checkRange_sound 100 13441 chk84 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 13541 chk85 n (by omega) (by omega) hn1 hn2
            · by_cases h_13741 : n < 13741
              · exact checkRange_sound 100 13641 chk86 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 13741 chk87 n (by omega) (by omega) hn1 hn2
          · by_cases h_14041 : n < 14041
            · by_cases h_13941 : n < 13941
              · exact checkRange_sound 100 13841 chk88 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 13941 chk89 n (by omega) (by omega) hn1 hn2
            · by_cases h_14141 : n < 14141
              · exact checkRange_sound 100 14041 chk90 n (by omega) (by omega) hn1 hn2
              · by_cases h_14241 : n < 14241
                · exact checkRange_sound 100 14141 chk91 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 14241 chk92 n (by omega) (by omega) hn1 hn2
      · by_cases h_15241 : n < 15241
        · by_cases h_14741 : n < 14741
          · by_cases h_14541 : n < 14541
            · by_cases h_14441 : n < 14441
              · exact checkRange_sound 100 14341 chk93 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 14441 chk94 n (by omega) (by omega) hn1 hn2
            · by_cases h_14641 : n < 14641
              · exact checkRange_sound 100 14541 chk95 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 14641 chk96 n (by omega) (by omega) hn1 hn2
          · by_cases h_14941 : n < 14941
            · by_cases h_14841 : n < 14841
              · exact checkRange_sound 100 14741 chk97 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 14841 chk98 n (by omega) (by omega) hn1 hn2
            · by_cases h_15041 : n < 15041
              · exact checkRange_sound 100 14941 chk99 n (by omega) (by omega) hn1 hn2
              · by_cases h_15141 : n < 15141
                · exact checkRange_sound 100 15041 chk100 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 15141 chk101 n (by omega) (by omega) hn1 hn2
        · by_cases h_15741 : n < 15741
          · by_cases h_15441 : n < 15441
            · by_cases h_15341 : n < 15341
              · exact checkRange_sound 100 15241 chk102 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 15341 chk103 n (by omega) (by omega) hn1 hn2
            · by_cases h_15541 : n < 15541
              · exact checkRange_sound 100 15441 chk104 n (by omega) (by omega) hn1 hn2
              · by_cases h_15641 : n < 15641
                · exact checkRange_sound 100 15541 chk105 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 15641 chk106 n (by omega) (by omega) hn1 hn2
          · by_cases h_15941 : n < 15941
            · by_cases h_15841 : n < 15841
              · exact checkRange_sound 100 15741 chk107 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 15841 chk108 n (by omega) (by omega) hn1 hn2
            · by_cases h_16041 : n < 16041
              · exact checkRange_sound 100 15941 chk109 n (by omega) (by omega) hn1 hn2
              · by_cases h_16141 : n < 16141
                · exact checkRange_sound 100 16041 chk110 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 16141 chk111 n (by omega) (by omega) hn1 hn2
    · by_cases h_18141 : n < 18141
      · by_cases h_17141 : n < 17141
        · by_cases h_16641 : n < 16641
          · by_cases h_16441 : n < 16441
            · by_cases h_16341 : n < 16341
              · exact checkRange_sound 100 16241 chk112 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 16341 chk113 n (by omega) (by omega) hn1 hn2
            · by_cases h_16541 : n < 16541
              · exact checkRange_sound 100 16441 chk114 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 16541 chk115 n (by omega) (by omega) hn1 hn2
          · by_cases h_16841 : n < 16841
            · by_cases h_16741 : n < 16741
              · exact checkRange_sound 100 16641 chk116 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 16741 chk117 n (by omega) (by omega) hn1 hn2
            · by_cases h_16941 : n < 16941
              · exact checkRange_sound 100 16841 chk118 n (by omega) (by omega) hn1 hn2
              · by_cases h_17041 : n < 17041
                · exact checkRange_sound 100 16941 chk119 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 17041 chk120 n (by omega) (by omega) hn1 hn2
        · by_cases h_17641 : n < 17641
          · by_cases h_17341 : n < 17341
            · by_cases h_17241 : n < 17241
              · exact checkRange_sound 100 17141 chk121 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 17241 chk122 n (by omega) (by omega) hn1 hn2
            · by_cases h_17441 : n < 17441
              · exact checkRange_sound 100 17341 chk123 n (by omega) (by omega) hn1 hn2
              · by_cases h_17541 : n < 17541
                · exact checkRange_sound 100 17441 chk124 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 17541 chk125 n (by omega) (by omega) hn1 hn2
          · by_cases h_17841 : n < 17841
            · by_cases h_17741 : n < 17741
              · exact checkRange_sound 100 17641 chk126 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 17741 chk127 n (by omega) (by omega) hn1 hn2
            · by_cases h_17941 : n < 17941
              · exact checkRange_sound 100 17841 chk128 n (by omega) (by omega) hn1 hn2
              · by_cases h_18041 : n < 18041
                · exact checkRange_sound 100 17941 chk129 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 18041 chk130 n (by omega) (by omega) hn1 hn2
      · by_cases h_19041 : n < 19041
        · by_cases h_18541 : n < 18541
          · by_cases h_18341 : n < 18341
            · by_cases h_18241 : n < 18241
              · exact checkRange_sound 100 18141 chk131 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 18241 chk132 n (by omega) (by omega) hn1 hn2
            · by_cases h_18441 : n < 18441
              · exact checkRange_sound 100 18341 chk133 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 18441 chk134 n (by omega) (by omega) hn1 hn2
          · by_cases h_18741 : n < 18741
            · by_cases h_18641 : n < 18641
              · exact checkRange_sound 100 18541 chk135 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 18641 chk136 n (by omega) (by omega) hn1 hn2
            · by_cases h_18841 : n < 18841
              · exact checkRange_sound 100 18741 chk137 n (by omega) (by omega) hn1 hn2
              · by_cases h_18941 : n < 18941
                · exact checkRange_sound 100 18841 chk138 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 18941 chk139 n (by omega) (by omega) hn1 hn2
        · by_cases h_19541 : n < 19541
          · by_cases h_19241 : n < 19241
            · by_cases h_19141 : n < 19141
              · exact checkRange_sound 100 19041 chk140 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 19141 chk141 n (by omega) (by omega) hn1 hn2
            · by_cases h_19341 : n < 19341
              · exact checkRange_sound 100 19241 chk142 n (by omega) (by omega) hn1 hn2
              · by_cases h_19441 : n < 19441
                · exact checkRange_sound 100 19341 chk143 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 100 19441 chk144 n (by omega) (by omega) hn1 hn2
          · by_cases h_19741 : n < 19741
            · by_cases h_19641 : n < 19641
              · exact checkRange_sound 100 19541 chk145 n (by omega) (by omega) hn1 hn2
              · exact checkRange_sound 100 19641 chk146 n (by omega) (by omega) hn1 hn2
            · by_cases h_19841 : n < 19841
              · exact checkRange_sound 100 19741 chk147 n (by omega) (by omega) hn1 hn2
              · by_cases h_19941 : n < 19941
                · exact checkRange_sound 100 19841 chk148 n (by omega) (by omega) hn1 hn2
                · exact checkRange_sound 60 19941 chk149 n (by omega) (by omega) hn1 hn2
