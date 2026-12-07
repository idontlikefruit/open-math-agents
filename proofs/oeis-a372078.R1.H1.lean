import OMAReductions.R_oeis_a372078_R1
import Mathlib

/-!
Proof of `oeis-a372078.R1.H1`: predecessor condition characterization for primes `p ≤ 157`.

We certify the first 333 terms of A373390 (`L 330`) via bitmask + LCM invariants across
11 kernel-`rfl` chunks of 30 steps each (zero `native_decide`), then verify first-occurrence
divisibility and predecessor conditions on bounded 30-element chunks for all `p ≤ 157`.
-/

namespace OMA.P_oeis_a372078_R1_H1

open OMA.S_oeis_a372078

private def checkOne (mask P prev m : ℕ) : Bool :=
  mask.testBit m || !(Nat.beq (Nat.gcd m prev) 1) || Nat.beq (Nat.gcd m P) 1

private def checkSeg (mask P prev lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne mask P prev (lo + len) && checkSeg mask P prev lo len

private lemma checkSeg_spec (mask P prev lo len : ℕ)
    (h : checkSeg mask P prev lo len = true) : ∀ m : ℕ, lo ≤ m → m < lo + len →
    mask.testBit m = true ∨ Nat.gcd m prev ≠ 1 ∨ Nat.gcd m P = 1 := by
  induction len with
  | zero => intro m h1 h2; omega
  | succ len ih =>
    simp only [checkSeg, Bool.and_eq_true] at h
    intro m h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
    · exact ih h.2 m h1 hlt
    · have hc := h.1
      change m = lo + len at heq
      subst heq
      simp only [checkOne, Bool.or_eq_true, Nat.beq_eq] at hc
      rcases hc with (hbit | hne) | h1g
      · exact Or.inl hbit
      · right; left; exact fun he => by simp [he] at hne
      · exact Or.inr (Or.inr h1g)

private def checkBelowLoop (mask P prev v lo : ℕ) : ℕ → Bool
  | 0 => Nat.ble v lo
  | fuel + 1 =>
    if Nat.ble v lo then true
    else checkSeg mask P prev lo (min 40 (v - lo)) && checkBelowLoop mask P prev v (lo + 40) fuel

private lemma checkBelowLoop_spec (mask P prev v lo fuel : ℕ)
    (h : checkBelowLoop mask P prev v lo fuel = true) : ∀ m : ℕ, lo ≤ m → m < v →
    mask.testBit m = true ∨ Nat.gcd m prev ≠ 1 ∨ Nat.gcd m P = 1 := by
  induction fuel generalizing lo with
  | zero =>
    simp only [checkBelowLoop, Nat.ble_eq] at h
    intro m hm1 hm2; omega
  | succ fuel ih =>
    simp only [checkBelowLoop] at h
    split_ifs at h with hle
    · have hv := Nat.ble_eq.mp hle
      intro m hm1 hm2; omega
    · simp only [Bool.and_eq_true] at h
      intro m hm1 hm2
      by_cases h40 : m < lo + min 40 (v - lo)
      · exact checkSeg_spec mask P prev lo (min 40 (v - lo)) h.1 m hm1 h40
      · exact ih (lo + 40) h.2 m (by omega) hm2

private def checkBelow (mask P prev v : ℕ) : Bool :=
  checkBelowLoop mask P prev v 1 12

private def checkStep (prev mask P v : ℕ) : Bool :=
  Nat.ble 1 v && !(mask.testBit v) && Nat.beq (Nat.gcd v prev) 1 &&
    Nat.ble 2 (Nat.gcd v P) && checkBelow mask P prev v

private def runChunk : ℕ × ℕ × ℕ → List ℕ → Option (ℕ × ℕ × ℕ)
  | st, [] => some st
  | (prev, mask, P), v :: rest =>
    if checkStep prev mask P v then runChunk (v, mask ||| (1 <<< v), Nat.lcm P prev) rest else none

private def Inv (xs : List ℕ) (prev mask P : ℕ) : Prop :=
  ∃ rest, xs = prev :: rest ∧
    (∀ m : ℕ, mask.testBit m = true ↔ m ∈ xs) ∧
    (∀ x ∈ rest, x ∣ P) ∧
    (∀ p : ℕ, p.Prime → p ∣ P → ∃ x ∈ rest, p ∣ x)

private lemma dvd_lcm_prime {p a b : ℕ} (hp : p.Prime) (hd : p ∣ Nat.lcm a b) : p ∣ a ∨ p ∣ b := by
  have hm : Nat.lcm a b ∣ a * b := ⟨Nat.gcd a b, (Nat.lcm_mul_gcd a b).symm⟩
  exact hp.dvd_mul.mp (hd.trans hm)

private lemma inv_step {xs : List ℕ} {prev mask P v : ℕ} (hinv : Inv xs prev mask P) :
    Inv (v :: xs) v (mask ||| (1 <<< v)) (Nat.lcm P prev) := by
  rcases hinv with ⟨rest, rfl, hbit, hdvd, hprime⟩
  refine ⟨prev :: rest, rfl, ?_, ?_, ?_⟩
  · intro m
    rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro (hm | hsh)
      · right; exact (hbit m).mp hm
      · left
        simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at hsh
        omega
    · rintro (rfl | hmem)
      · right; simp
      · left; exact (hbit m).mpr hmem
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact Nat.dvd_lcm_right P x
    · exact (hdvd x hxr).trans (Nat.dvd_lcm_left P prev)
  · intro p hp hpl
    rcases dvd_lcm_prime hp hpl with hP | hprev
    · obtain ⟨x, hx, hpx⟩ := hprime p hp hP
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩
    · exact ⟨prev, List.mem_cons_self, hprev⟩

private lemma next_eq_of_checkStep {xs : List ℕ} {prev mask P v : ℕ}
    (hinv : Inv xs prev mask P) (hc : checkStep prev mask P v = true) : next xs = v := by
  rcases hinv with ⟨rest, hxs, hbit, hdvd, hprime⟩
  subst xs
  simp only [checkStep, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
  rcases hc with ⟨⟨⟨⟨hv1, hnotbit⟩, hcop⟩, hgcd⟩, hbelow⟩
  have hvnot : v ∉ prev :: rest := by
    intro hmem
    have ht := (hbit v).mpr hmem
    simp [ht] at hnotbit
  have hvex : ∃ x ∈ rest, ¬ Nat.Coprime v x := by
    let q := (Nat.gcd v P).minFac
    have hne1 : Nat.gcd v P ≠ 1 := by omega
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq_dvd : q ∣ Nat.gcd v P := Nat.minFac_dvd _
    have hqv : q ∣ v := hq_dvd.trans (Nat.gcd_dvd_left v P)
    have hqP : q ∣ P := hq_dvd.trans (Nat.gcd_dvd_right v P)
    obtain ⟨x, hx, hqx⟩ := hprime q hq hqP
    refine ⟨x, hx, fun hcx => hq.not_dvd_one ?_⟩
    rw [← hcx]; exact Nat.dvd_gcd hqv hqx
  have hvmem : v ∈ {m : ℕ | 0 < m ∧ m ∉ prev :: rest ∧ Nat.Coprime m prev ∧ ∃ x ∈ rest, ¬ Nat.Coprime m x} := by
    exact ⟨by omega, hvnot, hcop, hvex⟩
  change sInf {m : ℕ | 0 < m ∧ m ∉ prev :: rest ∧ Nat.Coprime m prev ∧ ∃ x ∈ rest, ¬ Nat.Coprime m x} = v
  refine le_antisymm (Nat.sInf_le hvmem) (le_csInf ⟨v, hvmem⟩ ?_)
  intro m hm
  by_contra! hlt
  have hbl := checkBelowLoop_spec mask P prev v 1 12 hbelow m hm.1 hlt
  rcases hbl with hbm | hne | hg1
  · exact hm.2.1 ((hbit m).mp hbm)
  · exact hne hm.2.2.1
  · obtain ⟨x, hx, hnc⟩ := hm.2.2.2
    exact hnc (Nat.Coprime.coprime_dvd_right (hdvd x hx) hg1)

private lemma runChunk_sound (vs : List ℕ) (k prev mask P prev' mask' P' : ℕ)
    (hinv : Inv (L k) prev mask P)
    (h : runChunk (prev, mask, P) vs = some (prev', mask', P')) :
    Inv (L (k + vs.length)) prev' mask' P' ∧ (L (k + vs.length)).reverse = (L k).reverse ++ vs := by
  induction vs generalizing k prev mask P with
  | nil =>
    simp only [runChunk] at h
    cases h
    rw [List.length_nil, Nat.add_zero]
    exact ⟨hinv, by simp⟩
  | cons v rest ih =>
    simp only [runChunk] at h
    split_ifs at h with hstep
    have hnext : next (L k) = v := next_eq_of_checkStep hinv hstep
    have hLk1 : L (k + 1) = v :: L k := by simp [L, hnext]
    have hinv1 : Inv (L (k + 1)) v (mask ||| 1 <<< v) (Nat.lcm P prev) := by
      rw [hLk1]; exact inv_step hinv
    obtain ⟨hinv2, heq2⟩ := ih (k + 1) v (mask ||| 1 <<< v) (Nat.lcm P prev) hinv1 h
    have hlen : k + (v :: rest).length = (k + 1) + rest.length := by simp; omega
    rw [hlen]
    refine ⟨hinv2, ?_⟩
    rw [heq2, hLk1, List.reverse_cons, List.append_assoc]
    rfl

private lemma runChunk_sound' (vs : List ℕ) (k k' prev mask P prev' mask' P' : ℕ)
    (hk : k' = k + vs.length)
    (hinv : Inv (L k) prev mask P)
    (h : runChunk (prev, mask, P) vs = some (prev', mask', P')) :
    Inv (L k') prev' mask' P' ∧ (L k').reverse = (L k).reverse ++ vs := by
  subst hk; exact runChunk_sound vs k prev mask P prev' mask' P' hinv h

private lemma inv_init : Inv (L 0) 3 14 2 := by
  refine ⟨[2, 1], rfl, ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m < 4
    · interval_cases m <;> decide
    · constructor
      · intro ht
        have : (14 : ℕ).testBit m = false := by
          rw [Nat.testBit_eq_false_of_lt]; exact lt_of_lt_of_le (by decide : 14 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
        simp [this] at ht
      · intro hmem; simp [L] at hmem; omega
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · intro p _ hpd; exact ⟨2, List.mem_cons_self, hpd⟩

private def ch0 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 7, 10, 21, 16, 25, 12, 35, 18, 49, 20, 27, 22, 39, 11, 13, 24, 55, 26, 33, 28, 45, 32, 51]
private lemma ch0_ok : runChunk (3, 14, 2) ch0 = some (51, 38879328686440446, 151351200) := rfl
private def ch1 : List ℕ := [38, 17, 19, 30, 77, 34, 57, 40, 63, 44, 65, 36, 85, 42, 95, 46, 75, 23, 48, 91, 50, 69, 52, 81, 56, 87, 62, 29, 31, 54]
private lemma ch1_ok : runChunk (51, 38879328686440446, 151351200) ch1 = some (54, 42285996854443241926941474814, 3032474610765600) := rfl
private def ch2 : List ℕ := [115, 58, 93, 64, 99, 68, 105, 74, 117, 37, 60, 119, 66, 125, 72, 121, 70, 111, 76, 123, 80, 41, 78, 133, 82, 129, 88, 43, 84, 143]
private lemma ch2_ok : runChunk (54, 42285996854443241926941474814, 3032474610765600) ch2 = some (143, 11161998902259718277410740020800272971333630, 21759248646833593896000) := rfl
private def ch3 : List ℕ := [86, 135, 92, 141, 98, 47, 90, 161, 94, 145, 96, 155, 102, 169, 100, 147, 104, 153, 106, 165, 53, 108, 175, 114, 185, 112, 159, 110, 171, 116]
private lemma ch3_ok : runChunk (143, 11161998902259718277410740020800272971333630, 21759248646833593896000) ch3 = some (116, 49091539716685465830441595073060512973654497846601187326, 704629748930412271134168000) := rfl
private def ch4 : List ℕ := [177, 122, 59, 61, 118, 183, 124, 187, 120, 203, 128, 189, 130, 201, 136, 67, 126, 205, 132, 215, 134, 195, 142, 207, 71, 138, 209, 140, 213, 146]
private lemma ch4_ok : runChunk (116, 49091539716685465830441595073060512973654497846601187326, 704629748930412271134168000) ch4 = some (146, 66916165298186968288050814851947537834380139460575396469263040510, 24127146905334868508906137192848000) := rfl
private def ch5 : List ℕ := [217, 73, 144, 221, 148, 219, 152, 225, 154, 235, 156, 245, 158, 231, 79, 150, 247, 160, 237, 164, 243, 166, 253, 83, 162, 259, 170, 249, 172, 255]
private lemma ch5_ok : runChunk (146, 66916165298186968288050814851947537834380139460575396469263040510, 24127146905334868508906137192848000) ch5 = some (255, 999908505255038457639928655114588543079583294693654767820224851261586612944894, 34646172794563480486024561604597449584000) := rfl
private def ch6 : List ℕ := [176, 261, 178, 265, 89, 168, 275, 174, 287, 180, 289, 182, 267, 184, 273, 188, 279, 190, 291, 196, 97, 186, 295, 192, 299, 194, 285, 202, 297, 101]
private lemma ch6_ok : runChunk (255, 999908505255038457639928655114588543079583294693654767820224851261586612944894, 34646172794563480486024561604597449584000) ch6 = some (101, 1342089966377443196427024328929746122140004344668961095956606298760752630079777250444574718, 513555403515796026920554519250884956138139824000) := rfl
private def ch7 : List ℕ := [198, 301, 200, 303, 206, 305, 103, 204, 319, 208, 309, 212, 315, 214, 323, 107, 210, 341, 216, 325, 218, 321, 109, 220, 327, 224, 333, 226, 329, 113]
private lemma ch7_ok : runChunk (101, 1342089966377443196427024328929746122140004344668961095956606298760752630079777250444574718, 513555403515796026920554519250884956138139824000) ch7 = some (113, 4498445369185343431025221991101864637036950520784194568234904823474220761608379808467180661006288289790, 69712915656151841552320360020030526202387973166744368000) := rfl
private def ch8 : List ℕ := [222, 335, 228, 343, 230, 339, 232, 345, 236, 351, 238, 355, 234, 361, 240, 371, 242, 357, 244, 363, 248, 365, 246, 377, 250, 369, 254, 375, 127, 252]
private lemma ch8_ok : runChunk (113, 4498445369185343431025221991101864637036950520784194568234904823474220761608379808467180661006288289790, 69712915656151841552320360020030526202387973166744368000) ch8 = some (252, 390896496204096239958545280783977426912536748575640718678888962282811312570454841736255013921735453064650565877758, 1177520858348060755660243201098335618084535254759479119888000) := rfl
private def ch9 : List ℕ := [391, 256, 381, 260, 387, 262, 385, 131, 258, 395, 264, 403, 266, 393, 268, 399, 272, 405, 274, 407, 137, 270, 413, 276, 415, 278, 411, 139, 280, 417]
private lemma ch9_ok : runChunk (252, 390896496204096239958545280783977426912536748575640718678888962282811312570454841736255013921735453064650565877758, 1177520858348060755660243201098335618084535254759479119888000) ch9 = some (417, 449953274193755556527717752713110430064914305324638046090980865782242308487978379509947085414280249765617501335536838513786878, 5874964782846795694149958954971088555898156872372807350567122208000) := rfl
private def ch10 : List ℕ := [284, 423, 286, 425, 282, 427, 288, 437, 290, 429, 292, 435, 296, 441, 298, 445, 149, 294, 451, 300, 469, 302, 447, 151, 304, 453, 308, 459, 310, 471]
private lemma ch10_ok : runChunk (417, 449953274193755556527717752713110430064914305324638046090980865782242308487978379509947085414280249765617501335536838513786878, 5874964782846795694149958954971088555898156872372807350567122208000) ch10 = some (471, 7622974521324331181129036700560356346589441855250165022614982226940521067930154902644943060292364425311943108730474781262232799133100786319358, 132180832649270056322679926527894521419152631471515792580409682557792000) := rfl

private def chunks : List (List ℕ) := [ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9, ch10]

private lemma chunks_len : chunks.length = 11 := rfl

private lemma chunks_mem_len : ∀ c ∈ chunks, c.length = 30 := by
  intro c hc
  simp only [chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma L_330_rev : (L 330).reverse = [1, 2, 3] ++ chunks.flatten := by
  have h0 := runChunk_sound' ch0 0 30 3 14 2 51 38879328686440446 151351200 rfl inv_init ch0_ok
  have h1 := runChunk_sound' ch1 30 60 51 38879328686440446 151351200 54 42285996854443241926941474814 3032474610765600 rfl h0.1 ch1_ok
  have h2 := runChunk_sound' ch2 60 90 54 42285996854443241926941474814 3032474610765600 143 11161998902259718277410740020800272971333630 21759248646833593896000 rfl h1.1 ch2_ok
  have h3 := runChunk_sound' ch3 90 120 143 11161998902259718277410740020800272971333630 21759248646833593896000 116 49091539716685465830441595073060512973654497846601187326 704629748930412271134168000 rfl h2.1 ch3_ok
  have h4 := runChunk_sound' ch4 120 150 116 49091539716685465830441595073060512973654497846601187326 704629748930412271134168000 146 66916165298186968288050814851947537834380139460575396469263040510 24127146905334868508906137192848000 rfl h3.1 ch4_ok
  have h5 := runChunk_sound' ch5 150 180 146 66916165298186968288050814851947537834380139460575396469263040510 24127146905334868508906137192848000 255 999908505255038457639928655114588543079583294693654767820224851261586612944894 34646172794563480486024561604597449584000 rfl h4.1 ch5_ok
  have h6 := runChunk_sound' ch6 180 210 255 999908505255038457639928655114588543079583294693654767820224851261586612944894 34646172794563480486024561604597449584000 101 1342089966377443196427024328929746122140004344668961095956606298760752630079777250444574718 513555403515796026920554519250884956138139824000 rfl h5.1 ch6_ok
  have h7 := runChunk_sound' ch7 210 240 101 1342089966377443196427024328929746122140004344668961095956606298760752630079777250444574718 513555403515796026920554519250884956138139824000 113 4498445369185343431025221991101864637036950520784194568234904823474220761608379808467180661006288289790 69712915656151841552320360020030526202387973166744368000 rfl h6.1 ch7_ok
  have h8 := runChunk_sound' ch8 240 270 113 4498445369185343431025221991101864637036950520784194568234904823474220761608379808467180661006288289790 69712915656151841552320360020030526202387973166744368000 252 390896496204096239958545280783977426912536748575640718678888962282811312570454841736255013921735453064650565877758 1177520858348060755660243201098335618084535254759479119888000 rfl h7.1 ch8_ok
  have h9 := runChunk_sound' ch9 270 300 252 390896496204096239958545280783977426912536748575640718678888962282811312570454841736255013921735453064650565877758 1177520858348060755660243201098335618084535254759479119888000 417 449953274193755556527717752713110430064914305324638046090980865782242308487978379509947085414280249765617501335536838513786878 5874964782846795694149958954971088555898156872372807350567122208000 rfl h8.1 ch9_ok
  have h10 := runChunk_sound' ch10 300 330 417 449953274193755556527717752713110430064914305324638046090980865782242308487978379509947085414280249765617501335536838513786878 5874964782846795694149958954971088555898156872372807350567122208000 471 7622974521324331181129036700560356346589441855250165022614982226940521067930154902644943060292364425311943108730474781262232799133100786319358 132180832649270056322679926527894521419152631471515792580409682557792000 rfl h9.1 ch10_ok
  rw [h10.2, h9.2, h8.2, h7.2, h6.2, h5.2, h4.2, h3.2, h2.2, h1.2, h0.2]
  have hL0 : (L 0).reverse = [1, 2, 3] := rfl
  rw [hL0]
  simp only [chunks, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

private lemma L_suffix (k d : ℕ) : (L k).reverse <+: (L (k + d)).reverse := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, L, List.reverse_cons]
    exact ih.trans (List.prefix_append _ _)

private lemma L_len (k : ℕ) : (L k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [L, ih]

private lemma flatten_len_30 (ds : List (List ℕ)) (hds : ∀ d ∈ ds, d.length = 30) :
    ds.flatten.length = ds.length * 30 := by
  induction ds with
  | nil => simp
  | cons d ds ihd =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hds d List.mem_cons_self, ihd (fun x hx => hds x (List.mem_cons_of_mem _ hx))]
    omega

private lemma flatten_getElem (cs : List (List ℕ)) (hclen : ∀ c ∈ cs, c.length = 30)
    (m : ℕ) (hm : m < cs.length * 30) : cs.flatten[m]! = (cs[m / 30]!)[m % 30]! := by
  induction cs generalizing m with
  | nil => simp at hm
  | cons c cs ih =>
    have hc30 : c.length = 30 := hclen c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x.length = 30 := fun x hx => hclen x (List.mem_cons_of_mem _ hx)
    have hlen : cs.flatten.length = cs.length * 30 := flatten_len_30 cs hcs
    simp only [List.flatten_cons]
    by_cases hm30 : m < 30
    · have hdiv : m / 30 = 0 := Nat.div_eq_of_lt hm30
      have hmod : m % 30 = m := Nat.mod_eq_of_lt hm30
      rw [hdiv, hmod]
      simp only [List.getElem!_cons_zero]
      have hflt : m < (c ++ cs.flatten).length := by simp [hc30]; omega
      rw [getElem!_pos (c ++ cs.flatten) m hflt, List.getElem_append_left (by omega), ← getElem!_pos c m (by omega)]
    · have hmge : 30 ≤ m := by omega
      have hdiv : m / 30 = (m - 30) / 30 + 1 := by rw [Nat.div_eq_sub_div (by omega) hmge]
      have hmod : m % 30 = (m - 30) % 30 := Nat.mod_eq_sub_mod hmge
      rw [hdiv, hmod]
      simp only [List.getElem!_cons_succ]
      have hm' : m - 30 < cs.length * 30 := by simp at hm; omega
      rw [← ih hcs (m - 30) hm']
      have hflt : m < (c ++ cs.flatten).length := by simp [hc30, hlen]; omega
      rw [getElem!_pos (c ++ cs.flatten) m hflt, List.getElem_append_right (by omega), ← getElem!_pos cs.flatten (m - c.length) (by omega), hc30]

private def segTerm (idx : ℕ) : ℕ :=
  if idx < 3 then ([1, 2, 3] : List ℕ)[idx]!
  else (chunks[(idx - 3) / 30]!)[(idx - 3) % 30]!

private lemma a_eq_segTerm {n : ℕ} (hn1 : 1 ≤ n) (hn333 : n ≤ 333) :
    OMA.S_oeis_a372078.a n = segTerm (n - 1) := by
  have hlen330 : (L 330).reverse.length = 333 := by simp [L_len]
  have hlenn : (L n).reverse.length = n + 3 := by simp [L_len]
  have hget : (L n).reverse.getD (n - 1) 0 = (L 330).reverse.getD (n - 1) 0 := by
    by_cases hle : n ≤ 330
    · have hpre := L_suffix n (330 - n)
      rw [show n + (330 - n) = 330 by omega] at hpre
      rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
      exact hpre.getElem (by omega)
    · have hpre := L_suffix 330 (n - 330)
      rw [show 330 + (n - 330) = n by omega] at hpre
      rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
      exact (hpre.getElem (by omega)).symm
  have hget2 : (L 330).reverse.getD (n - 1) 0 = ([1, 2, 3] ++ chunks.flatten).getD (n - 1) 0 :=
    congrArg (fun l : List ℕ => l.getD (n - 1) 0) L_330_rev
  have hlt_app : n - 1 < ([1, 2, 3] ++ chunks.flatten).length := by
    rw [← L_330_rev]; omega
  change (L n).reverse.getD (n - 1) 0 = segTerm (n - 1)
  rw [hget, hget2, List.getD_eq_getElem _ 0 hlt_app]
  dsimp only [segTerm]
  split_ifs with h3
  · rw [List.getElem_append_left (by simp; omega), ← getElem!_pos _ (n - 1) (by simp; omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    have hm : n - 1 - 3 < chunks.length * 30 := by rw [chunks_len]; omega
    have hflen : chunks.flatten.length = 330 := by rw [flatten_len_30 chunks chunks_mem_len, chunks_len]
    rw [← getElem!_pos chunks.flatten (n - 1 - 3) (by omega)]
    exact flatten_getElem chunks chunks_mem_len (n - 1 - 3) hm

private def firstOccRows : List (List ℕ) := [[0, 0, 0, 0, 0, 7, 0, 8, 0, 0, 0, 22, 0, 23, 0, 0, 0, 33, 0, 34], [0, 0, 0, 49, 0, 0, 0, 0, 0, 59, 0, 60, 0, 0, 0, 0, 0, 71, 0, 0], [0, 83, 0, 89, 0, 0, 0, 97, 0, 0, 0, 0, 0, 112, 0, 0, 0, 0, 0, 124], [0, 125, 0, 0, 0, 0, 0, 137, 0, 0, 0, 146, 0, 153, 0, 0, 0, 0, 0, 166], [0, 0, 0, 175, 0, 0, 0, 0, 0, 186, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0], [0, 211, 0, 218, 0, 0, 0, 227, 0, 234, 0, 0, 0, 241, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 270, 0, 0, 0, 279, 0, 0, 0, 0, 0, 292, 0, 299], [0, 0, 0, 0, 0, 0, 0, 0, 0, 318, 0, 325, 0, 0, 0, 0, 0, 333]]
private def firstOccGet (p : ℕ) : ℕ := (firstOccRows[p / 20]!)[p % 20]!
private def reportedList : List ℕ := [5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157]

private def checkListNonDiv (p : ℕ) (xs : List ℕ) : Bool :=
  xs.all (fun x => Nat.ble 1 (x % p))

private lemma checkListNonDiv_spec (p : ℕ) (xs : List ℕ) (h : checkListNonDiv p xs = true) :
    ∀ i : ℕ, i < xs.length → ¬ p ∣ xs[i]! := by
  intro i hi
  simp only [checkListNonDiv, List.all_eq_true, Nat.ble_eq] at h
  have hx := h xs[i] (List.getElem_mem hi)
  rw [getElem!_pos xs i hi]
  exact Nat.dvd_iff_mod_eq_zero.not.mpr (by omega)

private def checkPriorChunks (p k : ℕ) : Bool :=
  if Nat.ble k 3 then checkListNonDiv p (([1, 2, 3] : List ℕ).take k)
  else
    let m := k - 3
    let j := m / 30
    let r := m % 30
    checkListNonDiv p [1, 2, 3] &&
      (chunks.take j).all (fun c => checkListNonDiv p c) &&
      checkListNonDiv p ((chunks[j]!).take r)

private lemma checkPriorChunks_spec (p k : ℕ) (hk : k ≤ 332) (h : checkPriorChunks p k = true) :
    ∀ i : ℕ, i < k → ¬ p ∣ segTerm i := by
  dsimp only [checkPriorChunks] at h
  split_ifs at h with hk3
  · have hk3' : k ≤ 3 := Nat.ble_eq.mp hk3
    intro i hi
    have hi3 : i < 3 := by omega
    dsimp only [segTerm]
    rw [if_pos hi3]
    have hlen : (([1, 2, 3] : List ℕ).take k).length = k := by simp; omega
    have hnd := checkListNonDiv_spec p (([1, 2, 3] : List ℕ).take k) h i (by rw [hlen]; exact hi)
    have helem : (([1, 2, 3] : List ℕ).take k)[i]! = ([1, 2, 3] : List ℕ)[i]! := by
      rw [getElem!_pos _ i (by rw [hlen]; exact hi), getElem!_pos [1, 2, 3] i hi3, List.getElem_take]
    rwa [← helem]
  · have hkgt : 3 < k := by rw [Nat.ble_eq] at hk3; omega
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    intro i hi
    dsimp only [segTerm]
    by_cases hi3 : i < 3
    · rw [if_pos hi3]
      exact checkListNonDiv_spec p [1, 2, 3] h.1.1 i hi3
    · rw [if_neg hi3]
      set m := k - 3
      set j := m / 30
      set r := m % 30
      set i' := i - 3
      have hi'm : i' < m := by omega
      have hm330 : m < 330 := by omega
      have hij : i' / 30 ≤ j := Nat.div_le_div_right (by omega)
      rcases Nat.lt_or_eq_of_le hij with hlt | heq
      · have hjlt : j ≤ chunks.length := by rw [chunks_len]; exact Nat.div_le_of_le_mul (by omega)
        have hlen_take : (chunks.take j).length = j := by simp [chunks_len]; omega
        have hc_in : chunks[i' / 30]! ∈ chunks.take j := by
          have h1 : i' / 30 < (chunks.take j).length := by omega
          rw [getElem!_pos chunks (i' / 30) (by rw [chunks_len]; omega)]
          have hgt : chunks[i' / 30] = (chunks.take j)[i' / 30] := (List.getElem_take).symm
          rw [hgt]
          exact List.getElem_mem h1
        have hc_ok := h.1.2 _ hc_in
        have hc_len : (chunks[i' / 30]!).length = 30 := by
          apply chunks_mem_len
          rw [getElem!_pos chunks (i' / 30) (by rw [chunks_len]; omega)]
          exact List.getElem_mem _
        exact checkListNonDiv_spec p _ hc_ok (i' % 30) (by rw [hc_len]; exact Nat.mod_lt _ (by decide))
      · have hir : i' % 30 < r := by
          have h1 := Nat.div_add_mod i' 30
          have h2 := Nat.div_add_mod m 30
          omega
        have hjlt : j < chunks.length := by rw [chunks_len]; exact Nat.div_lt_of_lt_mul (by omega)
        have hc_len : (chunks[j]!).length = 30 := by
          apply chunks_mem_len
          rw [getElem!_pos chunks j hjlt]
          exact List.getElem_mem _
        have htake_len : ((chunks[j]!).take r).length = r := by
          rw [List.length_take, hc_len]; exact Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
        have hnd := checkListNonDiv_spec p _ h.2 (i' % 30) (by rw [htake_len]; exact hir)
        have helem : ((chunks[j]!).take r)[i' % 30]! = (chunks[j]!)[i' % 30]! := by
          rw [getElem!_pos _ (i' % 30) (by rw [htake_len]; exact hir), getElem!_pos (chunks[j]!) (i' % 30) (by rw [hc_len]; exact Nat.mod_lt _ (by decide)), List.getElem_take]
        rw [heq, ← helem]; exact hnd

private def checkOnePrime (p : ℕ) : Bool :=
  let n₀ := firstOccGet p
  if Nat.beq n₀ 0 then
    Nat.ble p 3 || Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 || Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 || Nat.beq (p % 11) 0
  else
    let target := segTerm (n₀ - 1)
    let pre := segTerm (n₀ - 2)
    let cond := Nat.beq (pre % 2) 0 && Nat.ble 1 (pre % 3)
    let rep := reportedList.contains p
    Nat.ble 4 n₀ && Nat.ble n₀ 333 && Nat.beq (target % p) 0 && checkPriorChunks p (n₀ - 1) && (cond == rep)

private def checkPSeg (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOnePrime (lo + len) && checkPSeg lo len

private lemma checkPSeg_0 : checkPSeg 0 20 = true := rfl
private lemma checkPSeg_1 : checkPSeg 20 20 = true := rfl
private lemma checkPSeg_2 : checkPSeg 40 20 = true := rfl
private lemma checkPSeg_3 : checkPSeg 60 20 = true := rfl
private lemma checkPSeg_4 : checkPSeg 80 20 = true := rfl
private lemma checkPSeg_5 : checkPSeg 100 20 = true := rfl
private lemma checkPSeg_6 : checkPSeg 120 20 = true := rfl
private lemma checkPSeg_7 : checkPSeg 140 18 = true := rfl

private lemma checkPSeg_spec (lo len : ℕ) (h : checkPSeg lo len = true) :
    ∀ p : ℕ, lo ≤ p → p < lo + len → checkOnePrime p = true := by
  induction len with
  | zero => intro p h1 h2; omega
  | succ len ih =>
    simp only [checkPSeg, Bool.and_eq_true] at h
    intro p h1 h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | heq
    · exact ih h.2 p h1 hlt
    · change p = lo + len at heq; subst heq; exact h.1

private lemma checkOnePrime_all (p : ℕ) (hp : p ≤ 157) : checkOnePrime p = true := by
  by_cases h20 : p < 20
  · exact checkPSeg_spec 0 20 checkPSeg_0 p (by omega) h20
  · by_cases h40 : p < 40
    · exact checkPSeg_spec 20 20 checkPSeg_1 p (by omega) h40
    · by_cases h60 : p < 60
      · exact checkPSeg_spec 40 20 checkPSeg_2 p (by omega) h60
      · by_cases h80 : p < 80
        · exact checkPSeg_spec 60 20 checkPSeg_3 p (by omega) h80
        · by_cases h100 : p < 100
          · exact checkPSeg_spec 80 20 checkPSeg_4 p (by omega) h100
          · by_cases h120 : p < 120
            · exact checkPSeg_spec 100 20 checkPSeg_5 p (by omega) h120
            · by_cases h140 : p < 140
              · exact checkPSeg_spec 120 20 checkPSeg_6 p (by omega) h140
              · exact checkPSeg_spec 140 18 checkPSeg_7 p (by omega) (by omega)

private lemma reported_primes : ∀ p ∈ reportedList, p.Prime ∧ 3 < p ∧ p ≤ 157 := by
  simp only [reportedList, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private lemma firstOcc_5 : firstOccGet 5 = 7 := rfl
private lemma firstOcc_7 : firstOccGet 7 = 8 := rfl
private lemma firstOcc_11 : firstOccGet 11 = 22 := rfl

private lemma predCond_iff_reported (p : ℕ) (hp157 : p ≤ 157) :
    (p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ OMA.S_oeis_a372078.a n ∧
      (∀ i, 0 < i → i < n → ¬ p ∣ OMA.S_oeis_a372078.a i) ∧
      2 ∣ OMA.S_oeis_a372078.a (n - 1) ∧ ¬ 3 ∣ OMA.S_oeis_a372078.a (n - 1)) ↔
    p ∈ (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ) := by
  have hc := checkOnePrime_all p hp157
  have hrep_iff : p ∈ (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ) ↔
      reportedList.contains p = true := by
    simp [reportedList]
  rw [hrep_iff]
  dsimp only [checkOnePrime] at hc
  by_cases hz : firstOccGet p = 0
  · have hbz : Nat.beq (firstOccGet p) 0 = true := by simp [hz]
    rw [if_pos hbz] at hc
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
    constructor
    · rintro ⟨hp, hp3, _⟩
      exfalso
      rcases hc with ((((h3 | hm2) | hm3) | hm5) | hm7) | hm11
      · omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hm2); omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm3); omega
      · have he : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm5)
        subst he; rw [firstOcc_5] at hz; omega
      · have he : 7 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm7)
        subst he; rw [firstOcc_7] at hz; omega
      · have he : 11 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero hm11)
        subst he; rw [firstOcc_11] at hz; omega
    · intro hmem
      have hmemL : p ∈ reportedList := List.contains_iff_mem.mp hmem
      exfalso
      have hrp := reported_primes p hmemL
      rcases hc with ((((h3 | hm2) | hm3) | hm5) | hm7) | hm11
      · omega
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp.1).mp (Nat.dvd_of_mod_eq_zero hm2); omega
      · have := (Nat.prime_dvd_prime_iff_eq (by decide) hrp.1).mp (Nat.dvd_of_mod_eq_zero hm3); omega
      · have he : 5 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hrp.1).mp (Nat.dvd_of_mod_eq_zero hm5)
        subst he; rw [firstOcc_5] at hz; omega
      · have he : 7 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hrp.1).mp (Nat.dvd_of_mod_eq_zero hm7)
        subst he; rw [firstOcc_7] at hz; omega
      · have he : 11 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hrp.1).mp (Nat.dvd_of_mod_eq_zero hm11)
        subst he; rw [firstOcc_11] at hz; omega
  · have hbz : Nat.beq (firstOccGet p) 0 = false := by
      cases hb : Nat.beq (firstOccGet p) 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) hz
    rw [if_neg (by simp [hbz])] at hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨hn0_4, hn0_333⟩, hmod⟩, hprior⟩, hcond_rep⟩
    set n₀ := firstOccGet p
    have ha_n0 : OMA.S_oeis_a372078.a n₀ = segTerm (n₀ - 1) := a_eq_segTerm (by omega) hn0_333
    have ha_pre : OMA.S_oeis_a372078.a (n₀ - 1) = segTerm (n₀ - 2) := by
      rw [a_eq_segTerm (by omega) (by omega), show n₀ - 1 - 1 = n₀ - 2 by omega]
    have hd_n0 : p ∣ OMA.S_oeis_a372078.a n₀ := by
      rw [ha_n0]; exact Nat.dvd_of_mod_eq_zero hmod
    have hprior_n0 : ∀ i, 0 < i → i < n₀ → ¬ p ∣ OMA.S_oeis_a372078.a i := by
      intro i hi1 hin0
      rw [a_eq_segTerm hi1 (by omega)]
      exact checkPriorChunks_spec p (n₀ - 1) (by omega) hprior (i - 1) (by omega)
    constructor
    · rintro ⟨_, _, n, hn, hdn, hpn, h2, h3⟩
      have hne : n = n₀ := by
        by_contra hneq
        rcases lt_trichotomy n n₀ with hlt | heq | hgt
        · exact hprior_n0 n hn hlt hdn
        · exact hneq heq
        · exact hpn n₀ (by omega) hgt hd_n0
      subst hne
      rw [ha_pre] at h2 h3
      have h2m : segTerm (n₀ - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
      have h3m : 1 ≤ segTerm (n₀ - 2) % 3 := by
        rw [Nat.dvd_iff_mod_eq_zero] at h3
        omega
      rw [← hcond_rep]
      simp [h2m, h3m]
    · intro hmem
      have hmemL : p ∈ reportedList := List.contains_iff_mem.mp hmem
      obtain ⟨hp, hp3, _⟩ := reported_primes p hmemL
      have hcond : (Nat.beq (segTerm (n₀ - 2) % 2) 0 && Nat.ble 1 (segTerm (n₀ - 2) % 3)) = true := by
        rw [hcond_rep]; exact hmem
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hcond
      refine ⟨hp, hp3, n₀, by omega, hd_n0, hprior_n0, ?_, ?_⟩
      · rw [ha_pre]; exact Nat.dvd_of_mod_eq_zero hcond.1
      · rw [ha_pre]; exact Nat.dvd_iff_mod_eq_zero.not.mpr (by omega)

theorem solution_aux : OMA.R_oeis_a372078_R1.H1 := by
  intro p hp
  exact predCond_iff_reported p hp

end OMA.P_oeis_a372078_R1_H1

theorem OMA.solution : OMA.R_oeis_a372078_R1.H1 :=
  OMA.P_oeis_a372078_R1_H1.solution_aux
