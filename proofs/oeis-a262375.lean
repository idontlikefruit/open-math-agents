import OMAStatements.S_oeis_a262375
import Mathlib

namespace OMA.Aux262375

def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
      if e = 0 then acc
      else pm m f (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

lemma pm_modEq (m : ℕ) : ∀ (f b e acc : ℕ), e < 2 ^ f →
    pm m f b e acc ≡ acc * b ^ e [MOD m]
  | 0, b, e, acc, he => by
      have he0 : e = 0 := by simpa using he
      subst he0
      simp [pm, Nat.ModEq]
  | f + 1, b, e, acc, he => by
      by_cases he0 : e = 0
      · subst he0
        simp [pm, Nat.ModEq]
      · have he2 : e / 2 < 2 ^ f := by
          rw [pow_succ] at he
          omega
        have ih := pm_modEq m f (b * b % m) (e / 2)
          (if e % 2 = 1 then acc * b % m else acc) he2
        have hpm : pm m (f + 1) b e acc = pm m f (b * b % m) (e / 2)
            (if e % 2 = 1 then acc * b % m else acc) := by
          simp [pm, he0]
        rw [hpm]
        refine ih.trans ?_
        have hb : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
          (Nat.mod_modEq _ _).pow _
        have hbb : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
          rw [← pow_two, ← pow_mul]
        by_cases hodd : e % 2 = 1
        · rw [if_pos hodd]
          have hacc : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
          have he' : b ^ e = b ^ (2 * (e / 2)) * b := by
            rw [← pow_succ]
            congr 1
            omega
          have h1 : acc * b % m * (b * b % m) ^ (e / 2) ≡ acc * b * (b * b) ^ (e / 2) [MOD m] :=
            hacc.mul hb
          have h2 : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
            rw [hbb, he']
            ring
          rw [h2] at h1
          exact h1
        · rw [if_neg hodd]
          have he' : 2 * (e / 2) = e := by omega
          have h1 : acc * (b * b % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
            hb.mul_left _
          rw [hbb, he'] at h1
          exact h1

lemma mem_of_dvd_prod (r : ℕ) (hr : r.Prime) : ∀ l : List ℕ, (∀ x ∈ l, x.Prime) →
    r ∣ l.prod → r ∈ l
  | [], _, h => by
      simp only [List.prod_nil, Nat.dvd_one] at h
      exact absurd h hr.one_lt.ne'
  | x :: l, hl, h => by
      rw [List.prod_cons] at h
      rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
      · have h2 := (Nat.prime_dvd_prime_iff_eq hr (hl x List.mem_cons_self)).mp h1
        rw [h2]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _
          (mem_of_dvd_prod r hr l (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h1)

lemma lucas_cert (p a F : ℕ) (l : List ℕ) (hp : 1 < p) (hF : p - 1 < 2 ^ F)
    (hprod : l.prod = p - 1) (hl : ∀ x ∈ l, x.Prime)
    (h1 : pm p F a (p - 1) 1 % p = 1)
    (hd : ∀ x ∈ l, pm p F a ((p - 1) / x) 1 % p ≠ 1) : p.Prime := by
  have key : ∀ e, e < 2 ^ F → a ^ e % p = pm p F a e 1 % p := by
    intro e he
    have h := pm_modEq p F a e 1 he
    rw [one_mul] at h
    exact h.symm
  apply lucas_primality p (a : ZMod p)
  · have h2 : a ^ (p - 1) % p = 1 % p := by
      rw [key _ hF, h1, Nat.mod_eq_of_lt hp]
    have h3 : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2
    simpa using h3
  · intro q hq hqd hpow
    have hmem : q ∈ l := mem_of_dvd_prod q hq l hl (by rw [hprod]; exact hqd)
    apply hd q hmem
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using hpow
    have h4 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
    rw [← key _ (lt_of_le_of_lt (Nat.div_le_self _ _) hF), h4, Nat.mod_eq_of_lt hp]

lemma prime_a : Nat.Prime 61651424911 := by
  refine lucas_cert 61651424911 3 36 [2, 3, 5, 9181, 223837] (by norm_num) (by norm_num)
    (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma prime_b : Nat.Prime 1006381284177809 := by
  refine lucas_cert 1006381284177809 3 50 [2, 2, 2, 2, 7, 11, 47, 157, 8219, 13469]
    (by norm_num) (by norm_num) (by norm_num) ?_ (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma value_eq : OMA.S_oeis_a262375.value 25 = 61651424911 * 1006381284177809 := by
  norm_num [OMA.S_oeis_a262375.value, Nat.factorial]

lemma term_ge : 61651424911 ≤ OMA.S_oeis_a262375.term 25 := by
  unfold OMA.S_oeis_a262375.term
  rw [value_eq]
  have hm : (61651424911 * 1006381284177809).minFac.Prime :=
    Nat.minFac_prime (by norm_num)
  have hdv := Nat.minFac_dvd (61651424911 * 1006381284177809)
  rcases (Nat.Prime.dvd_mul hm).mp hdv with h1 | h1
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hm prime_a).mp h1).symm
  · have h2 := (Nat.prime_dvd_prime_iff_eq hm prime_b).mp h1
    rw [h2]
    norm_num

lemma term_le (k d : ℕ) (h2 : 2 ≤ d) (hd : d ∣ OMA.S_oeis_a262375.value k)
    (hle : d ≤ 61651424911) :
    OMA.S_oeis_a262375.term k ≤ OMA.S_oeis_a262375.term 25 :=
  ((Nat.minFac_le_of_dvd h2 hd).trans hle).trans term_ge

end OMA.Aux262375

open OMA.Aux262375 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262375.main) := by
  intro h
  have h25 := (h 25).mp ?_
  · rw [value_eq] at h25
    exact Nat.not_prime_mul (by norm_num) (by norm_num) h25
  · intro k hk
    interval_cases k
    · exact term_le 0 3 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 1 3 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 2 7 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 3 23 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 4 5 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 5 479 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 6 2879 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 7 19 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 8 17 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 9 569 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 10 14515199 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 11 159667199 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 12 73 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 13 47 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 14 61 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 15 4993 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 16 43 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 17 455999 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 18 409 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 19 1562713 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 20 1249 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 21 59 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 22 50207 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 23 29 (by norm_num) (by decide +kernel) (by norm_num)
    · exact term_le 24 71 (by norm_num) (by decide +kernel) (by norm_num)
