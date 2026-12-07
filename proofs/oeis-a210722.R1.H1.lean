import OMAReductions.R_oeis_a210722_R1

/-!
# Proof of OMA.R_oeis_a210722_R1.H1

Verifies `0 < a n ↔ n ∉ {1, 2, 3, 4, 5, 6, 7, 8, 10, 520, 689, 740}` for `0 < n ≤ 3000`:
* Positive values use a verified table of valid `(p, q, k)` witnesses whose primality and
  practicality (via sorted-divisor prefix sums `d ≤ s + 1`) are proved in the kernel.
* Excluded values `n ∈ {1, 2, 3, 4, 5, 6, 7, 8, 10, 520, 689, 740}` are proved to have `a n = 0`
  by exhaustive search over `q ≤ n` and `k < 11` with kernel-checked non-practicality witnesses.
-/

namespace OMA.R_oeis_a210722_R1.Proof

open OMA.S_oeis_a210722

private def noDivStep (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else decide (n % d ≠ 0) && noDivStep n k (d + 2)

private lemma noDivStep_sound (n : ℕ) (hodd : n % 2 = 1) :
    ∀ k d : ℕ, Odd d → noDivStep n k d = true →
    ∀ m : ℕ, d ≤ m → m < d + 2 * k → m * m ≤ n → ¬ (m ∣ n)
  | 0, _, _, _, m, hdm, hlt, _ => by omega
  | k + 1, d, hd, hchk, m, hdm, hlt, hmsq => by
    intro hdvd
    unfold noDivStep at hchk
    by_cases hgt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hgt] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hmd : m = d
      · subst hmd; exact hchk.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · by_cases hmd1 : m = d + 1
        · subst hmd1
          rcases hd with ⟨t, rfl⟩
          have h2 : 2 ∣ 2 * t + 1 + 1 := ⟨t + 1, by omega⟩
          have := Nat.mod_eq_zero_of_dvd (h2.trans hdvd)
          omega
        · exact noDivStep_sound n hodd k (d + 2) (by rcases hd with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩)
            hchk.2 m (by omega) (by omega) hmsq hdvd

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else noDivStep n (Nat.sqrt n + 1) 3

private lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases h2 : n < 2
  · rw [if_pos h2] at h; simp at h
  rw [if_neg h2] at h
  by_cases heq2 : n = 2
  · subst heq2; exact Nat.prime_two
  rw [if_neg heq2] at h
  by_cases heven : n % 2 = 0
  · rw [if_pos heven] at h; simp at h
  rw [if_neg heven] at h
  have hodd : n % 2 = 1 := by omega
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hm_dvd
  have hq_ne1 : n / n.minFac ≠ 1 := by
    intro hq1; rw [hq1, mul_one] at hmul; exact hnp (hmul ▸ hm_prime)
  have hq_pos : 0 < n / n.minFac := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
  have hq_dvd : (n / n.minFac) ∣ n := Nat.div_dvd_of_dvd hm_dvd
  have choose_fac : ∀ f : ℕ, 2 ≤ f → f ∣ n → f * f ≤ n → False := by
    intro f hf2 hfdvd hfsq
    have hfne : f ≠ 2 := by intro hfeq; rw [hfeq] at hfdvd; exact heven (Nat.mod_eq_zero_of_dvd hfdvd)
    have hf3 : 3 ≤ f := by omega
    have hlt_sq : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
    have hflt : f < Nat.sqrt n + 1 := by
      by_contra hge
      have h1 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ f * f := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact noDivStep_sound n hodd (Nat.sqrt n + 1) 3 ⟨1, rfl⟩ h f hf3 (by omega) hfsq hfdvd
  by_cases hle : n.minFac ≤ n / n.minFac
  · exact choose_fac n.minFac hm_prime.two_le hm_dvd (le_trans (Nat.mul_le_mul_left _ hle) hmul.le)
  · exact choose_fac (n / n.minFac) (by omega) hq_dvd (le_trans (Nat.mul_le_mul_right _ (by omega)) hmul.le)

private lemma noDivStep_complete (n : ℕ) (hn : n.Prime) :
    ∀ k d : ℕ, 3 ≤ d → noDivStep n k d = true
  | 0, _, _ => rfl
  | k + 1, d, hd3 => by
    unfold noDivStep
    by_cases hgt : n < d * d
    · rw [if_pos hgt]
    · rw [if_neg hgt]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, noDivStep_complete n hn k (d + 2) (by omega)⟩
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hn.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private lemma isPrimeBool_complete {n : ℕ} (hn : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  have h2 : ¬ n < 2 := by have := hn.two_le; omega
  rw [if_neg h2]
  by_cases heq2 : n = 2
  · rw [if_pos heq2]
  rw [if_neg heq2]
  have heven : n % 2 ≠ 0 := by
    intro h0
    rcases hn.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2eq
    · omega
    · exact heq2 h2eq.symm
  rw [if_neg heven]
  exact noDivStep_complete n hn (Nat.sqrt n + 1) 3 (by omega)

private def smallDivs (m : ℕ) : List ℕ :=
  (List.range (Nat.sqrt m + 1)).filter (fun d => decide (0 < d) && decide (m % d = 0))

private def largeDivs (m : ℕ) : List ℕ :=
  ((smallDivs m).reverse.filter (fun d => decide (d * d < m))).map (fun d => m / d)

private def fastDivs (m : ℕ) : List ℕ :=
  smallDivs m ++ largeDivs m

private lemma smallDivs_nodup (m : ℕ) : (smallDivs m).Nodup :=
  List.nodup_range.filter _

private lemma mem_smallDivs {m d : ℕ} (hd : d ∈ smallDivs m) :
    d ≤ Nat.sqrt m ∧ 0 < d ∧ m % d = 0 := by
  simp only [smallDivs, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hd
  exact ⟨by omega, hd.2.1, hd.2.2⟩

private lemma nodup_map_injOn {α β : Type*} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_injOn f as (List.nodup_cons.mp hnd).2
      (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfab⟩ := hm
    have := hinj b (by simp [hb]) a (by simp) hfab
    subst this
    exact (List.nodup_cons.mp hnd).1 hb

private lemma largeDivs_nodup {m : ℕ} (hm : 0 < m) : (largeDivs m).Nodup := by
  refine nodup_map_injOn (fun d => m / d) _ ((List.nodup_reverse.mpr (smallDivs_nodup m)).filter _) ?_
  intro a ha b hb hdiv
  simp only [List.mem_filter, List.mem_reverse, decide_eq_true_eq] at ha hb
  obtain ⟨_, hapos, hamod⟩ := mem_smallDivs ha.1
  obtain ⟨_, hbpos, hbmod⟩ := mem_smallDivs hb.1
  have hqa : a * (m / a) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hamod)
  have hqb : b * (m / b) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hbmod)
  have hqpos : 0 < m / a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hqa; omega
  rw [← hdiv] at hqb
  exact Nat.eq_of_mul_eq_mul_right hqpos (hqa.trans hqb.symm)

private lemma largeDivs_gt_sqrt {m x : ℕ} (hx : x ∈ largeDivs m) : Nat.sqrt m < x := by
  simp only [largeDivs, List.mem_map, List.mem_filter, List.mem_reverse, decide_eq_true_eq] at hx
  rcases hx with ⟨d, ⟨hd_mem, hd2⟩, rfl⟩
  obtain ⟨_, _, hdmod⟩ := mem_smallDivs hd_mem
  have hmul : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdmod)
  have hlt_q : d < m / d := Nat.lt_of_mul_lt_mul_left (by rw [hmul]; exact hd2)
  by_contra hle
  have hq_le : m / d ≤ Nat.sqrt m := by omega
  have h1 : m < (m / d) * (m / d) := calc
    m = d * (m / d) := hmul.symm
    _ < (m / d) * (m / d) := Nat.mul_lt_mul_of_pos_right hlt_q (by omega)
  have h2 : (m / d) * (m / d) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hq_le hq_le
  have h3 : Nat.sqrt m * Nat.sqrt m ≤ m := by simpa [sq] using Nat.sqrt_le' m
  omega

private lemma fastDivs_nodup {m : ℕ} (hm : 0 < m) : (fastDivs m).Nodup := by
  refine List.nodup_append.mpr ⟨smallDivs_nodup m, largeDivs_nodup hm, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hle := (mem_smallDivs hx).1
  have hgt := largeDivs_gt_sqrt hy
  omega

private lemma fastDivs_toFinset {m : ℕ} (hm : 0 < m) : (fastDivs m).toFinset = m.divisors := by
  ext x
  simp only [fastDivs, List.mem_toFinset, List.mem_append, Nat.mem_divisors]
  constructor
  · rintro (hx | hx)
    · exact ⟨Nat.dvd_of_mod_eq_zero (mem_smallDivs hx).2.2, hm.ne'⟩
    · simp only [largeDivs, List.mem_map, List.mem_filter, List.mem_reverse, decide_eq_true_eq] at hx
      rcases hx with ⟨d, ⟨hd_mem, _⟩, rfl⟩
      exact ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (mem_smallDivs hd_mem).2.2), hm.ne'⟩
  · rintro ⟨hdvd, _⟩
    have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hdvd hm
    by_cases hxle : x ≤ Nat.sqrt m
    · left
      simp only [smallDivs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, hxpos, Nat.mod_eq_zero_of_dvd hdvd⟩
    · right
      simp only [largeDivs, List.mem_map, List.mem_filter, List.mem_reverse, decide_eq_true_eq]
      have hmul : (m / x) * x = m := Nat.div_mul_cancel hdvd
      have hd_pos : 0 < m / x := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
      refine ⟨m / x, ⟨?_, ?_⟩, ?_⟩
      · have hsq_lt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' m
        have hd_le : m / x ≤ Nat.sqrt m := by
          by_contra hdgt
          have h1 : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ (m / x) * x := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hd_mod : m % (m / x) = 0 := by
          have hdiv : m % (m / x) = ((m / x) * x) % (m / x) := by rw [hmul]
          rw [hdiv]; exact Nat.mul_mod_right _ _
        simp only [smallDivs, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, hd_pos, hd_mod⟩
      · have hsq_lt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by simpa [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' m
        have hlt : m / x < x := by
          have hxx : m < x * x := by
            have : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
            omega
          have : (m / x) * x < x * x := by rw [hmul]; exact hxx
          exact Nat.lt_of_mul_lt_mul_right this
        calc (m / x) * (m / x) < (m / x) * x := Nat.mul_lt_mul_of_pos_left hlt hd_pos
          _ = m := hmul
      · have hdiv : m / (m / x) = ((m / x) * x) / (m / x) := by rw [hmul]
        rw [hdiv, Nat.mul_div_cancel_left _ hd_pos]

private lemma fastDivs_mem {m d : ℕ} (hm : 0 < m) (hd : d ∈ fastDivs m) : d ∈ m.divisors := by
  rw [← fastDivs_toFinset hm]
  exact List.mem_toFinset.mpr hd

private lemma list_sum_eq_finset_sum : ∀ L : List ℕ, L.Nodup → L.sum = ∑ x ∈ L.toFinset, x
  | [], _ => by simp
  | x :: xs, hnd => by
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs : xs.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert (by simp [hx]),
      list_sum_eq_finset_sum xs hxs]

private lemma fastDivs_sum {m : ℕ} (hm : 0 < m) : (fastDivs m).sum = ∑ d ∈ m.divisors, d := by
  rw [list_sum_eq_finset_sum _ (fastDivs_nodup hm), fastDivs_toFinset hm]

private def checkPracList : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, s => decide (d ≤ s + 1) && checkPracList ds (s + d)

private lemma pracList_sound (m : ℕ) :
    ∀ (L : List ℕ) (base : Finset ℕ) (s : ℕ),
    L.Nodup →
    (∀ d ∈ L, d ∈ m.divisors) →
    (∀ d ∈ L, d ∉ base) →
    base ⊆ m.divisors →
    (∀ k ≤ s, ∃ t : Finset ℕ, t ⊆ base ∧ ∑ x ∈ t, x = k) →
    checkPracList L s = true →
    ∀ k ≤ s + L.sum, ∃ t : Finset ℕ, t ⊆ m.divisors ∧ ∑ x ∈ t, x = k := by
  intro L
  induction L with
  | nil =>
    intro base s _ _ _ hsub hcov _ k hk
    simp only [List.sum_nil, add_zero] at hk
    obtain ⟨t, ht, hsum⟩ := hcov k hk
    exact ⟨t, ht.trans hsub, hsum⟩
  | cons d ds ih =>
    intro base s hnd hdiv hdisj hsub hcov hchk k hk
    simp only [checkPracList, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_mem : d ∈ m.divisors := hdiv d (by simp)
    have hd_not : d ∉ base := hdisj d (by simp)
    have hnd_ds : ds.Nodup := (List.nodup_cons.mp hnd).2
    have hdiv_ds : ∀ x ∈ ds, x ∈ m.divisors := fun x hx => hdiv x (by simp [hx])
    have hdisj_next : ∀ x ∈ ds, x ∉ insert d base := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hb
      · exact (List.nodup_cons.mp hnd).1 hx
      · exact hdisj x (by simp [hx]) hb
    have hsub_next : insert d base ⊆ m.divisors := Finset.insert_subset_iff.mpr ⟨hd_mem, hsub⟩
    have hcov_next : ∀ j ≤ s + d, ∃ t : Finset ℕ, t ⊆ insert d base ∧ ∑ x ∈ t, x = j := by
      intro j hj
      by_cases hjs : j ≤ s
      · obtain ⟨t, ht, hsum⟩ := hcov j hjs
        exact ⟨t, ht.trans (Finset.subset_insert d base), hsum⟩
      · have hle : d ≤ j := by omega
        obtain ⟨t, ht, hsum⟩ := hcov (j - d) (by omega)
        have hd_notin_t : d ∉ t := fun hdt => hd_not (ht hdt)
        refine ⟨insert d t, Finset.insert_subset_insert d ht, ?_⟩
        rw [Finset.sum_insert hd_notin_t, hsum]
        omega
    rw [List.sum_cons] at hk
    exact ih (insert d base) (s + d) hnd_ds hdiv_ds hdisj_next hsub_next hcov_next hchk.2 k (by omega)

private def checkPractical (m : ℕ) : Bool :=
  decide (0 < m) && checkPracList (fastDivs m) 0

private lemma checkPractical_sound {m : ℕ} (h : checkPractical m = true) : Practical m := by
  simp only [checkPractical, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun k hk => ?_⟩
  rw [← fastDivs_sum h.1] at hk
  exact pracList_sound m (fastDivs m) ∅ 0 (fastDivs_nodup h.1)
    (fun d hd => fastDivs_mem h.1 hd) (fun _ _ => Finset.notMem_empty _)
    (Finset.empty_subset _)
    (fun j hj => ⟨∅, Finset.Subset.refl _, by simp [Nat.le_zero.mp hj]⟩)
    h.2 k (by simpa using hk)

private def checkBadWit (m w : ℕ) : Bool :=
  decide (0 < m) && decide (w ≤ (fastDivs m).sum) &&
    decide (((fastDivs m).filter (fun d => decide (d ≤ w))).sum < w)

private lemma checkBadWit_sound {m w : ℕ} (h : checkBadWit m w = true) : ¬ Practical m := by
  simp only [checkBadWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hm, hw_le⟩, hlt⟩
  intro hprac
  rw [fastDivs_sum hm] at hw_le
  obtain ⟨s, hs_sub, hs_sum⟩ := hprac.2 w hw_le
  have hs_le : s ⊆ ((fastDivs m).filter (fun d => decide (d ≤ w))).toFinset := by
    intro d hd
    have hdm : d ∈ m.divisors := hs_sub hd
    rw [← fastDivs_toFinset hm, List.mem_toFinset] at hdm
    have hdw : d ≤ w := by
      calc d ≤ ∑ x ∈ s, x := Finset.single_le_sum (fun x _ => Nat.zero_le x) hd
        _ = w := hs_sum
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hdm, decide_eq_true hdw⟩)
  have hsum_le : ∑ x ∈ s, x ≤ ∑ x ∈ ((fastDivs m).filter (fun d => decide (d ≤ w))).toFinset, x :=
    Finset.sum_le_sum_of_subset hs_le
  rw [← list_sum_eq_finset_sum _ ((fastDivs_nodup hm).filter _), hs_sum] at hsum_le
  omega

private def badPrac (m : ℕ) : Bool :=
  ([2, 4, 8, 13, 16, 29] : List ℕ).any (checkBadWit m)

private lemma badPrac_sound {m : ℕ} (h : badPrac m = true) : ¬ Practical m := by
  simp only [badPrac, List.any_eq_true] at h
  obtain ⟨w, _, hw⟩ := h
  exact checkBadWit_sound hw

private def checkGoodP (p : ℕ) : Bool :=
  isPrimeBool p && checkPractical (p - 1) && checkPractical (p + 1)

private lemma checkGoodP_sound {p : ℕ} (h : checkGoodP p = true) :
    p.Prime ∧ Practical (p - 1) ∧ Practical (p + 1) := by
  simp only [checkGoodP, Bool.and_eq_true] at h
  exact ⟨isPrimeBool_sound h.1.1, checkPractical_sound h.1.2, checkPractical_sound h.2⟩

private def checkGoodQ (q : ℕ) : Bool :=
  isPrimeBool (q - 1) && isPrimeBool (q + 1) && checkPractical q

private lemma checkGoodQ_sound {q : ℕ} (h : checkGoodQ q = true) :
    (q - 1).Prime ∧ (q + 1).Prime ∧ Practical q := by
  simp only [checkGoodQ, Bool.and_eq_true] at h
  exact ⟨isPrimeBool_sound h.1.1, isPrimeBool_sound h.1.2, checkPractical_sound h.2⟩

private def goodP : List ℕ := [3, 5, 7, 17, 19, 29, 31, 41, 79, 89, 127, 197, 199, 271, 307, 379, 449, 461, 463, 521, 701, 727, 811, 859, 881, 919, 929, 967, 991, 1217, 1231, 1289, 1301, 1409, 1471, 1481, 1483, 1567, 1721, 1889, 1951, 1999, 2129, 2393, 2441, 2549, 2551, 2729, 2753, 2861, 2969]

private def goodQ : List ℕ := [4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270, 312, 348, 420, 432, 462, 522, 570, 600, 660, 810, 828, 858, 882, 1032, 1092, 1290, 1302, 1320, 1482, 2142]

private theorem goodP_ok : goodP.all checkGoodP = true := by decide +kernel
private theorem goodQ_ok : goodQ.all checkGoodQ = true := by decide +kernel

private lemma list_getElem?_mem {α : Type*} : ∀ (L : List α) (i : ℕ) (x : α), L[i]? = some x → x ∈ L
  | [], _, _, h => by simp at h
  | y :: _, 0, x, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | y :: ys, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem y (list_getElem?_mem ys i x h)

private lemma goodP_spec {pi p : ℕ} (h : goodP[pi]? = some p) :
    p.Prime ∧ Practical (p - 1) ∧ Practical (p + 1) :=
  checkGoodP_sound ((List.all_eq_true.mp goodP_ok) p (list_getElem?_mem goodP pi p h))

private lemma goodQ_spec {qi q : ℕ} (h : goodQ[qi]? = some q) :
    (q - 1).Prime ∧ (q + 1).Prime ∧ Practical q :=
  checkGoodQ_sound ((List.all_eq_true.mp goodQ_ok) q (list_getElem?_mem goodQ qi q h))

private def excList : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 10, 520, 689, 740]

private def checkWitItem (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  if n == 0 || excList.contains n then true
  else match goodP[w.1]?, goodQ[w.2.1]? with
    | some p, some q => decide ((2 - n % 2) * p + q + 2 ^ w.2.2 = n)
    | _, _ => false

private def checkFrom : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => checkWitItem n w && checkFrom (n + 1) ws

private lemma checkWitItem_sound {n : ℕ} {w : ℕ × ℕ × ℕ}
    (h0 : 0 < n) (hexc : n ∉ excList) (h : checkWitItem n w = true) :
    ∃ p q k, P n p q k := by
  have hb0 : (n == 0) = false := by simp [h0.ne']
  have hbe : excList.contains n = false := by
    cases hc : excList.contains n
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hexc
  simp only [checkWitItem, hb0, hbe, Bool.false_or, Bool.false_eq_true, if_false] at h
  cases hp : goodP[w.1]? with
  | none => simp [hp] at h
  | some p =>
    cases hq : goodQ[w.2.1]? with
    | none => simp [hp, hq] at h
    | some q =>
      simp only [hp, hq, decide_eq_true_eq] at h
      obtain ⟨hp1, hp2, hp3⟩ := goodP_spec hp
      obtain ⟨hq1, hq2, hq3⟩ := goodQ_spec hq
      exact ⟨p, q, w.2.2, h, hp1, hq1, hq2, hp2, hp3, hq3⟩

private lemma checkFrom_sound : ∀ (base : ℕ) (L : List (ℕ × ℕ × ℕ)),
    checkFrom base L = true →
    ∀ j, j < L.length → 0 < base + j → (base + j) ∉ excList →
    ∃ p q k, P (base + j) p q k
  | _, [], _, _, hj, _, _ => by simp at hj
  | base, w :: ws, h, j, hj, h0, hexc => by
    simp only [checkFrom, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simpa using checkWitItem_sound h0 hexc h.1
    | succ j' =>
      have h' : 0 < (base + 1) + j' := by omega
      have hn' : (base + 1) + j' ∉ excList := by simpa [add_assoc, add_left_comm, add_comm] using hexc
      have := checkFrom_sound (base + 1) ws h.2 j' (by simpa using hj) h' hn'
      simpa [add_assoc, add_left_comm, add_comm] using this

private def wc0 : List (ℕ × ℕ × ℕ) := [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,1), (0,0,0), (1,0,1), (0,0,1), (2,0,1), (0,0,2), (2,0,2), (1,0,1), (1,0,3), (1,0,2), (2,0,3), (2,0,1), (2,1,3), (2,0,2), (3,0,1), (2,1,2), (4,0,1), (2,0,3), (4,0,2), (2,1,3), (3,0,3), (1,0,4), (4,0,3), (1,1,4), (4,1,3), (2,0,4), (5,0,1), (2,1,4), (6,0,1), (1,2,4), (6,0,2), (3,0,1), (5,0,3), (3,0,2), (6,0,3), (4,0,1), (6,1,3), (4,0,2), (7,0,1), (4,1,2), (7,0,2), (4,0,3), (6,0,4), (4,1,3), (7,0,3), (3,0,4), (4,0,5), (3,1,4), (4,1,5), (4,0,4), (6,2,4), (4,1,4), (7,0,4), (3,2,4), (7,1,4), (5,0,1), (5,0,5), (5,0,2), (6,0,5), (6,0,1), (6,1,5), (6,0,2), (0,0,6), (6,1,2), (1,0,6), (6,0,3), (2,0,6), (6,1,3), (7,0,5), (5,0,4), (7,1,5), (5,1,4), (1,2,6), (6,0,4), (2,2,6), (6,1,4), (8,0,1), (5,2,4), (8,0,2), (7,0,1), (8,1,2), (7,0,2), (8,0,3), (7,1,2), (8,1,3), (7,0,3), (9,0,1), (7,1,3), (9,0,2), (6,0,5), (8,0,4)]
private lemma wc0_len : wc0.length = 100 := rfl
private theorem wc0_ok : checkFrom 0 wc0 = true := by decide +kernel

private def wc1 : List (ℕ × ℕ × ℕ) := [(6,1,5), (9,0,3), (7,0,4), (9,1,3), (7,1,4), (9,2,2), (4,0,6), (8,2,4), (4,1,6), (9,0,4), (7,2,4), (9,1,4), (6,3,5), (8,3,4), (4,2,6), (8,0,5), (7,3,4), (8,1,5), (7,0,5), (6,7,4), (7,1,5), (9,4,1), (5,6,2), (8,2,5), (6,4,5), (9,0,5), (5,0,6), (9,1,5), (5,1,6), (8,3,5), (6,0,6), (2,6,6), (6,1,6), (10,0,1), (5,2,6), (10,0,2), (6,5,5), (1,0,7), (0,0,7), (10,0,3), (0,1,7), (10,1,3), (1,0,7), (10,2,2), (1,1,7), (1,2,7), (2,0,7), (10,0,4), (2,1,7), (3,0,7), (7,0,6), (4,0,7), (7,1,6), (4,1,7), (2,2,7), (10,2,4), (1,3,7), (9,0,6), (7,2,6), (9,1,6), (2,3,7), (5,0,7), (4,6,6), (10,0,5), (8,0,1), (10,1,5), (8,0,2), (8,7,4), (8,1,2), (5,2,7), (8,0,3), (10,2,5), (8,1,3), (7,0,7), (8,2,2), (7,1,7), (7,4,6), (10,3,5), (8,0,4), (2,8,6), (8,1,4), (7,2,7), (5,6,6), (9,4,6), (9,0,1), (10,5,4), (9,0,2), (7,3,7), (9,1,2), (10,4,5), (9,0,3), (10,6,2), (9,1,3), (1,6,7), (8,0,5), (10,0,6), (8,1,5), (10,1,6), (9,0,4), (7,4,7)]
private lemma wc1_len : wc1.length = 100 := rfl
private theorem wc1_ok : checkFrom 100 wc1 = true := by decide +kernel

private def wc2 : List (ℕ × ℕ × ℕ) := [(9,1,4), (10,5,5), (8,2,5), (11,0,1), (9,3,3), (12,0,1), (9,2,4), (12,0,2), (8,3,5), (11,0,3), (9,4,1), (12,0,3), (9,3,4), (12,1,3), (9,0,5), (12,2,2), (9,1,5), (11,0,4), (7,7,6), (12,0,4), (8,4,5), (9,0,7), (9,2,5), (9,1,7), (9,4,4), (11,2,4), (8,0,6), (12,2,4), (8,1,6), (9,2,7), (5,8,6), (11,3,4), (8,5,5), (11,0,5), (8,2,6), (12,0,5), (9,5,4), (12,1,5), (8,7,3), (10,8,2), (8,3,6), (11,2,5), (9,6,2), (12,2,5), (6,9,5), (12,4,4), (9,0,6), (11,3,5), (9,1,6), (12,3,5), (8,6,5), (10,6,6), (8,4,6), (3,8,7), (9,2,6), (11,5,4), (6,11,1), (12,5,4), (9,7,3), (10,0,7), (10,0,1), (10,1,7), (10,0,2), (0,0,8), (10,1,2), (11,0,6), (10,0,3), (12,0,6), (10,1,3), (12,1,6), (1,0,8), (0,2,8), (1,1,8), (11,2,6), (10,0,4), (12,2,6), (10,1,4), (13,0,1), (1,2,8), (13,0,2), (10,3,3), (13,1,2), (10,2,4), (13,0,3), (1,3,8), (13,1,3), (10,4,1), (13,2,2), (10,3,4), (5,0,8), (10,0,5), (13,0,4), (10,1,5), (13,1,4), (3,0,8), (3,9,7), (3,1,8), (5,2,8), (4,0,8), (13,2,4)]
private lemma wc2_len : wc2.length = 100 := rfl
private theorem wc2_ok : checkFrom 200 wc2 = true := by decide +kernel

private def wc3 : List (ℕ × ℕ × ℕ) := [(4,1,8), (7,0,8), (3,2,8), (7,1,8), (10,3,5), (13,3,4), (4,2,8), (13,0,5), (3,3,8), (13,1,5), (9,0,7), (12,8,2), (9,1,7), (14,0,1), (9,7,6), (14,0,2), (10,4,5), (14,1,2), (5,0,8), (14,0,3), (5,1,8), (14,1,3), (10,0,6), (14,2,2), (10,1,6), (9,8,7), (5,2,8), (14,0,4), (10,5,5), (11,0,7), (10,2,6), (12,0,7), (5,3,8), (12,1,7), (10,7,3), (14,2,4), (10,3,6), (11,2,7), (1,7,8), (13,0,6), (8,9,5), (13,1,6), (7,0,8), (14,0,5), (7,1,8), (14,1,5), (10,6,5), (13,2,6), (10,4,6), (9,0,8), (7,2,8), (9,1,8), (8,11,1), (13,3,6), (4,6,8), (11,4,7), (7,3,8), (9,2,8), (10,7,5), (13,7,4), (10,5,6), (7,11,7), (3,7,8), (9,3,8), (10,8,1), (13,4,6), (9,6,7), (11,5,7), (7,4,8), (14,4,5), (10,8,3), (14,6,2), (8,9,6), (3,13,7), (5,6,8), (14,0,6), (6,16,1), (14,1,6), (10,6,6), (11,9,5), (7,5,8), (14,5,5), (8,11,5), (14,2,6), (9,12,3), (15,0,1), (10,0,7), (15,0,2), (10,1,7), (15,1,2), (10,7,6), (15,0,3), (9,9,6), (15,1,3), (10,2,7), (15,2,2), (6,15,6), (11,7,7), (7,6,8), (15,0,4)]
private lemma wc3_len : wc3.length = 100 := rfl
private theorem wc3_ok : checkFrom 300 wc3 = true := by decide +kernel

private def wc4 : List (ℕ × ℕ × ℕ) := [(11,0,1), (15,1,4), (11,0,2), (13,0,7), (12,0,1), (13,1,7), (12,0,2), (15,2,4), (12,1,2), (0,9,8), (12,0,3), (13,2,7), (12,1,3), (15,3,4), (11,0,4), (15,0,5), (11,1,4), (15,1,5), (12,0,4), (14,8,2), (12,1,4), (11,11,5), (11,2,4), (15,2,5), (12,3,3), (15,4,4), (12,2,4), (11,12,5), (11,3,4), (15,3,5), (11,0,5), (14,6,6), (11,1,5), (11,8,7), (12,0,5), (12,8,7), (12,1,5), (15,5,4), (9,0,8), (14,0,7), (9,1,8), (14,1,7), (12,2,5), (15,6,2), (11,3,5), (9,13,7), (9,2,8), (15,0,6), (12,3,5), (15,1,6), (10,10,4), (0,11,8), (9,3,8), (14,3,7), (10,7,7), (16,0,1), (11,4,5), (16,0,2), (11,6,2), (12,0,8), (12,4,5), (16,0,3), (11,0,6), (16,1,3), (11,1,6), (16,2,2), (12,0,6), (17,0,1), (12,1,6), (18,0,1), (11,2,6), (18,0,2), (12,5,5), (17,0,3), (12,2,6), (18,0,3), (11,3,6), (18,1,3), (12,7,3), (18,2,2), (12,3,6), (17,0,4), (11,7,4), (18,0,4), (10,12,5), (16,0,5), (11,6,5), (16,1,5), (11,4,6), (17,2,4), (12,6,5), (18,2,4), (12,4,6), (16,2,5), (9,6,8), (17,3,4), (10,14,1), (17,0,5), (11,7,5), (18,0,5)]
private lemma wc4_len : wc4.length = 100 := rfl
private theorem wc4_ok : checkFrom 400 wc4 = true := by decide +kernel

private def wc5 : List (ℕ × ℕ × ℕ) := [(11,5,6), (18,1,5), (12,7,5), (15,6,6), (12,5,6), (17,2,5), (9,7,8), (18,2,5), (12,8,1), (18,4,4), (12,8,2), (15,0,7), (5,12,8), (15,1,7), (10,0,8), (12,6,8), (10,1,8), (16,0,6), (11,6,6), (0,0,9), (0,0,0), (1,0,9), (0,0,9), (2,0,9), (0,1,9), (2,1,9), (11,0,7), (19,0,1), (11,1,7), (19,0,2), (12,0,7), (18,0,6), (12,1,7), (19,0,3), (11,2,7), (4,0,9), (0,3,9), (4,1,9), (12,2,7), (18,2,6), (11,3,7), (19,0,4), (9,8,8), (19,1,4), (12,3,7), (5,0,9), (11,9,1), (6,0,9), (13,0,1), (6,1,9), (13,0,2), (18,7,4), (13,1,2), (5,2,9), (13,0,3), (6,2,9), (13,1,3), (19,0,5), (13,2,2), (19,1,5), (0,5,9), (6,3,9), (13,0,4), (12,8,8), (13,1,4), (19,2,5), (11,8,6), (14,0,8), (13,3,3), (14,1,8), (13,2,4), (19,3,5), (3,21,4), (6,4,9), (5,0,9), (14,2,8), (5,1,9), (1,6,9), (13,0,5), (19,5,4), (13,1,5), (16,0,7), (5,2,9), (16,1,7), (9,9,8), (6,5,9), (13,2,5), (18,6,6), (5,3,9), (19,0,6), (0,7,9), (19,1,6), (13,3,5), (17,0,7), (11,7,7), (18,0,7), (11,12,2), (18,1,7), (7,0,9), (18,7,6)]
private lemma wc5_len : wc5.length = 100 := rfl
private theorem wc5_ok : checkFrom 500 wc5 = true := by decide +kernel

private def wc6 : List (ℕ × ℕ × ℕ) := [(7,1,9), (17,2,7), (11,11,4), (18,2,7), (13,4,5), (9,0,9), (7,2,9), (9,1,9), (11,9,6), (18,3,7), (13,0,6), (15,13,2), (13,1,6), (9,2,9), (9,10,8), (19,4,6), (13,5,5), (18,9,2), (13,2,6), (9,3,9), (14,0,1), (18,4,7), (14,0,2), (14,6,8), (14,1,2), (19,7,5), (14,0,3), (19,5,6), (14,1,3), (18,9,4), (14,2,2), (9,4,9), (9,12,8), (18,5,7), (14,0,4), (14,7,8), (14,1,4), (16,6,7), (11,10,6), (15,0,8), (14,3,3), (15,1,8), (14,2,4), (10,0,9), (9,20,2), (10,1,9), (14,4,1), (15,2,8), (14,3,4), (17,6,7), (14,0,5), (10,2,9), (14,1,5), (19,0,7), (11,0,8), (19,1,7), (11,1,8), (10,3,9), (12,0,8), (18,10,4), (12,1,8), (19,2,7), (11,2,8), (18,7,7), (14,3,5), (15,4,8), (12,2,8), (19,3,7), (11,3,8), (10,4,9), (12,14,5), (14,8,8), (12,3,8), (9,7,9), (13,0,7), (19,9,2), (13,1,7), (15,5,8), (14,6,2), (19,4,7), (11,4,8), (10,5,9), (14,0,6), (12,13,8), (14,1,6), (16,8,7), (11,13,6), (19,9,4), (13,3,7), (0,0,0), (14,2,6), (19,5,7), (11,5,8), (19,8,6), (9,0,9), (15,6,8), (9,1,9), (17,8,7), (0,10,9), (10,6,9)]
private lemma wc6_len : wc6.length = 100 := rfl
private theorem wc6_ok : checkFrom 600 wc6 = true := by decide +kernel

private def wc7 : List (ℕ × ℕ × ℕ) := [(13,4,7), (10,22,2), (9,2,9), (19,9,5), (9,15,8), (19,10,2), (14,6,5), (20,0,1), (9,3,9), (20,0,2), (11,6,8), (20,1,2), (13,5,7), (20,0,3), (12,6,8), (12,0,9), (0,12,9), (12,1,9), (14,7,5), (18,11,6), (9,4,9), (20,0,4), (11,7,8), (18,0,8), (14,8,1), (18,1,8), (12,7,8), (20,3,3), (11,15,6), (20,2,4), (13,6,7), (18,2,8), (9,5,9), (21,0,1), (5,18,8), (21,0,2), (13,11,1), (20,0,5), (14,6,6), (21,0,3), (0,0,0), (21,1,3), (13,7,7), (21,2,2), (7,9,9), (20,2,5), (14,0,7), (21,0,4), (14,1,7), (21,1,4), (9,6,9), (20,3,5), (3,20,8), (21,3,3), (14,2,7), (21,2,4), (13,9,6), (19,8,7), (11,8,8), (21,4,1), (14,3,7), (21,3,4), (9,7,9), (21,0,5), (15,0,1), (21,1,5), (15,0,2), (18,14,6), (15,1,2), (20,0,6), (15,0,3), (20,1,6), (15,1,3), (21,4,4), (15,2,2), (20,5,5), (5,20,8), (20,2,6), (15,0,4), (18,6,8), (15,1,4), (19,0,8), (9,17,8), (19,1,8), (15,3,3), (21,5,4), (15,2,4), (13,0,9), (0,15,9), (13,1,9), (15,4,1), (21,6,2), (15,3,4), (20,6,5), (15,0,5), (21,0,6), (15,1,5), (21,1,6), (9,8,9), (19,9,7)]
private lemma wc7_len : wc7.length = 100 := rfl
private theorem wc7_ok : checkFrom 700 wc7 = true := by decide +kernel

private def wc8 : List (ℕ × ℕ × ℕ) := [(11,9,8), (13,3,9), (13,0,8), (21,2,6), (13,1,8), (20,7,5), (11,17,6), (19,4,8), (15,3,5), (21,3,6), (13,2,8), (20,8,1), (3,21,8), (13,4,9), (14,7,7), (21,7,4), (13,3,8), (22,0,1), (11,18,2), (22,0,2), (15,4,5), (22,1,2), (15,6,2), (22,0,3), (1,25,2), (22,1,3), (15,0,6), (22,2,2), (15,1,6), (19,10,7), (11,10,8), (22,0,4), (15,5,5), (20,0,7), (15,2,6), (20,1,7), (5,21,8), (22,3,3), (15,7,3), (22,2,4), (15,3,6), (20,2,7), (11,11,8), (22,4,1), (14,12,5), (22,3,4), (15,7,4), (22,0,5), (11,12,8), (22,1,5), (15,6,5), (21,6,6), (15,4,6), (20,9,1), (9,18,8), (22,2,5), (14,14,1), (22,4,4), (13,6,8), (21,0,7), (11,20,2), (21,1,7), (15,7,5), (21,7,6), (15,5,6), (23,0,1), (0,17,9), (23,0,2), (15,8,1), (23,1,2), (13,7,8), (23,0,3), (11,20,4), (23,1,3), (14,0,8), (23,2,2), (14,1,8), (19,13,7), (11,13,8), (23,0,4), (6,25,3), (23,1,4), (14,2,8), (20,9,5), (5,22,8), (23,3,3), (14,14,5), (24,0,1), (14,3,8), (24,0,2), (15,0,7), (24,1,2), (15,1,7), (24,0,3), (15,7,6), (23,0,5), (9,20,8), (23,1,5), (15,2,7), (22,7,4)]
private lemma wc8_len : wc8.length = 100 := rfl
private theorem wc8_ok : checkFrom 800 wc8 = true := by decide +kernel

private def wc9 : List (ℕ × ℕ × ℕ) := [(14,4,8), (24,0,4), (9,24,6), (24,1,4), (16,0,1), (23,4,4), (16,0,2), (24,3,3), (16,1,2), (24,2,4), (16,0,3), (21,10,2), (16,1,3), (24,4,1), (12,0,9), (24,3,4), (12,1,9), (24,0,5), (16,0,4), (24,1,5), (16,1,4), (23,4,5), (12,2,9), (23,6,2), (16,3,3), (25,0,1), (16,2,4), (25,0,2), (17,0,1), (25,1,2), (17,0,2), (25,0,3), (18,0,1), (25,1,3), (18,0,2), (26,0,1), (18,1,2), (26,0,2), (18,0,3), (25,0,4), (18,1,3), (26,0,3), (17,0,4), (22,0,7), (17,1,4), (22,1,7), (18,0,4), (25,2,4), (18,1,4), (26,0,4), (17,2,4), (26,1,4), (18,3,3), (25,3,4), (18,2,4), (25,0,5), (17,3,4), (25,1,5), (17,0,5), (21,13,2), (17,1,5), (20,0,8), (18,0,5), (20,1,8), (18,1,5), (26,0,5), (16,0,6), (26,1,5), (16,1,6), (20,2,8), (18,2,5), (23,8,2), (17,3,5), (27,0,1), (16,2,6), (27,0,2), (18,3,5), (17,0,9), (16,7,3), (27,0,3), (16,3,6), (27,1,3), (12,7,9), (27,2,2), (17,4,5), (17,2,9), (17,6,2), (27,0,4), (18,4,5), (27,1,4), (17,0,6), (23,0,7), (17,1,6), (23,1,7), (18,0,6), (27,2,4), (18,1,6), (28,0,1), (17,2,6), (28,0,2)]
private lemma wc9_len : wc9.length = 100 := rfl
private theorem wc9_ok : checkFrom 900 wc9 = true := by decide +kernel

private def wc10 : List (ℕ × ℕ × ℕ) := [(18,5,5), (28,1,2), (18,2,6), (28,0,3), (17,3,6), (28,1,3), (18,7,3), (28,2,2), (18,3,6), (26,7,3), (17,7,4), (28,0,4), (14,15,7), (24,0,7), (17,6,5), (24,1,7), (17,4,6), (28,3,3), (15,0,8), (28,2,4), (15,1,8), (24,2,7), (16,6,6), (28,4,1), (8,27,3), (28,3,4), (15,2,8), (28,0,5), (17,5,6), (28,1,5), (16,0,7), (0,0,10), (16,1,7), (1,0,10), (0,0,10), (27,0,6), (0,1,10), (19,0,9), (1,0,10), (19,1,9), (1,1,10), (1,2,10), (2,0,10), (27,2,6), (2,1,10), (3,0,10), (1,2,10), (4,0,10), (19,0,1), (4,1,10), (19,0,2), (25,0,7), (19,1,2), (25,1,7), (19,0,3), (4,2,10), (19,1,3), (5,0,10), (18,0,7), (28,0,6), (18,1,7), (26,0,7), (19,0,4), (26,1,7), (19,1,4), (5,2,10), (4,0,10), (28,2,6), (4,1,10), (7,0,10), (19,2,4), (22,0,8), (18,3,7), (22,1,8), (4,2,10), (26,3,7), (19,3,4), (7,2,10), (19,0,5), (22,2,8), (19,1,5), (24,7,7), (16,10,2), (7,3,10), (18,4,7), (22,3,8), (5,0,10), (26,4,7), (5,1,10), (25,5,7), (6,0,10), (27,6,6), (6,1,10), (19,6,9), (5,2,10), (7,4,10), (18,5,7), (22,4,8), (6,2,10), (27,0,7)]
private lemma wc10_len : wc10.length = 100 := rfl
private theorem wc10_ok : checkFrom 1000 wc10 = true := by decide +kernel

private def wc11 : List (ℕ × ℕ × ℕ) := [(5,3,10), (27,1,7), (0,7,10), (4,6,10), (6,3,10), (19,7,9), (19,6,2), (8,0,10), (18,9,5), (8,1,10), (19,0,6), (26,9,5), (19,1,6), (27,3,7), (18,6,7), (8,2,10), (6,4,10), (9,0,10), (19,2,6), (23,0,8), (18,11,1), (23,1,8), (4,6,10), (28,0,7), (19,3,6), (28,1,7), (18,7,7), (23,2,8), (6,5,10), (26,7,7), (14,0,9), (28,2,7), (14,1,9), (23,3,8), (19,6,5), (0,8,10), (19,4,6), (28,3,7), (14,2,9), (22,7,8), (18,9,6), (24,0,8), (5,6,10), (24,1,8), (14,3,9), (23,4,8), (6,6,10), (16,22,7), (19,5,6), (24,2,8), (18,11,5), (4,8,10), (19,8,1), (17,10,9), (5,7,10), (10,0,10), (14,4,9), (10,1,10), (16,0,8), (24,9,7), (16,1,8), (28,5,7), (18,8,7), (10,2,10), (15,9,8), (26,8,7), (16,2,8), (24,4,8), (14,5,9), (10,3,10), (4,8,10), (17,12,9), (16,3,8), (9,6,10), (19,0,7), (23,6,8), (19,1,7), (0,9,10), (19,7,6), (25,0,8), (0,9,10), (25,1,8), (17,0,8), (19,9,9), (17,1,8), (9,7,10), (18,0,8), (25,2,8), (18,1,8), (26,0,8), (17,2,8), (26,1,8), (15,19,1), (25,3,8), (18,2,8), (24,16,1), (17,3,8), (26,2,8), (14,7,9), (28,11,4)]
private lemma wc11_len : wc11.length = 100 := rfl
private theorem wc11_ok : checkFrom 1100 wc11 = true := by decide +kernel

private def wc12 : List (ℕ × ℕ × ℕ) := [(18,3,8), (24,11,7), (16,14,6), (26,3,8), (18,9,7), (25,4,8), (9,0,10), (26,9,7), (9,1,10), (24,7,8), (0,10,10), (10,6,10), (18,4,8), (19,10,9), (9,2,10), (26,4,8), (14,22,5), (20,0,9), (2,10,10), (20,1,9), (9,3,10), (9,8,10), (0,11,10), (29,0,1), (18,5,8), (29,0,2), (16,7,8), (27,0,8), (0,12,10), (29,0,3), (19,6,7), (29,1,3), (9,4,10), (29,2,2), (14,8,9), (27,2,8), (6,9,10), (30,0,1), (17,6,8), (30,0,2), (18,16,1), (30,1,2), (18,6,8), (30,0,3), (9,5,10), (30,1,3), (18,11,7), (30,2,2), (19,12,3), (29,4,1), (17,7,8), (30,0,4), (18,12,7), (29,0,5), (18,7,8), (29,1,5), (19,9,6), (30,3,3), (0,13,10), (30,2,4), (4,12,10), (29,2,5), (9,6,10), (30,4,1), (14,21,7), (30,3,4), (6,10,10), (30,0,5), (11,25,6), (30,1,5), (0,14,10), (4,13,10), (19,12,5), (20,6,9), (15,0,9), (30,2,5), (15,1,9), (30,4,4), (19,8,7), (29,4,5), (5,12,10), (30,3,5), (10,0,10), (27,6,8), (10,1,10), (29,0,6), (17,8,8), (29,1,6), (15,3,9), (30,5,4), (10,2,10), (29,5,5), (9,27,8), (29,2,6), (18,14,7), (31,0,1), (10,3,10), (31,0,2), (19,11,6), (30,0,6)]
private lemma wc12_len : wc12.length = 100 := rfl
private theorem wc12_ok : checkFrom 1200 wc12 = true := by decide +kernel

private def wc13 : List (ℕ × ℕ × ℕ) := [(15,4,9), (31,0,3), (19,0,8), (31,1,3), (19,1,8), (31,2,2), (14,10,9), (32,0,1), (10,4,10), (32,0,2), (19,2,8), (32,1,2), (15,5,9), (32,0,3), (6,13,10), (32,1,3), (19,3,8), (32,2,2), (14,11,9), (30,7,4), (10,5,10), (32,0,4), (5,14,10), (32,1,4), (14,12,9), (31,0,5), (6,14,10), (22,0,9), (19,4,8), (22,1,9), (15,6,9), (27,8,8), (18,9,8), (31,2,5), (16,10,8), (14,0,10), (15,22,3), (32,0,5), (10,6,10), (32,1,5), (19,5,8), (22,3,9), (15,7,9), (14,2,10), (19,15,5), (32,2,5), (16,11,8), (32,4,4), (18,18,1), (29,0,7), (10,7,10), (29,1,7), (9,9,10), (22,4,9), (14,13,9), (30,6,6), (6,15,10), (31,0,6), (19,6,8), (31,1,6), (18,19,1), (14,4,10), (18,10,8), (30,0,7), (16,20,2), (30,1,7), (14,14,9), (30,7,6), (19,12,7), (32,0,6), (19,7,8), (32,1,6), (12,20,9), (14,5,10), (18,11,8), (23,0,9), (17,12,8), (23,1,9), (15,8,9), (10,13,10), (18,12,8), (31,6,5), (9,10,10), (23,2,9), (13,25,5), (30,9,2), (10,8,10), (29,5,7), (17,20,2), (23,3,9), (18,19,5), (14,6,10), (19,17,1), (32,6,5), (9,11,10), (32,4,6), (14,15,9), (24,0,9), (19,13,7), (24,1,9)]
private lemma wc13_len : wc13.length = 100 := rfl
private theorem wc13_ok : checkFrom 1300 wc13 = true := by decide +kernel

private def wc14 : List (ℕ × ℕ × ℕ) := [(9,12,10), (23,4,9), (18,17,7), (14,7,10), (18,20,4), (24,2,9), (19,8,8), (15,0,10), (20,0,1), (15,1,10), (20,0,2), (24,3,9), (20,1,2), (23,5,9), (20,0,3), (33,0,1), (20,1,3), (33,0,2), (20,2,2), (33,1,2), (15,9,9), (33,0,3), (20,0,4), (33,1,3), (20,1,4), (33,2,2), (12,0,10), (30,10,4), (12,1,10), (33,0,4), (20,2,4), (33,1,4), (12,21,9), (32,0,7), (12,2,10), (25,0,9), (20,3,4), (25,1,9), (20,0,5), (14,8,10), (20,1,5), (32,2,7), (18,0,9), (25,2,9), (18,1,9), (33,0,5), (20,2,5), (33,1,5), (20,4,4), (25,3,9), (18,2,9), (27,13,8), (20,3,5), (33,2,5), (19,17,6), (33,4,4), (18,3,9), (28,20,2), (10,10,10), (33,3,5), (21,0,1), (25,4,9), (21,0,2), (15,6,10), (21,1,2), (24,7,9), (21,0,3), (33,5,4), (21,1,3), (28,20,4), (20,0,6), (33,4,5), (20,1,6), (25,5,9), (21,0,4), (15,7,10), (21,1,4), (34,0,1), (20,2,6), (34,0,2), (21,3,3), (34,1,2), (21,2,4), (34,0,3), (20,3,6), (34,1,3), (21,4,1), (35,0,1), (21,3,4), (36,0,1), (21,0,5), (36,0,2), (21,1,5), (35,0,3), (20,6,5), (36,0,3), (20,4,6), (36,1,3), (21,2,5), (36,2,2)]
private lemma wc14_len : wc14.length = 100 := rfl
private theorem wc14_ok : checkFrom 1400 wc14 = true := by decide +kernel

private def wc15 : List (ℕ × ℕ × ℕ) := [(21,4,4), (35,0,4), (16,17,8), (36,0,4), (21,3,5), (36,1,4), (20,7,5), (34,0,5), (20,5,6), (34,1,5), (18,7,9), (36,2,4), (21,5,4), (35,4,1), (20,8,2), (34,2,5), (21,4,5), (35,0,5), (21,6,2), (36,0,5), (19,20,4), (36,1,5), (21,0,6), (14,11,10), (21,1,6), (35,2,5), (20,6,6), (36,2,5), (21,5,5), (36,4,4), (21,2,6), (35,3,5), (16,22,6), (36,3,5), (20,0,7), (34,6,2), (20,1,7), (32,8,7), (20,7,6), (34,0,6), (15,15,9), (33,0,7), (20,2,7), (33,1,7), (5,20,10), (36,4,5), (21,6,5), (34,2,6), (20,3,7), (35,0,6), (9,17,10), (36,0,6), (0,21,10), (36,1,6), (20,9,1), (33,3,7), (20,9,2), (35,2,6), (19,0,9), (36,2,6), (19,1,9), (32,0,8), (16,23,6), (32,1,8), (21,8,1), (36,3,6), (19,2,9), (33,4,7), (20,9,4), (32,2,8), (13,0,10), (36,7,4), (13,1,10), (37,0,1), (20,8,6), (37,0,2), (18,21,7), (37,1,2), (13,2,10), (37,0,3), (19,21,4), (37,1,3), (15,16,9), (37,2,2), (13,3,10), (35,7,5), (21,0,7), (37,0,4), (21,1,7), (37,1,4), (20,6,7), (35,8,1), (3,32,8), (37,3,3), (21,2,7), (37,2,4), (13,4,10), (33,6,7), (20,10,4), (37,4,1)]
private lemma wc15_len : wc15.length = 100 := rfl
private theorem wc15_ok : checkFrom 1500 wc15 = true := by decide +kernel

private def wc16 : List (ℕ × ℕ × ℕ) := [(21,3,7), (37,3,4), (20,7,7), (37,0,5), (20,12,2), (37,1,5), (21,9,1), (36,6,6), (13,5,10), (33,7,7), (20,11,4), (37,2,5), (21,4,7), (35,0,7), (19,6,9), (36,0,7), (20,9,6), (36,1,7), (18,10,9), (36,7,6), (21,9,4), (35,2,7), (9,18,10), (36,2,7), (21,5,7), (37,5,4), (13,6,10), (35,3,7), (22,0,1), (36,3,7), (22,0,2), (37,6,2), (22,1,2), (35,9,1), (22,0,3), (37,0,6), (22,1,3), (37,1,6), (22,2,2), (35,4,7), (17,20,8), (36,4,7), (22,0,4), (37,2,6), (22,1,4), (33,8,7), (20,10,6), (37,7,3), (22,3,3), (37,3,6), (22,2,4), (35,5,7), (5,22,10), (36,5,7), (22,4,1), (37,7,4), (22,3,4), (32,13,7), (22,0,5), (37,6,5), (22,1,5), (37,4,6), (20,0,8), (35,9,5), (20,1,8), (32,8,8), (22,2,5), (36,10,2), (22,4,4), (33,0,8), (20,2,8), (33,1,8), (22,3,5), (37,5,6), (13,8,10), (35,11,1), (20,3,8), (33,2,8), (21,11,5), (37,8,2), (22,5,4), (35,7,7), (5,23,10), (33,3,8), (22,4,5), (34,9,6), (22,6,2), (33,9,7), (20,4,8), (35,11,4), (22,0,6), (37,6,6), (22,1,6), (35,10,5), (20,13,6), (33,4,8), (22,5,5), (36,9,6), (22,2,6), (37,0,7)]
private lemma wc16_len : wc16.length = 100 := rfl
private theorem wc16_ok : checkFrom 1600 wc16 = true := by decide +kernel

private def wc17 : List (ℕ × ℕ × ℕ) := [(20,5,8), (37,1,7), (22,7,3), (37,7,6), (22,3,6), (35,11,5), (20,14,6), (37,2,7), (18,15,9), (30,20,4), (22,7,4), (35,12,5), (16,25,2), (37,3,7), (21,0,8), (34,10,6), (21,1,8), (35,8,7), (20,6,8), (36,8,7), (12,25,9), (37,9,2), (21,2,8), (35,14,1), (23,0,1), (37,4,7), (23,0,2), (38,0,1), (23,1,2), (38,0,2), (23,0,3), (34,0,8), (23,1,3), (38,0,3), (23,2,2), (38,1,3), (20,15,6), (38,2,2), (23,0,4), (34,2,8), (23,1,4), (38,0,4), (5,24,10), (36,0,8), (23,3,3), (36,1,8), (23,2,4), (30,0,9), (17,22,8), (30,1,9), (23,4,1), (36,2,8), (23,3,4), (38,4,1), (23,0,5), (21,0,10), (23,1,5), (38,0,5), (22,7,6), (38,1,5), (19,20,8), (30,3,9), (23,2,5), (21,2,10), (23,4,4), (38,2,5), (20,8,8), (38,4,4), (24,0,1), (21,3,10), (24,0,2), (38,3,5), (24,1,2), (30,4,9), (24,0,3), (37,11,4), (24,1,3), (33,14,7), (24,2,2), (38,5,4), (23,4,5), (21,4,10), (24,0,4), (38,4,5), (24,1,4), (30,5,9), (23,0,6), (34,6,8), (23,1,6), (38,0,6), (24,2,4), (38,1,6), (23,5,5), (21,5,10), (23,2,6), (38,5,5), (24,3,4), (38,2,6), (24,0,5), (36,6,8)]
private lemma wc17_len : wc17.length = 100 := rfl
private theorem wc17_ok : checkFrom 1700 wc17 = true := by decide +kernel

private def wc18 : List (ℕ × ℕ × ℕ) := [(24,1,5), (38,7,3), (9,23,10), (38,3,6), (22,9,5), (31,0,9), (24,2,5), (31,1,9), (24,4,4), (38,7,4), (23,6,5), (21,6,10), (24,3,5), (31,2,9), (20,17,6), (38,4,6), (22,11,1), (32,0,9), (21,8,8), (32,1,9), (24,5,4), (34,17,1), (23,7,5), (21,7,10), (24,4,5), (32,2,9), (24,6,2), (37,0,8), (23,8,1), (37,1,8), (24,0,6), (32,3,9), (24,1,6), (38,8,2), (23,8,3), (37,2,8), (24,5,5), (38,8,3), (24,2,6), (22,0,10), (15,22,9), (22,1,10), (23,6,6), (32,4,9), (25,0,1), (38,6,6), (25,0,2), (22,2,10), (25,1,2), (35,14,7), (25,0,3), (30,8,9), (25,1,3), (38,0,7), (25,2,2), (38,1,7), (24,4,6), (38,7,6), (25,0,4), (21,8,10), (25,1,4), (38,2,7), (9,24,10), (33,12,8), (26,0,1), (22,4,10), (26,0,2), (38,3,7), (26,1,2), (37,15,5), (26,0,3), (37,14,6), (26,1,3), (32,6,9), (25,0,5), (38,9,2), (25,1,5), (22,5,10), (26,0,4), (38,4,7), (26,1,4), (36,15,7), (22,0,8), (37,6,8), (22,1,8), (32,7,9), (26,2,4), (23,0,10), (25,3,5), (23,1,10), (22,2,8), (38,5,7), (26,3,4), (38,8,6), (26,0,5), (39,0,1), (26,1,5), (39,0,2), (24,7,6), (39,1,2)]
private lemma wc18_len : wc18.length = 100 := rfl
private theorem wc18_ok : checkFrom 1800 wc18 = true := by decide +kernel

private def wc19 : List (ℕ × ℕ × ℕ) := [(25,4,5), (39,0,3), (26,2,5), (39,1,3), (26,4,4), (39,2,2), (25,0,6), (22,7,10), (25,1,6), (39,0,4), (5,26,10), (39,1,4), (25,5,5), (23,4,10), (25,2,6), (39,3,3), (26,5,4), (39,2,4), (20,0,9), (36,10,8), (20,1,9), (39,4,1), (26,6,2), (39,3,4), (23,12,3), (39,0,5), (26,0,6), (39,1,5), (26,1,6), (38,11,4), (25,6,5), (37,8,8), (20,3,9), (39,2,5), (26,2,6), (39,4,4), (22,16,1), (36,12,8), (22,6,8), (39,3,5), (27,0,1), (30,12,9), (27,0,2), (23,6,10), (27,1,2), (38,11,5), (27,0,3), (25,0,10), (27,1,3), (25,1,10), (17,0,10), (39,4,5), (17,1,10), (39,6,2), (27,0,4), (25,2,10), (27,1,4), (40,0,1), (17,2,10), (40,0,2), (27,3,3), (40,1,2), (27,2,4), (40,0,3), (17,3,10), (40,1,3), (27,4,1), (40,2,2), (27,3,4), (39,7,3), (27,0,5), (40,0,4), (27,1,5), (40,1,4), (20,6,9), (35,20,5), (17,4,10), (40,3,3), (23,0,8), (40,2,4), (23,1,8), (38,0,8), (26,6,6), (38,1,8), (27,3,5), (40,3,4), (23,2,8), (40,0,5), (28,0,1), (40,1,5), (28,0,2), (23,8,10), (28,1,2), (39,7,5), (28,0,3), (27,0,10), (28,1,3), (35,0,9), (28,2,2), (36,0,9)]
private lemma wc19_len : wc19.length = 100 := rfl
private theorem wc19_ok : checkFrom 1900 wc19 = true := by decide +kernel

private def wc20 : List (ℕ × ℕ × ℕ) := [(0,34,9), (36,1,9), (28,0,4), (27,2,10), (28,1,4), (41,0,1), (17,6,10), (41,0,2), (28,3,3), (41,1,2), (28,2,4), (41,0,3), (26,9,2), (41,1,3), (28,4,1), (41,2,2), (28,3,4), (33,23,3), (28,0,5), (41,0,4), (28,1,5), (39,0,7), (24,0,8), (39,1,7), (24,1,8), (41,3,3), (28,2,5), (41,2,4), (28,4,4), (39,2,7), (24,2,8), (41,4,1), (28,3,5), (41,3,4), (23,6,8), (41,0,5), (24,3,8), (41,1,5), (27,7,5), (40,7,4), (28,5,4), (39,9,1), (26,10,2), (41,2,5), (28,4,5), (41,4,4), (28,6,2), (39,4,7), (24,4,8), (41,3,5), (28,0,6), (27,6,10), (28,1,6), (35,6,9), (17,8,10), (0,0,11), (28,5,5), (1,0,11), (0,0,11), (2,0,11), (0,1,11), (2,1,11), (1,0,11), (0,2,11), (1,1,11), (1,2,11), (27,0,7), (41,0,6), (27,1,7), (3,0,11), (19,0,10), (4,0,11), (19,1,10), (4,1,11), (27,2,7), (41,2,6), (1,3,11), (3,2,11), (19,2,10), (4,2,11), (27,3,7), (5,0,11), (23,8,8), (40,0,7), (19,3,10), (40,1,7), (3,0,11), (41,7,4), (3,1,11), (5,2,11), (4,0,11), (40,2,7), (4,1,11), (7,0,11), (3,2,11), (7,1,11), (19,4,10), (40,3,7), (25,0,8), (27,8,10)]
private lemma wc20_len : wc20.length = 100 := rfl
private theorem wc20_ok : checkFrom 2000 wc20 = true := by decide +kernel

private def wc21 : List (ℕ × ℕ × ℕ) := [(25,1,8), (7,2,11), (26,10,6), (41,7,5), (4,3,11), (41,5,6), (25,2,8), (7,3,11), (19,5,10), (40,4,7), (5,0,11), (0,6,11), (5,1,11), (1,6,11), (28,0,7), (2,6,11), (28,1,7), (40,9,4), (26,0,8), (7,4,11), (26,1,8), (40,5,7), (28,2,7), (41,6,6), (5,3,11), (3,6,11), (26,2,8), (4,6,11), (28,3,7), (30,28,4), (1,7,11), (41,0,7), (26,3,8), (41,1,7), (7,0,11), (42,0,1), (7,1,11), (42,0,2), (22,0,9), (42,1,2), (22,1,9), (42,0,3), (7,2,11), (42,1,3), (26,4,8), (42,2,2), (22,2,9), (40,10,4), (7,3,11), (42,0,4), (26,13,6), (42,1,4), (22,3,9), (41,9,2), (25,6,8), (42,3,3), (26,5,8), (42,2,4), (4,7,11), (0,8,11), (7,4,11), (42,4,1), (0,8,11), (42,3,4), (22,4,9), (42,0,5), (5,6,11), (42,1,5), (24,9,8), (41,5,7), (28,6,7), (41,8,6), (7,5,11), (42,2,5), (26,6,8), (42,4,4), (22,5,9), (30,28,6), (5,7,11), (10,0,11), (20,21,8), (10,1,11), (28,7,7), (41,10,2), (28,12,2), (5,8,11), (26,7,8), (10,2,11), (28,12,3), (27,12,10), (7,6,11), (42,4,5), (26,15,6), (10,3,11), (27,0,8), (41,10,4), (27,1,8), (42,0,6), (24,10,8), (42,1,6)]
private lemma wc21_len : wc21.length = 100 := rfl
private theorem wc21_ok : checkFrom 2100 wc21 = true := by decide +kernel

private def wc22 : List (ℕ × ℕ × ℕ) := [(22,22,3), (0,9,11), (27,2,8), (42,5,5), (0,9,11), (42,2,6), (22,7,9), (41,11,4), (27,3,8), (42,7,3), (8,0,11), (40,0,8), (8,1,11), (40,1,8), (5,8,11), (3,9,11), (19,9,10), (10,5,11), (8,2,11), (40,2,8), (27,4,8), (42,6,5), (26,8,8), (42,4,6), (8,3,11), (40,3,8), (28,10,6), (5,9,11), (24,20,2), (40,9,7), (9,0,11), (0,10,11), (9,1,11), (42,7,5), (23,0,9), (42,5,6), (23,1,9), (38,0,9), (9,2,11), (38,1,9), (24,20,4), (42,8,2), (28,0,8), (41,10,6), (28,1,8), (29,0,10), (19,10,10), (29,1,10), (23,3,9), (11,0,11), (28,2,8), (12,0,11), (0,12,11), (12,1,11), (27,11,7), (41,11,6), (28,3,8), (11,2,11), (19,11,10), (41,0,8), (23,4,9), (42,0,7), (27,7,8), (42,1,7), (26,9,8), (12,3,11), (8,6,11), (41,2,8), (28,4,8), (42,2,7), (26,17,6), (29,4,10), (23,5,9), (41,3,8), (25,10,8), (42,3,7), (20,25,6), (12,4,11), (24,0,9), (40,7,8), (24,1,9), (42,9,1), (0,13,11), (29,5,10), (22,9,9), (41,4,8), (24,2,9), (42,4,7), (24,15,8), (12,5,11), (23,6,9), (41,13,6), (24,3,9), (38,6,9), (26,10,8), (42,9,4), (28,16,1), (41,5,8), (28,6,8), (42,5,7)]
private lemma wc22_len : wc22.length = 100 := rfl
private theorem wc22_ok : checkFrom 2200 wc22 = true := by decide +kernel

private def wc23 : List (ℕ × ℕ × ℕ) := [(24,21,4), (29,6,10), (23,7,9), (41,14,6), (24,4,9), (11,6,11), (10,0,11), (12,6,11), (10,1,11), (36,22,8), (28,7,8), (42,9,5), (26,12,8), (29,7,10), (10,2,11), (41,6,8), (24,5,9), (31,0,10), (20,24,8), (31,1,10), (10,3,11), (0,15,11), (7,11,11), (13,0,11), (0,15,11), (13,1,11), (22,11,9), (41,7,8), (7,12,11), (32,0,10), (24,16,8), (32,1,10), (10,4,11), (41,15,6), (24,6,9), (42,12,3), (19,15,10), (32,2,10), (23,8,9), (27,17,10), (27,9,8), (38,8,9), (26,13,8), (32,3,10), (10,5,11), (23,20,10), (24,7,9), (5,15,11), (24,21,6), (13,4,11), (28,14,7), (41,17,2), (3,15,11), (11,8,11), (25,0,9), (32,4,10), (25,1,9), (40,9,8), (7,13,11), (14,0,11), (19,32,4), (14,1,11), (25,2,9), (41,8,8), (25,15,8), (42,8,7), (0,16,11), (14,2,11), (25,3,9), (36,28,2), (27,10,8), (42,14,1), (5,31,10), (14,3,11), (26,0,9), (41,16,6), (26,1,9), (42,14,3), (19,16,10), (13,6,11), (25,4,9), (37,25,2), (26,2,9), (38,9,9), (26,15,8), (14,4,11), (8,10,11), (40,10,8), (26,3,9), (42,0,8), (19,30,8), (42,1,8), (25,5,9), (37,22,8), (3,16,11), (11,9,11), (26,21,4), (42,2,8), (8,11,11), (43,0,1)]
private lemma wc23_len : wc23.length = 100 := rfl
private theorem wc23_ok : checkFrom 2300 wc23 = true := by decide +kernel

private def wc24 : List (ℕ × ℕ × ℕ) := [(26,4,9), (43,0,2), (0,17,11), (43,1,2), (8,12,11), (43,0,3), (9,10,11), (43,1,3), (17,20,10), (43,2,2), (25,6,9), (41,17,6), (26,5,9), (43,0,4), (19,17,10), (43,1,4), (28,19,1), (40,20,2), (28,10,8), (43,3,3), (17,34,4), (43,2,4), (25,7,9), (41,18,2), (24,9,9), (43,4,1), (26,16,8), (43,3,4), (23,12,9), (43,0,5), (20,0,10), (15,0,11), (20,1,10), (15,1,11), (8,13,11), (41,10,8), (28,12,8), (33,0,10), (20,2,10), (33,1,10), (29,0,1), (37,25,6), (29,0,2), (43,3,5), (29,1,2), (33,2,10), (29,0,3), (44,0,1), (29,1,3), (44,0,2), (27,0,9), (44,1,2), (27,1,9), (44,0,3), (29,0,4), (44,1,3), (29,1,4), (44,2,2), (27,2,9), (37,26,6), (29,3,3), (44,0,4), (29,2,4), (44,1,4), (27,3,9), (41,20,2), (29,4,1), (40,0,9), (30,0,1), (40,1,9), (30,0,2), (0,18,11), (30,1,2), (44,4,1), (30,0,3), (40,2,9), (30,1,3), (44,0,5), (30,2,2), (44,1,5), (29,4,4), (40,3,9), (30,0,4), (41,13,8), (30,1,4), (44,2,5), (20,6,10), (44,4,4), (30,3,3), (40,21,4), (30,2,4), (44,3,5), (29,5,4), (40,4,9), (30,4,1), (41,14,8), (30,3,4), (43,7,5), (30,0,5), (34,0,10)]
private lemma wc24_len : wc24.length = 100 := rfl
private theorem wc24_ok : checkFrom 2400 wc24 = true := by decide +kernel

private def wc25 : List (ℕ × ℕ × ℕ) := [(30,1,5), (16,0,11), (29,0,6), (16,1,11), (29,1,6), (40,5,9), (30,2,5), (34,2,10), (30,4,4), (44,0,6), (29,2,6), (36,0,10), (30,3,5), (17,0,11), (29,7,3), (41,0,9), (29,3,6), (41,1,9), (27,7,9), (36,2,10), (30,5,4), (17,2,11), (29,7,4), (41,2,9), (30,4,5), (43,0,7), (30,6,2), (43,1,7), (29,4,6), (41,3,9), (30,0,6), (36,29,4), (30,1,6), (43,2,7), (20,8,10), (44,4,6), (30,5,5), (36,4,10), (30,2,6), (43,3,7), (29,5,6), (41,4,9), (30,7,3), (25,23,10), (30,3,6), (44,7,5), (29,8,2), (44,5,6), (25,12,9), (36,5,10), (30,7,4), (43,4,7), (11,35,4), (41,5,9), (30,6,5), (45,0,1), (30,4,6), (46,0,1), (29,6,6), (46,0,2), (28,22,3), (45,0,3), (26,11,9), (46,0,3), (5,34,10), (46,1,3), (29,0,7), (46,2,2), (29,1,7), (45,0,4), (29,7,6), (46,0,4), (30,8,1), (44,0,7), (29,2,7), (44,1,7), (20,9,10), (45,2,4), (30,8,3), (46,2,4), (29,3,7), (44,2,7), (26,24,6), (45,3,4), (31,0,1), (45,0,5), (31,0,2), (46,0,5), (31,1,2), (46,1,5), (31,0,3), (27,23,10), (31,1,3), (45,2,5), (30,0,7), (37,0,10), (30,1,7), (37,1,10), (31,0,4), (45,3,5)]
private lemma wc25_len : wc25.length = 100 := rfl
private theorem wc25_ok : checkFrom 2500 wc25 = true := by decide +kernel

private def wc26 : List (ℕ × ℕ × ℕ) := [(31,1,4), (46,3,5), (30,2,7), (37,2,10), (31,3,3), (16,8,11), (31,2,4), (45,5,4), (32,0,1), (37,3,10), (32,0,2), (45,4,5), (32,1,2), (46,4,5), (32,0,3), (46,6,2), (32,1,3), (45,0,6), (32,2,2), (46,0,6), (30,4,7), (46,1,6), (32,0,4), (45,5,5), (32,1,4), (45,2,6), (27,10,9), (46,2,6), (32,3,3), (44,6,7), (32,2,4), (45,3,6), (30,5,7), (46,3,6), (32,4,1), (44,11,1), (32,3,4), (45,7,4), (32,0,5), (46,7,4), (32,1,5), (45,6,5), (31,6,2), (45,4,6), (30,9,5), (42,0,9), (31,0,6), (42,1,9), (31,1,6), (44,11,4), (22,0,10), (37,6,10), (22,1,10), (43,0,8), (31,2,6), (43,1,8), (30,11,1), (46,5,6), (22,2,10), (42,3,9), (31,3,6), (43,2,8), (30,7,7), (37,7,10), (22,3,10), (45,8,3), (14,0,11), (43,3,8), (14,1,11), (40,20,8), (32,0,6), (42,4,9), (32,1,6), (45,6,6), (14,2,11), (46,6,6), (22,4,10), (44,8,7), (32,2,6), (43,4,8), (14,3,11), (45,0,7), (32,7,3), (46,0,7), (32,3,6), (46,1,7), (30,11,5), (46,7,6), (22,5,10), (45,2,7), (32,7,4), (46,2,7), (14,4,11), (34,12,10), (29,0,8), (45,3,7), (29,1,8), (46,3,7), (30,8,7), (37,8,10)]
private lemma wc26_len : wc26.length = 100 := rfl
private theorem wc26_ok : checkFrom 2600 wc26 = true := by decide +kernel

private def wc27 : List (ℕ × ℕ × ℕ) := [(28,20,8), (44,0,8), (29,2,8), (44,1,8), (14,5,11), (46,9,2), (22,6,10), (45,4,7), (29,3,8), (44,2,8), (31,0,7), (0,24,11), (31,1,7), (42,7,9), (31,7,6), (44,3,8), (27,15,9), (46,9,4), (31,2,7), (45,5,7), (29,4,8), (46,5,7), (30,0,8), (46,8,6), (30,1,8), (16,13,11), (32,6,6), (44,4,8), (8,21,11), (40,21,8), (30,2,8), (45,9,5), (29,5,8), (46,9,5), (32,0,7), (47,0,1), (32,1,7), (47,0,2), (32,7,6), (47,1,2), (30,9,7), (47,0,3), (32,2,7), (47,1,3), (31,9,4), (47,2,2), (23,0,10), (46,10,4), (23,1,10), (47,0,4), (29,6,8), (47,1,4), (23,21,9), (20,0,11), (23,2,10), (20,1,11), (32,9,2), (47,2,4), (27,16,9), (48,0,1), (23,3,10), (48,0,2), (29,7,8), (48,1,2), (30,15,5), (48,0,3), (31,6,7), (48,1,3), (32,9,4), (48,2,2), (14,8,11), (37,10,10), (23,4,10), (48,0,4), (32,8,6), (48,1,4), (30,16,1), (36,15,10), (30,6,8), (21,0,11), (31,12,2), (21,1,11), (30,11,7), (37,11,10), (23,5,10), (48,4,1), (32,10,2), (21,2,11), (30,12,7), (48,0,5), (24,0,10), (48,1,5), (24,1,10), (21,3,11), (27,17,9), (46,10,6), (22,9,10), (47,0,6), (24,2,10), (47,1,6)]
private lemma wc27_len : wc27.length = 100 := rfl
private theorem wc27_ok : checkFrom 2700 wc27 = true := by decide +kernel

private def wc28 : List (ℕ × ℕ × ℕ) := [(23,22,9), (27,25,10), (23,6,10), (48,3,5), (24,3,10), (47,2,6), (30,16,5), (46,11,6), (32,12,3), (45,0,8), (15,0,11), (46,0,8), (15,1,11), (46,1,8), (23,7,10), (48,4,5), (24,4,10), (45,2,8), (15,2,11), (46,2,8), (31,14,1), (48,0,6), (31,10,6), (48,1,6), (33,0,1), (46,3,8), (33,0,2), (48,5,5), (33,1,2), (48,2,6), (33,0,3), (37,14,10), (33,1,3), (48,7,3), (33,2,2), (48,3,6), (15,4,11), (46,4,8), (33,0,4), (47,8,1), (33,1,4), (48,7,4), (14,10,11), (46,13,6), (33,3,3), (48,6,5), (33,2,4), (48,4,6), (15,5,11), (46,5,8), (33,4,1), (45,15,5), (33,3,4), (47,6,6), (33,0,5), (46,14,6), (33,1,5), (48,7,5), (24,7,10), (48,5,6), (14,12,11), (47,0,7), (32,0,8), (22,0,11), (32,1,8), (22,1,11), (25,0,10), (49,0,1), (25,1,10), (49,0,2), (32,2,8), (49,1,2), (25,21,9), (49,0,3), (25,2,10), (49,1,3), (32,3,8), (49,2,2), (15,7,11), (46,7,8), (25,3,10), (49,0,4), (33,6,2), (49,1,4), (30,18,1), (48,0,7), (33,0,6), (48,1,7), (33,1,6), (49,2,4), (14,13,11), (41,26,6), (25,4,10), (48,2,7), (33,2,6), (49,3,4), (30,19,1), (49,0,5), (33,7,3), (49,1,5)]
private lemma wc28_len : wc28.length = 100 := rfl
private theorem wc28_ok : checkFrom 2800 wc28 = true := by decide +kernel

private def wc29 : List (ℕ × ℕ × ℕ) := [(33,3,6), (22,5,11), (14,14,11), (37,16,10), (25,5,10), (49,2,5), (33,7,4), (49,4,4), (27,20,9), (43,0,9), (33,6,5), (23,0,11), (33,4,6), (23,1,11), (15,8,11), (46,8,8), (30,12,8), (39,0,10), (32,6,8), (39,1,10), (25,22,9), (41,27,6), (25,6,10), (43,3,9), (33,5,6), (39,2,10), (30,19,5), (46,16,6), (33,8,1), (49,0,6), (32,7,8), (49,1,6), (14,15,11), (24,0,11), (25,7,10), (24,1,11), (24,9,10), (49,2,6), (30,17,7), (37,17,10), (23,12,10), (24,2,11), (33,6,6), (49,3,6), (22,25,9), (41,28,6), (30,13,8), (24,3,11), (34,0,1), (23,5,11), (34,0,2), (37,33,6), (34,1,2), (49,6,5), (34,0,3), (49,4,6), (34,1,3), (44,0,9), (34,2,2), (44,1,9), (29,15,8), (48,11,4), (34,0,4), (46,17,6), (34,1,4), (44,2,9), (32,8,8), (49,5,6), (35,0,1), (36,20,10), (35,0,2), (25,0,11), (36,0,1), (25,1,11), (36,0,2), (50,0,1), (36,1,2), (50,0,2), (36,0,3), (40,0,10), (36,1,3), (50,0,3), (35,0,4), (50,1,3), (35,1,4), (50,2,2), (36,0,4), (40,2,10), (36,1,4), (50,0,4), (35,2,4), (50,1,4), (36,3,3), (49,0,7), (36,2,4), (49,1,7), (35,3,4), (50,2,4), (35,0,5), (46,11,8), (35,1,5)]
private lemma wc29_len : wc29.length = 101 := rfl
private theorem wc29_ok : checkFrom 2900 wc29 = true := by decide +kernel

private def checkExcQ (n q : ℕ) : Bool :=
  if q ≤ n ∧ isPrimeBool (q - 1) = true ∧ isPrimeBool (q + 1) = true then
    (List.range 11).all fun k =>
      if q + 2 ^ k < n ∧ (n - (q + 2 ^ k)) % (2 - n % 2) = 0 then
        if isPrimeBool ((n - (q + 2 ^ k)) / (2 - n % 2)) = true then
          badPrac ((n - (q + 2 ^ k)) / (2 - n % 2) - 1) ||
            badPrac ((n - (q + 2 ^ k)) / (2 - n % 2) + 1) || badPrac q
        else true
      else true
  else true

private def checkExcAt (n : ℕ) : Bool :=
  (List.range 8).all fun blk =>
    (List.range 100).all fun off => checkExcQ n (100 * blk + off)

private theorem exc_ok : excList.all checkExcAt = true := by decide +kernel

private lemma checkExcAt_sound {n : ℕ} (hle : n ≤ 740) (hchk : checkExcAt n = true) :
    ∀ p q k, ¬ P n p q k := by
  rintro p q k ⟨heq, hp, hq1, hq2, hpr1, hpr2, hprq⟩
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hq_le : q ≤ n := by omega
  have hk_lt : k < 11 := by
    by_contra hk
    have hpow : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 ^ 11 = 2048 := by norm_num
    omega
  have hb1 := (List.all_eq_true.mp hchk) (q / 100) (List.mem_range.mpr (by omega))
  have hb2 := (List.all_eq_true.mp hb1) (q % 100) (List.mem_range.mpr (by omega))
  rw [show 100 * (q / 100) + q % 100 = q by omega] at hb2
  have hq1b := isPrimeBool_complete hq1
  have hq2b := isPrimeBool_complete hq2
  have hpb := isPrimeBool_complete hp
  simp only [checkExcQ, if_pos (And.intro hq_le (And.intro hq1b hq2b))] at hb2
  have h2 := (List.all_eq_true.mp hb2) k (List.mem_range.mpr hk_lt)
  have hc_pos : 0 < 2 - n % 2 := by have := Nat.mod_lt n (by omega : 0 < 2); omega
  have hp_pos : 0 < p := hp.pos
  have hs_lt : q + 2 ^ k < n := by
    have : 0 < (2 - n % 2) * p := Nat.mul_pos hc_pos hp_pos
    omega
  have hrem : n - (q + 2 ^ k) = (2 - n % 2) * p := by omega
  have hdvd : (n - (q + 2 ^ k)) % (2 - n % 2) = 0 := by rw [hrem]; exact Nat.mul_mod_right _ _
  have hp_eq : (n - (q + 2 ^ k)) / (2 - n % 2) = p := by
    rw [hrem, Nat.mul_div_right _ hc_pos]
  simp only [if_pos (And.intro hs_lt hdvd)] at h2
  rw [hp_eq] at h2
  simp only [if_pos hpb, Bool.or_eq_true] at h2
  rcases h2 with (hb | hb) | hb
  · exact badPrac_sound hb hpr1
  · exact badPrac_sound hb hpr2
  · exact badPrac_sound hb hprq

private lemma pos_witness {n : ℕ} (h0 : 0 < n) (hn : n ≤ 3000) (hexc : n ∉ excList) :
    ∃ p q k, P n p q k := by
  by_cases h0 : n < 100
  · have res := checkFrom_sound 0 wc0 wc0_ok (n - 0) (by rw [wc0_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h1 : n < 200
  · have res := checkFrom_sound 100 wc1 wc1_ok (n - 100) (by rw [wc1_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h2 : n < 300
  · have res := checkFrom_sound 200 wc2 wc2_ok (n - 200) (by rw [wc2_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h3 : n < 400
  · have res := checkFrom_sound 300 wc3 wc3_ok (n - 300) (by rw [wc3_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h4 : n < 500
  · have res := checkFrom_sound 400 wc4 wc4_ok (n - 400) (by rw [wc4_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h5 : n < 600
  · have res := checkFrom_sound 500 wc5 wc5_ok (n - 500) (by rw [wc5_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h6 : n < 700
  · have res := checkFrom_sound 600 wc6 wc6_ok (n - 600) (by rw [wc6_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h7 : n < 800
  · have res := checkFrom_sound 700 wc7 wc7_ok (n - 700) (by rw [wc7_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h8 : n < 900
  · have res := checkFrom_sound 800 wc8 wc8_ok (n - 800) (by rw [wc8_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h9 : n < 1000
  · have res := checkFrom_sound 900 wc9 wc9_ok (n - 900) (by rw [wc9_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h10 : n < 1100
  · have res := checkFrom_sound 1000 wc10 wc10_ok (n - 1000) (by rw [wc10_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h11 : n < 1200
  · have res := checkFrom_sound 1100 wc11 wc11_ok (n - 1100) (by rw [wc11_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h12 : n < 1300
  · have res := checkFrom_sound 1200 wc12 wc12_ok (n - 1200) (by rw [wc12_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h13 : n < 1400
  · have res := checkFrom_sound 1300 wc13 wc13_ok (n - 1300) (by rw [wc13_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h14 : n < 1500
  · have res := checkFrom_sound 1400 wc14 wc14_ok (n - 1400) (by rw [wc14_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h15 : n < 1600
  · have res := checkFrom_sound 1500 wc15 wc15_ok (n - 1500) (by rw [wc15_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h16 : n < 1700
  · have res := checkFrom_sound 1600 wc16 wc16_ok (n - 1600) (by rw [wc16_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h17 : n < 1800
  · have res := checkFrom_sound 1700 wc17 wc17_ok (n - 1700) (by rw [wc17_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h18 : n < 1900
  · have res := checkFrom_sound 1800 wc18 wc18_ok (n - 1800) (by rw [wc18_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h19 : n < 2000
  · have res := checkFrom_sound 1900 wc19 wc19_ok (n - 1900) (by rw [wc19_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h20 : n < 2100
  · have res := checkFrom_sound 2000 wc20 wc20_ok (n - 2000) (by rw [wc20_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h21 : n < 2200
  · have res := checkFrom_sound 2100 wc21 wc21_ok (n - 2100) (by rw [wc21_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h22 : n < 2300
  · have res := checkFrom_sound 2200 wc22 wc22_ok (n - 2200) (by rw [wc22_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h23 : n < 2400
  · have res := checkFrom_sound 2300 wc23 wc23_ok (n - 2300) (by rw [wc23_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h24 : n < 2500
  · have res := checkFrom_sound 2400 wc24 wc24_ok (n - 2400) (by rw [wc24_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h25 : n < 2600
  · have res := checkFrom_sound 2500 wc25 wc25_ok (n - 2500) (by rw [wc25_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h26 : n < 2700
  · have res := checkFrom_sound 2600 wc26 wc26_ok (n - 2600) (by rw [wc26_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h27 : n < 2800
  · have res := checkFrom_sound 2700 wc27 wc27_ok (n - 2700) (by rw [wc27_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  by_cases h28 : n < 2900
  · have res := checkFrom_sound 2800 wc28 wc28_ok (n - 2800) (by rw [wc28_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
    rwa [Nat.add_sub_cancel' (by omega)] at res
  have res := checkFrom_sound 2900 wc29 wc29_ok (n - 2900) (by rw [wc29_len]; omega) (by omega) (by rw [Nat.add_sub_cancel' (by omega)]; exact hexc)
  rwa [Nat.add_sub_cancel' (by omega)] at res

private lemma P_finite (n : ℕ) : ({t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}).Finite := by
  refine Set.Finite.subset (Finset.finite_toSet ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))) ?_
  rintro ⟨p, q, k⟩ ⟨heq, _⟩
  dsimp only at heq
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hc : 1 ≤ 2 - n % 2 := by have := Nat.mod_lt n (by omega : 0 < 2); omega
  have hp : p ≤ (2 - n % 2) * p := Nat.le_mul_of_pos_left p hc
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  omega

private lemma exc_iff {n : ℕ} :
    n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 10, 520, 689, 740} : Finset ℕ) ↔ n ∈ excList := by
  simp [excList]

theorem H1_proof : OMA.R_oeis_a210722_R1.H1 := by
  intro n h0 hn
  rw [exc_iff]
  constructor
  · intro ha hmem
    have hfin := P_finite n
    obtain ⟨⟨p, q, k⟩, hpqk⟩ := (Set.ncard_pos hfin).mp ha
    have hall := List.all_eq_true.mp exc_ok n hmem
    have hle : n ≤ 740 := by
      rcases show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 520 ∨ n = 689 ∨ n = 740 by simpa [excList] using hmem with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact checkExcAt_sound hle hall p q k hpqk
  · intro hexc
    obtain ⟨p, q, k, hpqk⟩ := pos_witness h0 hn hexc
    have hfin := P_finite n
    exact (Set.ncard_pos hfin).mpr ⟨(p, q, k), hpqk⟩

end OMA.R_oeis_a210722_R1.Proof

theorem OMA.solution : OMA.R_oeis_a210722_R1.H1 :=
  OMA.R_oeis_a210722_R1.Proof.H1_proof
