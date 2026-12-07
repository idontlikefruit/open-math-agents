import OMAReductions.R_oeis_a242345_R1
import Mathlib

/-!
# Proof of oeis-a242345.R1.H1

Certifies for every odd prime `p ≤ 2000` the existence of a prime `q < p` such that both `q`
and `2 ^ q - q` have multiplicative order `p - 1` in `ZMod p`, via 16 balanced `64`-leaf trees
covering `2 * k + 3` (`k < 1024`) with explicit composite divisors and primitive-root factorization
certificates.
-/

namespace OEIS_A242345_H1

open OMA.S_oeis_a242345

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 1024) &&
    smallPrimes.all (fun d => (n == d) || decide (n % d ≠ 0))

private lemma prime_le_31_mem : ∀ p : ℕ, p < 32 → 2 ≤ p →
    (∀ d ∈ ([2, 3, 5] : List ℕ), d < p → p % d ≠ 0) → p ∈ smallPrimes := by
  decide

private lemma isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hn2, hnlt⟩, hall⟩
  by_contra hnp
  have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_sq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt_n : n.minFac < n := by nlinarith [hm_prime.two_le]
  have hm_lt32 : n.minFac < 32 := by nlinarith
  have hm_mem : n.minFac ∈ smallPrimes := by
    apply prime_le_31_mem n.minFac hm_lt32 hm_prime.two_le
    intro d hd hdl hmod
    have := (Nat.dvd_prime hm_prime).mp (Nat.dvd_of_mod_eq_zero hmod)
    rcases this with h1 | heq
    · have : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> omega
      omega
    · omega
  have hbad := hall n.minFac hm_mem
  rcases hbad with heq | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hm_dvd)

private def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (l, e) :: rest => l ^ e * facProd rest

private lemma prime_dvd_of_facProd :
    ∀ (facs : List (ℕ × ℕ)) {r : ℕ}, r.Prime → (∀ x ∈ facs, isPrimeSmall x.1 = true) →
      r ∣ facProd facs → ∃ x ∈ facs, r = x.1
  | [], _, hr, _, hdvd => by
    simp only [facProd] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | (l, e) :: rest, r, hr, hprim, hdvd => by
    simp only [facProd] at hdvd
    rcases hr.dvd_mul.mp hdvd with hpow | hrest
    · have hl : l.Prime := isPrimeSmall_sound (hprim (l, e) List.mem_cons_self)
      have hrd : r ∣ l := hr.dvd_of_dvd_pow hpow
      rcases (Nat.dvd_prime hl).mp hrd with rfl | heq
      · exact absurd rfl hr.ne_one
      · exact ⟨(l, e), List.mem_cons_self, heq⟩
    · obtain ⟨x, hx, hrx⟩ :=
        prime_dvd_of_facProd rest hr (fun y hy => hprim y (List.mem_cons_of_mem _ hy)) hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := modPowFuel fuel ((a * a) % m) (e / 2) m
      if e % 2 = 0 then h else (a * h) % m

private lemma modPowFuel_lt : ∀ (fuel a e p : ℕ), 1 < p → modPowFuel fuel a e p < p
  | 0, _, _, p, hp => Nat.mod_lt _ (by omega)
  | fuel + 1, a, e, p, hp => by
    unfold modPowFuel
    split_ifs
    · exact Nat.mod_lt _ (by omega)
    · exact modPowFuel_lt fuel _ _ p hp
    · exact Nat.mod_lt _ (by omega)

private lemma modPowFuel_cast : ∀ (fuel a e p : ℕ), e < 2 ^ fuel →
    ((modPowFuel fuel a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e
  | 0, a, e, p, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPowFuel]
  | fuel + 1, a, e, p, he => by
    unfold modPowFuel
    by_cases he0 : e = 0
    · subst he0
      simp
    · rw [if_neg he0]
      have he_half : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have ih := modPowFuel_cast fuel ((a * a) % p) (e / 2) p he_half
      dsimp only
      by_cases heven : e % 2 = 0
      · rw [if_pos heven, ih, ZMod.natCast_mod]
        push_cast
        rw [← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
      · rw [if_neg heven, ZMod.natCast_mod]
        push_cast
        rw [ih, ZMod.natCast_mod]
        push_cast
        rw [← sq, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

private lemma prim_root_of_cert (g p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hplt : p < 2048) (facs : List (ℕ × ℕ)) (hprod : facProd facs = p - 1)
    (hprim : ∀ x ∈ facs, isPrimeSmall x.1 = true)
    (hg0 : g % p ≠ 0)
    (hpow_ne : ∀ x ∈ facs, modPowFuel 11 g ((p - 1) / x.1) p ≠ 1) :
    orderOf (g : ZMod p) = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hgz : (g : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => hg0 (Nat.mod_eq_zero_of_dvd hd)
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hgz
  have hdvd : orderOf (g : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hfin : IsOfFinOrder (g : ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, hfermat⟩
  have hpos : 0 < orderOf (g : ZMod p) := hfin.orderOf_pos
  have hle : orderOf (g : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf (g : ZMod p) < p - 1 := lt_of_le_of_ne hle hne
  set d := orderOf (g : ZMod p)
  obtain ⟨m, hm⟩ := hdvd
  have hm1 : 1 < m := by nlinarith
  obtain ⟨l, hlp, hlm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hlp1 : l ∣ p - 1 := hlm.trans ⟨d, by rw [hm, mul_comm]⟩
  rw [← hprod] at hlp1
  obtain ⟨x, hx, rfl⟩ := prime_dvd_of_facProd facs hlp hprim hlp1
  obtain ⟨r, hr⟩ := hlm
  have hdiv : d ∣ (p - 1) / x.1 := by
    refine ⟨r, ?_⟩
    have hmul : d * r * x.1 = p - 1 := by
      calc d * r * x.1 = d * (x.1 * r) := by ring
        _ = d * m := by rw [← hr]
        _ = p - 1 := hm.symm
    rw [← hmul, Nat.mul_div_cancel _ hlp.pos]
  have hpow1 : (g : ZMod p) ^ ((p - 1) / x.1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have hexp_lt : (p - 1) / x.1 < 2 ^ 11 :=
    (Nat.div_le_self (p - 1) x.1).trans_lt (by omega)
  rw [← modPowFuel_cast 11 g ((p - 1) / x.1) p hexp_lt] at hpow1
  have hpow1' : ((modPowFuel 11 g ((p - 1) / x.1) p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simpa only [Nat.cast_one] using hpow1
  have hmod1 : modPowFuel 11 g ((p - 1) / x.1) p % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hpow1'
  have hlt_p : modPowFuel 11 g ((p - 1) / x.1) p < p :=
    modPowFuel_lt 11 g ((p - 1) / x.1) p (by omega)
  rw [Nat.mod_eq_of_lt hlt_p, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod1
  exact hpow_ne x hx hmod1

private inductive ETree
  | leaf (d q : ℕ) (facs : List (ℕ × ℕ))
  | node (l r : ETree)

private def ETree.size : ETree → ℕ
  | .leaf _ _ _ => 1
  | .node l r => l.size + r.size

private def checkLeaf (k d q : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  let p := 2 * k + 3
  if 2000 < p then true
  else if d != 0 then
    decide (1 < d) && decide (d < p) && decide (p % d = 0)
  else
    let g2 := (modPowFuel 11 2 q p + p - q % p) % p
    decide (q < p) && isPrimeSmall q && decide (q % p ≠ 0) &&
      decide (facProd facs = p - 1) &&
      facs.all (fun x => isPrimeSmall x.1) &&
      decide (g2 ≠ 0) &&
      facs.all (fun x =>
        let e := (p - 1) / x.1
        decide (modPowFuel 11 q e p ≠ 1) && decide (modPowFuel 11 g2 e p ≠ 1))

private lemma checkLeaf_sound {k d q : ℕ} {facs : List (ℕ × ℕ)}
    (h : checkLeaf k d q facs = true) (hle : 2 * k + 3 ≤ 2000) (hp : (2 * k + 3).Prime) :
    ∃ q' : ℕ, q'.Prime ∧ q' < 2 * k + 3 ∧
      IsPrimitiveRootMod q' (2 * k + 3) ∧ IsPrimitiveRootMod (2 ^ q' - q') (2 * k + 3) := by
  set p := 2 * k + 3
  have hp2 : 2 < p := by omega
  have hplt : p < 2048 := by omega
  unfold checkLeaf at h
  dsimp only at h
  rw [if_neg (by omega : ¬ 2000 < p)] at h
  by_cases hd0 : d = 0
  · simp only [hd0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hqlt, hqp⟩, hqmod⟩, hprod⟩, hfacp⟩, hg2mod⟩, hpowne⟩
    have hq_prime : q.Prime := isPrimeSmall_sound hqp
    have hq_prim : IsPrimitiveRootMod q p := by
      refine prim_root_of_cert q p hp hp2 hplt facs hprod hfacp hqmod ?_
      intro x hx
      exact (hpowne x hx).1
    set g2 := (modPowFuel 11 2 q p + p - q % p) % p
    have hg2_prim : IsPrimitiveRootMod g2 p := by
      refine prim_root_of_cert g2 p hp hp2 hplt facs hprod hfacp ?_ ?_
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp.pos)]
        exact hg2mod
      · intro x hx
        exact (hpowne x hx).2
    have hcast_eq : ((2 ^ q - q : ℕ) : ZMod p) = (g2 : ZMod p) := by
      have hq_le : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
      have hq_fuel : q < 2 ^ 11 := by omega
      have hsub_le : q % p ≤ modPowFuel 11 2 q p + p :=
        (Nat.mod_lt q hp.pos).le.trans (Nat.le_add_left p _)
      rw [Nat.cast_sub hq_le, Nat.cast_pow]
      dsimp only [g2]
      rw [ZMod.natCast_mod, Nat.cast_sub hsub_le, Nat.cast_add,
        modPowFuel_cast 11 2 q p hq_fuel, ZMod.natCast_mod, ZMod.natCast_self, add_zero]
    have hsub_prim : IsPrimitiveRootMod (2 ^ q - q) p := by
      unfold IsPrimitiveRootMod at hg2_prim ⊢
      rw [hcast_eq]
      exact hg2_prim
    exact ⟨q, hq_prime, hqlt, hq_prim, hsub_prim⟩
  · have hdn : (d != 0) = true := bne_iff_ne.mpr hd0
    simp only [hdn, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hd1, hdp⟩, hdmod⟩
    exact False.elim (Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hdmod) hd1 hdp hp)

private def checkETree (start : ℕ) : ETree → Bool × ℕ
  | .leaf d q facs => (checkLeaf start d q facs, start + 1)
  | .node l r =>
    let rl := checkETree start l
    let rr := checkETree rl.2 r
    (rl.1 && rr.1, rr.2)

private lemma checkETree_snd (t : ETree) : ∀ start : ℕ, (checkETree start t).2 = start + t.size := by
  induction t with
  | leaf _ _ _ => intro start; simp [checkETree, ETree.size]
  | node l r ihl ihr =>
    intro start
    simp only [checkETree, ETree.size, ihr, ihl]
    omega

private lemma checkETree_sound (t : ETree) : ∀ start : ℕ, (checkETree start t).1 = true →
    ∀ i < t.size, 2 * (start + i) + 3 ≤ 2000 → (2 * (start + i) + 3).Prime →
      ∃ q : ℕ, q.Prime ∧ q < 2 * (start + i) + 3 ∧
        IsPrimitiveRootMod q (2 * (start + i) + 3) ∧
        IsPrimitiveRootMod (2 ^ q - q) (2 * (start + i) + 3) := by
  induction t with
  | leaf d q facs =>
    intro start h i hi hle hp
    simp only [ETree.size] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.add_zero] at hle hp ⊢
    exact checkLeaf_sound h hle hp
  | node l r ihl ihr =>
    intro start h i hi hle hp
    simp only [checkETree, Bool.and_eq_true] at h
    simp only [ETree.size] at hi
    by_cases hil : i < l.size
    · exact ihl start h.1 i hil hle hp
    · have hsnd := checkETree_snd l start
      have hrec := ihr (start + l.size) (hsnd ▸ h.2) (i - l.size) (by omega)
        (by rw [show start + l.size + (i - l.size) = start + i by omega]; exact hle)
        (by rw [show start + l.size + (i - l.size) = start + i by omega]; exact hp)
      rw [show start + l.size + (i - l.size) = start + i by omega] at hrec
      exact hrec

private def tree0 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1)]) (.leaf 0 2 [(2, 2)])) (.node (.leaf 0 3 [(2, 1), (3, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (5, 1)]) (.leaf 0 2 [(2, 2), (3, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 4)])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 2)]) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (11, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (7, 1)])) (.node (.leaf 0 11 [(2, 1), (3, 1), (5, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 0 2 [(2, 2), (3, 2)])) (.node (.leaf 3 0 []) (.leaf 0 11 [(2, 3), (5, 1)]))) (.node (.node (.leaf 0 3 [(2, 1), (3, 1), (7, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (23, 1)]) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (13, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (29, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (5, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))))) (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (11, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 67 [(2, 1), (5, 1), (7, 1)]) (.leaf 0 31 [(2, 3), (3, 2)]))) (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 0 59 [(2, 1), (3, 1), (13, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (41, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 19 [(2, 3), (11, 1)]))) (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 71 [(2, 5), (3, 1)]))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 2)])) (.node (.leaf 0 53 [(2, 1), (3, 1), (17, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (53, 1)]) (.leaf 0 47 [(2, 2), (3, 3)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 4), (7, 1)])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 11 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 43 [(2, 1), (3, 2), (7, 1)]) (.leaf 3 0 [])))))))
private lemma sz0 : tree0.size = 64 := by rfl
private theorem chk0 : (checkETree 0 tree0).1 = true := by rfl
private def tree1 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (5, 1), (13, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (17, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (23, 1)]) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (37, 1)])) (.node (.leaf 0 71 [(2, 1), (3, 1), (5, 2)]) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 0 43 [(2, 2), (3, 1), (13, 1)])) (.node (.leaf 3 0 []) (.leaf 7 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 4)]) (.leaf 3 0 [])) (.node (.leaf 0 13 [(2, 1), (83, 1)]) (.leaf 13 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (43, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (89, 1)]) (.leaf 0 2 [(2, 2), (3, 2), (5, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 11 0 []) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (5, 1), (19, 1)]) (.leaf 0 41 [(2, 6), (3, 1)])))))) (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (7, 2)])) (.node (.leaf 0 97 [(2, 1), (3, 2), (11, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 11 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (5, 1), (7, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 13 0 [])) (.node (.leaf 0 3 [(2, 1), (3, 1), (37, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (113, 1)]) (.leaf 0 29 [(2, 2), (3, 1), (19, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (29, 1)]))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 13 [(2, 1), (7, 1), (17, 1)]) (.leaf 0 37 [(2, 4), (3, 1), (5, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 13 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 11 [(2, 1), (5, 3)]) (.leaf 11 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 8)])))))))
private lemma sz1 : tree1.size = 64 := by rfl
private theorem chk1 : (checkETree 64 tree1).1 = true := by rfl
private def tree2 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (131, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (67, 1)])) (.node (.leaf 0 43 [(2, 1), (3, 3), (5, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 0 11 [(2, 2), (3, 1), (23, 1)])) (.node (.leaf 3 0 []) (.leaf 0 13 [(2, 3), (5, 1), (7, 1)]))) (.node (.node (.leaf 0 3 [(2, 1), (3, 1), (47, 1)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 17 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (73, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 13 0 []) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 0 13 [(2, 1), (3, 2), (17, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 17 [(2, 1), (5, 1), (31, 1)]) (.leaf 0 17 [(2, 3), (3, 1), (13, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (79, 1)])) (.node (.leaf 11 0 []) (.leaf 3 0 [])))))) (.node (.node (.node (.node (.node (.leaf 17 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 0 29 [(2, 1), (3, 1), (5, 1), (11, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 23 [(2, 4), (3, 1), (7, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 11 0 [])) (.node (.leaf 7 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (173, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (29, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 5), (11, 1)]))))) (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (179, 1)]) (.leaf 19 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 19 [(2, 1), (3, 1), (61, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 1), (31, 1)])) (.node (.leaf 3 0 []) (.leaf 13 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (3, 3), (7, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (191, 1)]) (.leaf 5 0 [])))))))
private lemma sz2 : tree2.size = 64 := by rfl
private theorem chk2 : (checkETree 128 tree2).1 = true := by rfl
private def tree3 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (97, 1)])) (.node (.leaf 17 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 0 13 [(2, 2), (3, 2), (11, 1)])) (.node (.leaf 3 0 []) (.leaf 0 23 [(2, 4), (5, 2)])))) (.node (.node (.node (.leaf 13 0 []) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 0 113 [(2, 3), (3, 1), (17, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (11, 1), (19, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (5, 1), (7, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 0 13 [(2, 1), (5, 1), (43, 1)]) (.leaf 0 19 [(2, 4), (3, 3)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 19 0 [])) (.node (.leaf 0 23 [(2, 1), (3, 1), (73, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (13, 1), (17, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 19 [(2, 6), (7, 1)])))))) (.node (.node (.node (.node (.node (.leaf 11 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 61 [(2, 3), (3, 1), (19, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 1), (23, 1)])) (.node (.leaf 0 3 [(2, 1), (3, 1), (7, 1), (11, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (233, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 11 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 29 [(2, 1), (239, 1)]) (.leaf 13 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 13 [(2, 1), (3, 5)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (5, 1), (7, 2)]) (.leaf 17 0 [])) (.node (.leaf 3 0 []) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 0 11 [(2, 1), (3, 1), (83, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 29 [(2, 1), (251, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (127, 1)])) (.node (.leaf 7 0 []) (.leaf 3 0 [])))))))
private lemma sz3 : tree3.size = 64 := by rfl
private theorem chk3 : (checkETree 192 tree3).1 = true := by rfl
private def tree4 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 11 0 [])) (.node (.leaf 3 0 []) (.leaf 0 67 [(2, 3), (5, 1), (13, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 2), (29, 1)]) (.leaf 3 0 [])) (.node (.leaf 17 0 []) (.leaf 23 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 13 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 3), (5, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (7, 1), (13, 1)]) (.leaf 3 0 [])) (.node (.leaf 19 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (139, 1)])) (.node (.leaf 13 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (281, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 19 [(2, 3), (71, 1)]))) (.node (.node (.leaf 0 17 [(2, 1), (3, 1), (5, 1), (19, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 13 [(2, 6), (3, 2)])))))) (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 11 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (293, 1)]) (.leaf 19 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 4), (37, 1)])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 23 [(2, 1), (13, 1), (23, 1)]) (.leaf 0 41 [(2, 3), (3, 1), (5, 2)]))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 3 [(2, 1), (3, 1), (101, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 13 0 []) (.leaf 0 2 [(2, 2), (3, 2), (17, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (7, 1), (11, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (103, 1)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 17 0 [])) (.node (.leaf 0 59 [(2, 1), (3, 2), (5, 1), (7, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 0 53 [(2, 7), (5, 1)])))))))
private lemma sz4 : tree4.size = 64 := by rfl
private theorem chk4 : (checkETree 256 tree4).1 = true := by rfl
private def tree5 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 0 19 [(2, 1), (3, 1), (107, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (17, 1), (19, 1)]) (.leaf 11 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (163, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (7, 1), (47, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (5, 1), (11, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 23 0 []) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 0 47 [(2, 5), (3, 1), (7, 1)]))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (13, 2)])) (.node (.leaf 7 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 11 [(2, 1), (11, 1), (31, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 13 0 [])))) (.node (.node (.node (.leaf 0 17 [(2, 1), (3, 1), (5, 1), (23, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 17 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 2), (7, 1)])) (.node (.leaf 19 0 []) (.leaf 3 0 [])))))) (.node (.node (.node (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 1), (59, 1)])) (.node (.leaf 3 0 []) (.leaf 23 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (359, 1)]) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 19 [(2, 1), (3, 1), (11, 2)]) (.leaf 3 0 []))) (.node (.node (.leaf 17 0 []) (.leaf 0 23 [(2, 2), (3, 1), (61, 1)])) (.node (.leaf 3 0 []) (.leaf 11 0 []))))) (.node (.node (.node (.node (.leaf 0 19 [(2, 1), (3, 2), (41, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 59 [(2, 1), (7, 1), (53, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 0 17 [(2, 1), (3, 1), (5, 3)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 0 2 [(2, 2), (3, 3), (7, 1)])) (.node (.leaf 3 0 []) (.leaf 0 43 [(2, 3), (5, 1), (19, 1)]))) (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 13 0 []) (.leaf 0 23 [(2, 8), (3, 1)])))))))
private lemma sz5 : tree5.size = 64 := by rfl
private theorem chk5 : (checkETree 320 tree5).1 = true := by rfl
private def tree6 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (193, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 19 0 []) (.leaf 11 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (131, 1)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 13 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (199, 1)])) (.node (.leaf 17 0 []) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 11 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 11 [(2, 3), (101, 1)]))) (.node (.node (.leaf 0 113 [(2, 1), (3, 4), (5, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 19 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 1), (41, 1)])) (.node (.leaf 0 101 [(2, 1), (3, 1), (137, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (7, 1), (59, 1)]) (.leaf 0 2 [(2, 2), (3, 2), (23, 1)])) (.node (.leaf 3 0 []) (.leaf 7 0 [])))))) (.node (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (419, 1)]) (.leaf 29 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 7 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 23 0 []) (.leaf 0 2 [(2, 2), (3, 1), (71, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (107, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (11, 1), (13, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 83 [(2, 1), (431, 1)]) (.leaf 5 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 11 0 [])) (.node (.leaf 13 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 0 2 [(2, 2), (3, 1), (73, 1)])) (.node (.leaf 3 0 []) (.leaf 0 23 [(2, 4), (5, 1), (11, 1)])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 2), (7, 2)]) (.leaf 3 0 [])) (.node (.leaf 0 23 [(2, 1), (443, 1)]) (.leaf 7 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 19 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))))))
private lemma sz6 : tree6.size = 64 := by rfl
private theorem chk6 : (checkETree 384 tree6).1 = true := by rfl
private def tree7 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 29 0 []) (.leaf 17 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (151, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 59 [(2, 1), (5, 1), (7, 1), (13, 1)]) (.leaf 11 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 0 41 [(2, 1), (3, 3), (17, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 13 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 17 [(2, 5), (29, 1)]))))) (.node (.node (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 103 [(2, 3), (3, 2), (13, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 1), (47, 1)])) (.node (.leaf 23 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (11, 1), (43, 1)]) (.leaf 13 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (7, 1), (17, 1)]))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 31 0 [])))))) (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 19 [(2, 1), (3, 1), (7, 1), (23, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 101 [(2, 1), (5, 1), (97, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 4), (61, 1)])))) (.node (.node (.node (.leaf 11 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (491, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 23 0 [])) (.node (.leaf 0 73 [(2, 1), (3, 2), (5, 1), (11, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 0 11 [(2, 2), (3, 1), (83, 1)])) (.node (.leaf 3 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 17 0 []) (.leaf 3 0 [])) (.node (.leaf 19 0 []) (.leaf 0 17 [(2, 4), (3, 2), (7, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 2), (11, 1), (23, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (509, 1)]) (.leaf 0 103 [(2, 2), (3, 1), (5, 1), (17, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))))))
private lemma sz7 : tree7.size = 64 := by rfl
private theorem chk7 : (checkETree 448 tree7).1 = true := by rfl
private def tree8 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 13 0 []) (.leaf 3 0 [])) (.node (.leaf 0 71 [(2, 1), (5, 1), (103, 1)]) (.leaf 0 11 [(2, 3), (3, 1), (43, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 17 0 [])) (.node (.leaf 0 53 [(2, 1), (3, 1), (173, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 7 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 17 [(2, 3), (131, 1)]))) (.node (.node (.leaf 0 13 [(2, 1), (3, 1), (5, 2), (7, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 7 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 1), (53, 1)])) (.node (.leaf 0 31 [(2, 1), (3, 2), (59, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 11 0 []) (.leaf 0 11 [(2, 2), (3, 1), (89, 1)])) (.node (.leaf 3 0 []) (.leaf 29 0 [])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 13 0 []) (.leaf 23 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 29 [(2, 1), (3, 1), (181, 1)]) (.leaf 3 0 [])))))) (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (5, 1), (109, 1)]) (.leaf 0 19 [(2, 2), (3, 1), (7, 1), (13, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (137, 1)]))) (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (19, 1), (29, 1)]) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (277, 1)])) (.node (.leaf 11 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 0 2 [(2, 2), (3, 2), (31, 1)])) (.node (.leaf 3 0 []) (.leaf 19 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (11, 1), (17, 1)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 0 41 [(2, 3), (3, 1), (47, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 11 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 17 0 []) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 31 0 []) (.leaf 3 0 [])) (.node (.leaf 0 17 [(2, 1), (5, 2), (23, 1)]) (.leaf 0 19 [(2, 7), (3, 2)])))))))
private lemma sz8 : tree8.size = 64 := by rfl
private theorem chk8 : (checkETree 512 tree8).1 = true := by rfl
private def tree9 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 13 0 [])) (.node (.leaf 19 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 17 [(2, 1), (7, 1), (83, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 2), (5, 1), (13, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 11 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 31 [(2, 2), (5, 1), (59, 1)])) (.node (.leaf 7 0 []) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (593, 1)]) (.leaf 29 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (149, 1)]))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 0 17 [(2, 4), (3, 1), (5, 2)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 17 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 1), (101, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 6), (19, 1)])))))) (.node (.node (.node (.node (.node (.leaf 23 0 []) (.leaf 3 0 [])) (.node (.leaf 0 31 [(2, 1), (13, 1), (47, 1)]) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (307, 1)])) (.node (.leaf 0 223 [(2, 1), (3, 1), (5, 1), (41, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 0 2 [(2, 2), (3, 1), (103, 1)])) (.node (.leaf 3 0 []) (.leaf 17 0 []))) (.node (.node (.leaf 11 0 []) (.leaf 3 0 [])) (.node (.leaf 29 0 []) (.leaf 0 11 [(2, 5), (3, 1), (13, 1)]))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (17, 1), (37, 1)]) (.leaf 13 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 31 0 []) (.leaf 19 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (11, 1), (29, 1)])) (.node (.leaf 0 29 [(2, 1), (3, 2), (71, 1)]) (.leaf 3 0 [])))))))
private lemma sz9 : tree9.size = 64 := by rfl
private theorem chk9 : (checkETree 576 tree9).1 = true := by rfl
private def tree10 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (641, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 13 [(2, 3), (7, 1), (23, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (5, 1), (43, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 113 [(2, 4), (3, 4)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 2), (13, 1)])) (.node (.leaf 0 107 [(2, 1), (3, 1), (7, 1), (31, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (653, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 13 0 []))))) (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 17 [(2, 1), (659, 1)]) (.leaf 0 151 [(2, 3), (3, 1), (5, 1), (11, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 3 [(2, 1), (3, 1), (13, 1), (17, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 11 0 []) (.leaf 31 0 [])) (.node (.leaf 3 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 13 0 []) (.leaf 3 0 [])) (.node (.leaf 17 0 []) (.leaf 5 0 [])))))) (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 19 0 [])) (.node (.leaf 7 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 23 0 [])) (.node (.leaf 3 0 []) (.leaf 0 43 [(2, 4), (5, 1), (17, 1)])))) (.node (.node (.node (.leaf 29 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (683, 1)]) (.leaf 37 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (7, 3)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 1), (5, 1), (23, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 19 0 []) (.leaf 3 0 [])) (.node (.leaf 13 0 []) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 11 0 [])) (.node (.leaf 0 31 [(2, 1), (3, 1), (233, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 23 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 43 [(2, 7), (11, 1)])))))))
private lemma sz10 : tree10.size = 64 := by rfl
private theorem chk10 : (checkETree 640 tree10).1 = true := by rfl
private def tree11 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 17 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 13 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 0 19 [(2, 1), (3, 2), (79, 1)]) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (23, 1), (31, 1)]) (.leaf 0 29 [(2, 2), (3, 1), (7, 1), (17, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (179, 1)]))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 11 [(2, 1), (719, 1)]) (.leaf 11 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 67 [(2, 1), (3, 1), (241, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (5, 2), (29, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (11, 2)])) (.node (.leaf 3 0 []) (.leaf 31 0 [])))) (.node (.node (.node (.leaf 0 41 [(2, 1), (3, 6)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 13 0 [])) (.node (.leaf 0 47 [(2, 1), (3, 1), (5, 1), (7, 2)]) (.leaf 3 0 [])))))) (.node (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 0 29 [(2, 3), (5, 1), (37, 1)]))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (13, 1), (19, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (743, 1)]) (.leaf 0 29 [(2, 4), (3, 1), (31, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (373, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (7, 1), (107, 1)]) (.leaf 19 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 []))))) (.node (.node (.node (.node (.leaf 11 0 []) (.leaf 3 0 [])) (.node (.leaf 0 37 [(2, 1), (5, 1), (151, 1)]) (.leaf 17 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 37 0 [])) (.node (.leaf 7 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (761, 1)]) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 11 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (3, 2), (5, 1), (17, 1)]) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 29 0 [])))))))
private lemma sz11 : tree11.size = 64 := by rfl
private theorem chk11 : (checkETree 704 tree11).1 = true := by rfl
private def tree12 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 23 0 [])) (.node (.leaf 0 43 [(2, 1), (3, 1), (257, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 0 2 [(2, 2), (3, 2), (43, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 4), (97, 1)])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (19, 1), (41, 1)]) (.leaf 7 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 0 3 [(2, 1), (3, 3), (29, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (5, 1), (157, 1)]) (.leaf 11 0 [])) (.node (.leaf 3 0 []) (.leaf 19 0 []))) (.node (.node (.leaf 0 89 [(2, 1), (3, 1), (263, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (7, 1), (113, 1)]) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 37 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 0 11 [(2, 2), (3, 1), (7, 1), (19, 1)])) (.node (.leaf 3 0 []) (.leaf 0 101 [(2, 6), (5, 2)])))))) (.node (.node (.node (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 0 19 [(2, 1), (11, 1), (73, 1)]) (.leaf 0 29 [(2, 3), (3, 1), (67, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 2), (13, 1), (31, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (809, 1)]) (.leaf 0 2 [(2, 2), (3, 4), (5, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 0 43 [(2, 1), (3, 1), (271, 1)]) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 23 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (409, 1)])) (.node (.leaf 11 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 31 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 17 0 [])))) (.node (.node (.node (.leaf 13 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 11 [(2, 3), (3, 2), (23, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 11 0 [])) (.node (.leaf 0 3 [(2, 1), (3, 1), (277, 1)]) (.leaf 3 0 [])))))))
private lemma sz12 : tree12.size = 64 := by rfl
private theorem chk12 : (checkETree 768 tree12).1 = true := by rfl
private def tree13 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (7, 2), (17, 1)]) (.leaf 0 2 [(2, 2), (3, 1), (139, 1)])) (.node (.leaf 3 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 23 0 []) (.leaf 41 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 7 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 19 0 []) (.leaf 0 2 [(2, 2), (3, 2), (47, 1)])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 5), (53, 1)]))))) (.node (.node (.node (.node (.leaf 0 11 [(2, 1), (3, 1), (283, 1)]) (.leaf 3 0 [])) (.node (.leaf 13 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 19 [(2, 2), (7, 1), (61, 1)])) (.node (.leaf 29 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 5 0 []) (.leaf 17 0 [])) (.node (.leaf 3 0 []) (.leaf 0 23 [(2, 3), (5, 1), (43, 1)]))) (.node (.node (.leaf 0 17 [(2, 1), (3, 1), (7, 1), (41, 1)]) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 7 0 [])))))) (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (433, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 37 0 []) (.leaf 0 2 [(2, 2), (3, 1), (5, 1), (29, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 2), (97, 1)]) (.leaf 3 0 [])) (.node (.leaf 17 0 []) (.leaf 0 151 [(2, 3), (3, 1), (73, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 7 0 [])) (.node (.leaf 0 139 [(2, 1), (3, 1), (293, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 41 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 29 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 0 29 [(2, 4), (3, 1), (37, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 13 0 [])) (.node (.leaf 0 101 [(2, 1), (3, 4), (11, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (19, 1), (47, 1)]) (.leaf 0 37 [(2, 2), (3, 1), (149, 1)])) (.node (.leaf 3 0 []) (.leaf 11 0 [])))))))
private lemma sz13 : tree13.size = 64 := by rfl
private theorem chk13 : (checkETree 832 tree13).1 = true := by rfl
private def tree14 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 0 11 [(2, 3), (3, 2), (5, 2)]))) (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 13 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 41 [(2, 1), (5, 1), (181, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 23 0 []))) (.node (.node (.leaf 17 0 []) (.leaf 3 0 [])) (.node (.leaf 0 31 [(2, 1), (911, 1)]) (.leaf 5 0 []))))) (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 31 0 [])) (.node (.leaf 0 41 [(2, 1), (3, 1), (5, 1), (61, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 5 0 []) (.leaf 11 0 [])) (.node (.leaf 3 0 []) (.leaf 7 0 [])))) (.node (.node (.node (.leaf 19 0 []) (.leaf 3 0 [])) (.node (.leaf 0 17 [(2, 1), (13, 1), (71, 1)]) (.leaf 43 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 17 0 [])) (.node (.leaf 5 0 []) (.leaf 3 0 [])))))) (.node (.node (.node (.node (.node (.leaf 11 0 []) (.leaf 0 2 [(2, 2), (3, 1), (5, 1), (31, 1)])) (.node (.leaf 3 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (311, 1)]) (.leaf 3 0 [])) (.node (.leaf 0 41 [(2, 1), (5, 1), (11, 1), (17, 1)]) (.leaf 0 41 [(2, 4), (3, 2), (13, 1)])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (7, 1), (67, 1)])) (.node (.leaf 0 11 [(2, 1), (3, 1), (313, 1)]) (.leaf 3 0 []))) (.node (.node (.leaf 7 0 []) (.leaf 5 0 [])) (.node (.leaf 3 0 []) (.leaf 0 11 [(2, 5), (59, 1)]))))) (.node (.node (.node (.node (.leaf 31 0 []) (.leaf 3 0 [])) (.node (.leaf 5 0 []) (.leaf 7 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (5, 2), (19, 1)])) (.node (.leaf 11 0 []) (.leaf 3 0 [])))) (.node (.node (.node (.leaf 0 2 [(2, 1), (953, 1)]) (.leaf 23 0 [])) (.node (.leaf 3 0 []) (.leaf 0 3 [(2, 3), (239, 1)]))) (.node (.node (.leaf 5 0 []) (.leaf 3 0 [])) (.node (.leaf 19 0 []) (.leaf 17 0 [])))))))
private lemma sz14 : tree14.size = 64 := by rfl
private theorem chk14 : (checkETree 896 tree14).1 = true := by rfl
private def tree15 : ETree := (.node (.node (.node (.node (.node (.node (.leaf 3 0 []) (.leaf 5 0 [])) (.node (.leaf 41 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (5, 1), (193, 1)]) (.leaf 0 41 [(2, 2), (3, 1), (7, 1), (23, 1)])) (.node (.leaf 3 0 []) (.leaf 13 0 [])))) (.node (.node (.node (.leaf 7 0 []) (.leaf 3 0 [])) (.node (.leaf 29 0 []) (.leaf 5 0 []))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (487, 1)])) (.node (.leaf 0 11 [(2, 1), (3, 1), (5, 2), (13, 1)]) (.leaf 3 0 []))))) (.node (.node (.node (.node (.leaf 5 0 []) (.leaf 19 0 [])) (.node (.leaf 3 0 []) (.leaf 37 0 []))) (.node (.node (.leaf 13 0 []) (.leaf 3 0 [])) (.node (.leaf 7 0 []) (.leaf 11 0 [])))) (.node (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (17, 1), (29, 1)])) (.node (.leaf 5 0 []) (.leaf 3 0 []))) (.node (.node (.leaf 0 2 [(2, 1), (23, 1), (43, 1)]) (.leaf 7 0 [])) (.node (.leaf 3 0 []) (.leaf 5 0 [])))))) (.node (.node (.node (.node (.node (.leaf 0 2 [(2, 1), (3, 1), (331, 1)]) (.leaf 3 0 [])) (.node (.leaf 11 0 []) (.leaf 0 53 [(2, 3), (3, 1), (83, 1)]))) (.node (.node (.leaf 3 0 []) (.leaf 0 2 [(2, 2), (499, 1)])) (.node (.leaf 0 17 [(2, 1), (3, 3), (37, 1)]) (.leaf 1 0 [])))) (.node (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 []))) (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 []))))) (.node (.node (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 []))) (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 [])))) (.node (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 []))) (.node (.node (.leaf 1 0 []) (.leaf 1 0 [])) (.node (.leaf 1 0 []) (.leaf 1 0 [])))))))
private lemma sz15 : tree15.size = 64 := by rfl
private theorem chk15 : (checkETree 960 tree15).1 = true := by rfl

end OEIS_A242345_H1

theorem OMA.solution : OMA.R_oeis_a242345_R1.H1 := by
  intro p hp hp2 hple
  have hodd : p % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.dvd_prime hp).mp hd
      omega
    omega
  set k := (p - 3) / 2
  have hpk : 2 * k + 3 = p := by omega
  have hkle : k < 1024 := by omega
  rw [← hpk] at hp hple ⊢
  by_cases hk_0_15 : k < 512
  ·
    by_cases hk_0_7 : k < 256
    ·
      by_cases hk_0_3 : k < 128
      ·
        by_cases hk_0_1 : k < 64
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree0 0 OEIS_A242345_H1.chk0 k (by rw [OEIS_A242345_H1.sz0]; omega) (by simpa only [Nat.zero_add] using hple) (by simpa only [Nat.zero_add] using hp)
          simpa only [Nat.zero_add] using hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree1 64 OEIS_A242345_H1.chk1 (k - 64) (by rw [OEIS_A242345_H1.sz1]; omega) (by rw [show 64 + (k - 64) = k by omega]; exact hple) (by rw [show 64 + (k - 64) = k by omega]; exact hp)
          rwa [show 64 + (k - 64) = k by omega] at hres
      ·
        by_cases hk_2_3 : k < 192
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree2 128 OEIS_A242345_H1.chk2 (k - 128) (by rw [OEIS_A242345_H1.sz2]; omega) (by rw [show 128 + (k - 128) = k by omega]; exact hple) (by rw [show 128 + (k - 128) = k by omega]; exact hp)
          rwa [show 128 + (k - 128) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree3 192 OEIS_A242345_H1.chk3 (k - 192) (by rw [OEIS_A242345_H1.sz3]; omega) (by rw [show 192 + (k - 192) = k by omega]; exact hple) (by rw [show 192 + (k - 192) = k by omega]; exact hp)
          rwa [show 192 + (k - 192) = k by omega] at hres
    ·
      by_cases hk_4_7 : k < 384
      ·
        by_cases hk_4_5 : k < 320
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree4 256 OEIS_A242345_H1.chk4 (k - 256) (by rw [OEIS_A242345_H1.sz4]; omega) (by rw [show 256 + (k - 256) = k by omega]; exact hple) (by rw [show 256 + (k - 256) = k by omega]; exact hp)
          rwa [show 256 + (k - 256) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree5 320 OEIS_A242345_H1.chk5 (k - 320) (by rw [OEIS_A242345_H1.sz5]; omega) (by rw [show 320 + (k - 320) = k by omega]; exact hple) (by rw [show 320 + (k - 320) = k by omega]; exact hp)
          rwa [show 320 + (k - 320) = k by omega] at hres
      ·
        by_cases hk_6_7 : k < 448
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree6 384 OEIS_A242345_H1.chk6 (k - 384) (by rw [OEIS_A242345_H1.sz6]; omega) (by rw [show 384 + (k - 384) = k by omega]; exact hple) (by rw [show 384 + (k - 384) = k by omega]; exact hp)
          rwa [show 384 + (k - 384) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree7 448 OEIS_A242345_H1.chk7 (k - 448) (by rw [OEIS_A242345_H1.sz7]; omega) (by rw [show 448 + (k - 448) = k by omega]; exact hple) (by rw [show 448 + (k - 448) = k by omega]; exact hp)
          rwa [show 448 + (k - 448) = k by omega] at hres
  ·
    by_cases hk_8_15 : k < 768
    ·
      by_cases hk_8_11 : k < 640
      ·
        by_cases hk_8_9 : k < 576
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree8 512 OEIS_A242345_H1.chk8 (k - 512) (by rw [OEIS_A242345_H1.sz8]; omega) (by rw [show 512 + (k - 512) = k by omega]; exact hple) (by rw [show 512 + (k - 512) = k by omega]; exact hp)
          rwa [show 512 + (k - 512) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree9 576 OEIS_A242345_H1.chk9 (k - 576) (by rw [OEIS_A242345_H1.sz9]; omega) (by rw [show 576 + (k - 576) = k by omega]; exact hple) (by rw [show 576 + (k - 576) = k by omega]; exact hp)
          rwa [show 576 + (k - 576) = k by omega] at hres
      ·
        by_cases hk_10_11 : k < 704
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree10 640 OEIS_A242345_H1.chk10 (k - 640) (by rw [OEIS_A242345_H1.sz10]; omega) (by rw [show 640 + (k - 640) = k by omega]; exact hple) (by rw [show 640 + (k - 640) = k by omega]; exact hp)
          rwa [show 640 + (k - 640) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree11 704 OEIS_A242345_H1.chk11 (k - 704) (by rw [OEIS_A242345_H1.sz11]; omega) (by rw [show 704 + (k - 704) = k by omega]; exact hple) (by rw [show 704 + (k - 704) = k by omega]; exact hp)
          rwa [show 704 + (k - 704) = k by omega] at hres
    ·
      by_cases hk_12_15 : k < 896
      ·
        by_cases hk_12_13 : k < 832
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree12 768 OEIS_A242345_H1.chk12 (k - 768) (by rw [OEIS_A242345_H1.sz12]; omega) (by rw [show 768 + (k - 768) = k by omega]; exact hple) (by rw [show 768 + (k - 768) = k by omega]; exact hp)
          rwa [show 768 + (k - 768) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree13 832 OEIS_A242345_H1.chk13 (k - 832) (by rw [OEIS_A242345_H1.sz13]; omega) (by rw [show 832 + (k - 832) = k by omega]; exact hple) (by rw [show 832 + (k - 832) = k by omega]; exact hp)
          rwa [show 832 + (k - 832) = k by omega] at hres
      ·
        by_cases hk_14_15 : k < 960
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree14 896 OEIS_A242345_H1.chk14 (k - 896) (by rw [OEIS_A242345_H1.sz14]; omega) (by rw [show 896 + (k - 896) = k by omega]; exact hple) (by rw [show 896 + (k - 896) = k by omega]; exact hp)
          rwa [show 896 + (k - 896) = k by omega] at hres
        ·
          have hres := OEIS_A242345_H1.checkETree_sound OEIS_A242345_H1.tree15 960 OEIS_A242345_H1.chk15 (k - 960) (by rw [OEIS_A242345_H1.sz15]; omega) (by rw [show 960 + (k - 960) = k by omega]; exact hple) (by rw [show 960 + (k - 960) = k by omega]; exact hp)
          rwa [show 960 + (k - 960) = k by omega] at hres
