import OMAStatements.S_mo_365392
import Mathlib

open OMA.S_mo_365392

private lemma nth_prime_ge_add_two (j : ℕ) : j + 2 ≤ Nat.nth Nat.Prime j := by
  induction j with
  | zero =>
    have hmem : (Nat.nth Nat.Prime 0).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
    have h2 := hmem.two_le
    omega
  | succ j ih =>
    have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

private lemma nth_prime_ge_add_three {j : ℕ} (hj : 2 ≤ j) : j + 3 ≤ Nat.nth Nat.Prime j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h0 : 2 ≤ Nat.nth Nat.Prime 0 := by
      have hmem := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
      exact hmem.two_le
    have h01 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have h12 : Nat.nth Nat.Prime 1 < Nat.nth Nat.Prime 2 :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have h2p : (Nat.nth Nat.Prime 2).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 2
    have hge4 : 4 ≤ Nat.nth Nat.Prime 2 := by omega
    have hne4 : Nat.nth Nat.Prime 2 ≠ 4 := by
      intro heq
      rw [heq] at h2p
      exact absurd h2p (by decide)
    omega
  | succ j hj ih =>
    have hlt : Nat.nth Nat.Prime j < Nat.nth Nat.Prime (j + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
    omega

private lemma gapWeight_one : gapWeight 1 = 2 := by
  unfold gapWeight
  simp only [Nat.sub_self]
  have h0 : Nat.count Nat.Prime 2 = 0 := by
    simp [Nat.count_succ, Nat.count_zero, Nat.not_prime_zero, Nat.not_prime_one]
  rw [← h0]
  exact Nat.nth_count Nat.prime_two

private lemma gapWeight_ge_add_one {k : ℕ} (hk : 0 < k) : k + 1 ≤ gapWeight k := by
  unfold gapWeight
  have h := nth_prime_ge_add_two (k - 1)
  omega

private lemma gapWeight_ge_add_two {k : ℕ} (hk : 3 ≤ k) : k + 2 ≤ gapWeight k := by
  unfold gapWeight
  have h := nth_prime_ge_add_three (j := k - 1) (by omega)
  omega

private lemma gapWeight_odd {k : ℕ} (hk : 2 ≤ k) : Odd (gapWeight k) := by
  unfold gapWeight
  have hmem : (Nat.nth Nat.Prime (k - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hlt : 2 < Nat.nth Nat.Prime (k - 1) := by
    have h1 := nth_prime_ge_add_two (k - 1)
    omega
  exact hmem.odd_of_ne_two (by omega)

private lemma gapChain_props {a b : ℕ} {ks : List ℕ} (h : GapChain a b ks) :
    a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a ≤ b ∧ b = a + 2 * ks.sum ∧ ∀ k ∈ ks, 0 < k := by
  induction h with
  | single p hp ho =>
    simp [hp, ho]
  | step hp ho hk he hgap tail ih =>
    rcases ih with ⟨hq, hb, h3q, hqb, hsum, hpos⟩
    refine ⟨hp, hb, ho, by omega, by simp [List.sum_cons]; omega, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hk
    · exact hpos x hx

private lemma gapChain_one_mem {a b : ℕ} {ks : List ℕ} (h : GapChain a b ks) (h1 : 1 ∈ ks) :
    ∃ p ≥ a, p.Prime ∧ (p + 2).Prime := by
  induction h with
  | single p hp ho =>
    simp at h1
  | @step p q s k ks hp ho hk he hgap tail ih =>
    simp only [List.mem_cons] at h1
    rcases h1 with rfl | h1
    · have hq := (gapChain_props tail).1
      refine ⟨p, le_rfl, hp, ?_⟩
      simpa [he] using hq
    · rcases ih h1 with ⟨p', hp', hp'1, hp'2⟩
      exact ⟨p', by omega, hp'1, hp'2⟩

private lemma prod_map_gapWeight_ge_add_one {l : List ℕ} (hl : ∀ k ∈ l, 0 < k) :
    (l.map (· + 1)).prod ≤ (l.map gapWeight).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha : a + 1 ≤ gapWeight a := gapWeight_ge_add_one (hl a (by simp))
    have ht : (t.map (· + 1)).prod ≤ (t.map gapWeight).prod :=
      ih (fun x hx => hl x (by simp [hx]))
    exact Nat.mul_le_mul ha ht

private lemma prod_add_one_ge_two_add_sum {l : List ℕ} (hlen : 2 ≤ l.length)
    (hl : ∀ k ∈ l, 0 < k) : 2 + l.sum ≤ (l.map (· + 1)).prod := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have ha : 0 < a := hl a (by simp)
    have hb : 0 < b := hl b (by simp)
    nlinarith
  | a :: b :: c :: t =>
    have hlen' : 2 ≤ (b :: c :: t).length := by simp
    have ih := prod_add_one_ge_two_add_sum hlen' (fun x hx => hl x (by simp [hx]))
    have ha : 0 < a := hl a (by simp)
    simp only [List.sum_cons, List.map_cons, List.prod_cons] at ih ⊢
    have hmul := Nat.mul_le_mul_left (a + 1) ih
    have hstep : 2 + (a + (b + (c + t.sum))) ≤ (a + 1) * (2 + (b + (c + t.sum))) := by
      nlinarith [Nat.zero_le (b + (c + t.sum))]
    omega

private lemma odd_prod_of_forall {l : List ℕ} (hl : ∀ x ∈ l, Odd x) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons a t ih =>
    simp only [List.prod_cons]
    exact (hl a (by simp)).mul (ih (fun x hx => hl x (by simp [hx])))

private lemma sum_le_three_and_one_mem {ks : List ℕ} (hpos : ∀ k ∈ ks, 0 < k)
    (heq : (ks.map gapWeight).prod = 2 * ks.sum) :
    1 ∈ ks ∧ ks.sum ≤ 3 := by
  have h1 : 1 ∈ ks := by
    by_contra hnot
    have hodd : Odd (ks.map gapWeight).prod := by
      apply odd_prod_of_forall
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨k, hk, rfl⟩
      have hkpos := hpos k hk
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have : k = 1 := by omega
        subst this
        exact hnot hk
      exact gapWeight_odd hk2
    rw [heq] at hodd
    exact absurd hodd (by simp [Nat.odd_iff])
  refine ⟨h1, ?_⟩
  let ks' := ks.erase 1
  have hperm : List.Perm ks (1 :: ks') := List.perm_cons_erase h1
  have hsum : ks.sum = 1 + ks'.sum := by
    simpa [List.sum_cons] using hperm.sum_eq
  have hprod : (ks.map gapWeight).prod = 2 * (ks'.map gapWeight).prod := by
    have hp := (hperm.map gapWeight).prod_eq
    simpa [List.map_cons, List.prod_cons, gapWeight_one] using hp
  have heq' : (ks'.map gapWeight).prod = 1 + ks'.sum := by omega
  have hpos' : ∀ k ∈ ks', 0 < k := fun k hk => hpos k (List.mem_of_mem_erase hk)
  have hlen : ks'.length ≤ 1 := by
    by_contra hlen2
    have hlen_ge2 : 2 ≤ ks'.length := by omega
    have h1' := prod_add_one_ge_two_add_sum hlen_ge2 hpos'
    have h2' := prod_map_gapWeight_ge_add_one hpos'
    omega
  match hks' : ks' with
  | [] =>
    simp at hsum
    omega
  | [k] =>
    simp only [hks', List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero] at heq' hpos' hsum ⊢
    have hk : 0 < k := hpos' k (by simp)
    have hk2 : k ≤ 2 := by
      by_contra hk3
      have hge := gapWeight_ge_add_two (by omega : 3 ≤ k)
      omega
    omega
  | _ :: _ :: _ =>
    simp [hks'] at hlen

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro hfp N
    obtain ⟨n, hn, hfix⟩ := hfp (N + 3)
    rcases hfix with ⟨hn4, hnprime, r, ks, hleast, hchain, hprod⟩
    rcases gapChain_props hchain with ⟨hnr_p, hnr2_p, h3, hle, hsum, hpos⟩
    have h2r : r = ks.sum := by omega
    rw [h2r] at hprod
    obtain ⟨h1, hsum3⟩ := sum_le_three_and_one_mem hpos hprod
    obtain ⟨p, hp_ge, hp1, hp2⟩ := gapChain_one_mem hchain h1
    refine ⟨p, by omega, hp1, hp2⟩
  · intro htwin N
    obtain ⟨p, hp_ge, hp1, hp2⟩ := htwin (max N 3)
    have hp3 : 3 ≤ p := le_trans (le_max_right N 3) hp_ge
    have hp_odd : Odd p := hp1.odd_of_ne_two (by omega)
    have hn_even : Even (p + 1) := hp_odd.add_one
    have hn_not_prime : ¬(p + 1).Prime := by
      intro hpr
      rcases hn_even with ⟨k, hk⟩
      rcases hpr.eq_two_or_odd with h2 | hodd
      · omega
      · omega
    refine ⟨p + 1, by omega, by omega, hn_not_prime, 1, [1], ?_, ?_, ?_⟩
    · refine ⟨⟨by omega, by simpa using hp1, by simpa using hp2⟩, ?_⟩
      intro s hs
      exact hs.1
    · have hgap : ∀ j, p < j → j < p + 2 → ¬j.Prime := by
        intro j hj1 hj2
        have : j = p + 1 := by omega
        rw [this]
        exact hn_not_prime
      simpa using GapChain.step hp1 hp3 (by omega) rfl hgap (GapChain.single (p + 2) hp2 (by omega))
    · simp [gapWeight_one]
