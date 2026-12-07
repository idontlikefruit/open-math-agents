import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R4.H2.R4.H2.R3.H2

For each prime `p ≤ B`, we bound the set of `x < N` with
`x.centralBinom.factorization p < 2 * (∏ j ∈ range L, (x + j + 1)).factorization p`
by splitting into two regimes at a threshold `M = 2 * L * r`:
1. `2 * (∏ j ∈ range L, (x + j + 1)).factorization p ≥ M`: some shift `x + j + 1` is divisible
   by `p ^ r`, giving at most `L * (N / p ^ r + 1)` values of `x < N`.
2. `x.centralBinom.factorization p < M`: by Legendre's formula, every base-`p` digit `s` of `x`
   with `p ≤ 2 * ((x / p ^ s) % p)` contributes at least `1` to `x.centralBinom.factorization p`,
   so among `M` disjoint blocks of `D` consecutive base-`p` digits, some block has no digit
   `≥ (p + 1) / 2`. For each block, at most `((p + 1) / 2) ^ D * p ^ (b * D)` residues modulo
   `p ^ ((b + 1) * D)` avoid high digits, giving density at most `(2 / 3) ^ D`.
Choosing `r`, `D`, and `A` sufficiently large makes the sum over all `p ≤ B` at most `N / c`.
-/

open Finset
open scoped Classical

private lemma card_range_modEq_le (N q r : ℕ) :
    ((Finset.range N).filter (fun x => x % q = r)).card ≤ N / q + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.mod_zero, Nat.div_zero, zero_add]
    have hsub : (Finset.range N).filter (fun x => x = r) ⊆ {r} := fun x hx =>
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    exact (Finset.card_le_card hsub).trans (by simp)
  · let f : ℕ → ℕ := fun x => x / q
    have hinj : Set.InjOn f (((Finset.range N).filter (fun x => x % q = r)) : Set ℕ) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      dsimp only [f] at hab
      rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab, ha', hb']
    have hsub : ((Finset.range N).filter (fun x => x % q = r)).image f ⊆ Finset.range (N / q + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxN : x < N := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hxN)))
    calc ((Finset.range N).filter (fun x => x % q = r)).card
        = (((Finset.range N).filter (fun x => x % q = r)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card hsub
      _ = N / q + 1 := Finset.card_range _

private lemma card_high_digits_le_centralBinom_val (p x R : ℕ) (hp : p.Prime) :
    ((Finset.range R).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card ≤
      x.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_eq : x.centralBinom * (x.factorial * x.factorial) = (2 * x).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show x ≤ 2 * x by omega)
    rw [show 2 * x - x = x by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hval_eq : padicValNat p (2 * x).factorial =
      x.centralBinom.factorization p + 2 * padicValNat p x.factorial := by
    have hcb0 : x.centralBinom ≠ 0 := Nat.centralBinom_ne_zero x
    have hf0 : x.factorial ≠ 0 := Nat.factorial_ne_zero x
    rw [← hcb_eq, padicValNat.mul hcb0 (mul_ne_zero hf0 hf0), padicValNat.mul hf0 hf0,
      Nat.factorization_def _ hp]
    ring
  let b : ℕ := max (Nat.log p (2 * x) + 1) (R + 1)
  have h2x_lt : Nat.log p (2 * x) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hx_lt : Nat.log p x < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) h2x_lt
  have hleg2x : padicValNat p (2 * x).factorial = ∑ j ∈ Finset.Ico 1 b, (2 * x) / p ^ j :=
    padicValNat_factorial h2x_lt
  have hlegx : padicValNat p x.factorial = ∑ j ∈ Finset.Ico 1 b, x / p ^ j :=
    padicValNat_factorial hx_lt
  have hdiff_sum : x.centralBinom.factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j)) := by
    have hle : ∀ j ∈ Finset.Ico 1 b, 2 * (x / p ^ j) ≤ (2 * x) / p ^ j := by
      intro j _
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos j)]
      have := Nat.div_mul_le_self x (p ^ j)
      linarith
    have hadd : (∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j))) +
        ∑ j ∈ Finset.Ico 1 b, 2 * (x / p ^ j) = ∑ j ∈ Finset.Ico 1 b, (2 * x) / p ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hle j hj)
    rw [← Finset.mul_sum, ← hlegx, ← hleg2x] at hadd
    omega
  rw [hdiff_sum]
  let S := (Finset.range R).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))
  have hS_img : S.image (· + 1) ⊆ Finset.Ico 1 b := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
    have hsR : s < R := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hRb : R + 1 ≤ b := le_max_right _ _
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm_ge1 : ∀ s ∈ S, 1 ≤ (2 * x) / p ^ (s + 1) - 2 * (x / p ^ (s + 1)) := by
    intro s hs
    have hdig : p ≤ 2 * ((x / p ^ s) % p) := (Finset.mem_filter.mp hs).2
    have hdiv_step : x / p ^ s = p * (x / p ^ (s + 1)) + (x / p ^ s) % p := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod (x / p ^ s) p).symm
    have hmul_ps : p ^ s * (x / p ^ s) ≤ x := Nat.mul_div_le x (p ^ s)
    have h2x_ge : p ^ (s + 1) * (2 * (x / p ^ (s + 1)) + 1) ≤ 2 * x := by
      calc p ^ (s + 1) * (2 * (x / p ^ (s + 1)) + 1)
          = p ^ s * (2 * (p * (x / p ^ (s + 1))) + p) := by rw [pow_succ]; ring
        _ ≤ p ^ s * (2 * (p * (x / p ^ (s + 1)) + (x / p ^ s) % p)) := by
            apply Nat.mul_le_mul_left
            omega
        _ = 2 * (p ^ s * (x / p ^ s)) := by rw [← hdiv_step]; ring
        _ ≤ 2 * x := Nat.mul_le_mul_left 2 hmul_ps
    have hge : 2 * (x / p ^ (s + 1)) + 1 ≤ (2 * x) / p ^ (s + 1) :=
      (Nat.le_div_iff_mul_le (pow_pos hp.pos (s + 1))).mpr (by rw [mul_comm]; exact h2x_ge)
    omega
  calc S.card = (S.image (· + 1)).card :=
        (Finset.card_image_of_injective S Nat.succ_injective).symm
    _ = ∑ _j ∈ S.image (· + 1), 1 := by simp
    _ ≤ ∑ j ∈ S.image (· + 1), ((2 * x) / p ^ j - 2 * (x / p ^ j)) := by
        apply Finset.sum_le_sum
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨s, hs, rfl⟩
        exact hterm_ge1 s hs
    _ ≤ ∑ j ∈ Finset.Ico 1 b, ((2 * x) / p ^ j - 2 * (x / p ^ j)) :=
        Finset.sum_le_sum_of_subset hS_img

private lemma low_digits_card_le (p D : ℕ) (hp : 2 ≤ p) :
    ((Finset.range (p ^ D)).filter (fun y => ∀ t < D, 2 * ((y / p ^ t) % p) < p)).card ≤
      ((p + 1) / 2) ^ D := by
  induction D with
  | zero =>
    have hsub : (Finset.range (p ^ 0)).filter (fun y => ∀ t < 0, 2 * ((y / p ^ t) % p) < p) ⊆ {0} := by
      intro y hy
      simp only [Finset.mem_filter, pow_zero, Finset.mem_range] at hy
      exact Finset.mem_singleton.mpr (by omega)
    refine (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    convert hsub
  | succ D ih =>
    let S1 := (Finset.range (p ^ (D + 1))).filter (fun y => ∀ t < D + 1, 2 * ((y / p ^ t) % p) < p)
    let S0 := (Finset.range (p ^ D)).filter (fun y => ∀ t < D, 2 * ((y / p ^ t) % p) < p)
    let f : ℕ → ℕ × ℕ := fun y => (y / p ^ D, y % p ^ D)
    have hinj : Set.InjOn f (S1 : Set ℕ) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      have h1 : a / p ^ D = b / p ^ D := congrArg Prod.fst hab
      have h2 : a % p ^ D = b % p ^ D := congrArg Prod.snd hab
      rw [← Nat.div_add_mod a (p ^ D), ← Nat.div_add_mod b (p ^ D), h1, h2]
    have hmaps : S1.image f ⊆ Finset.range ((p + 1) / 2) ×ˢ S0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      simp only [S1, Finset.mem_filter] at hy
      rcases hy with ⟨hylt, hydig⟩
      have hylt' : y < p ^ (D + 1) := Finset.mem_range.mp hylt
      have htop_lt : y / p ^ D < p := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) D)]
        simpa [pow_succ'] using hylt'
      have htop_dig := hydig D (Nat.lt_succ_self D)
      rw [Nat.mod_eq_of_lt htop_lt] at htop_dig
      dsimp only [f]
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [S0, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt y (pow_pos (by omega) D)), ?_⟩
      intro t ht
      have hpow : p ^ D = p ^ t * (p * p ^ (D - 1 - t)) := by
        have h : D = t + (1 + (D - 1 - t)) := by omega
        conv_lhs => rw [h, pow_add, pow_add, pow_one]
      have hdiv : y / p ^ t = p * (p ^ (D - 1 - t) * (y / p ^ D)) + (y % p ^ D) / p ^ t := by
        have h1 : y = p ^ t * (p * (p ^ (D - 1 - t) * (y / p ^ D))) + y % p ^ D := by
          calc y = p ^ D * (y / p ^ D) + y % p ^ D := (Nat.div_add_mod y _).symm
            _ = p ^ t * (p * (p ^ (D - 1 - t) * (y / p ^ D))) + y % p ^ D := by rw [hpow]; ring
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div (pow_pos (by omega) t)]
      have hmod_eq : ((y % p ^ D) / p ^ t) % p = (y / p ^ t) % p := by
        rw [hdiv, Nat.mul_add_mod]
      rw [hmod_eq]
      exact hydig t (by omega)
    calc S1.card = (S1.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((p + 1) / 2) ×ˢ S0).card := Finset.card_le_card hmaps
      _ = ((p + 1) / 2) * S0.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ D := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (D + 1) := by rw [pow_succ']

private lemma single_prime_density (p L K : ℕ) (hp : p.Prime) (hK : 1 ≤ K) :
    ∃ A : ℕ, ∀ N > A,
      K * ((Finset.range N).filter (fun x =>
        x.centralBinom.factorization p < 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p)).card ≤ N := by
  have hp_pos_R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let r : ℕ := 4 * K * (L + 1)
  have hpr_ge : 4 * K * (L + 1) ≤ p ^ r := by
    calc 4 * K * (L + 1) = r := rfl
      _ ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self
      _ ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
  let M : ℕ := 2 * L * r
  have hM_pos : 0 < M + 1 := Nat.succ_pos M
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (4 * (K : ℝ) * ((M + 1 : ℕ) : ℝ)) by positivity)
    (show (2 / 3 : ℝ) < 1 by norm_num)
  have hD_bound : 4 * (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ D ≤ 1 := by
    have h1 := (lt_div_iff₀' (show (0 : ℝ) < 4 * (K : ℝ) * ((M + 1 : ℕ) : ℝ) by positivity)).mp hD
    linarith
  let A_const : ℕ := 4 * K * (L + M * p ^ (M * D))
  refine ⟨A_const, fun N hN => ?_⟩
  let Bad := (Finset.range N).filter (fun x =>
    x.centralBinom.factorization p < 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p)
  let BadHi := (Finset.range L).biUnion fun j =>
    (Finset.range N).filter (fun x => p ^ r ∣ x + j + 1)
  let BadBlock : ℕ → Finset ℕ := fun b =>
    (Finset.range N).filter (fun x => ∀ t < D, 2 * ((x / p ^ (b * D + t)) % p) < p)
  let BadLo := (Finset.range M).biUnion BadBlock
  have hBad_sub : Bad ⊆ BadHi ∪ BadLo := by
    intro x hx
    simp only [Bad, Finset.mem_filter] at hx
    rcases hx with ⟨hxN, hlt⟩
    by_cases hval : M ≤ 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p
    · apply Finset.mem_union_left
      have hprod_ne : ∏ j ∈ Finset.range L, (x + j + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => by omega
      have hsum_fac : (∏ j ∈ Finset.range L, (x + j + 1)).factorization p =
          ∑ j ∈ Finset.range L, (x + j + 1).factorization p := by
        rw [Nat.factorization_prod (fun j _ => by omega)]
        simp
      rw [hsum_fac] at hval
      have hex_j : ∃ j ∈ Finset.range L, r ≤ (x + j + 1).factorization p := by
        by_contra hnone
        push Not at hnone
        have hsum_lt : ∑ j ∈ Finset.range L, (x + j + 1).factorization p ≤ ∑ _j ∈ Finset.range L, (r - 1) :=
          Finset.sum_le_sum fun j hj => by have := hnone j hj; omega
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_lt
        have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith
        have : L * (r - 1) < L * r ∨ L = 0 := by
          rcases Nat.eq_zero_or_pos L with rfl | hL
          · exact Or.inr rfl
          · exact Or.inl (Nat.mul_lt_mul_of_pos_left (by omega) hL)
        rcases this with h1 | h0
        · dsimp only [M] at hval; nlinarith
        · subst h0; dsimp only [M] at hval; simp at hval; omega
      obtain ⟨j, hj, hjr⟩ := hex_j
      have hdvd : p ^ r ∣ x + j + 1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hjr
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hxN, hdvd⟩⟩
    · apply Finset.mem_union_right
      have hcb_lt : x.centralBinom.factorization p < M := by omega
      have htot_lt : ((Finset.range (M * D)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card < M :=
        lt_of_le_of_lt (card_high_digits_le_centralBinom_val p x (M * D) hp) hcb_lt
      have hex_b : ∃ b ∈ Finset.range M, ∀ t < D, 2 * ((x / p ^ (b * D + t)) % p) < p := by
        by_contra hnone
        push Not at hnone
        have hpick : ∀ b ∈ Finset.range M, ∃ t < D, p ≤ 2 * ((x / p ^ (b * D + t)) % p) := by
          intro b hb
          obtain ⟨t, ht, hge⟩ := hnone b hb
          exact ⟨t, ht, hge⟩
        choose t ht_lt ht_ge using hpick
        let g : {b // b ∈ Finset.range M} → ℕ := fun b => b.1 * D + t b.1 b.2
        have hinj : Set.InjOn g ((Finset.range M).attach : Set {b // b ∈ Finset.range M}) := by
          intro a _ b' _ hab
          dsimp only [g] at hab
          have hta : t a.1 a.2 < D := ht_lt a.1 a.2
          have htb : t b'.1 b'.2 < D := ht_lt b'.1 b'.2
          have hDpos : 0 < D := by omega
          have heq_b : a.1 = b'.1 := by
            have h1 : (a.1 * D + t a.1 a.2) / D = a.1 := by
              rw [mul_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hta, add_zero]
            have h2 : (b'.1 * D + t b'.1 b'.2) / D = b'.1 := by
              rw [mul_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt htb, add_zero]
            rw [← h1, ← h2, hab]
          exact Subtype.ext heq_b
        have hmaps : (Finset.range M).attach.image g ⊆
            (Finset.range (M * D)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p)) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨⟨b, hb⟩, _, rfl⟩
          have hbM : b < M := Finset.mem_range.mp hb
          have htb : t b hb < D := ht_lt b hb
          have hslt : b * D + t b hb < M * D := by
            have : (b + 1) * D ≤ M * D := Nat.mul_le_mul_right D (by omega)
            nlinarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, ht_ge b hb⟩
        have hM_le : M ≤ ((Finset.range (M * D)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card := by
          calc M = (Finset.range M).attach.card := by simp
            _ = ((Finset.range M).attach.image g).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ ((Finset.range (M * D)).filter (fun s => p ≤ 2 * ((x / p ^ s) % p))).card :=
                Finset.card_le_card hmaps
        omega
      obtain ⟨b, hb, hbdig⟩ := hex_b
      refine Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩
      simp only [BadBlock, Finset.mem_filter]
      exact ⟨hxN, hbdig⟩
  -- Bound BadHi
  have hBadHi : BadHi.card ≤ L * (N / p ^ r + 1) := by
    calc BadHi.card ≤ ∑ j ∈ Finset.range L, ((Finset.range N).filter (fun x => p ^ r ∣ x + j + 1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range L, (N / p ^ r + 1) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hne : ((Finset.range N).filter (fun x => p ^ r ∣ x + j + 1)).Nonempty
          · obtain ⟨x0, hx0⟩ := hne
            have hx0_dvd : p ^ r ∣ x0 + j + 1 := (Finset.mem_filter.mp hx0).2
            have hsub_mod : (Finset.range N).filter (fun x => p ^ r ∣ x + j + 1) ⊆
                (Finset.range N).filter (fun x => x % p ^ r = x0 % p ^ r) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxN, hx_dvd⟩
              refine Finset.mem_filter.mpr ⟨hxN, ?_⟩
              have h1 : x + (j + 1) ≡ 0 [MOD p ^ r] := Nat.modEq_zero_iff_dvd.mpr (by simpa [add_assoc] using hx_dvd)
              have h2 : x0 + (j + 1) ≡ 0 [MOD p ^ r] := Nat.modEq_zero_iff_dvd.mpr (by simpa [add_assoc] using hx0_dvd)
              exact Nat.ModEq.add_right_cancel' (j + 1) (h1.trans h2.symm)
            exact (Finset.card_le_card hsub_mod).trans (card_range_modEq_le N (p ^ r) (x0 % p ^ r))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
      _ = L * (N / p ^ r + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- Bound each BadBlock b
  have hBadBlock : ∀ b ∈ Finset.range M,
      ((BadBlock b).card : ℝ) ≤ (N : ℝ) * (2 / 3 : ℝ) ^ D + (p ^ (M * D) : ℕ) := by
    intro b hb
    have hbM : b < M := Finset.mem_range.mp hb
    let q : ℕ := p ^ ((b + 1) * D)
    have hq_pos : 0 < q := pow_pos hp.pos _
    let G : Finset ℕ := (Finset.range q).filter (fun y => ∀ t < D, 2 * ((y / p ^ (b * D + t)) % p) < p)
    have hG_card : G.card ≤ p ^ (b * D) * ((p + 1) / 2) ^ D := by
      let f : ℕ → ℕ × ℕ := fun y => (y % p ^ (b * D), y / p ^ (b * D))
      let S_hi := (Finset.range (p ^ D)).filter (fun z => ∀ t < D, 2 * ((z / p ^ t) % p) < p)
      have hinj : Set.InjOn f (G : Set ℕ) := by
        intro a _ c _ hac
        dsimp only [f] at hac
        have h1 : a % p ^ (b * D) = c % p ^ (b * D) := congrArg Prod.fst hac
        have h2 : a / p ^ (b * D) = c / p ^ (b * D) := congrArg Prod.snd hac
        rw [← Nat.div_add_mod a (p ^ (b * D)), ← Nat.div_add_mod c (p ^ (b * D)), h1, h2]
      have hmaps : G.image f ⊆ Finset.range (p ^ (b * D)) ×ˢ S_hi := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        simp only [G, Finset.mem_filter] at hy
        rcases hy with ⟨hylt, hydig⟩
        have hylt' : y < p ^ ((b + 1) * D) := Finset.mem_range.mp hylt
        have hdiv_lt : y / p ^ (b * D) < p ^ D := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
          have heq : p ^ D * p ^ (b * D) = p ^ ((b + 1) * D) := by
            rw [← pow_add]; congr 1; ring
          omega
        dsimp only [f]
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y (pow_pos hp.pos _)), ?_⟩
        simp only [S_hi, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hdiv_lt, ?_⟩
        intro t ht
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        exact hydig t ht
      calc G.card = (G.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (b * D)) ×ˢ S_hi).card := Finset.card_le_card hmaps
        _ = p ^ (b * D) * S_hi.card := by rw [Finset.card_product, Finset.card_range]
        _ ≤ p ^ (b * D) * ((p + 1) / 2) ^ D := Nat.mul_le_mul_left _ (low_digits_card_le p D hp.two_le)
    have hsub : BadBlock b ⊆ G.biUnion fun y => (Finset.range N).filter (fun x => x % q = y) := by
      intro x hx
      simp only [BadBlock, Finset.mem_filter] at hx
      rcases hx with ⟨hxN, hxdig⟩
      refine Finset.mem_biUnion.mpr ⟨x % q, ?_, Finset.mem_filter.mpr ⟨hxN, rfl⟩⟩
      simp only [G, Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt x hq_pos), ?_⟩
      intro t ht
      have hle_exp : b * D + t < (b + 1) * D := by nlinarith
      have hpow : q = p ^ (b * D + t) * (p * p ^ ((b + 1) * D - 1 - (b * D + t))) := by
        dsimp only [q]
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hdiv : x / p ^ (b * D + t) =
          p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q)) + (x % q) / p ^ (b * D + t) := by
        have h1 : x = p ^ (b * D + t) * (p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q))) + x % q := by
          calc x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
            _ = p ^ (b * D + t) * (p * (p ^ ((b + 1) * D - 1 - (b * D + t)) * (x / q))) + x % q := by
                rw [hpow]; ring
        conv_lhs => rw [h1]
        rw [Nat.mul_add_div (pow_pos hp.pos _)]
      rw [show ((x % q) / p ^ (b * D + t)) % p = (x / p ^ (b * D + t)) % p by rw [hdiv, Nat.mul_add_mod]]
      exact hxdig t ht
    have hcard_nat : (BadBlock b).card ≤ p ^ (b * D) * ((p + 1) / 2) ^ D * (N / q + 1) := by
      calc (BadBlock b).card ≤ (G.biUnion fun y => (Finset.range N).filter (fun x => x % q = y)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ G, ((Finset.range N).filter (fun x => x % q = y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ G, (N / q + 1) := Finset.sum_le_sum fun y _ => card_range_modEq_le N q y
        _ = G.card * (N / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ p ^ (b * D) * ((p + 1) / 2) ^ D * (N / q + 1) := Nat.mul_le_mul_right _ hG_card
    have hdiv_real : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ (b * D) * (p : ℝ) ^ D) := by
      have hq_eq : (q : ℝ) = (p : ℝ) ^ (b * D) * (p : ℝ) ^ D := by
        dsimp only [q]
        rw [show (b + 1) * D = b * D + D by ring, pow_add]
        push_cast
        rfl
      rw [← hq_eq, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N q
    have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 := hp.two_le
      have hnat : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
      exact_mod_cast hnat
    have hG_le_top : p ^ (b * D) * ((p + 1) / 2) ^ D ≤ p ^ (M * D) := by
      have hhalf : (p + 1) / 2 ≤ p := by have := hp.two_le; omega
      calc p ^ (b * D) * ((p + 1) / 2) ^ D ≤ p ^ (b * D) * p ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhalf D)
        _ = p ^ ((b + 1) * D) := by rw [← pow_add]; congr 1; ring
        _ ≤ p ^ (M * D) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right D (by omega))
    calc ((BadBlock b).card : ℝ)
        ≤ ((p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D) * (((N / q : ℕ) : ℝ) + 1) := by
          exact_mod_cast hcard_nat
      _ ≤ ((p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D) *
            ((N : ℝ) / ((p : ℝ) ^ (b * D) * (p : ℝ) ^ D) + 1) := by gcongr
      _ = (N : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D +
            (p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D := by
          rw [div_pow]
          have hp0 : (p : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (N : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (M * D) : ℕ) : ℝ) := by
          have h1 : ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D ≤ (2 / 3 : ℝ) ^ D :=
            pow_le_pow_left₀ (by positivity) hratio D
          have h2 : (N : ℝ) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ D ≤ (N : ℝ) * (2 / 3 : ℝ) ^ D :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : (p : ℝ) ^ (b * D) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ D ≤ ((p ^ (M * D) : ℕ) : ℝ) := by
            exact_mod_cast hG_le_top
          linarith
  -- Combine BadHi and BadLo in ℝ
  have hBad_real : (K : ℝ) * (Bad.card : ℝ) ≤ (N : ℝ) := by
    have hcard_le : (Bad.card : ℝ) ≤ (BadHi.card : ℝ) + (BadLo.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    have hBadLo_real : (BadLo.card : ℝ) ≤ (M : ℝ) * ((N : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (M * D) : ℕ) : ℝ)) := by
      have h1 : (BadLo.card : ℝ) ≤ ∑ b ∈ Finset.range M, ((BadBlock b).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (BadLo.card : ℝ)
          ≤ ∑ b ∈ Finset.range M, ((BadBlock b).card : ℝ) := h1
        _ ≤ ∑ _b ∈ Finset.range M, ((N : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (M * D) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hBadBlock
        _ = (M : ℝ) * ((N : ℝ) * (2 / 3 : ℝ) ^ D + ((p ^ (M * D) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hBadHi_real : (K : ℝ) * (BadHi.card : ℝ) ≤ (N : ℝ) / 4 + (K : ℝ) * (L : ℝ) := by
      have hdiv : ((N / p ^ r : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ r : ℕ) := by
        have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos r
        rw [le_div_iff₀ hpr_pos]
        exact_mod_cast Nat.div_mul_le_self N (p ^ r)
      have h1 : (K : ℝ) * (BadHi.card : ℝ) ≤ (K : ℝ) * ((L : ℝ) * (((N / p ^ r : ℕ) : ℝ) + 1)) := by
        have := Nat.mul_le_mul_left K hBadHi
        exact_mod_cast this
      have h2 : (K : ℝ) * (L : ℝ) * ((N : ℝ) / (p ^ r : ℕ)) ≤ (N : ℝ) / 4 := by
        have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos r
        have hpr_real : 4 * (K : ℝ) * ((L : ℝ) + 1) ≤ ((p ^ r : ℕ) : ℝ) := by exact_mod_cast hpr_ge
        have hKL : 4 * (K : ℝ) * (L : ℝ) ≤ ((p ^ r : ℕ) : ℝ) := by nlinarith
        rw [show (K : ℝ) * (L : ℝ) * ((N : ℝ) / (p ^ r : ℕ)) = ((K : ℝ) * (L : ℝ) * (N : ℝ)) / (p ^ r : ℕ) by ring]
        rw [div_le_div_iff₀ hpr_pos (by norm_num)]
        nlinarith
      calc (K : ℝ) * (BadHi.card : ℝ)
          ≤ (K : ℝ) * ((L : ℝ) * ((N : ℝ) / (p ^ r : ℕ) + 1)) := by
            calc (K : ℝ) * (BadHi.card : ℝ) ≤ (K : ℝ) * ((L : ℝ) * (((N / p ^ r : ℕ) : ℝ) + 1)) := h1
              _ ≤ _ := by gcongr
        _ = (K : ℝ) * (L : ℝ) * ((N : ℝ) / (p ^ r : ℕ)) + (K : ℝ) * (L : ℝ) := by ring
        _ ≤ (N : ℝ) / 4 + (K : ℝ) * (L : ℝ) := by linarith
    have hLo_part1 : (K : ℝ) * ((M : ℝ) * ((N : ℝ) * (2 / 3 : ℝ) ^ D)) ≤ (N : ℝ) / 4 := by
      have hMle : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      have hmul : 4 * (K : ℝ) * (M : ℝ) * (2 / 3 : ℝ) ^ D ≤ 1 := by
        calc 4 * (K : ℝ) * (M : ℝ) * (2 / 3 : ℝ) ^ D
            ≤ 4 * (K : ℝ) * ((M + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ D := by gcongr
          _ ≤ 1 := hD_bound
      nlinarith
    have hconst : (K : ℝ) * (L : ℝ) + (K : ℝ) * ((M : ℝ) * ((p ^ (M * D) : ℕ) : ℝ)) ≤ (N : ℝ) / 4 := by
      have hA_le : (A_const : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt hN
      have hA_eq : (A_const : ℝ) = 4 * ((K : ℝ) * (L : ℝ) + (K : ℝ) * ((M : ℝ) * ((p ^ (M * D) : ℕ) : ℝ))) := by
        dsimp only [A_const]; push_cast; ring
      linarith
    nlinarith
  exact_mod_cast hBad_real

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3.H2 := by
  intro B L c
  by_cases hc0 : c = 0
  · subst hc0; exact ⟨0, fun N _ => by simp⟩
  let P : Finset ℕ := (Finset.Icc 1 B).filter Nat.Prime
  have hP_card : P.card ≤ B := by
    calc P.card ≤ (Finset.Icc 1 B).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = B := by simp
  have hex : ∀ p ∈ P, ∃ A : ℕ, ∀ N > A,
      (c * (B + 1)) * ((Finset.range N).filter (fun x =>
        x.centralBinom.factorization p < 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p)).card ≤ N := by
    intro p hp
    exact single_prime_density p L (c * (B + 1)) (Finset.mem_filter.mp hp).2
      (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (Nat.succ_pos B))
  choose Ap hAp using hex
  let A : ℕ := P.attach.sup (fun p => Ap p.1 p.2)
  refine ⟨A, fun N hN => ?_⟩
  let Bad := (Finset.range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
    x.centralBinom.factorization p < 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p)
  let BadP : ℕ → Finset ℕ := fun p => (Finset.range N).filter (fun x =>
    x.centralBinom.factorization p < 2 * (∏ j ∈ Finset.range L, (x + j + 1)).factorization p)
  have hsub : Bad ⊆ P.biUnion BadP := by
    intro x hx
    simp only [Bad, Finset.mem_filter] at hx
    rcases hx with ⟨hxN, p, hpB, hpp, hlt⟩
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, hpB⟩, hpp⟩, ?_⟩
    simp only [BadP, Finset.mem_filter]
    exact ⟨hxN, hlt⟩
  have hsum : (c * (B + 1)) * Bad.card ≤ P.card * N := by
    calc (c * (B + 1)) * Bad.card
        ≤ (c * (B + 1)) * (P.biUnion BadP).card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ (c * (B + 1)) * ∑ p ∈ P, (BadP p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p ∈ P, (c * (B + 1)) * (BadP p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ P, N := by
          apply Finset.sum_le_sum
          intro p hp
          have hAp_le : Ap p hp ≤ A :=
            Finset.le_sup (f := fun q : {q // q ∈ P} => Ap q.1 q.2) (Finset.mem_attach P ⟨p, hp⟩)
          exact hAp p hp N (lt_of_le_of_lt hAp_le hN)
      _ = P.card * N := by rw [Finset.sum_const, smul_eq_mul]
  have hB1 : P.card * N ≤ (B + 1) * N := Nat.mul_le_mul_right N (by omega)
  have hmul : (B + 1) * (c * Bad.card) ≤ (B + 1) * N := by
    calc (B + 1) * (c * Bad.card) = (c * (B + 1)) * Bad.card := by ring
      _ ≤ (B + 1) * N := hsum.trans hB1
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos B)
