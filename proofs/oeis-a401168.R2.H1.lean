import OMAReductions.R_oeis_a401168_R2

-- Proof of oeis-a401168.R2.H1
-- Brackets alpha = log (2 + sqrt 3) / 2 = artanh (1 / sqrt 3) via 900 terms of its
-- power series in fixed-point integer arithmetic (base 3^900) and a 1500-bit sqrt(3)
-- bracket, extracts the exact first 391 continued-fraction partial quotients by
-- simultaneous Euclidean division on the lower and upper rational endpoints, and
-- certifies all 195 even convergents k < 390 using small quadratic-nonresidue moduli <= 31.

namespace OMA_A401168_R2_H1

open Real Finset

/-! ### Part 1: Exact rational bracket for alpha = log (2 + sqrt 3) / 2 -/

private noncomputable def alphaVal : ℝ := Real.log (2 + Real.sqrt 3) / 2

private lemma hasSum_alphaVal :
    HasSum (fun j : ℕ => (1 / Real.sqrt 3) * (1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j))) alphaVal := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by nlinarith
  have hx_pos : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
  have hx_lt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hs3_gt1
  have hser := (Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_pos hx_pos])).mul_left (1 / 2 : ℝ)
  have hlog : (1 / 2 : ℝ) * (Real.log (1 + 1 / Real.sqrt 3) - Real.log (1 - 1 / Real.sqrt 3)) = alphaVal := by
    rw [← Real.log_div (by positivity) (sub_pos.mpr hx_lt1).ne']
    have hfrac : (1 + 1 / Real.sqrt 3) / (1 - 1 / Real.sqrt 3) = 2 + Real.sqrt 3 := by
      have hsub_ne : Real.sqrt 3 - 1 ≠ 0 := by linarith
      field_simp [hs3_pos.ne', hsub_ne]
      nlinarith [hs3_sq]
    rw [hfrac]
    dsimp [alphaVal]
    ring
  rw [hlog] at hser
  have hterm : (fun j : ℕ => (1 / 2 : ℝ) * (2 * (1 / (2 * (j : ℝ) + 1)) * (1 / Real.sqrt 3) ^ (2 * j + 1))) =
      fun j : ℕ => (1 / Real.sqrt 3) * (1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j)) := by
    funext j
    rw [pow_succ, pow_mul, div_pow, one_pow, hs3_sq]
    have hden : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (3 : ℝ) ^ j ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp [hs3_pos.ne', hden, h3]
  rwa [hterm] at hser

private lemma hasSum_sqrt3_mul_alpha :
    HasSum (fun j : ℕ => 1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j)) (Real.sqrt 3 * alphaVal) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h := hasSum_alphaVal.mul_left (Real.sqrt 3)
  have hterm : (fun j : ℕ => Real.sqrt 3 * ((1 / Real.sqrt 3) * (1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j)))) =
      fun j : ℕ => 1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j) := by
    funext j
    field_simp [hs3_pos.ne']
  rwa [hterm] at h

private def sumTree : ℕ → ℕ → ℕ → ℕ × ℕ
  | _, 0, pw => (0, pw)
  | lo, 1, pw =>
    let pw1 := pw * 3
    (pw1 / (2 * lo + 1), pw1)
  | lo, len + 2, pw =>
    let half := (len + 2) / 2
    let (sR, pwMid) := sumTree (lo + half) (len + 2 - half) pw
    let (sL, pwL) := sumTree lo half pwMid
    (sL + sR, pwL)

private lemma sumTree_spec : ∀ (len lo pw : ℕ),
    (sumTree lo len pw).2 = pw * 3 ^ len ∧
    (sumTree lo len pw).1 =
      ∑ j ∈ Finset.range len, (pw * 3 ^ (len - j)) / (2 * (lo + j) + 1) := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo pw
    match len with
    | 0 => simp [sumTree]
    | 1 => simp [sumTree]
    | len + 2 =>
      let half := (len + 2) / 2
      have hhalf_lt : half < len + 2 := by dsimp [half]; omega
      have hrem_lt : len + 2 - half < len + 2 := by dsimp [half]; omega
      have hR := ih (len + 2 - half) hrem_lt (lo + half) pw
      set resR := sumTree (lo + half) (len + 2 - half) pw
      have hL := ih half hhalf_lt lo resR.2
      set resL := sumTree lo half resR.2
      have hdef : sumTree lo (len + 2) pw = (resL.1 + resR.1, resL.2) := by
        simp [sumTree, half, resR, resL]
      rw [hdef]
      constructor
      · dsimp only
        rw [hL.1, hR.1, mul_assoc, ← pow_add]
        congr 2
        omega
      · dsimp only
        rw [hL.2, hR.2, hR.1]
        have hsplit : len + 2 = half + (len + 2 - half) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hjlt : j < half := Finset.mem_range.mp hj
          rw [mul_assoc, ← pow_add]
          have hexp : len + 2 - half + (half - j) = half + (len + 2 - half) - j := by omega
          rw [hexp]
        · apply Finset.sum_congr rfl
          intro j hj
          have hjlt : j < len + 2 - half := Finset.mem_range.mp hj
          congr 1
          · congr 2; omega
          · congr 1; ring

private def N_terms : ℕ := 900
private def K_bits : ℕ := 1500
private def B_scale : ℕ := 2 ^ K_bits

private def sSqrt3 : ℕ :=
  60751096833582778785871018289578510446112428376326122416743780210526816733712898087191337089331627965752471405757728769696877805193779465400455075790803453484934651183644201207293452236189803319259737792330966520855837529613231876716387150221394619050986130817090186551984309583908570886906474099545048315485270088234270732737281034062556705160947124600555451685159201276880792842395155358904347806620852859012080743367373636093230137106336439199348402

private def sumLoVal : ℕ := (sumTree 0 N_terms 1).1
private def M_scale : ℕ := (sumTree 0 N_terms 1).2

private def L_num : ℕ := sumLoVal * B_scale
private def L_den : ℕ := M_scale * (sSqrt3 + 1)
private def U_num : ℕ := (sumLoVal + N_terms + 1) * B_scale
private def U_den : ℕ := M_scale * sSqrt3

private lemma M_scale_eq : M_scale = 3 ^ N_terms := by
  have h := (sumTree_spec N_terms 0 1).1
  simpa [M_scale] using h

set_option maxRecDepth 20000 in
private lemma sSqrt3_bounds_nat :
    sSqrt3 * sSqrt3 < 3 * (B_scale * B_scale) ∧ 3 * (B_scale * B_scale) < (sSqrt3 + 1) * (sSqrt3 + 1) := by
  decide +kernel

private lemma sSqrt3_bounds_real :
    (sSqrt3 : ℝ) < Real.sqrt 3 * (B_scale : ℝ) ∧ Real.sqrt 3 * (B_scale : ℝ) < (sSqrt3 : ℝ) + 1 := by
  have hnat := sSqrt3_bounds_nat
  have h1 : ((sSqrt3 : ℝ)) ^ 2 < (Real.sqrt 3 * (B_scale : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have : ((sSqrt3 * sSqrt3 : ℕ) : ℝ) < ((3 * (B_scale * B_scale) : ℕ) : ℝ) := by exact_mod_cast hnat.1
    simp only [Nat.cast_mul, Nat.cast_ofNat] at this
    linarith
  have h2 : (Real.sqrt 3 * (B_scale : ℝ)) ^ 2 < ((sSqrt3 : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have : ((3 * (B_scale * B_scale) : ℕ) : ℝ) < (((sSqrt3 + 1) * (sSqrt3 + 1) : ℕ) : ℝ) := by exact_mod_cast hnat.2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    linarith
  have hs : 0 ≤ (sSqrt3 : ℝ) := Nat.cast_nonneg _
  have hpos : 0 ≤ Real.sqrt 3 * (B_scale : ℝ) := mul_nonneg (Real.sqrt_nonneg 3) (Nat.cast_nonneg _)
  generalize (sSqrt3 : ℝ) = s at h1 h2 hs ⊢
  generalize Real.sqrt 3 * (B_scale : ℝ) = t at h1 h2 hpos ⊢
  clear hnat
  constructor <;> nlinarith only [h1, h2, hs, hpos]

private lemma alpha_bracket :
    (L_num : ℝ) / (L_den : ℝ) < alphaVal ∧ alphaVal < (U_num : ℝ) / (U_den : ℝ) := by
  let f : ℕ → ℝ := fun j => 1 / ((2 * (j : ℝ) + 1) * (3 : ℝ) ^ j)
  have hf_sum : HasSum f (Real.sqrt 3 * alphaVal) := hasSum_sqrt3_mul_alpha
  have htail_sum : HasSum (fun k : ℕ => f (k + N_terms))
      (Real.sqrt 3 * alphaVal - ∑ j ∈ Finset.range N_terms, f j) :=
    (hasSum_nat_add_iff' N_terms).mpr hf_sum
  have htail_pos : 0 < ∑' k : ℕ, f (k + N_terms) := by
    have h0 : 0 < f (0 + N_terms) := by dsimp [f]; positivity
    have hle := htail_sum.summable.le_tsum 0 (fun k _ => by dsimp [f]; positivity)
    linarith
  have hgeom : HasSum (fun k : ℕ => ((1 / 3 : ℝ) ^ N_terms / (2 * (N_terms : ℝ) + 1)) * (1 / 3 : ℝ) ^ k)
      (((1 / 3 : ℝ) ^ N_terms / (2 * (N_terms : ℝ) + 1)) * (1 - 1 / 3 : ℝ)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_le : ∑' k : ℕ, f (k + N_terms) ≤
      ((1 / 3 : ℝ) ^ N_terms / (2 * (N_terms : ℝ) + 1)) * (1 - 1 / 3 : ℝ)⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine Summable.tsum_le_tsum ?_ htail_sum.summable hgeom.summable
    intro k
    dsimp [f]
    rw [pow_add, one_div_pow, one_div_pow]
    have hden : (2 * (N_terms : ℝ) + 1) ≤ 2 * ((k + N_terms : ℕ) : ℝ) + 1 := by
      push_cast; linarith
    have h1 : (1 : ℝ) / (2 * ((k + N_terms : ℕ) : ℝ) + 1) ≤ 1 / (2 * (N_terms : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hden
    have h2 : (1 : ℝ) / ((2 * ((k + N_terms : ℕ) : ℝ) + 1) * ((3 : ℝ) ^ k * (3 : ℝ) ^ N_terms)) =
        (1 / (2 * ((k + N_terms : ℕ) : ℝ) + 1)) * ((3 : ℝ) ^ N_terms)⁻¹ * ((3 : ℝ) ^ k)⁻¹ := by
      field_simp
    rw [h2]
    have h3 : (1 / ((3 : ℝ) ^ N_terms) / (2 * (N_terms : ℝ) + 1)) * (1 / (3 : ℝ) ^ k) =
        (1 / (2 * (N_terms : ℝ) + 1)) * ((3 : ℝ) ^ N_terms)⁻¹ * ((3 : ℝ) ^ k)⁻¹ := by
      field_simp
    rw [h3]
    gcongr
  have htail_lt : (3 : ℝ) ^ N_terms * (∑' k : ℕ, f (k + N_terms)) < 1 := by
    have hmul := mul_le_mul_of_nonneg_left htail_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N_terms)
    have hsimp : (3 : ℝ) ^ N_terms * (((1 / 3 : ℝ) ^ N_terms / (2 * (N_terms : ℝ) + 1)) * (1 - 1 / 3 : ℝ)⁻¹) =
        3 / (2 * (2 * (N_terms : ℝ) + 1)) := by
      rw [one_div_pow]
      have h3 : (3 : ℝ) ^ N_terms ≠ 0 := by positivity
      field_simp [h3]
      ring
    rw [hsimp] at hmul
    have hsmall : (3 : ℝ) / (2 * (2 * (N_terms : ℝ) + 1)) < 1 := by
      norm_num [N_terms]
    linarith
  have hsum_eq : (sumLoVal : ℝ) = ∑ j ∈ Finset.range N_terms, ((3 ^ (N_terms - j) / (2 * j + 1) : ℕ) : ℝ) := by
    have h := (sumTree_spec N_terms 0 1).2
    simp only [one_mul, zero_add] at h
    change ((sumTree 0 N_terms 1).1 : ℝ) = _
    rw [h]
    push_cast
    rfl
  have hpart_bounds : (sumLoVal : ℝ) ≤ (3 : ℝ) ^ N_terms * (∑ j ∈ Finset.range N_terms, f j) ∧
      (3 : ℝ) ^ N_terms * (∑ j ∈ Finset.range N_terms, f j) ≤ (sumLoVal : ℝ) + (N_terms : ℝ) := by
    rw [hsum_eq, Finset.mul_sum]
    have hterm_eq : ∀ j ∈ Finset.range N_terms,
        (3 : ℝ) ^ N_terms * f j = ((3 ^ (N_terms - j) : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
      intro j hj
      have hjlt : j < N_terms := Finset.mem_range.mp hj
      dsimp [f]
      push_cast
      have hpow : (3 : ℝ) ^ N_terms = (3 : ℝ) ^ (N_terms - j) * (3 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjlt.le]
      rw [hpow]
      have h3j : (3 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h3j]
    constructor
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [hterm_eq j hj]
      have hdiv : ((3 ^ (N_terms - j) / (2 * j + 1)) * (2 * j + 1) : ℕ) ≤ 3 ^ (N_terms - j) :=
        Nat.div_mul_le_self _ _
      have hdivR : ((3 ^ (N_terms - j) / (2 * j + 1) : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤
          ((3 ^ (N_terms - j) : ℕ) : ℝ) := by exact_mod_cast hdiv
      exact (le_div_iff₀ (by positivity)).mpr hdivR
    · have hN : (N_terms : ℝ) = ∑ _j ∈ Finset.range N_terms, (1 : ℝ) := by simp
      rw [hN, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hterm_eq j hj]
      have hdm := Nat.div_add_mod (3 ^ (N_terms - j)) (2 * j + 1)
      have hmod := Nat.mod_lt (3 ^ (N_terms - j)) (by omega : 0 < 2 * j + 1)
      have hle : 3 ^ (N_terms - j) ≤ (3 ^ (N_terms - j) / (2 * j + 1) + 1) * (2 * j + 1) := by
        nlinarith
      have hleR : ((3 ^ (N_terms - j) : ℕ) : ℝ) ≤
          (((3 ^ (N_terms - j) / (2 * j + 1) : ℕ) : ℝ) + 1) * ((2 * j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      exact (div_le_iff₀ (by positivity)).mpr hleR
  have hfull_eq : Real.sqrt 3 * alphaVal =
      (∑ j ∈ Finset.range N_terms, f j) + ∑' k : ℕ, f (k + N_terms) := by
    rw [htail_sum.tsum_eq]; ring
  have hscaled_lo : (sumLoVal : ℝ) < (M_scale : ℝ) * (Real.sqrt 3 * alphaVal) := by
    rw [M_scale_eq, hfull_eq, mul_add]
    push_cast
    have hpos : 0 < (3 : ℝ) ^ N_terms * ∑' k : ℕ, f (k + N_terms) := mul_pos (by positivity) htail_pos
    linarith [hpart_bounds.1]
  have hscaled_hi : (M_scale : ℝ) * (Real.sqrt 3 * alphaVal) < (sumLoVal : ℝ) + (N_terms : ℝ) + 1 := by
    rw [M_scale_eq, hfull_eq, mul_add]
    push_cast
    linarith [hpart_bounds.2, htail_lt]
  have hs3_b := sSqrt3_bounds_real
  have hM_pos : (0 : ℝ) < (M_scale : ℝ) := by rw [M_scale_eq]; positivity
  have hB_pos : (0 : ℝ) < (B_scale : ℝ) := by dsimp [B_scale]; positivity
  have hs_pos : (0 : ℝ) < (sSqrt3 : ℝ) := by norm_num [sSqrt3]
  have halpha_pos : 0 < alphaVal := by
    dsimp [alphaVal]
    apply div_pos (Real.log_pos _) (by norm_num)
    linarith [Real.sqrt_nonneg 3]
  constructor
  · dsimp [L_num, L_den]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_lt_iff₀ (mul_pos hM_pos (by linarith))]
    have h1 : (sumLoVal : ℝ) * (B_scale : ℝ) <
        ((M_scale : ℝ) * (Real.sqrt 3 * alphaVal)) * (B_scale : ℝ) :=
      mul_lt_mul_of_pos_right hscaled_lo hB_pos
    have h2 : ((M_scale : ℝ) * (Real.sqrt 3 * alphaVal)) * (B_scale : ℝ) =
        alphaVal * ((M_scale : ℝ) * (Real.sqrt 3 * (B_scale : ℝ))) := by ring
    have h3 : alphaVal * ((M_scale : ℝ) * (Real.sqrt 3 * (B_scale : ℝ))) <
        alphaVal * ((M_scale : ℝ) * ((sSqrt3 : ℝ) + 1)) := by
      have := mul_lt_mul_of_pos_left hs3_b.2 hM_pos
      exact mul_lt_mul_of_pos_left this halpha_pos
    linarith
  · dsimp [U_num, U_den]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [lt_div_iff₀ (mul_pos hM_pos hs_pos)]
    have h1 : alphaVal * ((M_scale : ℝ) * (sSqrt3 : ℝ)) <
        alphaVal * ((M_scale : ℝ) * (Real.sqrt 3 * (B_scale : ℝ))) := by
      have := mul_lt_mul_of_pos_left hs3_b.1 hM_pos
      exact mul_lt_mul_of_pos_left this halpha_pos
    have h2 : alphaVal * ((M_scale : ℝ) * (Real.sqrt 3 * (B_scale : ℝ))) =
        ((M_scale : ℝ) * (Real.sqrt 3 * alphaVal)) * (B_scale : ℝ) := by ring
    have h3 : ((M_scale : ℝ) * (Real.sqrt 3 * alphaVal)) * (B_scale : ℝ) <
        ((sumLoVal : ℝ) + (N_terms : ℝ) + 1) * (B_scale : ℝ) :=
      mul_lt_mul_of_pos_right hscaled_hi hB_pos
    linarith

/-! ### Part 2: Continued fraction evaluation and exact bracket stepping -/

private noncomputable def cfTail : ℝ → ℕ → ℝ
  | ξ, 0 => ξ
  | ξ, k + 1 => cfTail (Int.fract ξ)⁻¹ k

private lemma cfTail_succ_eq (ξ : ℝ) (k : ℕ) :
    cfTail ξ (k + 1) = (Int.fract (cfTail ξ k))⁻¹ := by
  induction k generalizing ξ with
  | zero => rfl
  | succ k ih => exact ih (Int.fract ξ)⁻¹

private def evalCF : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + (evalCF (b :: rest))⁻¹

private lemma evalCF_nonneg (l : List ℕ) : 0 ≤ evalCF l := by
  match l with
  | [] => simp [evalCF]
  | [a] => simp [evalCF]
  | a :: b :: rs =>
    change 0 ≤ (a : ℚ) + (evalCF (b :: rs))⁻¹
    have h := evalCF_nonneg (b :: rs)
    positivity

private lemma evalCF_pos_of_pos_head {a : ℕ} {rest : List ℕ} (ha : 0 < a) :
    0 < evalCF (a :: rest) := by
  cases rest with
  | nil => simpa [evalCF] using (Nat.cast_pos.mpr ha : (0 : ℚ) < a)
  | cons b rs =>
    change 0 < (a : ℚ) + (evalCF (b :: rs))⁻¹
    have h1 : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
    have h2 : 0 ≤ (evalCF (b :: rs))⁻¹ := inv_nonneg.mpr (evalCF_nonneg (b :: rs))
    linarith

private lemma bracket_step {ξ : ℝ} {ln ld un ud : ℕ}
    (hld : 0 < ld) (hud : 0 < ud)
    (hlo : (ln : ℝ) / (ld : ℝ) < ξ) (hhi : ξ < (un : ℝ) / (ud : ℝ))
    (hq : ln / ld = un / ud) (hrl : 0 < ln % ld) (hru : 0 < un % ud) :
    ⌊ξ⌋ = (ln / ld : ℤ) ∧
    0 < Int.fract ξ ∧
    (ud : ℝ) / ((un % ud : ℕ) : ℝ) < (Int.fract ξ)⁻¹ ∧
    (Int.fract ξ)⁻¹ < (ld : ℝ) / ((ln % ld : ℕ) : ℝ) := by
  set q := ln / ld
  have hldR : (0 : ℝ) < ld := Nat.cast_pos.mpr hld
  have hudR : (0 : ℝ) < ud := Nat.cast_pos.mpr hud
  have hrlR : (0 : ℝ) < (ln % ld : ℕ) := Nat.cast_pos.mpr hrl
  have hruR : (0 : ℝ) < (un % ud : ℕ) := Nat.cast_pos.mpr hru
  have hln_eq : (ln : ℝ) = (q : ℝ) * ld + (ln % ld : ℕ) := by
    have := Nat.div_add_mod ln ld
    have hcast : ((ld * q + ln % ld : ℕ) : ℝ) = (ln : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hun_eq : (un : ℝ) = (q : ℝ) * ud + (un % ud : ℕ) := by
    have := Nat.div_add_mod un ud
    rw [← hq] at this
    have hcast : ((ud * q + un % ud : ℕ) : ℝ) = (un : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hlt1 : (ln % ld : ℕ) < ld := Nat.mod_lt ln hld
  have hlt2 : (un % ud : ℕ) < ud := Nat.mod_lt un hud
  have hlo' : (q : ℝ) + (ln % ld : ℕ) / (ld : ℝ) < ξ := by
    have : (ln : ℝ) / (ld : ℝ) = (q : ℝ) + (ln % ld : ℕ) / (ld : ℝ) := by
      rw [hln_eq]; field_simp [hldR.ne']
    linarith
  have hhi' : ξ < (q : ℝ) + (un % ud : ℕ) / (ud : ℝ) := by
    have : (un : ℝ) / (ud : ℝ) = (q : ℝ) + (un % ud : ℕ) / (ud : ℝ) := by
      rw [hun_eq]; field_simp [hudR.ne']
    linarith
  have hfrac_lo : (ln % ld : ℕ) / (ld : ℝ) < ξ - (q : ℝ) := by linarith
  have hfrac_hi : ξ - (q : ℝ) < (un % ud : ℕ) / (ud : ℝ) := by linarith
  have hru_lt1 : ((un % ud : ℕ) : ℝ) / (ud : ℝ) < 1 := (div_lt_one hudR).mpr (by exact_mod_cast hlt2)
  have hfloor : ⌊ξ⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · have : (0 : ℝ) < (ln % ld : ℕ) / (ld : ℝ) := div_pos hrlR hldR
      linarith
    · linarith
  have hfract_eq : Int.fract ξ = ξ - (q : ℝ) := by
    rw [Int.fract, hfloor]; push_cast; rfl
  have hfract_pos : 0 < Int.fract ξ := by
    rw [hfract_eq]
    have : (0 : ℝ) < (ln % ld : ℕ) / (ld : ℝ) := div_pos hrlR hldR
    linarith
  refine ⟨hfloor, hfract_pos, ?_, ?_⟩
  · have h1 : (Int.fract ξ) < ((un % ud : ℕ) : ℝ) / (ud : ℝ) := by rwa [hfract_eq]
    have h2 := inv_strictAnti₀ hfract_pos h1
    simpa [inv_div] using h2
  · have h1 : ((ln % ld : ℕ) : ℝ) / (ld : ℝ) < Int.fract ξ := by rwa [hfract_eq]
    have h2 := inv_strictAnti₀ (div_pos hrlR hldR) h1
    simpa [inv_div] using h2

private lemma convergent_eq_evalCF :
    ∀ (l : List ℕ) (hnn : l ≠ []) (ξ : ℝ),
      (∀ i (hi : i < l.length),
        ⌊cfTail ξ i⌋ = (l[i] : ℤ) ∧ 0 < Int.fract (cfTail ξ i) ∧ (0 < i → 0 < l[i])) →
      ξ.convergent (l.length - 1) = evalCF l ∧
      (Even (l.length - 1) → (evalCF l : ℝ) < ξ) ∧
      (Odd (l.length - 1) → ξ < (evalCF l : ℝ)) := by
  intro l
  induction l with
  | nil => intro hnn; exact absurd rfl hnn
  | cons a rest ih =>
    intro _ ξ hspec
    have h0 := hspec 0 (by simp)
    have hfl0 : ⌊ξ⌋ = (a : ℤ) := h0.1
    have hfr0 : 0 < Int.fract ξ := h0.2.1
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Real.convergent_zero, evalCF]
      refine ⟨by rw [hfl0]; simp, ?_, fun hodd => absurd hodd (by decide)⟩
      intro _
      have : Int.fract ξ = ξ - (a : ℝ) := by rw [Int.fract, hfl0]; push_cast; rfl
      have hcast : (((a : ℚ) : ℝ)) = (a : ℝ) := by simp
      rw [hcast]
      linarith
    | cons b rs =>
      have hsub : ∀ i (hi : i < (b :: rs).length),
          ⌊cfTail (Int.fract ξ)⁻¹ i⌋ = ((b :: rs)[i] : ℤ) ∧
          0 < Int.fract (cfTail (Int.fract ξ)⁻¹ i) ∧
          (0 < i → 0 < (b :: rs)[i]) := by
        intro i hi
        have h := hspec (i + 1) (by simpa using Nat.succ_lt_succ hi)
        exact ⟨h.1, h.2.1, fun _ => h.2.2 (Nat.succ_pos i)⟩
      have hrec := ih (List.cons_ne_nil b rs) (Int.fract ξ)⁻¹ hsub
      have hb_pos : 0 < b := (hspec 1 (by simp)).2.2 (by decide)
      have heval_pos : (0 : ℝ) < (evalCF (b :: rs) : ℝ) := by
        exact_mod_cast evalCF_pos_of_pos_head hb_pos
      have hinv_pos : (0 : ℝ) < (Int.fract ξ)⁻¹ := inv_pos.mpr hfr0
      have hxi_eq : ξ = (a : ℝ) + ((Int.fract ξ)⁻¹)⁻¹ := by
        rw [inv_inv, Int.fract, hfl0]; push_cast; ring
      have hlen : (a :: b :: rs).length - 1 = ((b :: rs).length - 1) + 1 := by simp
      have hconv : ξ.convergent ((a :: b :: rs).length - 1) = evalCF (a :: b :: rs) := by
        rw [hlen, Real.convergent_succ, hfl0, hrec.1]
        simp [evalCF]
      refine ⟨hconv, ?_, ?_⟩
      · intro hev
        rw [hlen] at hev
        have hodd : Odd ((b :: rs).length - 1) := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
        have hlt := hrec.2.2 hodd
        have hinv := inv_strictAnti₀ hinv_pos hlt
        simp only [evalCF, Rat.cast_add, Rat.cast_natCast, Rat.cast_inv]
        linarith
      · intro hodd
        rw [hlen] at hodd
        have hev : Even ((b :: rs).length - 1) := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
        have hlt := hrec.2.1 hev
        have hinv := inv_strictAnti₀ heval_pos hlt
        simp only [evalCF, Rat.cast_add, Rat.cast_natCast, Rat.cast_inv]
        linarith

private def evalMat (p1 q1 p0 q0 : ℕ) : List ℕ → ℕ × ℕ × ℕ × ℕ
  | [] => (p1, q1, p0, q0)
  | a :: rest => evalMat (a * p1 + p0) (a * q1 + q0) p1 q1 rest

private lemma evalMat_spec :
    ∀ (rest : List ℕ) (p1 q1 p0 q0 : ℕ),
      0 < q1 →
      (∀ x ∈ rest, 0 < x) →
      let (P, Q, Pp, Qp) := evalMat p1 q1 p0 q0 rest
      0 < Q ∧
      ((P : ℤ) * (Qp : ℤ) - (Q : ℤ) * (Pp : ℤ) =
        (-1 : ℤ) ^ rest.length * ((p1 : ℤ) * (q0 : ℤ) - (q1 : ℤ) * (p0 : ℤ))) ∧
      (∀ (_hne : rest ≠ []),
        ((P : ℚ) / (Q : ℚ)) =
          ((p1 : ℚ) * evalCF rest + (p0 : ℚ)) / ((q1 : ℚ) * evalCF rest + (q0 : ℚ))) := by
  intro rest
  induction rest with
  | nil =>
    intro p1 q1 p0 q0 hq1 _
    refine ⟨hq1, by simp, fun hne => absurd rfl hne⟩
  | cons b rs ih =>
    intro p1 q1 p0 q0 hq1 hpos
    have hb : 0 < b := hpos b (by simp)
    have hrs : ∀ x ∈ rs, 0 < x := fun x hx => hpos x (by simp [hx])
    have hq1' : 0 < b * q1 + q0 := by nlinarith
    have hrec := ih (b * p1 + p0) (b * q1 + q0) p1 q1 hq1' hrs
    simp only [evalMat]
    refine ⟨hrec.1, ?_, ?_⟩
    · rw [hrec.2.1]
      simp only [List.length_cons, pow_succ]
      push_cast
      ring
    · intro _
      cases rs with
      | nil =>
        simp only [evalMat, evalCF]
        push_cast
        ring_nf
      | cons c rs' =>
        have hstep := hrec.2.2 (List.cons_ne_nil c rs')
        simp only [evalMat]
        rw [hstep]
        have hc : 0 < c := hrs c (by simp)
        set z : ℚ := evalCF (c :: rs')
        have hz : 0 < z := evalCF_pos_of_pos_head hc
        have hden1 : (q1 : ℚ) * ((b : ℚ) + z⁻¹) + (q0 : ℚ) ≠ 0 := by
          have : (0 : ℚ) < (q1 : ℚ) := Nat.cast_pos.mpr hq1
          have : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
          positivity
        have hden2 : ((b * q1 + q0 : ℕ) : ℚ) * z + (q1 : ℚ) ≠ 0 := by
          have : (0 : ℚ) < ((b * q1 + q0 : ℕ) : ℚ) := Nat.cast_pos.mpr hq1'
          positivity
        change _ = ((p1 : ℚ) * ((b : ℚ) + z⁻¹) + (p0 : ℚ)) / ((q1 : ℚ) * ((b : ℚ) + z⁻¹) + (q0 : ℚ))
        push_cast
        field_simp [hz.ne', hden1, hden2]
        ring

private lemma convergent_pq {a0 : ℕ} {rest : List ℕ} (hpos : ∀ x ∈ rest, 0 < x) :
    let (P, Q, Pp, Qp) := evalMat a0 1 1 0 rest
    0 < Q ∧
    Nat.Coprime P Q ∧
    evalCF (a0 :: rest) = (P : ℚ) / (Q : ℚ) ∧
    (evalCF (a0 :: rest)).den = Q ∧
    (P : ℤ) * (Qp : ℤ) - (Q : ℤ) * (Pp : ℤ) = (-1 : ℤ) ^ (rest.length + 1) := by
  have hspec := evalMat_spec rest a0 1 1 0 (by decide) hpos
  obtain ⟨P, Q, Pp, Qp, hres⟩ : ∃ P Q Pp Qp, evalMat a0 1 1 0 rest = (P, Q, Pp, Qp) := ⟨_, _, _, _, rfl⟩
  rw [hres] at hspec ⊢
  have hQ : 0 < Q := hspec.1
  have hdet : (P : ℤ) * (Qp : ℤ) - (Q : ℤ) * (Pp : ℤ) = (-1 : ℤ) ^ (rest.length + 1) := by
    have h := hspec.2.1
    rw [pow_succ]
    push_cast at h ⊢
    linarith
  have hcop : Nat.Coprime P Q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : (Nat.gcd P Q : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left P Q)
    have hd2 : (Nat.gcd P Q : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right P Q)
    have hpm : (Nat.gcd P Q : ℤ) ∣ (-1 : ℤ) ^ (rest.length + 1) := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
    have hnat : Nat.gcd P Q ∣ 1 := by
      rcases Nat.even_or_odd (rest.length + 1) with he | ho
      · rw [he.neg_one_pow] at hpm; exact Int.natCast_dvd_natCast.mp hpm
      · rw [ho.neg_one_pow] at hpm; exact Int.natCast_dvd_natCast.mp (dvd_neg.mp hpm)
    exact Nat.eq_one_of_dvd_one hnat
  have heq : evalCF (a0 :: rest) = (P : ℚ) / (Q : ℚ) := by
    cases rest with
    | nil =>
      have hnil : (a0, 1, 1, 0) = (P, Q, Pp, Qp) := hres
      simp only [Prod.mk.injEq] at hnil
      obtain ⟨rfl, rfl, _, _⟩ := hnil
      simp [evalCF]
    | cons b rs =>
      have h := hspec.2.2 (List.cons_ne_nil b rs)
      rw [h]
      have hb : 0 < b := hpos b (by simp)
      set y : ℚ := evalCF (b :: rs)
      have hy : 0 < y := evalCF_pos_of_pos_head hb
      change (a0 : ℚ) + y⁻¹ = _
      push_cast
      field_simp [hy.ne']
      ring
  have hden : (evalCF (a0 :: rest)).den = Q := by
    set r : ℚ := evalCF (a0 :: rest)
    have hr_nonneg : 0 ≤ r := by
      rw [heq]; positivity
    have hr_num_nn : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
    have hnd : (r.num : ℚ) / (r.den : ℚ) = (P : ℚ) / (Q : ℚ) := by
      rw [Rat.num_div_den, heq]
    have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hrdne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hmulQ : (r.num : ℚ) * (Q : ℚ) = (P : ℚ) * (r.den : ℚ) := by
      field_simp [hQne, hrdne] at hnd
      linarith
    have hmulZ : r.num * (Q : ℤ) = (P : ℤ) * (r.den : ℤ) := by exact_mod_cast hmulQ
    have hmulN : r.num.natAbs * Q = P * r.den := by
      have habs := congrArg Int.natAbs hmulZ
      simpa [Int.natAbs_mul] using habs
    have hd1 : r.den ∣ Q := by
      have h1 : r.den ∣ r.num.natAbs * Q := ⟨P, by linarith⟩
      exact r.reduced.symm.dvd_of_dvd_mul_left h1
    have hd2 : Q ∣ r.den := by
      have h2 : Q ∣ P * r.den := ⟨r.num.natAbs, by linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left h2
    exact Nat.dvd_antisymm hd1 hd2
  exact ⟨hQ, hcop, heq, hden, hdet⟩

private lemma even_convergent_gap {a0 : ℕ} {rest : List ℕ} {a1 a2 : ℕ}
    (hev : Even rest.length) (hpos : ∀ x ∈ rest, 0 < x) (ha1 : 0 < a1) (ha2 : 0 < a2) :
    let (_, Q0, _, _) := evalMat a0 1 1 0 rest
    let (_, Q2, _, _) := evalMat a0 1 1 0 (rest ++ [a1, a2])
    ((evalCF (a0 :: (rest ++ [a1, a2])) : ℝ) - (evalCF (a0 :: rest) : ℝ)) =
      (a2 : ℝ) / ((Q0 : ℝ) * (Q2 : ℝ)) := by
  have hpos2 : ∀ x ∈ rest ++ [a1, a2], 0 < x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hpos x hx
    · exact ha1
    · exact ha2
  have h0 := convergent_pq (a0 := a0) hpos
  have h2 := convergent_pq (a0 := a0) hpos2
  have hpos1 : ∀ x ∈ rest ++ [a1], 0 < x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl
    · exact hpos x hx
    · exact ha1
  have h1 := convergent_pq (a0 := a0) hpos1
  have happ : ∀ (p1 q1 p0 q0 : ℕ) (l1 l2 : List ℕ),
      evalMat p1 q1 p0 q0 (l1 ++ l2) =
        let (x1, y1, x0, y0) := evalMat p1 q1 p0 q0 l1
        evalMat x1 y1 x0 y0 l2 := by
    intro p1 q1 p0 q0 l1
    induction l1 generalizing p1 q1 p0 q0 with
    | nil => intro l2; rfl
    | cons a ls ih => intro l2; exact ih (a * p1 + p0) (a * q1 + q0) p1 q1 l2
  obtain ⟨P0, Q0, Pp0, Qp0, hr0⟩ : ∃ P0 Q0 Pp0 Qp0, evalMat a0 1 1 0 rest = (P0, Q0, Pp0, Qp0) :=
    ⟨_, _, _, _, rfl⟩
  rw [hr0] at h0 ⊢
  have hr1 : evalMat a0 1 1 0 (rest ++ [a1]) = (a1 * P0 + Pp0, a1 * Q0 + Qp0, P0, Q0) := by
    rw [happ, hr0]; rfl
  have hr2 : evalMat a0 1 1 0 (rest ++ [a1, a2]) =
      (a2 * (a1 * P0 + Pp0) + P0, a2 * (a1 * Q0 + Qp0) + Q0, a1 * P0 + Pp0, a1 * Q0 + Qp0) := by
    rw [happ, hr0]; rfl
  set P1 := a1 * P0 + Pp0
  set Q1 := a1 * Q0 + Qp0
  set P2 := a2 * P1 + P0
  set Q2 := a2 * Q1 + Q0
  have hdet1 : (P1 : ℤ) * (Q0 : ℤ) - (Q1 : ℤ) * (P0 : ℤ) = 1 := by
    have hd := h1.2.2.2.2
    rw [hr1] at hd
    simp only [List.length_append, List.length_singleton] at hd
    have hev2 : Even (rest.length + 1 + 1) := by
      rcases hev with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    rw [hev2.neg_one_pow] at hd
    exact hd
  have hdet2 : (P2 : ℤ) * (Q0 : ℤ) - (Q2 : ℤ) * (P0 : ℤ) = (a2 : ℤ) := by
    dsimp [P2, Q2]
    linear_combination (a2 : ℤ) * hdet1
  have hQ0 : (0 : ℝ) < (Q0 : ℝ) := Nat.cast_pos.mpr h0.1
  have hQ2 : (0 : ℝ) < (Q2 : ℝ) := by
    have := h2.1
    rw [hr2] at this
    exact Nat.cast_pos.mpr this
  have heq0 : (evalCF (a0 :: rest) : ℝ) = (P0 : ℝ) / (Q0 : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h0.2.2.1
    simpa using this
  have heq2 : (evalCF (a0 :: (rest ++ [a1, a2])) : ℝ) = (P2 : ℝ) / (Q2 : ℝ) := by
    have h := h2.2.2.1
    rw [hr2] at h
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa using this
  rw [hr2, heq2, heq0]
  have hdetR : (P2 : ℝ) * (Q0 : ℝ) - (Q2 : ℝ) * (P0 : ℝ) = (a2 : ℝ) := by
    exact_mod_cast hdet2
  field_simp [hQ0.ne', hQ2.ne']
  linarith

/-! ### Part 3: Modular non-square certificate and 391-step CF checker -/

private def checkMods : List ℕ := [4, 8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isNonSqMod (x m : ℕ) : Bool :=
  (List.range m).all (fun r => (r * r) % m != x % m)

private def hasNonSqMod (x : ℕ) : Bool :=
  checkMods.any (fun m => isNonSqMod x m)

private lemma not_sq_of_hasNonSqMod {x : ℕ} (h : hasNonSqMod x = true) : ∀ t : ℕ, t * t ≠ x := by
  intro t ht
  simp only [hasNonSqMod, List.any_eq_true] at h
  obtain ⟨m, hm_mem, hm_ok⟩ := h
  have hm_pos : 0 < m := by
    simp only [checkMods, List.mem_cons, List.not_mem_nil, or_false] at hm_mem
    rcases hm_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [isNonSqMod, List.all_eq_true, bne_iff_ne] at hm_ok
  have hne := hm_ok (t % m) (List.mem_range.mpr (Nat.mod_lt t hm_pos))
  apply hne
  rw [← Nat.mul_mod, ht]

private def checkEvenLoop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | fuel, c, qk, ak2, qk2 =>
    if qk2 ≤ 4 * ak2 * c * c * qk then true
    else match fuel with
      | 0 => false
      | fuel' + 1 =>
        if hasNonSqMod (c * qk) then checkEvenLoop fuel' (c + 2) qk ak2 qk2
        else false

private lemma checkEvenLoop_sound :
    ∀ (fuel c qk ak2 qk2 : ℕ),
      checkEvenLoop fuel c qk ak2 qk2 = true →
      Odd c →
      ∀ (t m : ℕ), Odd t → c ≤ m → m * qk = t * t → qk2 ≤ 4 * ak2 * m * m * qk := by
  intro fuel
  induction fuel with
  | zero =>
    intro c qk ak2 qk2 h hc t m _ hcm _
    unfold checkEvenLoop at h
    split at h
    · rename_i hle
      have hc2 : c * c ≤ m * m := Nat.mul_le_mul hcm hcm
      have h1 : 4 * ak2 * c * c * qk ≤ 4 * ak2 * m * m * qk := by
        have hstep : 4 * ak2 * (c * c) * qk ≤ 4 * ak2 * (m * m) * qk :=
          Nat.mul_le_mul_right qk (Nat.mul_le_mul_left (4 * ak2) hc2)
        simpa [Nat.mul_assoc] using hstep
      exact le_trans hle h1
    · simp at h
  | succ fuel' ih =>
    intro c qk ak2 qk2 h hc t m ht hcm hmul
    unfold checkEvenLoop at h
    split at h
    · rename_i hle
      have hc2 : c * c ≤ m * m := Nat.mul_le_mul hcm hcm
      have h1 : 4 * ak2 * c * c * qk ≤ 4 * ak2 * m * m * qk := by
        have hstep : 4 * ak2 * (c * c) * qk ≤ 4 * ak2 * (m * m) * qk :=
          Nat.mul_le_mul_right qk (Nat.mul_le_mul_left (4 * ak2) hc2)
        simpa [Nat.mul_assoc] using hstep
      exact le_trans hle h1
    · dsimp only at h
      split at h
      · rename_i hnsq
        have hm_odd : Odd m := by
          have htt : Odd (t * t) := ht.mul ht
          rw [← hmul] at htt
          exact (Nat.odd_mul.mp htt).1
        have hm_ne : m ≠ c := by
          intro heq
          subst heq
          exact not_sq_of_hasNonSqMod hnsq t hmul.symm
        have hm_ge : c + 2 ≤ m := by
          obtain ⟨a, rfl⟩ := hc
          obtain ⟨b, rfl⟩ := hm_odd
          omega
        exact ih (c + 2) qk ak2 qk2 h (by obtain ⟨a, rfl⟩ := hc; exact ⟨a + 1, by ring⟩) t m ht hm_ge hmul
      · simp at h

private structure CFState where
  k : ℕ
  ln : ℕ
  ld : ℕ
  un : ℕ
  ud : ℕ
  qPrev : ℕ
  qCurr : ℕ
  ok : Bool

private def stepOne (st : CFState) : CFState :=
  if !st.ok then st
  else
    let a := st.ln / st.ld
    let b := st.un / st.ud
    let rl := st.ln % st.ld
    let ru := st.un % st.ud
    let goodStep := decide (a = b ∧ 0 < rl ∧ 0 < ru ∧ (0 < st.k → 0 < a))
    if !goodStep then { st with ok := false }
    else
      let qNext :=
        if st.k = 0 then 1
        else if st.k = 1 then a
        else a * st.qCurr + st.qPrev
      let evenOk :=
        if 2 ≤ st.k && st.k % 2 == 0 then
          let qk := st.qPrev
          if qk % 2 == 0 then true
          else
            let startC := if st.k == 2 then 9 else 1
            checkEvenLoop 20 startC qk a qNext
        else true
      { k := st.k + 1
        ln := st.ud
        ld := ru
        un := st.ld
        ud := rl
        qPrev := st.qCurr
        qCurr := qNext
        ok := evenOk }

private def stepN : ℕ → CFState → CFState
  | 0, st => st
  | n + 1, st => stepN n (stepOne st)

private def step20 (st : CFState) : CFState := stepN 20 st

private def run391 (st : CFState) : CFState :=
  stepN 11 (step20 (step20 (step20 (step20 (step20 (step20 (step20 (step20 (step20 (step20
    (step20 (step20 (step20 (step20 (step20 (step20 (step20 (step20 (step20 st)))))))))))))))))))

private def initState : CFState :=
  { k := 0, ln := L_num, ld := L_den, un := U_num, ud := U_den, qPrev := 0, qCurr := 1, ok := true }

set_option maxRecDepth 20000 in
private lemma cert_ok : (run391 initState).ok = true := by
  decide +kernel

private lemma stepN_add (m n : ℕ) (st : CFState) : stepN (m + n) st = stepN n (stepN m st) := by
  induction m generalizing st with
  | zero => simp [stepN]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (stepOne st)

private lemma run391_eq_stepN (st : CFState) : run391 st = stepN 391 st := by
  unfold run391 step20
  simp only [← stepN_add]

private lemma stepOne_ok_false (st : CFState) (h : st.ok = false) : stepOne st = st := by
  simp [stepOne, h]

private lemma stepN_ok_false (n : ℕ) (st : CFState) (h : st.ok = false) : (stepN n st).ok = false := by
  induction n generalizing st with
  | zero => exact h
  | succ n ih => rw [stepN, stepOne_ok_false st h]; exact ih st h

private lemma stepN_ok_prefix {n m : ℕ} {st : CFState} (hmn : m ≤ n) (hok : (stepN n st).ok = true) :
    (stepN m st).ok = true := by
  have hsplit : n = m + (n - m) := by omega
  rw [hsplit, stepN_add] at hok
  by_contra hbad
  have hf : (stepN m st).ok = false := Bool.eq_false_iff.mpr hbad
  rw [stepN_ok_false (n - m) (stepN m st) hf] at hok
  exact Bool.false_ne_true hok

private def stateAt (k : ℕ) : CFState := stepN k initState

private lemma stateAt_succ (k : ℕ) : stateAt (k + 1) = stepOne (stateAt k) := by
  dsimp [stateAt]
  rw [show k + 1 = k + 1 from rfl, stepN_add]
  rfl

private lemma stateAt_ok {k : ℕ} (hk : k ≤ 391) : (stateAt k).ok = true := by
  have h391 : (stateAt 391).ok = true := by
    dsimp [stateAt]
    rw [← run391_eq_stepN]
    exact cert_ok
  exact stepN_ok_prefix hk h391

private def cfDigits (k : ℕ) : List ℕ :=
  (List.range k).map (fun i => (stateAt i).ln / (stateAt i).ld)

private lemma cfDigits_length (k : ℕ) : (cfDigits k).length = k := by
  simp [cfDigits]

private lemma cfDigits_succ (k : ℕ) :
    cfDigits (k + 1) = cfDigits k ++ [(stateAt k).ln / (stateAt k).ld] := by
  simp [cfDigits, List.range_succ]

private lemma cfDigits_get {k i : ℕ} (hi : i < k) :
    (cfDigits k)[i]'(by rw [cfDigits_length]; exact hi) = (stateAt i).ln / (stateAt i).ld := by
  simp [cfDigits]

private lemma stateAt_k_eq (k : ℕ) (hk : k ≤ 391) : (stateAt k).k = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hok1 := stateAt_ok hk
    have hok0 := stateAt_ok (by omega : k ≤ 391)
    rw [stateAt_succ] at hok1 ⊢
    unfold stepOne at hok1 ⊢
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1 ⊢
    split at hok1
    · simp at hok1
    · rename_i hgood
      rw [if_neg hgood]
      exact congrArg Nat.succ (ih (by omega))

private lemma stateAt_bracket (k : ℕ) (hk : k ≤ 391) :
    0 < (stateAt k).ld ∧
    0 < (stateAt k).ud ∧
    ((stateAt k).ln : ℝ) / ((stateAt k).ld : ℝ) < cfTail alphaVal k ∧
    cfTail alphaVal k < ((stateAt k).un : ℝ) / ((stateAt k).ud : ℝ) ∧
    (k < 391 →
      ⌊cfTail alphaVal k⌋ = (((stateAt k).ln / (stateAt k).ld : ℕ) : ℤ) ∧
      0 < Int.fract (cfTail alphaVal k) ∧
      (0 < k → 0 < (stateAt k).ln / (stateAt k).ld)) := by
  induction k with
  | zero =>
    have hLden : 0 < L_den := by
      dsimp [L_den]
      rw [M_scale_eq]
      positivity
    have hUden : 0 < U_den := by
      dsimp [U_den]
      rw [M_scale_eq]
      have hs : 0 < sSqrt3 := by decide
      exact Nat.mul_pos (by positivity) hs
    have hbr := alpha_bracket
    refine ⟨hLden, hUden, hbr.1, hbr.2, fun _ => ?_⟩
    have hok1 := stateAt_ok (by decide : 1 ≤ 391)
    rw [stateAt_succ] at hok1
    unfold stepOne at hok1
    have hok0 : (stateAt 0).ok = true := rfl
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
    split at hok1
    · simp at hok1
    · rename_i hng
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hng
      have hln0 : (stateAt 0).ln = L_num := rfl
      have hld0 : (stateAt 0).ld = L_den := rfl
      have hun0 : (stateAt 0).un = U_num := rfl
      have hud0 : (stateAt 0).ud = U_den := rfl
      rw [hln0, hld0] at hng ⊢
      rw [hun0, hud0] at hng
      have hbs := bracket_step hLden hUden hbr.1 hbr.2 hng.1 hng.2.1 hng.2.2.1
      exact ⟨hbs.1, hbs.2.1, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | succ k ih =>
    have hprev := ih (by omega)
    have hok1 := stateAt_ok hk
    have hok0 := stateAt_ok (by omega : k ≤ 391)
    have hk_eq := stateAt_k_eq k (by omega)
    have hstep_eq : stateAt (k + 1) = stepOne (stateAt k) := stateAt_succ k
    have hok1' := hok1
    rw [hstep_eq] at hok1'
    unfold stepOne at hok1'
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1'
    split at hok1'
    · simp at hok1'
    · rename_i hng
      have hgood : (stateAt k).ln / (stateAt k).ld = (stateAt k).un / (stateAt k).ud ∧
          0 < (stateAt k).ln % (stateAt k).ld ∧
          0 < (stateAt k).un % (stateAt k).ud ∧
          (0 < (stateAt k).k → 0 < (stateAt k).ln / (stateAt k).ld) := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hng
        exact hng
      have hst_val : stateAt (k + 1) =
          { k := (stateAt k).k + 1
            ln := (stateAt k).ud
            ld := (stateAt k).un % (stateAt k).ud
            un := (stateAt k).ld
            ud := (stateAt k).ln % (stateAt k).ld
            qPrev := (stateAt k).qCurr
            qCurr := if (stateAt k).k = 0 then 1 else if (stateAt k).k = 1 then (stateAt k).ln / (stateAt k).ld
              else (stateAt k).ln / (stateAt k).ld * (stateAt k).qCurr + (stateAt k).qPrev
            ok := (stateAt (k + 1)).ok } := by
        rw [hstep_eq]
        unfold stepOne
        simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [if_neg hng]
      have hbs := bracket_step hprev.1 hprev.2.1 hprev.2.2.1 hprev.2.2.2.1 hgood.1 hgood.2.1 hgood.2.2.1
      have hld' : 0 < (stateAt (k + 1)).ld := by rw [hst_val]; exact hgood.2.2.1
      have hud' : 0 < (stateAt (k + 1)).ud := by rw [hst_val]; exact hgood.2.1
      have hlo' : ((stateAt (k + 1)).ln : ℝ) / ((stateAt (k + 1)).ld : ℝ) < cfTail alphaVal (k + 1) := by
        rw [hst_val, cfTail_succ_eq]; exact hbs.2.2.1
      have hhi' : cfTail alphaVal (k + 1) < ((stateAt (k + 1)).un : ℝ) / ((stateAt (k + 1)).ud : ℝ) := by
        rw [hst_val, cfTail_succ_eq]; exact hbs.2.2.2
      refine ⟨hld', hud', hlo', hhi', fun hlt => ?_⟩
      have hok2 := stateAt_ok (by omega : k + 2 ≤ 391)
      have hk1_eq := stateAt_k_eq (k + 1) hk
      rw [stateAt_succ] at hok2
      unfold stepOne at hok2
      simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok2
      split at hok2
      · simp at hok2
      · rename_i hng2
        have hgood2 : (stateAt (k + 1)).ln / (stateAt (k + 1)).ld = (stateAt (k + 1)).un / (stateAt (k + 1)).ud ∧
            0 < (stateAt (k + 1)).ln % (stateAt (k + 1)).ld ∧
            0 < (stateAt (k + 1)).un % (stateAt (k + 1)).ud ∧
            (0 < (stateAt (k + 1)).k → 0 < (stateAt (k + 1)).ln / (stateAt (k + 1)).ld) := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hng2
          exact hng2
        have hbs2 := bracket_step hld' hud' hlo' hhi' hgood2.1 hgood2.2.1 hgood2.2.2.1
        exact ⟨hbs2.1, hbs2.2.1, fun hpos => hgood2.2.2.2 (by omega)⟩

private lemma evalMat_append (p1 q1 p0 q0 : ℕ) (l1 l2 : List ℕ) :
    evalMat p1 q1 p0 q0 (l1 ++ l2) =
      let (x1, y1, x0, y0) := evalMat p1 q1 p0 q0 l1
      evalMat x1 y1 x0 y0 l2 := by
  induction l1 generalizing p1 q1 p0 q0 with
  | nil => rfl
  | cons a ls ih => exact ih (a * p1 + p0) (a * q1 + q0) p1 q1

private def cfTailDigits (k : ℕ) : List ℕ :=
  (List.range k).map (fun i => (stateAt (i + 1)).ln / (stateAt (i + 1)).ld)

private lemma cfDigits_eq_cons (k : ℕ) :
    cfDigits (k + 1) = ((stateAt 0).ln / (stateAt 0).ld) :: cfTailDigits k := by
  dsimp [cfDigits, cfTailDigits]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

private lemma cfTailDigits_succ (k : ℕ) :
    cfTailDigits (k + 1) = cfTailDigits k ++ [(stateAt (k + 1)).ln / (stateAt (k + 1)).ld] := by
  simp [cfTailDigits, List.range_succ]

private lemma cfTailDigits_length (k : ℕ) : (cfTailDigits k).length = k := by
  simp [cfTailDigits]

private lemma cfTailDigits_pos {k : ℕ} (hk : k < 391) : ∀ x ∈ cfTailDigits k, 0 < x := by
  intro x hx
  simp only [cfTailDigits, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact (stateAt_bracket (i + 1) (by omega)).2.2.2.2 (by omega) |>.2.2 (Nat.succ_pos i)

private lemma stateAt_q_eq (k : ℕ) (hk : k ≤ 390) :
    let (_, Q, _, Qp) := evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)
    (stateAt (k + 1)).qCurr = Q ∧ (0 < k → (stateAt (k + 1)).qPrev = Qp) := by
  induction k with
  | zero =>
    have hok1 := stateAt_ok (by decide : 1 ≤ 391)
    have hstep := stateAt_succ 0
    have hst := hok1
    rw [hstep] at hst ⊢
    unfold stepOne at hst ⊢
    have hok0 : (stateAt 0).ok = true := rfl
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    split at hst
    · simp at hst
    · rename_i hng
      rw [if_neg hng]
      have hk0 : (stateAt 0).k = 0 := rfl
      refine ⟨?_, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
      simp [cfTailDigits, evalMat, hk0]
  | succ k ih =>
    have hprev := ih (by omega)
    have hok_k2 := stateAt_ok (by omega : k + 2 ≤ 391)
    have hok_k1 := stateAt_ok (by omega : k + 1 ≤ 391)
    have hk1_eq := stateAt_k_eq (k + 1) (by omega)
    rw [cfTailDigits_succ, evalMat_append]
    obtain ⟨P, Q, Pp, Qp, hres⟩ :
        ∃ P Q Pp Qp, evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k) = (P, Q, Pp, Qp) :=
      ⟨_, _, _, _, rfl⟩
    rw [hres] at hprev ⊢
    simp only [evalMat]
    have hstep := stateAt_succ (k + 1)
    have hst := hok_k2
    rw [hstep] at hst ⊢
    unfold stepOne at hst ⊢
    simp only [hok_k1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    split at hst
    · simp at hst
    · rename_i hng
      rw [if_neg hng]
      simp only [hk1_eq]
      cases k with
      | zero =>
        simp only [Nat.zero_add, one_ne_zero, ↓reduceIte]
        have hQ : (stateAt 1).qCurr = Q := hprev.1
        have hres0 : ((stateAt 0).ln / (stateAt 0).ld, 1, 1, 0) = (P, Q, Pp, Qp) := hres
        simp only [Prod.mk.injEq] at hres0
        obtain ⟨_, rfl, _, rfl⟩ := hres0
        exact ⟨by ring, fun _ => hQ⟩
      | succ k' =>
        have hne0 : k' + 1 + 1 ≠ 0 := by omega
        have hne1 : k' + 1 + 1 ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte]
        exact ⟨by rw [hprev.1, hprev.2 (Nat.succ_pos k')], fun _ => hprev.1⟩

private lemma stateAt_even_check (k : ℕ) (hk : k < 390) (hev : Even k) :
    let (_, Q0, _, _) := evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)
    let (_, Q2, _, _) := evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits (k + 2))
    let a2 := (stateAt (k + 2)).ln / (stateAt (k + 2)).ld
    Q0 % 2 = 0 ∨ checkEvenLoop 20 (if k = 0 then 9 else 1) Q0 a2 Q2 = true := by
  have hk_even : k ≤ 388 := by obtain ⟨m, hm⟩ := hev; omega
  have hok_k3 := stateAt_ok (by omega : k + 3 ≤ 391)
  have hok_k2 := stateAt_ok (by omega : k + 2 ≤ 391)
  have hk2_eq := stateAt_k_eq (k + 2) (by omega)
  have hq_k1 := stateAt_q_eq (k + 1) (by omega)
  have hq_k2 := stateAt_q_eq (k + 2) (by omega)
  have hq_k0 := stateAt_q_eq k (by omega)
  -- relate Qp of k+1 to Q of k
  have hQp1 : (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits (k + 1))).2.2.2 =
      (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)).2.1 := by
    rw [cfTailDigits_succ, evalMat_append]
    cases evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)
    rfl
  rw [stateAt_succ] at hok_k3
  unfold stepOne at hok_k3
  simp only [hok_k2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok_k3
  split at hok_k3
  · simp at hok_k3
  · rename_i hng
    simp only [hk2_eq] at hok_k3
    have h2le : 2 ≤ k + 2 := by omega
    have hmod2 : (k + 2) % 2 = 0 := by obtain ⟨m, rfl⟩ := hev; omega
    have hcond : (decide (2 ≤ k + 2) && ((k + 2) % 2 == 0)) = true := by
      simp [h2le, hmod2]
    simp only [hcond, ↓reduceIte] at hok_k3
    have hqprev_eq : (stateAt (k + 2)).qPrev =
        (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)).2.1 := by
      rw [← hQp1]
      exact hq_k1.2 (Nat.succ_pos k)
    have hne0 : k + 2 ≠ 0 := by omega
    have hne1 : k + 2 ≠ 1 := by omega
    have hqnext_eq : (stateAt (k + 2)).ln / (stateAt (k + 2)).ld * (stateAt (k + 2)).qCurr + (stateAt (k + 2)).qPrev =
        (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits (k + 2))).2.1 := by
      have hq3 := hq_k2.1
      rw [stateAt_succ] at hq3
      unfold stepOne at hq3
      simp only [hok_k2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hq3
      rw [if_neg hng] at hq3
      simp only [hk2_eq, hne0, hne1, ↓reduceIte] at hq3
      exact hq3
    simp only [hne0, hne1, ↓reduceIte] at hok_k3
    rw [hqnext_eq, hqprev_eq] at hok_k3
    by_cases hpar : (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)).2.1 % 2 = 0
    · exact Or.inl hpar
    · right
      have hparb : ((evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits k)).2.1 % 2 == 0) = false :=
        beq_false_of_ne hpar
      simp only [hparb, Bool.false_eq_true, ↓reduceIte] at hok_k3
      have hstart : (if (k + 2 == 2) = true then 9 else 1) = (if k = 0 then 9 else 1) := by
        by_cases hk0 : k = 0
        · subst hk0; decide
        · have : (k + 2 == 2) = false := beq_false_of_ne (by omega)
          simp [hk0, this]
      simpa [hstart] using hok_k3

/-! ### Part 4: Assembly of OMA.solution -/

private theorem h1_proof : OMA.R_oeis_a401168_R2.H1 := by
  dsimp only [OMA.R_oeis_a401168_R2.H1]
  intro index hidx n hn hle hdvd
  change (alphaVal.convergent index : ℝ) ≤ alphaVal at hle
  change (alphaVal.convergent index).den ∣ (2 * n + 1) ^ 2 at hdvd
  change 1 / (4 * (((2 * n + 1) ^ 2 : ℕ) : ℝ) ^ 2) ≤ alphaVal - (alphaVal.convergent index : ℝ)
  have hspec : ∀ i (hi : i < (cfDigits (index + 1)).length),
      ⌊cfTail alphaVal i⌋ = ((cfDigits (index + 1))[i] : ℤ) ∧
      0 < Int.fract (cfTail alphaVal i) ∧
      (0 < i → 0 < (cfDigits (index + 1))[i]) := by
    intro i hi
    rw [cfDigits_length] at hi
    rw [cfDigits_get hi]
    exact (stateAt_bracket i (by omega)).2.2.2.2 (by omega)
  have hconv := convergent_eq_evalCF (cfDigits (index + 1)) (by simp [cfDigits]) alphaVal hspec
  simp only [cfDigits_length, Nat.add_sub_cancel] at hconv
  rcases Nat.even_or_odd index with hev | hodd
  · -- Even index: compare alphaVal with convergent (index + 2)
    have hidx_even : index ≤ 388 := by obtain ⟨m, hm⟩ := hev; omega
    have hspec2 : ∀ i (hi : i < (cfDigits (index + 3)).length),
        ⌊cfTail alphaVal i⌋ = ((cfDigits (index + 3))[i] : ℤ) ∧
        0 < Int.fract (cfTail alphaVal i) ∧
        (0 < i → 0 < (cfDigits (index + 3))[i]) := by
      intro i hi
      rw [cfDigits_length] at hi
      rw [cfDigits_get hi]
      exact (stateAt_bracket i (by omega)).2.2.2.2 (by omega)
    have hconv2 := convergent_eq_evalCF (cfDigits (index + 3)) (by simp [cfDigits]) alphaVal hspec2
    simp only [cfDigits_length] at hconv2
    have hev2 : Even (index + 3 - 1) := by obtain ⟨m, rfl⟩ := hev; exact ⟨m + 1, by omega⟩
    have hlt2 : (evalCF (cfDigits (index + 3)) : ℝ) < alphaVal := hconv2.2.1 hev2
    rw [cfDigits_eq_cons] at hconv
    have hpos0 := cfTailDigits_pos (k := index) (by omega)
    have hpq0 := convergent_pq (a0 := (stateAt 0).ln / (stateAt 0).ld) hpos0
    set Q0 := (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits index)).2.1
    have hden_eq : (alphaVal.convergent index).den = Q0 := by
      rw [hconv.1]
      exact hpq0.2.2.2.1
    rw [hden_eq] at hdvd
    have hQ0_pos : 0 < Q0 := hpq0.1
    have ha1_pos : 0 < (stateAt (index + 1)).ln / (stateAt (index + 1)).ld :=
      (stateAt_bracket (index + 1) (by omega)).2.2.2.2 (by omega) |>.2.2 (Nat.succ_pos index)
    have ha2_pos : 0 < (stateAt (index + 2)).ln / (stateAt (index + 2)).ld :=
      (stateAt_bracket (index + 2) (by omega)).2.2.2.2 (by omega) |>.2.2 (Nat.succ_pos _)
    set a1 := (stateAt (index + 1)).ln / (stateAt (index + 1)).ld
    set a2 := (stateAt (index + 2)).ln / (stateAt (index + 2)).ld
    have htail2 : cfTailDigits (index + 2) = cfTailDigits index ++ [a1, a2] := by
      rw [cfTailDigits_succ, cfTailDigits_succ, List.append_assoc]
      rfl
    have hgap := even_convergent_gap (a0 := (stateAt 0).ln / (stateAt 0).ld)
      (by rw [cfTailDigits_length]; exact hev) hpos0 ha1_pos ha2_pos
    rw [← htail2] at hgap
    set Q2 := (evalMat ((stateAt 0).ln / (stateAt 0).ld) 1 1 0 (cfTailDigits (index + 2))).2.1
    have hQ2_pos : 0 < Q2 :=
      (convergent_pq (a0 := (stateAt 0).ln / (stateAt 0).ld) (cfTailDigits_pos (k := index + 2) (by omega))).1
    have hdiff : (a2 : ℝ) / ((Q0 : ℝ) * (Q2 : ℝ)) < alphaVal - (alphaVal.convergent index : ℝ) := by
      rw [hconv.1]
      rw [cfDigits_eq_cons] at hlt2
      have hgap' : (evalCF (((stateAt 0).ln / (stateAt 0).ld) :: cfTailDigits (index + 2)) : ℝ) -
          (evalCF (((stateAt 0).ln / (stateAt 0).ld) :: cfTailDigits index) : ℝ) =
          (a2 : ℝ) / ((Q0 : ℝ) * (Q2 : ℝ)) := hgap
      linarith
    -- Now use stateAt_even_check to bound Q2 <= 4 * a2 * m^2 * Q0
    have hchk := stateAt_even_check index hidx hev
    obtain ⟨m, hm⟩ := hdvd
    have hsq_odd : Odd ((2 * n + 1) ^ 2) := by
      have : Odd (2 * n + 1) := ⟨n, rfl⟩
      exact this.pow
    rcases hchk with hQ0_even | hloop
    · exfalso
      have h2dvd : 2 ∣ (2 * n + 1) ^ 2 := by
        rw [hm]
        exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hQ0_even) m
      have hev_sq : Even ((2 * n + 1) ^ 2) := even_iff_two_dvd.mpr h2dvd
      exact (Nat.not_even_iff_odd.mpr hsq_odd) hev_sq
    · have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        have : 0 < (2 * n + 1) ^ 2 := by positivity
        omega
      have hstart_le : (if index = 0 then 9 else 1) ≤ m := by
        by_cases h0 : index = 0
        · rw [if_pos h0]
          have hQ0_one : Q0 = 1 := by
            dsimp only [Q0]
            rw [h0]
            rfl
          rw [hQ0_one, one_mul] at hm
          have h3 : 3 ≤ 2 * n + 1 := by omega
          have h9 : 9 ≤ (2 * n + 1) ^ 2 := by nlinarith
          omega
        · rw [if_neg h0]
          omega
      have hstart_odd : Odd (if index = 0 then 9 else 1) := by
        split <;> decide
      have hbound_nat : Q2 ≤ 4 * a2 * m * m * Q0 :=
        checkEvenLoop_sound 20 (if index = 0 then 9 else 1) Q0 a2 Q2 hloop hstart_odd
          (2 * n + 1) m ⟨n, rfl⟩ hstart_le (by rw [← sq, hm, mul_comm])
      have hbound_real : (Q0 : ℝ) * (Q2 : ℝ) ≤ (a2 : ℝ) * (4 * (((2 * n + 1) ^ 2 : ℕ) : ℝ) ^ 2) := by
        have h1 : Q0 * Q2 ≤ a2 * (4 * ((Q0 * m) ^ 2)) := by
          have : 4 * a2 * m * m * Q0 * Q0 = a2 * (4 * ((Q0 * m) ^ 2)) := by ring
          have := Nat.mul_le_mul_right Q0 hbound_nat
          linarith
        rw [← hm] at h1
        exact_mod_cast h1
      have hle_gap : 1 / (4 * (((2 * n + 1) ^ 2 : ℕ) : ℝ) ^ 2) ≤ (a2 : ℝ) / ((Q0 : ℝ) * (Q2 : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      linarith
  · -- Odd index: convergent > alphaVal, contradicting hle
    exfalso
    have hgt : alphaVal < (evalCF (cfDigits (index + 1)) : ℝ) := hconv.2.2 hodd
    rw [← hconv.1] at hgt
    linarith

end OMA_A401168_R2_H1

theorem OMA.solution : OMA.R_oeis_a401168_R2.H1 :=
  OMA_A401168_R2_H1.h1_proof
