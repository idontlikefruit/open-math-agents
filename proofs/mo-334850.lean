import OMAStatements.S_mo_334850
import Mathlib

def OMA.m334_aux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | _, [x] => [x]
  | k, x :: y :: rest => (k * y + x) :: OMA.m334_aux (k + 1) (y :: rest)

def OMA.m334_row : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => 0 :: OMA.m334_aux 1 (OMA.m334_row n)

def OMA.m334_alt : List ℕ → ℤ
  | [] => 0
  | x :: rest => (x : ℤ) - OMA.m334_alt rest

theorem OMA.m334_aux_getD (L : List ℕ) (k j : ℕ) :
    (OMA.m334_aux k L).getD j 0 = (k + j) * L.getD (j + 1) 0 + L.getD j 0 := by
  induction L generalizing k j with
  | nil => simp [OMA.m334_aux]
  | cons x rest ih =>
    cases rest with
    | nil => cases j <;> simp [OMA.m334_aux]
    | cons y rest' =>
      cases j with
      | zero => simp [OMA.m334_aux]
      | succ j =>
        simp only [OMA.m334_aux, List.getD_cons_succ]
        rw [ih (k + 1) j]
        simp only [List.getD_cons_succ]
        ring

theorem OMA.m334_aux_len (L : List ℕ) (k : ℕ) : (OMA.m334_aux k L).length = L.length := by
  induction L generalizing k with
  | nil => simp [OMA.m334_aux]
  | cons x rest ih =>
    cases rest with
    | nil => simp [OMA.m334_aux]
    | cons y rest' =>
      simp only [OMA.m334_aux, List.length_cons]
      rw [ih (k + 1)]
      simp

theorem OMA.m334_len (n : ℕ) : (OMA.m334_row n).length = n + 1 := by
  induction n with
  | zero => simp [OMA.m334_row]
  | succ n ih => simp [OMA.m334_row, OMA.m334_aux_len, ih]

theorem OMA.m334_row_getD (n k : ℕ) : (OMA.m334_row n).getD k 0 = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [OMA.m334_row, Nat.stirlingSecond_zero_succ]
  | succ n ih =>
    cases k with
    | zero => simp [OMA.m334_row, Nat.stirlingSecond_succ_zero]
    | succ k =>
      simp only [OMA.m334_row, List.getD_cons_succ]
      rw [OMA.m334_aux_getD, ih, ih, Nat.stirlingSecond_succ_succ]
      ring

theorem OMA.m334_alt_eq (L : List ℕ) :
    OMA.m334_alt L = ∑ k ∈ Finset.range L.length, (-1 : ℤ) ^ k * (L.getD k 0 : ℤ) := by
  induction L with
  | nil => simp [OMA.m334_alt]
  | cons x rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', OMA.m334_alt, ih]
    have h : ∀ k, (-1 : ℤ) ^ (k + 1) * (((x :: rest).getD (k + 1) 0 : ℕ) : ℤ) =
        -((-1 : ℤ) ^ k * (rest.getD k 0 : ℤ)) := by
      intro k; rw [List.getD_cons_succ, pow_succ]; ring
    simp only [h, Finset.sum_neg_distrib, List.getD_cons_zero, pow_zero, one_mul]
    ring

theorem OMA.m334_Bpm (n : ℕ) : OMA.S_mo_334850.Bpm n = OMA.m334_alt (OMA.m334_row n) := by
  rw [OMA.m334_alt_eq, OMA.m334_len]
  unfold OMA.S_mo_334850.Bpm
  simp only [OMA.m334_row_getD]

theorem OMA.m334_pv (x : ℤ) (v : ℕ) (h1 : x % 2 ^ v = 0) (h2 : x / 2 ^ v % 2 = 1) :
    padicValInt 2 x = v := by
  have hx : x = 2 ^ v * (x / 2 ^ v) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm
  have hc : x / 2 ^ v ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hodd : ¬ (2 : ℤ) ∣ x / 2 ^ v := by
    rw [Int.dvd_iff_emod_eq_zero]; omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : padicValInt 2 ((2 : ℤ) ^ v) = v := by
    rw [show ((2 : ℤ) ^ v) = ((2 ^ v : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
      padicValNat.prime_pow]
  have hz : padicValInt 2 (x / 2 ^ v) = 0 :=
    padicValInt.eq_zero_of_not_dvd (z := x / 2 ^ v) (by exact_mod_cast hodd)
  rw [hx, padicValInt.mul (pow_ne_zero _ two_ne_zero) hc, hpow]
  rw [hz, add_zero]

theorem OMA.m334_v38 : padicValInt 2 (OMA.S_mo_334850.Bpm 38) = 7 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v62 : padicValInt 2 (OMA.S_mo_334850.Bpm 62) = 5 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v86 : padicValInt 2 (OMA.S_mo_334850.Bpm 86) = 6 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v110 : padicValInt 2 (OMA.S_mo_334850.Bpm 110) = 5 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v134 : padicValInt 2 (OMA.S_mo_334850.Bpm 134) = 8 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v158 : padicValInt 2 (OMA.S_mo_334850.Bpm 158) = 5 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)
theorem OMA.m334_v182 : padicValInt 2 (OMA.S_mo_334850.Bpm 182) = 6 :=
  OMA.m334_pv _ _ (by rw [OMA.m334_Bpm]; decide +kernel) (by rw [OMA.m334_Bpm]; decide +kernel)

theorem OMA.m334_c1 : OMA.S_mo_334850.Bpm 86 ≡ OMA.S_mo_334850.Bpm 38 + 2 ^ 6 [ZMOD 2 ^ 7] := by
  rw [OMA.m334_Bpm, OMA.m334_Bpm]; decide +kernel
theorem OMA.m334_c2 : OMA.S_mo_334850.Bpm 134 ≡ OMA.S_mo_334850.Bpm 38 + 2 ^ 7 [ZMOD 2 ^ 8] := by
  rw [OMA.m334_Bpm, OMA.m334_Bpm]; decide +kernel
theorem OMA.m334_c3 : OMA.S_mo_334850.Bpm 326 ≡ OMA.S_mo_334850.Bpm 134 + 2 ^ 8 [ZMOD 2 ^ 9] := by
  rw [OMA.m334_Bpm, OMA.m334_Bpm]; decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_334850.main := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · refine ⟨1, by decide, ?_, OMA.m334_c1⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    norm_num at hi
    omega
  · refine ⟨1, by decide, ?_, OMA.m334_c2⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    obtain ⟨h1, h2⟩ := hi
    norm_num at h2
    interval_cases i <;> first | exact absurd rfl hne |
      norm_num [OMA.m334_v38, OMA.m334_v62, OMA.m334_v86, OMA.m334_v110, OMA.m334_v134,
        OMA.m334_v158, OMA.m334_v182]
  · refine ⟨5, by decide, ?_, OMA.m334_c3⟩
    intro i hi hne
    simp only [Finset.mem_Icc] at hi
    obtain ⟨h1, h2⟩ := hi
    norm_num at h2
    interval_cases i <;> first | exact absurd rfl hne |
      norm_num [OMA.m334_v38, OMA.m334_v62, OMA.m334_v86, OMA.m334_v110, OMA.m334_v134,
        OMA.m334_v158, OMA.m334_v182]
