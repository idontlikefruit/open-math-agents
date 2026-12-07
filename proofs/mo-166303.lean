import OMAStatements.S_mo_166303
import Mathlib

open OMA.S_mo_166303

private def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

private def checkWord (n k : ℕ) (w : List Bool) : ℕ :=
  ((List.range n).flatMap fun i =>
    (List.range n).filter fun L0 =>
      let L := L0 + 1
      i + k * L ≤ n &&
        (List.range (k * L)).all fun j =>
          w.getD (i + j) false == w.getD (i + j % L) false).length

private def sumOne (n a : ℕ) : ℕ :=
  ((allWords n).map fun w => checkWord n a w).sum

private def sumProd (n a b : ℕ) : ℕ :=
  ((allWords n).map fun w => checkWord n a w * checkWord n b w).sum

private lemma sum_fin_bool_list {n : ℕ} (f : List Bool → ℕ) :
    (∑ w : Fin n → Bool, (f (List.ofFn w) : ℚ)) = (((allWords n).map f).sum : ℚ) := by
  induction n generalizing f with
  | zero =>
    rw [Fintype.sum_unique]
    simp [allWords]
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    rw [← Fintype.sum_equiv e (fun p => (f (List.ofFn (e p)) : ℚ))
      (fun w => (f (List.ofFn w) : ℚ)) (fun _ => rfl), Fintype.sum_prod_type]
    have hcons : ∀ (b : Bool) (u : Fin n → Bool),
        List.ofFn (e (b, u)) = b :: List.ofFn u := by
      intro b u
      change List.ofFn (Fin.cons b u) = b :: List.ofFn u
      rw [List.ofFn_succ, Fin.cons_zero]
      simp [Fin.cons_succ]
    simp_rw [hcons]
    rw [Fintype.sum_bool, ih (fun l => f (true :: l)), ih (fun l => f (false :: l))]
    simp [allWords, List.map_append, List.map_map, add_comm]
    rfl

private lemma letter_eq_getD {n : ℕ} (w : Fin n → Bool) (m : ℕ) :
    letter w m = (List.ofFn w).getD m false := by
  unfold letter
  by_cases hm : m < n
  · rw [dif_pos hm]
    simp [List.getD, hm]
  · rw [dif_neg hm]
    simp [List.getD, hm]

private lemma finset_sum_eq_toList_map_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x = (s.toList.map f).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma occ_eq_checkWord {n : ℕ} (k : ℕ) (w : Fin n → Bool) :
    occ k w = checkWord n k (List.ofFn w) := by
  unfold occ checkWord
  rw [Finset.card_filter, Finset.sum_product]
  have hflat : ∀ (L : List ℕ) (f : ℕ → List ℕ),
      (L.flatMap f).length = (L.map fun x => (f x).length).sum := by
    intro L f; induction L with | nil => simp | cons a t ih => simp [ih]
  rw [hflat, finset_sum_eq_toList_map_sum]
  have h1 : (Finset.range n).toList.Perm (List.range n) := by
    have hnd1 := (Finset.range n).nodup_toList
    have hnd2 := List.nodup_range (n := n)
    exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (by simp)
  rw [(h1.map _).sum_eq]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have hIcc : (Finset.Icc 1 n).toList.Perm ((List.range n).map (· + 1)) := by
    have hnd1 := (Finset.Icc 1 n).nodup_toList
    have hnd2 : ((List.range n).map (· + 1)).Nodup :=
      List.nodup_range.map (fun a b h => by omega)
    refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
    simp only [Finset.mem_toList, Finset.mem_Icc, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega
  rw [finset_sum_eq_toList_map_sum, (hIcc.map _).sum_eq, List.map_map]
  have hfilt : ∀ (L : List ℕ) (p : ℕ → Bool),
      (L.filter p).length = (L.map fun x => if p x then 1 else 0).sum := by
    intro L p; induction L with
    | nil => simp
    | cons a t ih => cases hpa : p a <;> simp [ih, hpa, add_comm]
  rw [hfilt]
  congr 1
  refine List.map_congr_left fun L0 _ => ?_
  dsimp only [Function.comp_def]
  have hiff : (i + k * (L0 + 1) ≤ n ∧
      ∀ j < k * (L0 + 1), letter w (i + j) = letter w (i + j % (L0 + 1))) ↔
      ((decide (i + k * (L0 + 1) ≤ n) &&
        (List.range (k * (L0 + 1))).all fun j =>
          (List.ofFn w).getD (i + j) false == (List.ofFn w).getD (i + j % (L0 + 1)) false) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq, letter_eq_getD]
  by_cases h : i + k * (L0 + 1) ≤ n ∧
      ∀ j < k * (L0 + 1), letter w (i + j) = letter w (i + j % (L0 + 1))
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun ht => h (hiff.mpr ht))]

private lemma cov_eq (n a b : ℕ) :
    cov n a b = (sumProd n a b : ℚ) / 2 ^ n -
      ((sumOne n a : ℚ) / 2 ^ n) * ((sumOne n b : ℚ) / 2 ^ n) := by
  unfold cov sumProd sumOne
  have hp : (∑ w : Fin n → Bool, ((occ a w * occ b w : ℕ) : ℚ)) =
      (((allWords n).map fun w => checkWord n a w * checkWord n b w).sum : ℚ) := by
    simp_rw [occ_eq_checkWord]
    exact sum_fin_bool_list (fun l => checkWord n a l * checkWord n b l)
  have ha : (∑ w : Fin n → Bool, (occ a w : ℚ)) =
      (((allWords n).map fun w => checkWord n a w).sum : ℚ) := by
    simp_rw [occ_eq_checkWord]
    exact sum_fin_bool_list (fun l => checkWord n a l)
  have hb : (∑ w : Fin n → Bool, (occ b w : ℚ)) =
      (((allWords n).map fun w => checkWord n b w).sum : ℚ) := by
    simp_rw [occ_eq_checkWord]
    exact sum_fin_bool_list (fun l => checkWord n b l)
  simp only [← Nat.cast_mul, hp, ha, hb]

private lemma cov_check (n a b p q : ℕ) (hq : q ≠ 0)
    (h : (2 ^ n * sumProd n a b - sumOne n a * sumOne n b : ℤ) * (q : ℤ) =
      (p : ℤ) * ((2 ^ n : ℤ) ^ 2)) :
    cov n a b = (p : ℚ) / (q : ℚ) := by
  rw [cov_eq]
  have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hQ : ((2 : ℚ) ^ n * (sumProd n a b : ℚ) - (sumOne n a : ℚ) * (sumOne n b : ℚ)) * (q : ℚ) =
      (p : ℚ) * ((2 : ℚ) ^ n) ^ 2 := by
    exact_mod_cast h
  field_simp [h2, hq']
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_166303.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cov_check 2 2 2 1 4 (by norm_num) (by decide)
  · exact cov_check 3 2 2 8 16 (by norm_num) (by decide)
  · exact cov_check 3 2 3 4 16 (by norm_num) (by decide)
  · exact cov_check 3 3 2 4 16 (by norm_num) (by decide)
  · exact cov_check 3 3 3 3 16 (by norm_num) (by decide)
  · exact cov_check 4 2 2 60 64 (by norm_num) (by decide)
  · exact cov_check 4 2 3 40 64 (by norm_num) (by decide)
  · exact cov_check 4 2 4 18 64 (by norm_num) (by decide)
  · exact cov_check 4 3 2 40 64 (by norm_num) (by decide)
  · exact cov_check 4 3 3 32 64 (by norm_num) (by decide)
  · exact cov_check 4 3 4 12 64 (by norm_num) (by decide)
  · exact cov_check 4 4 2 18 64 (by norm_num) (by decide)
  · exact cov_check 4 4 3 12 64 (by norm_num) (by decide)
  · exact cov_check 4 4 4 7 64 (by norm_num) (by decide)
