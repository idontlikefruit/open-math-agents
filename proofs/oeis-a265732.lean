import OMAStatements.S_oeis_a265732
import Mathlib

namespace OMA.P265732
open OMA.S_oeis_a265732

def G (c : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  l.tails.flatMap fun tail =>
    match tail with
    | [] => []
    | x :: _ => tail.flatMap fun y => List.replicate (c (x + y)) (x + y)

theorem G_cons (c : ℕ → ℕ) (x : ℕ) (l : List ℕ) :
    G c (x :: l) = (x :: l).flatMap (fun y => List.replicate (c (x + y)) (x + y)) ++ G c l := rfl

theorem filt_inner (c : ℕ → ℕ) (m x : ℕ) (l : List ℕ) :
    (l.flatMap fun y => List.replicate (c (x + y)) (x + y)).filter (· ≤ m) =
    (l.filter (· ≤ m)).flatMap fun y =>
      List.replicate (if x + y ≤ m then c (x + y) else 0) (x + y) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_replicate]
    by_cases hy : y ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hy), List.flatMap_cons]
      by_cases hxy : x + y ≤ m
      · simp [hxy]
      · simp [hxy]
    · rw [List.filter_cons_of_neg (by simpa using hy)]
      have : ¬ x + y ≤ m := by omega
      simp [this]

theorem G_filter (c : ℕ → ℕ) (m : ℕ) (l : List ℕ) :
    (G c l).filter (· ≤ m) = G (fun v => if v ≤ m then c v else 0) (l.filter (· ≤ m)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [G_cons, List.filter_append, ih, filt_inner]
    by_cases hx : x ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hx), G_cons]
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      have h : ((l.filter (· ≤ m)).flatMap fun y =>
          List.replicate (if x + y ≤ m then c (x + y) else 0) (x + y)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro y _
        have : ¬ x + y ≤ m := by omega
        simp [this]
      rw [h, List.nil_append]

def Gen (E B : ℕ) : List ℕ :=
  (List.range' 2 E).flatMap fun e => (List.range' 2 B).map fun b => b ^ e

theorem r_split (a k : ℕ) : List.range' 2 (a + k) = List.range' 2 a ++ List.range' (2 + a) k := by
  simpa using (List.range'_append (s := 2) (m := a) (n := k) (step := 1)).symm

theorem Q_eq (m E B : ℕ) (hE : Nat.log 2 m - 1 ≤ E) (hB : Nat.sqrt m - 1 ≤ B) :
    ((List.range' 2 (Nat.log 2 m - 1)).flatMap fun e =>
      ((List.range' 2 (Nat.sqrt m - 1)).map fun b => b ^ e).filter (· ≤ m)) =
      (Gen E B).filter (· ≤ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hE
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hB
  rw [Gen, List.filter_flatMap, r_split (Nat.log 2 m - 1) k, List.flatMap_append]
  have h2 : ((List.range' (2 + (Nat.log 2 m - 1)) k).flatMap fun e =>
      ((List.range' 2 (Nat.sqrt m - 1 + j)).map fun b => b ^ e).filter (· ≤ m)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro e he
    rw [List.filter_eq_nil_iff]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [List.mem_range'_1] at he hb
    have h1 : m < 2 ^ e := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : 2 ^ e ≤ b ^ e := Nat.pow_le_pow_left (by omega) e
    simp; omega
  rw [h2, List.append_nil]
  apply List.flatMap_congr
  intro e he
  rw [r_split (Nat.sqrt m - 1) j, List.map_append, List.filter_append]
  have h3 : ((List.range' (2 + (Nat.sqrt m - 1)) j).map fun b => b ^ e).filter (· ≤ m) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨b, hb, rfl⟩ := hv
    rw [List.mem_range'_1] at he hb
    have h1 := Nat.lt_succ_sqrt m
    have : (Nat.sqrt m).succ * (Nat.sqrt m).succ ≤ b ^ e := by
      calc (Nat.sqrt m).succ * (Nat.sqrt m).succ ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
        _ = b ^ 2 := (sq b).symm
        _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    simp; omega
  rw [h3, List.append_nil]

theorem P_filter (m M : ℕ) (h : m ≤ M) :
    powerValuesUpTo m = (powerValuesUpTo M).filter (· ≤ m) := by
  have hE : Nat.log 2 m - 1 ≤ Nat.log 2 M - 1 := Nat.sub_le_sub_right (Nat.log_mono_right h) 1
  have hB : Nat.sqrt m - 1 ≤ Nat.sqrt M - 1 := Nat.sub_le_sub_right (Nat.sqrt_le_sqrt h) 1
  unfold powerValuesUpTo
  rw [Q_eq m _ _ hE hB, Q_eq M _ _ le_rfl le_rfl, List.filter_append, List.filter_filter]
  congr 1
  · by_cases h1 : 1 ≤ m <;> by_cases h2 : 1 ≤ M <;> simp [h1, h2] <;> omega
  · apply List.filter_congr
    intro v _
    simp
    omega

theorem terms_eq (m : ℕ) : termsUpTo m =
    (G (fun v => (powerValuesUpTo m).count v) (powerValuesUpTo m)).mergeSort := rfl

theorem L_filter (m M : ℕ) (h : m ≤ M) :
    (G (fun v => (powerValuesUpTo M).count v) (powerValuesUpTo M)).filter (· ≤ m) =
      G (fun v => (powerValuesUpTo m).count v) (powerValuesUpTo m) := by
  rw [G_filter, ← P_filter m M h]
  congr 1
  funext v
  rw [P_filter m M h]
  split_ifs with hv
  · rw [List.count_filter (by simpa using hv)]
  · symm
    rw [List.count_eq_zero]
    intro hm
    rw [List.mem_filter] at hm
    simp at hm
    omega

theorem T_pairwise (m : ℕ) : (termsUpTo m).Pairwise (· ≤ ·) := by
  rw [terms_eq]
  exact (List.pairwise_mergeSort (fun a b c hab hbc => by simp at *; omega)
    (fun a b => by simpa using Nat.le_total a b) _).imp (fun h => by simpa using h)

theorem T_filter (m M : ℕ) (h : m ≤ M) : termsUpTo m = (termsUpTo M).filter (· ≤ m) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · intro a b _ _ h1 h2; omega
  · exact T_pairwise m
  · exact (T_pairwise M).filter _
  · rw [terms_eq, terms_eq]
    refine (List.mergeSort_perm _ _).trans ?_
    rw [← L_filter m M h]
    exact ((List.mergeSort_perm _ _).filter _).symm

theorem filter_get (m : ℕ) : ∀ (S : List ℕ), S.Pairwise (· ≤ ·) → ∀ i : ℕ,
    (S.filter (· ≤ m))[i]? = S[i]?.filter (fun x => decide (x ≤ m))
  | [], _, i => by simp
  | x :: S, hS, i => by
    rw [List.pairwise_cons] at hS
    by_cases hx : x ≤ m
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      cases i with
      | zero => simp [Option.filter_some, hx]
      | succ i =>
        simp only [List.getElem?_cons_succ]
        exact filter_get m S hS.2 i
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      have hnil : S.filter (· ≤ m) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hS.1 y hy
        simp
        omega
      rw [hnil]
      cases i with
      | zero => simp [Option.filter_some, hx]
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil]
        cases h : S[i]? with
        | none => simp
        | some y =>
          have hy : y ∈ S := List.mem_of_getElem? h
          have := hS.1 y hy
          have hym : ¬ y ≤ m := by omega
          simp [Option.filter_some, hym]

theorem mem_G (c : ℕ → ℕ) (x : ℕ) (hc : 0 < c (x + x)) : ∀ l : List ℕ, x ∈ l → x + x ∈ G c l
  | [], h => by simp at h
  | a :: l, h => by
    rw [G_cons, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · left
      rw [List.mem_flatMap]
      exact ⟨x, by simp, List.mem_replicate.2 ⟨by omega, rfl⟩⟩
    · right
      exact mem_G c x hc l h

theorem pow_mem_P (M j : ℕ) (hj : 2 ≤ j) (hM : 2 ^ j ≤ M) : 2 ^ j ∈ powerValuesUpTo M := by
  unfold powerValuesUpTo
  rw [List.mem_append]
  right
  rw [List.mem_flatMap]
  refine ⟨j, ?_, ?_⟩
  · rw [List.mem_range'_1]
    have : j ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) hM
    omega
  · rw [List.mem_filter, List.mem_map]
    refine ⟨⟨2, ?_, rfl⟩, by simpa using hM⟩
    rw [List.mem_range'_1]
    have h4 : 4 ≤ M := le_trans (by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj) hM
    have : 2 ≤ Nat.sqrt M := Nat.le_sqrt.2 (by omega)
    omega

theorem unbounded (n : ℕ) : ∃ M, n ≤ (termsUpTo M).length := by
  refine ⟨2 ^ (n + 3), ?_⟩
  rw [terms_eq, (List.mergeSort_perm _ _).length_eq]
  have hsub : (Finset.Icc 2 (n + 1)).image (fun j => 2 ^ j + 2 ^ j) ⊆
      (G (fun v => (powerValuesUpTo (2 ^ (n + 3))).count v)
        (powerValuesUpTo (2 ^ (n + 3)))).toFinset := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [Finset.mem_Icc] at hj
    rw [List.mem_toFinset]
    have hjM : 2 ^ j ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj1 : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by ring
    apply mem_G
    · rw [hj1]
      apply List.count_pos_iff.2
      apply pow_mem_P _ _ (by omega)
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · exact pow_mem_P _ j hj.1 hjM
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have h' : 2 ^ a = 2 ^ b := by omega
    exact Nat.pow_right_injective (le_refl 2) h')] at hcard
  simp at hcard
  have := List.toFinset_card_le (G (fun v => (powerValuesUpTo (2 ^ (n + 3))).count v)
        (powerValuesUpTo (2 ^ (n + 3))))
  omega

end OMA.P265732

theorem OMA.solution : type_of% @OMA.S_oeis_a265732.main := by
  choose N hN using OMA.P265732.unbounded
  refine ⟨fun n => ((OMA.S_oeis_a265732.termsUpTo (N n))[n - 1]?).getD 0, ?_⟩
  intro n m hn
  beta_reduce
  have key := fun k => OMA.P265732.filter_get k
    (OMA.S_oeis_a265732.termsUpTo (max m (N n))) (OMA.P265732.T_pairwise _) (n - 1)
  have h1 := key (N n)
  rw [← OMA.P265732.T_filter (N n) (max m (N n)) (le_max_right _ _)] at h1
  have h2 := key m
  rw [← OMA.P265732.T_filter m (max m (N n)) (le_max_left _ _)] at h2
  rw [h2]
  have hlt : n - 1 < (OMA.S_oeis_a265732.termsUpTo (N n)).length := by
    have := hN n
    omega
  rw [List.getElem?_eq_getElem hlt] at h1
  have ha : ((OMA.S_oeis_a265732.termsUpTo (N n))[n - 1]?).getD 0 =
      (OMA.S_oeis_a265732.termsUpTo (N n))[n - 1] := by
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [ha]
  cases hS : (OMA.S_oeis_a265732.termsUpTo (max m (N n)))[n - 1]? with
  | none =>
    rw [hS] at h1
    simp at h1
  | some y =>
    rw [hS, Option.filter_some] at h1
    split_ifs at h1 with hy
    · obtain rfl := Option.some.inj h1
      simp [Option.filter_some]

