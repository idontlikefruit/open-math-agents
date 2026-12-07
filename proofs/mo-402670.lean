import OMAStatements.S_mo_402670

namespace OMA.P_mo_402670

open OMA.S_mo_402670

private lemma le_foldr_min (m init : ℕ) (L : List ℕ) :
    m ≤ L.foldr min init ↔ m ≤ init ∧ ∀ x ∈ L, m ≤ x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma hookBase_self (P : Multiset ℕ) (p : ℕ) (hp : 1 ≤ p) :
    hookBase P p p = 1 := by
  simp only [hookBase, Nat.sub_self, zero_add]
  have h0 : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    omega
  rw [h0, Multiset.card_zero, add_zero]

private lemma room_iff (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) (P : Multiset ℕ) (m : ℕ) :
    (∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m → hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1) ↔
      m ≤ room s p P := by
  simp only [room, le_foldr_min, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have hp1 : p - 1 < p := by omega
    have hself := h p hp le_rfl
    have hb1 : hookBase P p ((p - 1) + 1) = 1 := by
      rw [Nat.sub_add_cancel hp]
      exact hookBase_self P p hp
    have hm_s1 : m ≤ s - 1 := by
      by_contra hlt
      push_neg at hlt
      have h0 : s - 1 < m := hlt
      have hbad := hself (s - 1) h0
      rw [hookBase_self P p hp] at hbad
      omega
    refine ⟨by omega, fun j hj => ?_⟩
    set b := hookBase P p (j + 1)
    split_ifs with hb
    · by_contra hlt
      push_neg at hlt
      have hbad := h (j + 1) (by omega) (by omega) (s - b) hlt
      omega
    · omega
  · rintro ⟨hm_s, h_all⟩ c hc1 hcp r hr
    have hj : c - 1 < p := by omega
    have hle := h_all (c - 1) hj
    rw [Nat.sub_add_cancel hc1] at hle
    split_ifs at hle with hb <;> omega

private lemma hookBase_add_ge {P R : Multiset ℕ} {p c : ℕ} (hR : ∀ q ∈ R, p ≤ q) :
    hookBase (R + P) p c = hookBase P p c := by
  simp only [hookBase, Multiset.filter_add, Multiset.card_add]
  have h0 : R.filter (fun q => c ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    have := hR q hq.1
    omega
  rw [h0, Multiset.card_zero, zero_add]

private lemma isCore_of_add_gt {s p : ℕ} {P R : Multiset ℕ}
    (hP_lt : ∀ q ∈ P, q < p) (hR_gt : ∀ q ∈ R, p < q)
    (hcore : IsCore s (R + P)) : IsCore s P := by
  intro q hq c hc1 hcq r hr
  have hqp : q < p := hP_lt q hq
  have hcount : (R + P).count q = P.count q := by
    rw [Multiset.count_add]
    have hRq : R.count q = 0 := Multiset.count_eq_zero.mpr (fun hmem => by
      have := hR_gt q hmem; omega)
    rw [hRq, zero_add]
  have hmem : q ∈ R + P := Multiset.mem_add.mpr (Or.inr hq)
  have hres := hcore q hmem c hc1 hcq r (by rwa [hcount])
  rwa [hookBase_add_ge (fun x hx => by have := hR_gt x hx; omega)] at hres

private lemma ncard_biUnion_range {α : Type*} (T : ℕ → Set α) :
    ∀ n : ℕ, (∀ m < n, (T m).Finite) → (∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (T m₁) (T m₂)) →
      (⋃ m ∈ Finset.range n, T m).Finite ∧
      (⋃ m ∈ Finset.range n, T m).ncard = ((List.range n).map (fun m => (T m).ncard)).sum := by
  intro n hfin hdisj
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun m hm => hfin m (Nat.lt_succ_of_lt hm))
    have hfin_n : (T n).Finite := hfin n (Nat.lt_succ_self n)
    have hunion_eq : (⋃ m ∈ Finset.range (n + 1), T m) = (⋃ m ∈ Finset.range n, T m) ∪ T n := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, Nat.lt_succ_iff]
      constructor
      · rintro ⟨m, hm, hx⟩
        rcases lt_or_eq_of_le hm with hlt | rfl
        · exact Or.inl ⟨m, hlt, hx⟩
        · exact Or.inr hx
      · rintro (⟨m, hm, hx⟩ | hx)
        · exact ⟨m, hm.le, hx⟩
        · exact ⟨n, le_rfl, hx⟩
    rw [hunion_eq]
    refine ⟨ih'.1.union hfin_n, ?_⟩
    have hdisj_n : Disjoint (⋃ m ∈ Finset.range n, T m) (T n) := by
      rw [Set.disjoint_iUnion_left]
      intro m
      rw [Set.disjoint_iUnion_left]
      intro hm
      exact hdisj m n (Finset.mem_range.mp hm).ne
    rw [Set.ncard_union_eq hdisj_n ih'.1 hfin_n, ih'.2, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]

private def ExtSet (s k i : ℕ) (P : Multiset ℕ) : Set (Multiset ℕ) :=
  {R : Multiset ℕ | (∀ q ∈ R, ∃ j, i ≤ j ∧ j < i + k ∧ q = 2 ^ j) ∧ IsCore s (R + P)}

private lemma extSet_card (s : ℕ) (hs : 1 ≤ s) :
    ∀ k i : ℕ, ∀ P : Multiset ℕ, (∀ q ∈ P, q < 2 ^ i) → IsCore s P →
      (ExtSet s k i P).Finite ∧ (ExtSet s k i P).ncard = countFrom s k i P := by
  intro k
  induction k with
  | zero =>
    intro i P _ hP_core
    have heq : ExtSet s 0 i P = {0} := by
      ext R
      simp only [ExtSet, Set.mem_setOf_eq, Set.mem_singleton_iff, add_zero]
      constructor
      · rintro ⟨hR, _⟩
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro q hq
        obtain ⟨j, hij, hj, _⟩ := hR q hq
        omega
      · rintro rfl
        refine ⟨fun q hq => by simp at hq, ?_⟩
        simpa using hP_core
    rw [heq]
    exact ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩
  | succ k ih =>
    intro i P hP_lt hP_core
    let M := room s (2 ^ i) P
    let f : ℕ → Multiset ℕ → Multiset ℕ := fun m R' => R' + Multiset.replicate m (2 ^ i)
    let T : ℕ → Set (Multiset ℕ) :=
      fun m => (f m) '' ExtSet s k (i + 1) (Multiset.replicate m (2 ^ i) + P)
    have hP'_core : ∀ m ≤ M, IsCore s (Multiset.replicate m (2 ^ i) + P) := by
      intro m hm
      intro p hp c hc1 hcp r hr
      rcases Multiset.mem_add.mp hp with hp_rep | hp_P
      · have hp_eq : p = 2 ^ i := Multiset.eq_of_mem_replicate hp_rep
        subst hp_eq
        have hcount : (Multiset.replicate m (2 ^ i) + P).count (2 ^ i) = m := by
          rw [Multiset.count_add, Multiset.count_replicate_self]
          have hP0 : P.count (2 ^ i) = 0 := Multiset.count_eq_zero.mpr (fun h => by
            have := hP_lt (2 ^ i) h; omega)
          omega
        rw [hcount] at hr
        rw [hookBase_add_ge (fun q hq => by rw [Multiset.eq_of_mem_replicate hq])]
        exact (room_iff s (2 ^ i) hs Nat.one_le_two_pow P m).mpr hm c hc1 hcp r hr
      · have hp_lt : p < 2 ^ i := hP_lt p hp_P
        have hcount : (Multiset.replicate m (2 ^ i) + P).count p = P.count p := by
          rw [Multiset.count_add]
          have h0 : (Multiset.replicate m (2 ^ i)).count p = 0 :=
            Multiset.count_eq_zero.mpr (fun h => by have := Multiset.eq_of_mem_replicate h; omega)
          omega
        rw [hcount] at hr
        rw [hookBase_add_ge (fun q hq => by rw [Multiset.eq_of_mem_replicate hq]; omega)]
        exact hP_core p hp_P c hc1 hcp r hr
    have hP'_lt : ∀ m, ∀ q ∈ Multiset.replicate m (2 ^ i) + P, q < 2 ^ (i + 1) := by
      intro m q hq
      rcases Multiset.mem_add.mp hq with hq_rep | hq_P
      · rw [Multiset.eq_of_mem_replicate hq_rep]
        exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i)
      · exact lt_trans (hP_lt q hq_P) (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self i))
    have hExt_eq : ExtSet s (k + 1) i P = ⋃ m ∈ Finset.range (M + 1), T m := by
      ext R
      simp only [ExtSet, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_image, T, f]
      constructor
      · rintro ⟨hR_mem, hR_core⟩
        let m := R.count (2 ^ i)
        let R' := R.filter (· ≠ 2 ^ i)
        have hR_decomp : R = R' + Multiset.replicate m (2 ^ i) := by
          ext q
          rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
          by_cases hq : q = 2 ^ i
          · subst hq; simp [m]
          · simp [hq, Ne.symm hq]
        have hR'_mem : ∀ q ∈ R', ∃ j, i + 1 ≤ j ∧ j < i + 1 + k ∧ q = 2 ^ j := by
          intro q hq
          rw [Multiset.mem_filter] at hq
          obtain ⟨j, hij, hj, rfl⟩ := hR_mem q hq.1
          have hne : i ≠ j := fun h => hq.2 (by subst h; rfl)
          exact ⟨j, by omega, by omega, rfl⟩
        have hm_le : m ≤ M := by
          by_cases hm0 : m = 0
          · rw [hm0]; exact Nat.zero_le _
          · rw [← room_iff s (2 ^ i) hs Nat.one_le_two_pow P m]
            intro c hc1 hcp r hr
            have hmem_add : 2 ^ i ∈ R + P := Multiset.mem_add.mpr (Or.inl (Multiset.count_pos.mp (Nat.pos_of_ne_zero hm0)))
            have hcount_add : (R + P).count (2 ^ i) = m := by
              rw [Multiset.count_add]
              have hP0 : P.count (2 ^ i) = 0 := Multiset.count_eq_zero.mpr (fun h => by
                have := hP_lt (2 ^ i) h; omega)
              omega
            have hres := hR_core (2 ^ i) hmem_add c hc1 hcp r (by rwa [hcount_add])
            have hR_ge : ∀ q ∈ R, 2 ^ i ≤ q := by
              intro q hq
              obtain ⟨j, hij, _, rfl⟩ := hR_mem q hq
              exact Nat.pow_le_pow_right (by norm_num) hij
            rwa [hookBase_add_ge hR_ge] at hres
        refine ⟨m, hm_le, R', ⟨hR'_mem, ?_⟩, hR_decomp.symm⟩
        rwa [← add_assoc, ← hR_decomp]
      · rintro ⟨m, hm, R', ⟨hR'_mem, hR'_core⟩, rfl⟩
        refine ⟨fun q hq => ?_, ?_⟩
        · rcases Multiset.mem_add.mp hq with hq' | hq_rep
          · obtain ⟨j, hij, hj, rfl⟩ := hR'_mem q hq'
            exact ⟨j, by omega, by omega, rfl⟩
          · rw [Multiset.eq_of_mem_replicate hq_rep]
            exact ⟨i, le_rfl, by omega, rfl⟩
        · rwa [add_assoc]
    have hT_fin : ∀ m < M + 1, (T m).Finite := by
      intro m hm
      have hm' : m ≤ M := Nat.lt_succ_iff.mp hm
      exact ((ih (i + 1) (Multiset.replicate m (2 ^ i) + P) (hP'_lt m) (hP'_core m hm')).1).image _
    have hT_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (T m₁) (T m₂) := by
      intro m₁ m₂ hne
      rw [Set.disjoint_left]
      rintro R ⟨R₁, ⟨hR₁, _⟩, rfl⟩ ⟨R₂, ⟨hR₂, _⟩, hEq⟩
      have hc1 : (f m₁ R₁).count (2 ^ i) = m₁ := by
        simp only [f, Multiset.count_add, Multiset.count_replicate_self]
        have h0 : R₁.count (2 ^ i) = 0 := Multiset.count_eq_zero.mpr (fun h => by
          obtain ⟨j, hij, _, heq⟩ := hR₁ (2 ^ i) h
          have : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two hij
          omega)
        omega
      have hc2 : (f m₂ R₂).count (2 ^ i) = m₂ := by
        simp only [f, Multiset.count_add, Multiset.count_replicate_self]
        have h0 : R₂.count (2 ^ i) = 0 := Multiset.count_eq_zero.mpr (fun h => by
          obtain ⟨j, hij, _, heq⟩ := hR₂ (2 ^ i) h
          have : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two hij
          omega)
        omega
      rw [hEq] at hc2
      exact hne (hc1.symm.trans hc2)
    have hres := ncard_biUnion_range T (M + 1) hT_fin hT_disj
    rw [← hExt_eq] at hres
    refine ⟨hres.1, ?_⟩
    rw [hres.2, countFrom]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [List.mem_range, Nat.lt_succ_iff] at hm
    have hinj : Function.Injective (f m) := add_left_injective (Multiset.replicate m (2 ^ i))
    rw [Set.ncard_image_of_injective _ hinj]
    exact (ih (i + 1) (Multiset.replicate m (2 ^ i) + P) (hP'_lt m) (hP'_core m hm)).2

private lemma isBinaryCore_bound {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ} (hP : IsBinaryCore s P)
    {p : ℕ} (hp : p ∈ P) : ∃ j < Nat.log 2 (2 * s - 1) + 1, p = 2 ^ j := by
  obtain ⟨j, rfl⟩ := hP.1 p hp
  refine ⟨j, ?_, rfl⟩
  by_contra hge
  push_neg at hge
  have hpow_gt : 2 * s - 1 < 2 ^ (Nat.log 2 (2 * s - 1) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (2 * s - 1)
  have hpow_ge : 2 * s ≤ 2 ^ j := by
    have hle : 2 ^ (Nat.log 2 (2 * s - 1) + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have hj_pos : 0 < j := by
    by_contra hj0
    have : j = 0 := Nat.eq_zero_of_not_pos hj0
    subst this
    omega
  let c := 2 ^ j + 1 - s
  have hc1 : 1 ≤ c := by omega
  have hcp : c ≤ 2 ^ j := by omega
  have hfilter : P.filter (fun q => c ≤ q ∧ q < 2 ^ j) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    obtain ⟨j', rfl⟩ := hP.1 q hq.1
    have hj'_lt : j' < j := (Nat.pow_lt_pow_iff_right one_lt_two).mp hq.2.2
    have h2q : 2 * 2 ^ j' ≤ 2 ^ j := by
      have h1 : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj'_lt
      simpa [pow_succ'] using h1
    omega
  have hbase : hookBase P (2 ^ j) c = s := by
    simp only [hookBase, hfilter, Multiset.card_zero, add_zero]
    omega
  have hcount : 0 < P.count (2 ^ j) := Multiset.count_pos.mpr hp
  have hbad := hP.2 (2 ^ j) hp c hc1 hcp 0 hcount
  rw [hbase, add_zero] at hbad
  exact hbad.1 rfl

end OMA.P_mo_402670

theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  constructor
  · intro s hs
    have heq : {P : Multiset ℕ | OMA.S_mo_402670.IsBinaryCore s P} =
        OMA.P_mo_402670.ExtSet s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
      ext P
      simp only [Set.mem_setOf_eq, OMA.P_mo_402670.ExtSet, add_zero, zero_add]
      constructor
      · intro hP
        refine ⟨fun p hp => ?_, hP.2⟩
        obtain ⟨j, hj, rfl⟩ := OMA.P_mo_402670.isBinaryCore_bound hs hP hp
        exact ⟨j, Nat.zero_le _, hj, rfl⟩
      · rintro ⟨hP_mem, hP_core⟩
        refine ⟨fun p hp => ?_, hP_core⟩
        obtain ⟨j, _, _, rfl⟩ := hP_mem p hp
        exact ⟨j, rfl⟩
    rw [heq]
    have h0_core : OMA.S_mo_402670.IsCore s 0 := fun p hp => by simp at hp
    exact (OMA.P_mo_402670.extSet_card s hs (Nat.log 2 (2 * s - 1) + 1) 0 0
      (fun q hq => by simp at hq) h0_core).2
  · decide
