import OMAStatements.S_mo_452206

namespace OMA.P_mo_452206

open scoped BigOperators

private lemma generalCoeff_strict {n : ℕ} (p : Nat.Partition n)
    (f : (Σ m : ℕ, Nat.Partition m) → ℕ) :
    ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
      (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧
      OMA.S_mo_452206.generalCoeff f n < OMA.S_mo_452206.generalCoeff g n := by
  classical
  let g : (Σ m : ℕ, Nat.Partition m) → ℕ :=
    fun q => if q = ⟨n, p⟩ then f q + 1 else f q
  refine ⟨g, fun q hq => if_neg hq, ?_⟩
  simp only [OMA.S_mo_452206.generalCoeff]
  refine Finset.sum_lt_sum ?_ ?_
  · intro q _
    by_cases hq : q = p
    · subst hq
      simp only [g, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hne : (⟨n, q⟩ : Σ m : ℕ, Nat.Partition m) ≠ ⟨n, p⟩ := fun h =>
        hq (eq_of_heq (Sigma.ext_iff.mp h).2)
      simp only [g, hne, ↓reduceIte, le_rfl]
  · refine ⟨p, Finset.mem_univ p, ?_⟩
    simp only [g, ↓reduceIte]
    have hw : 0 < (p.parts.map Nat.factorial).prod := by
      refine Multiset.prod_pos fun a ha => ?_
      rcases Multiset.mem_map.mp ha with ⟨k, _, rfl⟩
      exact Nat.factorial_pos k
    rw [Nat.add_one_mul]
    exact Nat.lt_add_of_pos_right hw

private lemma bounded_zero_left {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) :
    OMA.S_mo_452206.bounded a 0 M = 1 := by
  unfold OMA.S_mo_452206.bounded
  have hfilt : (Finset.univ : Finset (Fin 0 → Fin (M + 1))).filter Antitone =
      {fun i => i.elim0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext i
      exact i.elim0
    · rintro rfl i _ _
      exact i.elim0
  rw [hfilt, Finset.sum_singleton]
  simp [Polynomial.monomial_zero_left]

private lemma bounded_zero_right {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) :
    OMA.S_mo_452206.bounded a L 0 = 1 := by
  unfold OMA.S_mo_452206.bounded
  have hfilt : (Finset.univ : Finset (Fin L → Fin 1)).filter Antitone = {fun _ => 0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext i
      exact Nat.lt_one_iff.mp (u i).isLt
    · rintro rfl _ _ _
      exact le_rfl
  rw [hfilt, Finset.sum_singleton]
  simp [OMA.S_mo_452206.partWeight, Polynomial.monomial_zero_left]

private lemma bounded_succ_succ {R : Type*} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    OMA.S_mo_452206.bounded a (L + 1) (M + 1) =
      OMA.S_mo_452206.bounded a (L + 1) M +
        Polynomial.monomial (M + 1) (OMA.S_mo_452206.partWeight a 0 (M + 1)) *
          OMA.S_mo_452206.bounded (fun i v => a (i + 1) v) L (M + 1) := by
  classical
  unfold OMA.S_mo_452206.bounded
  let S : Finset (Fin (L + 1) → Fin (M + 2)) :=
    (Finset.univ : Finset (Fin (L + 1) → Fin (M + 2))).filter Antitone
  rw [← Finset.sum_filter_add_sum_filter_not S (fun u => (u 0).val < M + 1)]
  congr 1
  · let T₁ : Finset (Fin (L + 1) → Fin (M + 1)) :=
      (Finset.univ : Finset (Fin (L + 1) → Fin (M + 1))).filter Antitone
    let embed₁ : (Fin (L + 1) → Fin (M + 1)) → (Fin (L + 1) → Fin (M + 2)) :=
      fun v i => (v i).castSucc
    have hS₁ : S.filter (fun u => (u 0).val < M + 1) = T₁.image embed₁ := by
      ext u
      simp only [S, T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hu_anti, hu0⟩
        refine ⟨fun i => ⟨(u i).val, ?_⟩, ?_, ?_⟩
        · have hle : (u i).val ≤ (u 0).val := hu_anti (Fin.zero_le i)
          omega
        · intro i j hij
          exact hu_anti hij
        · ext i
          rfl
      · rintro ⟨v, hv_anti, rfl⟩
        refine ⟨fun i j hij => ?_, ?_⟩
        · exact hv_anti hij
        · exact (v 0).isLt
    rw [hS₁, Finset.sum_image]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rfl
    · intro v₁ _ v₂ _ h
      ext i
      simpa [embed₁] using congrArg Fin.val (congrFun h i)
  · let T₂ : Finset (Fin L → Fin (M + 2)) :=
      (Finset.univ : Finset (Fin L → Fin (M + 2))).filter Antitone
    let embed₂ : (Fin L → Fin (M + 2)) → (Fin (L + 1) → Fin (M + 2)) :=
      fun v => Fin.cases (Fin.last (M + 1)) v
    have hS₂ : S.filter (fun u => ¬ (u 0).val < M + 1) = T₂.image embed₂ := by
      ext u
      simp only [S, T₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hu_anti, hu0⟩
        have hu0_eq : u 0 = Fin.last (M + 1) := by
          ext
          rw [Fin.val_last]
          have hlt := (u 0).isLt
          omega
        refine ⟨fun i => u i.succ, fun i j hij => hu_anti (Fin.succ_le_succ_iff.mpr hij), ?_⟩
        ext i
        induction i using Fin.cases with
        | zero => simp [embed₂, hu0_eq]
        | succ j => rfl
      · rintro ⟨v, hv_anti, rfl⟩
        refine ⟨fun i j hij => ?_, ?_⟩
        · induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact le_rfl
            | succ j =>
              simp only [embed₂, Fin.cases_zero, Fin.cases_succ]
              exact Fin.le_last (v j)
          | succ i =>
            induction j using Fin.cases with
            | zero =>
              exfalso
              have := Fin.succ_pos i
              exact not_lt_of_ge hij this
            | succ j =>
              simp only [embed₂, Fin.cases_succ]
              exact hv_anti (Fin.succ_le_succ_iff.mp hij)
        · simp [embed₂, Fin.val_last]
    rw [hS₂, Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hexp : (∑ i : Fin (L + 1), (embed₂ v i).val) = (M + 1) + ∑ i : Fin L, (v i).val := by
        rw [Fin.sum_univ_succ]
        simp [embed₂, Fin.val_last]
      have hcoef : (∏ i : Fin (L + 1), OMA.S_mo_452206.partWeight a i.val (embed₂ v i).val) =
          OMA.S_mo_452206.partWeight a 0 (M + 1) *
            ∏ i : Fin L, OMA.S_mo_452206.partWeight (fun j w => a (j + 1) w) i.val (v i).val := by
        rw [Fin.prod_univ_succ]
        simp only [embed₂, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_last,
          Fin.val_succ]
        rfl
      rw [hexp, hcoef, Polynomial.monomial_mul_monomial]
    · intro v₁ _ v₂ _ h
      ext i
      have hi := congrFun h i.succ
      simp only [embed₂, Fin.cases_succ] at hi
      exact congrArg Fin.val hi

end OMA.P_mo_452206

/-- Proof of both parts of MathOverflow 452206: every partition contributes nontrivially
to `generalCoeff`, and the bounded conjugate-partition generating polynomial satisfies the
stated two-index recurrence. -/
theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  constructor
  · intro n _ p f
    exact OMA.P_mo_452206.generalCoeff_strict p f
  · intro R _ a
    exact ⟨OMA.P_mo_452206.bounded_zero_left a,
      OMA.P_mo_452206.bounded_zero_right a,
      OMA.P_mo_452206.bounded_succ_succ a⟩
