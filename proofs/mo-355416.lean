import OMAStatements.S_mo_355416
import Mathlib

/-!
# Proof of mo-355416: Quasi-Gram negative-eigenvalue fraction in L¹ via two-coordinate Hamming scheme

Embeds `I := Fin (m + 1) × Fin (m + 1)` into `D := Fin (m + 1) ⊕ Fin (m + 1)` via
`p (a, b) := 1_{inl a} + 1_{inr b}`. The L¹ quasi-Gram matrix simplifies to
`gram p (a, b) (a', b') = -4 + 6 * (δ_{a,a'} + δ_{b,b'}) - 4 * δ_{a,a'} * δ_{b,b'}`, so the
`(m)^2` linearly independent tensor products `v (r, s) (a, b) := f r a * f s b` of zero-sum
vectors `f r := e_{r+1} - e_0` are exact eigenvectors with eigenvalue `-4 < 0`, achieving
fraction `(m / (m + 1))^2 > 1 - ε` for `m + 1 > 2 / ε`.
-/

namespace OMA.P_mo_355416

open OMA.S_mo_355416 Finset

private def pt {n : ℕ} (x : Fin n × Fin n) (d : Fin n ⊕ Fin n) : ℝ :=
  match d with
  | Sum.inl i => if i = x.1 then 1 else 0
  | Sum.inr j => if j = x.2 then 1 else 0

private lemma pt_inj (n : ℕ) : Function.Injective (pt (n := n)) := by
  intro x y hxy
  have h1 := congrFun hxy (Sum.inl x.1)
  have h2 := congrFun hxy (Sum.inr x.2)
  simp only [pt, ↓reduceIte] at h1 h2
  have hx1 : x.1 = y.1 := by
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1
  have hx2 : x.2 = y.2 := by
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  exact Prod.ext hx1 hx2

private lemma normOne_pt {n : ℕ} (x : Fin n × Fin n) : normOne (pt x) = 2 := by
  rw [normOne, Fintype.sum_sum_type]
  have s1 : ∑ i : Fin n, |(if i = x.1 then (1 : ℝ) else 0)| = 1 := by
    have heq : (fun i : Fin n => |(if i = x.1 then (1 : ℝ) else 0)|) =
        fun i => if i = x.1 then 1 else 0 := by
      ext i
      split_ifs <;> norm_num
    rw [heq, Finset.sum_ite_eq' Finset.univ x.1]
    simp
  have s2 : ∑ j : Fin n, |(if j = x.2 then (1 : ℝ) else 0)| = 1 := by
    have heq : (fun j : Fin n => |(if j = x.2 then (1 : ℝ) else 0)|) =
        fun j => if j = x.2 then 1 else 0 := by
      ext j
      split_ifs <;> norm_num
    rw [heq, Finset.sum_ite_eq' Finset.univ x.2]
    simp
  simp only [pt, s1, s2]
  norm_num

private lemma normOne_diff_pt {n : ℕ} (x y : Fin n × Fin n) :
    normOne (pt x - pt y) = (if x.1 = y.1 then (0 : ℝ) else 2) +
      (if x.2 = y.2 then (0 : ℝ) else 2) := by
  rw [normOne, Fintype.sum_sum_type]
  have s1 : ∑ i : Fin n, |(pt x - pt y) (Sum.inl i)| = if x.1 = y.1 then 0 else 2 := by
    by_cases h : x.1 = y.1
    · rw [if_pos h]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [pt, h]
    · rw [if_neg h]
      have hterm : ∀ i : Fin n, |(pt x - pt y) (Sum.inl i)| =
          (if i = x.1 then (1 : ℝ) else 0) + (if i = y.1 then (1 : ℝ) else 0) := by
        intro i
        simp only [Pi.sub_apply, pt]
        by_cases hix : i = x.1 <;> by_cases hiy : i = y.1
        · exact absurd (hix.symm.trans hiy) h
        · rw [if_pos hix, if_neg hiy]
          norm_num
        · rw [if_neg hix, if_pos hiy]
          norm_num
        · simp [hix, hiy]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
      simp
      norm_num
  have s2 : ∑ j : Fin n, |(pt x - pt y) (Sum.inr j)| = if x.2 = y.2 then 0 else 2 := by
    by_cases h : x.2 = y.2
    · rw [if_pos h]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [pt, h]
    · rw [if_neg h]
      have hterm : ∀ j : Fin n, |(pt x - pt y) (Sum.inr j)| =
          (if j = x.2 then (1 : ℝ) else 0) + (if j = y.2 then (1 : ℝ) else 0) := by
        intro j
        simp only [Pi.sub_apply, pt]
        by_cases hjx : j = x.2 <;> by_cases hjy : j = y.2
        · exact absurd (hjx.symm.trans hjy) h
        · rw [if_pos hjx, if_neg hjy]
          norm_num
        · rw [if_neg hjx, if_pos hjy]
          norm_num
        · simp [hjx, hjy]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
      simp
      norm_num
  rw [s1, s2]

private lemma gram_pt_eq {n : ℕ} (x y : Fin n × Fin n) :
    gram pt x y = -4 + 6 * ((if x.1 = y.1 then (1 : ℝ) else 0) +
      (if x.2 = y.2 then (1 : ℝ) else 0)) -
      4 * (if x.1 = y.1 then (1 : ℝ) else 0) * (if x.2 = y.2 then (1 : ℝ) else 0) := by
  rw [gram, normOne_pt, normOne_pt, normOne_diff_pt]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2] <;> norm_num

private def fVec {m : ℕ} (r : Fin m) (a : Fin (m + 1)) : ℝ :=
  if a = 0 then -1 else if a = r.succ then 1 else 0

private lemma sum_fVec {m : ℕ} (r : Fin m) : ∑ a : Fin (m + 1), fVec r a = 0 := by
  have hne : (0 : Fin (m + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
  have h1 : ∀ a : Fin (m + 1), fVec r a =
      (if a = 0 then (-1 : ℝ) else 0) + (if a = r.succ then (1 : ℝ) else 0) := by
    intro a
    dsimp only [fVec]
    by_cases ha0 : a = 0
    · rw [if_pos ha0, if_pos ha0, if_neg (by rw [ha0]; exact hne), add_zero]
    · rw [if_neg ha0, if_neg ha0, zero_add]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp

private def eigVec {m : ℕ} (j : Fin m × Fin m) (x : Fin (m + 1) × Fin (m + 1)) : ℝ :=
  fVec j.1 x.1 * fVec j.2 x.2

theorem main_proof : ∀ ε : ℝ, 0 < ε → ∃ (I J D : Type) (i : Fintype I) (j : Fintype J)
    (d : Fintype D), @Realizes I J D i j d ε := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  let N := m + 1
  have hN_pos : 0 < N := Nat.succ_pos m
  refine ⟨Fin N × Fin N, Fin m × Fin m, Fin N ⊕ Fin N, inferInstance, inferInstance,
    inferInstance, ?_⟩
  refine ⟨pt, pt_inj N, by simp [N], eigVec, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hpt := congrFun hc (j.1.succ, j.2.succ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hpt
    have hterm : ∀ k : Fin m × Fin m,
        c k * eigVec k (j.1.succ, j.2.succ) = if k = j then c j else 0 := by
      intro k
      dsimp only [eigVec, fVec]
      have h01 : k.1.succ ≠ (0 : Fin N) := Fin.succ_ne_zero k.1
      have h02 : k.2.succ ≠ (0 : Fin N) := Fin.succ_ne_zero k.2
      rw [if_neg (Fin.succ_ne_zero j.1), if_neg (Fin.succ_ne_zero j.2)]
      by_cases hk1 : j.1.succ = k.1.succ <;> by_cases hk2 : j.2.succ = k.2.succ
      · have hk_eq : k = j := Prod.ext (Fin.succ_inj.mp hk1).symm (Fin.succ_inj.mp hk2).symm
        rw [if_pos hk1, if_pos hk2, if_pos hk_eq, hk_eq]
        ring
      · have hne : k ≠ j := fun h => hk2 (congrArg (fun p => p.2.succ) h.symm)
        rw [if_neg hk2, if_neg hne]
        ring
      · have hne : k ≠ j := fun h => hk1 (congrArg (fun p => p.1.succ) h.symm)
        rw [if_neg hk1, if_neg hne]
        ring
      · have hne : k ≠ j := fun h => hk1 (congrArg (fun p => p.1.succ) h.symm)
        rw [if_neg hk1, if_neg hne]
        ring
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ] at hpt
    simpa using hpt
  · intro j
    refine ⟨-4, by norm_num, fun x => ?_⟩
    rw [Fintype.sum_prod_type]
    have hexpand : ∀ a b : Fin N,
        gram pt x (a, b) * eigVec j (a, b) =
          (-4) * (fVec j.1 a * fVec j.2 b) +
            6 * ((if x.1 = a then fVec j.1 a else 0) * fVec j.2 b) +
            6 * (fVec j.1 a * (if x.2 = b then fVec j.2 b else 0)) -
            4 * ((if x.1 = a then fVec j.1 a else 0) * (if x.2 = b then fVec j.2 b else 0)) := by
      intro a b
      rw [gram_pt_eq x (a, b)]
      dsimp only [eigVec]
      by_cases h1 : x.1 = a <;> by_cases h2 : x.2 = b <;> simp [h1, h2] <;> ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    have hs1 : ∑ a : Fin N, (if x.1 = a then fVec j.1 a else 0) = fVec j.1 x.1 := by
      have hcomm : (fun a : Fin N => if x.1 = a then fVec j.1 a else 0) =
          fun a => if a = x.1 then fVec j.1 a else 0 := by
        ext a
        simp [eq_comm]
      rw [hcomm, Finset.sum_ite_eq' Finset.univ x.1]
      simp
    have hs2 : ∑ b : Fin N, (if x.2 = b then fVec j.2 b else 0) = fVec j.2 x.2 := by
      have hcomm : (fun b : Fin N => if x.2 = b then fVec j.2 b else 0) =
          fun b => if b = x.2 then fVec j.2 b else 0 := by
        ext b
        simp [eq_comm]
      rw [hcomm, Finset.sum_ite_eq' Finset.univ x.2]
      simp
    rw [hs1, hs2, sum_fVec, sum_fVec]
    simp [eigVec]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast [N]
    have hm_pos : (2 : ℝ) < ε * m := by linarith [(div_lt_iff₀ hε).mp hm]
    have hN_gt : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiff : (m : ℝ) * (m : ℝ) - (1 - ε) * (((m : ℝ) + 1) * ((m : ℝ) + 1)) =
        ε * ((m : ℝ) + 1) ^ 2 - (2 * (m : ℝ) + 1) := by ring
    have hpos : 0 < ε * ((m : ℝ) + 1) ^ 2 - (2 * (m : ℝ) + 1) := by
      have h1 : ε * ((m : ℝ) + 1) ^ 2 = ε * (m : ℝ) * ((m : ℝ) + 2) + ε := by ring
      have h2 : 2 * ((m : ℝ) + 2) < ε * (m : ℝ) * ((m : ℝ) + 2) := by
        nlinarith [hm_pos]
      nlinarith
    linarith

end OMA.P_mo_355416

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := OMA.P_mo_355416.main_proof
