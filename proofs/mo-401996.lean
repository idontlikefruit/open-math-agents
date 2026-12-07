import OMAStatements.S_mo_401996

open Matrix
open scoped BigOperators

namespace Mo401996Proof

variable {n p : ℕ} [Fact p.Prime]

private abbrev K (p : ℕ) := ZMod p
private abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin n) (K p)
private abbrev SpMat (n p : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (K p)

private def G (n p : ℕ) : Submonoid (SpMat n p) :=
  Submonoid.closure (OMA.S_mo_401996.rootElements n p)

private def U (B : Mat n p) : SpMat n p := Matrix.fromBlocks 1 B 0 1
private def L (C : Mat n p) : SpMat n p := Matrix.fromBlocks 1 0 C 1
private noncomputable def blockDiag (A : Mat n p) : SpMat n p := Matrix.fromBlocks A 0 0 (Aᵀ)⁻¹

private lemma single_mul_single (i j k l : Fin n) (a b : K p) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hr : i = r <;> by_cases hc : l = c <;> simp [hr, hc]
    · intro x _ hxj; simp [hxj.symm]
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : j = x
    · subst h1; simp [Ne.symm hjk]
    · simp [h1]

private lemma single_transpose (i j : Fin n) (a : K p) :
    (Matrix.single i j a)ᵀ = Matrix.single j i a := by
  ext r c; simp [Matrix.single, and_comm]

private lemma U_add (B₁ B₂ : Mat n p) : U B₁ * U B₂ = U (B₁ + B₂) := by
  simp [U, Matrix.fromBlocks_multiply, add_comm]

private lemma L_add (C₁ C₂ : Mat n p) : L C₁ * L C₂ = L (C₁ + C₂) := by
  simp [L, Matrix.fromBlocks_multiply, add_comm]

private lemma U_zero : U (0 : Mat n p) = 1 := by
  simp [U, Matrix.fromBlocks_one]

private lemma L_zero : L (0 : Mat n p) = 1 := by
  simp [L, Matrix.fromBlocks_one]

private lemma symm_decomp {B : Mat n p} (hB : Bᵀ = B) :
    B = (∑ i : Fin n, Matrix.single i i (B i i)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (Matrix.single i j (B i j) + Matrix.single j i (B i j)) := by
  ext r c
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.single]
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · have h1 : ∑ i : Fin n, Matrix.of (fun a b => if i = a ∧ i = b then B i i else 0) r c = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp [show ¬(i = r ∧ i = c) by intro ⟨h1, h2⟩; exact hrc.ne (h1.symm.trans h2)]
    rw [h1, zero_add]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp [hrc.ne]
      · intro j _ hjc
        simp [hjc, hrc.ne]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hrc⟩)
    · intro i _ hir
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne1 : ¬(i = r ∧ j = c) := fun h => hir h.1
      have hne2 : ¬(j = r ∧ i = c) := fun ⟨hjr, hic⟩ => by subst hjr; subst hic; exact lt_asymm hrc hj
      simp [hne1, hne2]
    · simp
  · have h1 : ∑ i : Fin n, Matrix.of (fun a b => if i = a ∧ i = b then B i i else 0) r r = B r r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hir; simp [hir]
      · simp
    have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (Matrix.of (fun a b => if i = a ∧ j = b then B i j else 0) r r +
         Matrix.of (fun a b => if j = a ∧ i = b then B i j else 0) r r) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : i ≠ j := hj.ne
      have h1' : ¬(i = r ∧ j = r) := fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)
      have h2' : ¬(j = r ∧ i = r) := fun ⟨h1, h2⟩ => hne (h2.trans h1.symm)
      simp [h1', h2']
    rw [h1, h2, add_zero]
  · have h1 : ∑ i : Fin n, Matrix.of (fun a b => if i = a ∧ i = b then B i i else 0) r c = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp [show ¬(i = r ∧ i = c) by intro ⟨h1, h2⟩; exact hcr.ne' (h1.symm.trans h2)]
    rw [h1, zero_add]
    rw [Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single r]
      · have hsym : B c r = B r c := by
          have := congr_fun (congr_fun hB r) c
          simpa [Matrix.transpose_apply] using this
        simp [hcr.ne', hsym]
      · intro j _ hjr
        simp [hjr, hcr.ne]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hcr⟩)
    · intro i _ hic
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne1 : ¬(i = r ∧ j = c) := fun ⟨hir, hjc⟩ => by subst hir; subst hjc; exact lt_asymm hcr hj
      have hne2 : ¬(j = r ∧ i = c) := fun h => hic h.2
      simp [hne1, hne2]
    · simp

private lemma U_mem_G_of_symm {B : Mat n p} (hB : Bᵀ = B) : U B ∈ G n p := by
  have hsingle_diag : ∀ i : Fin n, ∀ t : K p, U (Matrix.single i i t) ∈ G n p := fun i t => by
    apply Submonoid.subset_closure
    refine ⟨i, i, t, Or.inr (Or.inl ?_)⟩
    simp [U]
  have hsingle_pair : ∀ i j : Fin n, i ≠ j → ∀ t : K p,
      U (Matrix.single i j t + Matrix.single j i t) ∈ G n p := fun i j hij t => by
    apply Submonoid.subset_closure
    refine ⟨i, j, t, Or.inr (Or.inl ?_)⟩
    simp [U, hij]
  have hU_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat n p),
      (∀ x ∈ s, U (f x) ∈ G n p) → U (∑ x ∈ s, f x) ∈ G n p := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp [U_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← U_add]
      exact Submonoid.mul_mem _ (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  rw [symm_decomp hB, ← U_add]
  refine Submonoid.mul_mem _ (hU_sum _ _ fun i _ => hsingle_diag i (B i i)) ?_
  refine hU_sum _ _ fun i _ => hU_sum _ _ fun j hj => ?_
  exact hsingle_pair i j (Finset.mem_filter.mp hj).2.ne (B i j)

private lemma L_mem_G_of_symm {C : Mat n p} (hC : Cᵀ = C) : L C ∈ G n p := by
  have hsingle_diag : ∀ i : Fin n, ∀ t : K p, L (Matrix.single i i t) ∈ G n p := fun i t => by
    apply Submonoid.subset_closure
    refine ⟨i, i, t, Or.inr (Or.inr ?_)⟩
    simp [L]
  have hsingle_pair : ∀ i j : Fin n, i ≠ j → ∀ t : K p,
      L (Matrix.single i j t + Matrix.single j i t) ∈ G n p := fun i j hij t => by
    apply Submonoid.subset_closure
    refine ⟨i, j, t, Or.inr (Or.inr ?_)⟩
    simp [L, hij]
  have hL_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat n p),
      (∀ x ∈ s, L (f x) ∈ G n p) → L (∑ x ∈ s, f x) ∈ G n p := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp [L_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← L_add]
      exact Submonoid.mul_mem _ (hf a (Finset.mem_insert_self a s))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  rw [symm_decomp hC, ← L_add]
  refine Submonoid.mul_mem _ (hL_sum _ _ fun i _ => hsingle_diag i (C i i)) ?_
  refine hL_sum _ _ fun i _ => hL_sum _ _ fun j hj => ?_
  exact hsingle_pair i j (Finset.mem_filter.mp hj).2.ne (C i j)

private def Wmat (i : Fin n) (t : K p) : SpMat n p :=
  Matrix.fromBlocks (1 - Matrix.single i i 1) (Matrix.single i i t)
    (-Matrix.single i i t⁻¹) (1 - Matrix.single i i 1)

private lemma Wmat_mem_G (i : Fin n) {t : K p} (ht : t ≠ 0) : Wmat i t ∈ G n p := by
  have hU : U (Matrix.single i i t) ∈ G n p :=
    U_mem_G_of_symm (by rw [single_transpose])
  have hL : L (-Matrix.single i i t⁻¹) ∈ G n p :=
    L_mem_G_of_symm (by rw [Matrix.transpose_neg, single_transpose])
  have heq : U (Matrix.single i i t) * L (-Matrix.single i i t⁻¹) * U (Matrix.single i i t) =
      Wmat i t := by
    simp only [U, L, Wmat, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add,
      Matrix.add_mul, single_mul_single, ↓reduceIte,
      mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_mul, mul_one, sub_eq_add_neg]
    congr 1
    · ext a b; simp [Matrix.single]
    · rw [add_comm]
  rw [← heq]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hL) hU

private lemma diag_single_mem_G (i : Fin n) {t : K p} (ht : t ≠ 0) :
    blockDiag (Matrix.diagonal (Function.update 1 i t)) ∈ G n p := by
  have h1 : Wmat i t * Wmat i (-1) =
      Matrix.fromBlocks (Matrix.diagonal (Function.update 1 i t)) 0 0
        (Matrix.diagonal (Function.update 1 i t⁻¹)) := by
    simp only [Wmat, Matrix.fromBlocks_multiply]
    have hdiag : ∀ c : K p, (1 : Mat n p) - Matrix.single i i 1 + Matrix.single i i c =
        Matrix.diagonal (Function.update 1 i c) := fun c => by
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single,
        Matrix.of_apply, Matrix.diagonal_apply, Function.update_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a = i
        · subst ha; simp
        · simp [ha, Ne.symm ha]
      · by_cases ha : i = a
        · subst ha; simp [hab]
        · simp [hab, ha]
    have h11 : (1 - Matrix.single i i 1) * (1 - Matrix.single i i 1) +
        Matrix.single i i t * -Matrix.single i i (-1)⁻¹ =
        Matrix.diagonal (Function.update 1 i t) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, single_mul_single, ↓reduceIte,
        one_mul, inv_neg, inv_one, mul_neg, mul_one, sub_sub, sub_self, add_zero]
      rw [show -(Matrix.single i i (-t)) = Matrix.single i i t by
        ext a b; simp only [Matrix.neg_apply, Matrix.single, Matrix.of_apply]; split_ifs <;> simp]
      exact hdiag t
    have h12 : (1 - Matrix.single i i 1) * Matrix.single i i (-1) +
        Matrix.single i i t * (1 - Matrix.single i i 1) = 0 := by
      simp [Matrix.sub_mul, Matrix.mul_sub]
    have h21 : -Matrix.single i i t⁻¹ * (1 - Matrix.single i i 1) +
        (1 - Matrix.single i i 1) * -Matrix.single i i (-1)⁻¹ = 0 := by
      simp [Matrix.sub_mul, Matrix.mul_sub]
    have h22 : -Matrix.single i i t⁻¹ * Matrix.single i i (-1) +
        (1 - Matrix.single i i 1) * (1 - Matrix.single i i 1) =
        Matrix.diagonal (Function.update 1 i t⁻¹) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, single_mul_single, ↓reduceIte,
        one_mul, mul_neg, mul_one, sub_sub, sub_self, add_zero]
      rw [add_comm, show -(Matrix.single i i (-t⁻¹)) = Matrix.single i i t⁻¹ by
        ext a b; simp only [Matrix.neg_apply, Matrix.single, Matrix.of_apply]; split_ifs <;> simp]
      exact hdiag t⁻¹
    rw [h11, h12, h21, h22]
  have hinv : ((Matrix.diagonal (Function.update (1 : Fin n → K p) i t))ᵀ)⁻¹ =
      Matrix.diagonal (Function.update (1 : Fin n → K p) i t⁻¹) := by
    rw [Matrix.diagonal_transpose]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      Function.update_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha : a = i <;> simp [ha, ht]
    · simp [hab]
  dsimp only [blockDiag]
  rw [hinv, ← h1]
  exact Submonoid.mul_mem _ (Wmat_mem_G i ht) (Wmat_mem_G i (by simp))

private lemma blockDiag_mul {A B : Mat n p} :
    blockDiag A * blockDiag B = blockDiag (A * B) := by
  dsimp only [blockDiag]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  rw [Matrix.transpose_mul, Matrix.mul_inv_rev]

private lemma blockDiag_mem_G {A : Mat n p} (hA : A.det ≠ 0) : blockDiag A ∈ G n p := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => M.det ≠ 0 → blockDiag M ∈ G n p) A hA ?_ ?_ ?_ hA
  · intro d hd _
    have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i hi => by
      rw [Matrix.det_diagonal] at hd
      exact hd (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hprod : ∀ s : Finset (Fin n),
        blockDiag (Matrix.diagonal (fun i => if i ∈ s then d i else 1)) ∈ G n p := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h1 : Matrix.diagonal (fun _ : Fin n => (1 : K p)) = 1 := Matrix.diagonal_one
        simp [blockDiag, h1, Matrix.fromBlocks_one]
      | insert a s ha ih =>
        have hmul_eq : Matrix.diagonal (Function.update (1 : Fin n → K p) a (d a)) *
            Matrix.diagonal (fun i => if i ∈ s then d i else 1) =
            Matrix.diagonal (fun i => if i ∈ insert a s then d i else 1) := by
          ext i j
          simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Function.update_apply]
          by_cases hij : i = j
          · subst hij
            by_cases hia : i = a
            · subst hia; simp [ha]
            · simp [hia]
          · simp [hij]
        rw [← hmul_eq, ← blockDiag_mul]
        exact Submonoid.mul_mem _ (diag_single_mem_G a (hd_ne a)) ih
    simpa using hprod Finset.univ
  · intro t _
    have hinv : ((Matrix.transvection t.i t.j t.c)ᵀ)⁻¹ = 1 - Matrix.single t.j t.i t.c := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one, single_transpose]
      simp [Matrix.add_mul, Matrix.mul_sub, t.hij]
    have hmem : blockDiag t.toMatrix ∈ G n p := by
      dsimp only [blockDiag, Matrix.TransvectionStruct.toMatrix]
      rw [hinv]
      apply Submonoid.subset_closure
      exact ⟨t.i, t.j, t.c, Or.inl ⟨t.hij, rfl⟩⟩
    exact hmem
  · intro A B hA hB ihA ihB _
    rw [← blockDiag_mul]
    exact Submonoid.mul_mem _ (ihA hA) (ihB hB)

private lemma root_mem_sp {M : SpMat n p} (hM : M ∈ OMA.S_mo_401996.rootElements n p) :
    M ∈ Matrix.symplecticGroup (Fin n) (K p) := by
  rcases hM with ⟨i, j, t, (⟨hij, rfl⟩ | rfl | rfl)⟩
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [Matrix.add_mul, Matrix.mul_sub, hij]
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    split_ifs <;> simp [Matrix.transpose_add, add_comm]
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    split_ifs <;> simp [Matrix.transpose_add, add_comm]

private lemma G_le_sp : G n p ≤ Matrix.symplecticGroup (Fin n) (K p) :=
  Submonoid.closure_le.mpr fun _ hM => root_mem_sp hM

private lemma inv_mem_G {M : SpMat n p} (hM : M ∈ G n p) : M⁻¹ ∈ G n p := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, t, (⟨hij, rfl⟩ | rfl | rfl)⟩
    · have hinv : (Matrix.fromBlocks (1 + Matrix.single i j t) 0 0 (1 - Matrix.single j i t))⁻¹ =
          Matrix.fromBlocks (1 + Matrix.single i j (-t)) 0 0 (1 - Matrix.single j i (-t)) := by
        refine Matrix.inv_eq_right_inv ?_
        have h1 : (1 + Matrix.single i j t) * (1 + Matrix.single i j (-t)) = 1 := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            single_mul_single, hij.symm, ↓reduceIte, add_zero]
          ext a b; by_cases h : i = a ∧ j = b <;> simp [Matrix.single, h]
        have h2 : (1 - Matrix.single j i t) * (1 - Matrix.single j i (-t)) = 1 := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            single_mul_single, hij, ↓reduceIte, sub_zero]
          ext a b; by_cases h : j = a ∧ i = b <;> simp [Matrix.single, h]
        simp [Matrix.fromBlocks_multiply, h1, h2, Matrix.fromBlocks_one]
      rw [hinv]
      exact Submonoid.subset_closure ⟨i, j, -t, Or.inl ⟨hij, rfl⟩⟩
    · have hinv : (U (if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t))⁻¹ =
          U (-(if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t)) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [U_add, add_neg_cancel, U_zero]
      rw [show Matrix.fromBlocks 1 (if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t) 0 1 =
          U _ from rfl, hinv]
      refine U_mem_G_of_symm ?_
      split_ifs <;> simp [Matrix.transpose_neg, Matrix.transpose_add, add_comm]
    · have hinv : (L (if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t))⁻¹ =
          L (-(if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t)) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [L_add, add_neg_cancel, L_zero]
      rw [show Matrix.fromBlocks 1 0 (if i = j then Matrix.single i i t else Matrix.single i j t + Matrix.single j i t) 1 =
          L _ from rfl, hinv]
      refine L_mem_G_of_symm ?_
      split_ifs <;> simp [Matrix.transpose_neg, Matrix.transpose_add, add_comm]
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [Matrix.mul_inv_rev]
    exact Submonoid.mul_mem _ ihy ihx

private lemma sp_blocks {M : SpMat n p} (hM : M ∈ Matrix.symplecticGroup (Fin n) (K p)) :
    M.toBlocks₁₁ᵀ * M.toBlocks₂₁ = M.toBlocks₂₁ᵀ * M.toBlocks₁₁ ∧
    M.toBlocks₁₂ᵀ * M.toBlocks₂₂ = M.toBlocks₂₂ᵀ * M.toBlocks₁₂ ∧
    M.toBlocks₁₁ᵀ * M.toBlocks₂₂ - M.toBlocks₂₁ᵀ * M.toBlocks₁₂ = 1 := by
  rw [← Matrix.fromBlocks_toBlocks M] at hM
  exact SymplecticGroup.fromBlocks_mem_iff.mp hM

private lemma sp_mem_G_of_det_A_ne_zero {M : SpMat n p}
    (hM : M ∈ Matrix.symplecticGroup (Fin n) (K p)) (hA : M.toBlocks₁₁.det ≠ 0) :
    M ∈ G n p := by
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  obtain ⟨hAC, _, _⟩ := sp_blocks hM
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAtu : IsUnit (Aᵀ).det := by rw [Matrix.det_transpose]; exact hAu
  have hCA_symm : (C * A⁻¹)ᵀ = C * A⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    have h1 : (Aᵀ)⁻¹ * Cᵀ * A = C := by
      calc (Aᵀ)⁻¹ * Cᵀ * A = (Aᵀ)⁻¹ * (Cᵀ * A) := by rw [Matrix.mul_assoc]
        _ = (Aᵀ)⁻¹ * (Aᵀ * C) := by rw [hAC]
        _ = ((Aᵀ)⁻¹ * Aᵀ) * C := by rw [← Matrix.mul_assoc]
        _ = C := by rw [Matrix.nonsing_inv_mul _ hAtu, Matrix.one_mul]
    calc (Aᵀ)⁻¹ * Cᵀ = ((Aᵀ)⁻¹ * Cᵀ) * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one]
      _ = ((Aᵀ)⁻¹ * Cᵀ * A) * A⁻¹ := by simp [Matrix.mul_assoc]
      _ = C * A⁻¹ := by rw [h1]
  let M₁ : SpMat n p := L (-(C * A⁻¹)) * M
  have hM₁_sp : M₁ ∈ Matrix.symplecticGroup (Fin n) (K p) :=
    Submonoid.mul_mem _ (G_le_sp (L_mem_G_of_symm (by rw [Matrix.transpose_neg, hCA_symm]))) hM
  have hM₁_eq : M₁ = Matrix.fromBlocks A B 0 (D - C * A⁻¹ * B) := by
    dsimp only [M₁, L]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [A, B, C, D, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAu,
      sub_eq_add_neg, add_comm]
  have hD₁ : D - C * A⁻¹ * B = (Aᵀ)⁻¹ := by
    obtain ⟨_, _, hAD₁⟩ := sp_blocks hM₁_sp
    rw [hM₁_eq] at hAD₁
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.transpose_zero, Matrix.zero_mul, sub_zero] at hAD₁
    exact (Matrix.inv_eq_right_inv hAD₁).symm
  let M₂ : SpMat n p := blockDiag A⁻¹ * M₁
  have hAinv_det : (A⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]
    exact hAu.ringInverse.ne_zero
  have hM₂_sp : M₂ ∈ Matrix.symplecticGroup (Fin n) (K p) :=
    Submonoid.mul_mem _ (G_le_sp (blockDiag_mem_G hAinv_det)) hM₁_sp
  have hM₂_eq : M₂ = U (A⁻¹ * B) := by
    dsimp only [M₂, blockDiag, U]
    rw [hM₁_eq, hD₁, Matrix.fromBlocks_multiply]
    have hinv_t : ((A⁻¹)ᵀ)⁻¹ = Aᵀ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ hAtu]
    rw [hinv_t]
    congr 1 <;> simp [Matrix.nonsing_inv_mul _ hAu, Matrix.mul_nonsing_inv _ hAtu]
  have hAB_symm : (A⁻¹ * B)ᵀ = A⁻¹ * B := by
    have hM₂_t : M₂ᵀ ∈ Matrix.symplecticGroup (Fin n) (K p) :=
      SymplecticGroup.transpose_mem hM₂_sp
    obtain ⟨h1, _, _⟩ := sp_blocks hM₂_t
    rw [hM₂_eq] at h1
    simpa [U, Matrix.fromBlocks_transpose] using h1
  have hM₂_G : M₂ ∈ G n p := by rw [hM₂_eq]; exact U_mem_G_of_symm hAB_symm
  have hg1_G : L (-(C * A⁻¹)) ∈ G n p := L_mem_G_of_symm (by rw [Matrix.transpose_neg, hCA_symm])
  have hg2_G : blockDiag A⁻¹ ∈ G n p := blockDiag_mem_G hAinv_det
  have hprod_G : (blockDiag A⁻¹ * L (-(C * A⁻¹)))⁻¹ * M₂ ∈ G n p :=
    Submonoid.mul_mem _ (inv_mem_G (Submonoid.mul_mem _ hg2_G hg1_G)) hM₂_G
  have hunit : IsUnit (blockDiag A⁻¹ * L (-(C * A⁻¹))).det :=
    SymplecticGroup.symplectic_det (G_le_sp (Submonoid.mul_mem _ hg2_G hg1_G))
  have hback : (blockDiag A⁻¹ * L (-(C * A⁻¹)))⁻¹ * M₂ = M := by
    calc (blockDiag A⁻¹ * L (-(C * A⁻¹)))⁻¹ * M₂
        = (blockDiag A⁻¹ * L (-(C * A⁻¹)))⁻¹ * ((blockDiag A⁻¹ * L (-(C * A⁻¹))) * M) := by
            simp [M₂, M₁, Matrix.mul_assoc]
      _ = ((blockDiag A⁻¹ * L (-(C * A⁻¹)))⁻¹ * (blockDiag A⁻¹ * L (-(C * A⁻¹)))) * M := by
            rw [← Matrix.mul_assoc]
      _ = M := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  rwa [hback] at hprod_G

private lemma exists_inv_mat_first_row (hn : 0 < n) (w : Fin n → K p) (hw : w ≠ 0) :
    ∃ P : Mat n p, P.det ≠ 0 ∧ P ⟨0, hn⟩ = w := by
  have hk_ex : ∃ k : Fin n, w k ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨k, hk⟩ := hk_ex
  let i0 : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 k
  let v : Fin n → K p := w ∘ σ
  have hv0 : v i0 ≠ 0 := by
    simp [v, σ, hk]
  let Q : Mat n p := Matrix.of fun r c => if r = i0 then v c else if r = c then 1 else 0
  have hQ_ut : Q.BlockTriangular id := by
    intro r c hcr
    have hr0 : r ≠ i0 := by
      intro h; subst h; exact Nat.not_lt_zero c.val hcr
    have hrc : r ≠ c := ne_of_gt hcr
    simp [Q, hr0, hrc]
  have hQ_det : Q.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hQ_ut, Finset.prod_ne_zero_iff]
    intro r _
    by_cases hr : r = i0
    · subst hr; simp [Q, hv0]
    · simp [Q, hr]
  let S : Mat n p := Matrix.of fun r c => if σ r = c then 1 else 0
  have hS_sq : S * S = 1 := by
    ext r c
    simp only [Matrix.mul_apply, S, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ r)]
    · simp [σ]
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  have hS_det : S.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hS_sq
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨Q * S, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero hQ_det hS_det
  · ext c
    change (Q * S) i0 c = w c
    simp only [Matrix.mul_apply, Q, S, Matrix.of_apply, ↓reduceIte]
    rw [Finset.sum_eq_single (σ c)]
    · simp [v, σ]
    · intro x _ hx
      have hne : σ x ≠ c := fun h => hx (by rw [← h, Equiv.swap_apply_self])
      simp [hne]
    · simp

private lemma sp_mem_G_by_ker :
    ∀ (r : ℕ) (M : SpMat n p),
      M ∈ Matrix.symplecticGroup (Fin n) (K p) →
      Module.finrank (K p) (LinearMap.ker (Matrix.toLin' M.toBlocks₁₁)) ≤ r →
      M ∈ G n p
  | 0, M, hM, hr => by
    have hker : LinearMap.ker (Matrix.toLin' M.toBlocks₁₁) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hr)
    have hA : M.toBlocks₁₁.det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hv_mem : v ∈ LinearMap.ker (Matrix.toLin' M.toBlocks₁₁) := hv0
      rw [hker, Submodule.mem_bot] at hv_mem
      exact hv_ne hv_mem
    exact sp_mem_G_of_det_A_ne_zero hM hA
  | r + 1, M, hM, hr => by
    by_cases hA : M.toBlocks₁₁.det ≠ 0
    · exact sp_mem_G_of_det_A_ne_zero hM hA
    · push Not at hA
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp [Matrix.det_isEmpty] at hA
      obtain ⟨u, hu_ne, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
      have hu_mem : u ∈ LinearMap.ker (Matrix.toLin' M.toBlocks₁₁) := hAu
      let w : Fin n → K p := M.toBlocks₂₁.mulVec u
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hMu : M.mulVec (Sum.elim u 0) = 0 := by
          conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
          rw [Matrix.fromBlocks_mulVec]
          ext x; cases x with
          | inl i => simp [hAu]
          | inr i => simp [w, hw0]
        have hdetM : IsUnit M.det := SymplecticGroup.symplectic_det hM
        have hzero : Sum.elim u (0 : Fin n → K p) = 0 := by
          have := congr_arg (M⁻¹).mulVec hMu
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec, Matrix.mulVec_zero] at this
          exact this
        apply hu_ne
        ext i; exact congr_fun hzero (Sum.inl i)
      obtain ⟨hAC, _, _⟩ := sp_blocks hM
      have hAtw : M.toBlocks₁₁ᵀ.mulVec w = 0 := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hAC, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_zero]
      obtain ⟨P, hP_det, hP_row⟩ := exists_inv_mat_first_row hn w hw_ne
      let i0 : Fin n := ⟨0, hn⟩
      let M₁ : SpMat n p := blockDiag P * M
      have hM₁_sp : M₁ ∈ Matrix.symplecticGroup (Fin n) (K p) :=
        Submonoid.mul_mem _ (G_le_sp (blockDiag_mem_G hP_det)) hM
      have hA₁ : M₁.toBlocks₁₁ = P * M.toBlocks₁₁ := by
        dsimp only [M₁, blockDiag]
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
        simp [Matrix.fromBlocks_multiply]
      have hC₁ : M₁.toBlocks₂₁ = (Pᵀ)⁻¹ * M.toBlocks₂₁ := by
        dsimp only [M₁, blockDiag]
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
        simp [Matrix.fromBlocks_multiply]
      have hA₁_row0 : ∀ v : Fin n → K p, M₁.toBlocks₁₁.mulVec v i0 = 0 := fun v => by
        rw [hA₁, ← Matrix.mulVec_mulVec]
        calc (P.mulVec (M.toBlocks₁₁.mulVec v)) i0
            = P i0 ⬝ᵥ M.toBlocks₁₁.mulVec v := rfl
          _ = w ⬝ᵥ M.toBlocks₁₁.mulVec v := by rw [hP_row]
          _ = M.toBlocks₁₁ᵀ.mulVec w ⬝ᵥ v := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = 0 := by rw [hAtw, zero_dotProduct]
      have hC₁u_0 : M₁.toBlocks₂₁.mulVec u i0 = 1 := by
        rw [hC₁, ← Matrix.mulVec_mulVec]
        have hPtu : IsUnit (Pᵀ).det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hP_det
        have hPt_single : Pᵀ.mulVec (Pi.single i0 1) = w := by
          have hP_row' : P i0 = w := hP_row
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
          rw [Finset.sum_eq_single i0]
          · simp [hP_row']
          · intro x _ hx; simp [hx]
          · simp
        have : (Pᵀ)⁻¹.mulVec w = Pi.single i0 1 := by
          rw [← hPt_single, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPtu, Matrix.one_mulVec]
        change (Pᵀ)⁻¹.mulVec w i0 = 1
        rw [this, Pi.single_eq_same]
      let M₂ : SpMat n p := Wmat i0 1 * M₁
      have hM₂_sp : M₂ ∈ Matrix.symplecticGroup (Fin n) (K p) :=
        Submonoid.mul_mem _ (G_le_sp (Wmat_mem_G i0 one_ne_zero)) hM₁_sp
      have hA₂ : M₂.toBlocks₁₁ = (1 - Matrix.single i0 i0 1) * M₁.toBlocks₁₁ +
          Matrix.single i0 i0 1 * M₁.toBlocks₂₁ := by
        dsimp only [M₂, Wmat]
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M₁]
        simp [Matrix.fromBlocks_multiply]
      have hA₂_apply : ∀ (v : Fin n → K p) (k : Fin n),
          M₂.toBlocks₁₁.mulVec v k =
            if k = i0 then M₁.toBlocks₂₁.mulVec v i0 else M₁.toBlocks₁₁.mulVec v k := fun v k => by
        rw [hA₂, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        have hs : ∀ (x : Fin n → K p), (Matrix.single i0 i0 (1 : K p)).mulVec x k =
            if k = i0 then x i0 else 0 := fun x => by
          simp only [Matrix.mulVec, dotProduct, Matrix.single, Matrix.of_apply]
          by_cases hk : k = i0
          · subst hk
            rw [Finset.sum_eq_single i0]
            · simp
            · intro j _ hji; simp [hji.symm]
            · simp
          · simp [hk, eq_comm]
        rw [hs, hs]
        by_cases hk : k = i0 <;> simp [hk]
      have hker_eq : LinearMap.ker (Matrix.toLin' M₁.toBlocks₁₁) =
          LinearMap.ker (Matrix.toLin' M.toBlocks₁₁) := by
        ext v
        simp only [LinearMap.mem_ker, Matrix.toLin'_apply, hA₁, ← Matrix.mulVec_mulVec]
        constructor
        · intro hv
          have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_det
          have := congr_arg (P⁻¹).mulVec hv
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPu, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        · intro hv; rw [hv, Matrix.mulVec_zero]
      have hker_lt : LinearMap.ker (Matrix.toLin' M₂.toBlocks₁₁) <
          LinearMap.ker (Matrix.toLin' M₁.toBlocks₁₁) := by
        rw [lt_iff_le_and_ne]
        constructor
        · intro v hv
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
          ext k
          by_cases hk : k = i0
          · subst hk; exact hA₁_row0 v
          · have h2 := congr_fun hv k
            rw [hA₂_apply v k, if_neg hk] at h2
            exact h2
        · intro heq
          have hu₁ : u ∈ LinearMap.ker (Matrix.toLin' M₁.toBlocks₁₁) := by
            rw [hker_eq]; exact hu_mem
          rw [← heq] at hu₁
          have h2 := congr_fun (show M₂.toBlocks₁₁.mulVec u = 0 from hu₁) i0
          rw [hA₂_apply u i0, if_pos rfl, hC₁u_0] at h2
          exact one_ne_zero h2
      have hfin_lt : Module.finrank (K p) (LinearMap.ker (Matrix.toLin' M₂.toBlocks₁₁)) <
          Module.finrank (K p) (LinearMap.ker (Matrix.toLin' M.toBlocks₁₁)) := by
        rw [← hker_eq]
        exact Submodule.finrank_lt_finrank_of_lt hker_lt
      have hM₂_G : M₂ ∈ G n p := sp_mem_G_by_ker r M₂ hM₂_sp (by omega)
      have hcomb_G : Wmat i0 1 * blockDiag P ∈ G n p :=
        Submonoid.mul_mem _ (Wmat_mem_G i0 one_ne_zero) (blockDiag_mem_G hP_det)
      have hunit : IsUnit (Wmat i0 1 * blockDiag P).det :=
        SymplecticGroup.symplectic_det (G_le_sp hcomb_G)
      have hback : (Wmat i0 1 * blockDiag P)⁻¹ * M₂ = M := by
        calc (Wmat i0 1 * blockDiag P)⁻¹ * M₂
            = (Wmat i0 1 * blockDiag P)⁻¹ * ((Wmat i0 1 * blockDiag P) * M) := by
                simp [M₂, M₁, Matrix.mul_assoc]
          _ = ((Wmat i0 1 * blockDiag P)⁻¹ * (Wmat i0 1 * blockDiag P)) * M := by
                rw [← Matrix.mul_assoc]
          _ = M := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      rw [← hback]
      exact Submonoid.mul_mem _ (inv_mem_G hcomb_G) hM₂_G

end Mo401996Proof

open Mo401996Proof in
theorem OMA.solution : type_of% @OMA.S_mo_401996.main := by
  intro n p hp
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ G_le_sp
  intro M hM
  exact sp_mem_G_by_ker (Module.finrank (ZMod p) (LinearMap.ker (Matrix.toLin' M.toBlocks₁₁))) M hM le_rfl
