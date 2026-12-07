import OMAStatements.S_mo_240116
import Mathlib

/-!
The Hoffman-Singleton graph (Robertson's pentagon-pentagram construction, 50 vertices) is
triangle-free and strongly regular with parameters (50, 7, 0, 1), so with `A` its adjacency
matrix, `M = 3 I + A` satisfies `M = P^T P / 5 + J / 5` for `P = M - J / 5` (using `P^2 = 5 P`).
Hence `X = M / 150` is feasible for the theta program of the complement, with entry sum `10/3`.
The feasible values are bounded by `50`, since `2 X i j <= X i i + X j j` for PSD `X`.
-/

namespace OMA.Sol_mo_240116

/-- Robertson's construction of the Hoffman-Singleton graph on `25 t + 5 h + j`. -/
def hsAdjB (a b : ℕ) : Bool :=
  if a = b then false else
  let ta := a / 25
  let ha := a / 5 % 5
  let ja := a % 5
  let tb := b / 25
  let hb := b / 5 % 5
  let jb := b % 5
  if ta = tb then
    (ha == hb) &&
      (if ta = 0 then ((ja + 1) % 5 == jb || (jb + 1) % 5 == ja)
       else ((ja + 2) % 5 == jb || (jb + 2) % 5 == ja))
  else if ta = 0 then jb == (ha * hb + ja) % 5
  else ja == (hb * ha + jb) % 5

theorem hs_symm : ∀ a b : Fin 50, hsAdjB a.val b.val = true → hsAdjB b.val a.val = true := by
  decide

theorem hs_irrefl (a : ℕ) : hsAdjB a a = false := by
  simp [hsAdjB]

def HS : SimpleGraph (Fin 50) where
  Adj a b := hsAdjB a.val b.val = true
  symm := ⟨fun a b h => hs_symm a b h⟩
  loopless := ⟨fun a h => by rw [hs_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel HS.Adj := fun a b => inferInstanceAs (Decidable (hsAdjB a.val b.val = true))

set_option maxRecDepth 100000 in
theorem hs_regular : HS.IsRegularOfDegree 7 := by
  intro v
  revert v
  decide

set_option maxRecDepth 100000 in
theorem hs_cn : ∀ v w : Fin 50, Fintype.card (HS.commonNeighbors v w) =
    if v = w then 7 else if HS.Adj v w then 0 else 1 := by
  decide

theorem hs_srg : HS.IsSRGWith 50 7 0 1 where
  card := by simp
  regular := hs_regular
  of_adj v w h := by
    have := hs_cn v w
    rwa [if_neg (HS.ne_of_adj h), if_pos h] at this
  of_not_adj v w hne h := by
    have := hs_cn v w
    rwa [if_neg hne, if_neg h] at this

open Matrix

noncomputable abbrev A : Matrix (Fin 50) (Fin 50) ℝ := HS.adjMatrix ℝ
noncomputable abbrev J : Matrix (Fin 50) (Fin 50) ℝ := Matrix.of fun _ _ => 1

theorem A_sq : A * A = (6 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) - A + J := by
  have h := hs_srg.matrix_eq (α := ℝ)
  rw [sq] at h
  rw [h]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [Matrix.one_apply]
    norm_num
  · by_cases ha : HS.Adj i j
    · simp [hij, ha, Matrix.one_apply]
    · simp [hij, ha, Matrix.one_apply]

theorem A_J : A * J = (7 : ℝ) • J := by
  ext i j
  rw [SimpleGraph.adjMatrix_mul_apply]
  simp [hs_regular.degree_eq i]

theorem J_A : J * A = (7 : ℝ) • J := by
  ext i j
  rw [SimpleGraph.mul_adjMatrix_apply]
  simp [hs_regular.degree_eq j]

theorem J_J : J * J = (50 : ℝ) • J := by
  ext i j
  simp [Matrix.mul_apply]

noncomputable abbrev P : Matrix (Fin 50) (Fin 50) ℝ := (3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A - (1/5 : ℝ) • J

theorem P_sq : P * P = (5 : ℝ) • P := by
  simp only [P, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    A_sq, A_J, J_A, J_J, smul_smul, smul_add, smul_sub]
  module

theorem P_symm : Pᴴ = P := by
  rw [conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [P, transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    by_cases ha : HS.Adj i j
    · rw [if_pos ha, if_pos (HS.adj_symm ha)]
    · rw [if_neg ha, if_neg (fun h => ha (HS.adj_symm h))]

theorem P_psd : P.PosSemidef := by
  have h : P = (1/5 : ℝ) • (Pᴴ * P) := by
    rw [P_symm, P_sq, smul_smul]; norm_num
  rw [h]
  exact (posSemidef_conjTranspose_mul_self P).smul (by norm_num)

theorem J_psd : J.PosSemidef := by
  have h : J = (Matrix.of fun (_ : Fin 50) (_ : Unit) => (1 : ℝ)) *
      (Matrix.of fun (_ : Fin 50) (_ : Unit) => (1 : ℝ))ᴴ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h]
  exact posSemidef_self_mul_conjTranspose _

noncomputable abbrev X : Matrix (Fin 50) (Fin 50) ℝ :=
  (1/150 : ℝ) • ((3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A)

theorem X_psd : X.PosSemidef := by
  have h : (3 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) + A = P + (1/5 : ℝ) • J := by
    simp only [P]; abel
  rw [X, h]
  exact (P_psd.add (J_psd.smul (by norm_num))).smul (by norm_num)

theorem X_trace : X.trace = 1 := by
  simp [Matrix.trace, Matrix.one_apply]
  norm_num

theorem X_zero : ∀ i j, HSᶜ.Adj i j → X i j = 0 := by
  intro i j h
  rw [SimpleGraph.compl_adj] at h
  simp [h.1, h.2]

theorem row_A : ∀ i, ∑ j, A i j = 7 := by
  intro i
  have := congrFun (congrFun A_J i) i
  simpa [Matrix.mul_apply] using this

theorem X_sum : ∑ i, ∑ j, X i j = 10/3 := by
  have hr : ∀ i, ∑ j, X i j = 1/15 := by
    intro i
    simp only [X, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, row_A, Matrix.one_apply]
    simp
    norm_num
  rw [Finset.sum_congr rfl (fun i _ => hr i)]
  simp
  norm_num

theorem psd_sum_le {Y : Matrix (Fin 50) (Fin 50) ℝ} (hY : Y.PosSemidef) :
    ∑ i, ∑ j, Y i j ≤ 50 * Y.trace := by
  have key : ∀ i j, 2 * Y i j ≤ Y i i + Y j j := by
    intro i j
    have h := hY.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
    have hs : Y j i = Y i j := by
      have := hY.1.apply i j
      simpa using this
    simp [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hs] at h
    linarith
  calc ∑ i, ∑ j, Y i j ≤ ∑ i, ∑ j, (Y i i + Y j j) / 2 := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
        linarith [key i j]
    _ = 50 * Y.trace := by
        have h1 : ∀ i, ∑ j, (Y i i + Y j j) / 2 = 25 * Y i i + (∑ j, Y j j) / 2 := by
          intro i
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.trace,
          Matrix.diag]
        ring

theorem hs_cliqueFree : HS.CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  have h0 := hs_srg.of_adj a b hab
  rw [Fintype.card_eq_zero_iff] at h0
  exact h0.false ⟨c, by rw [SimpleGraph.mem_commonNeighbors]; exact ⟨hac, hbc⟩⟩

end OMA.Sol_mo_240116

open OMA.Sol_mo_240116 in
theorem OMA.solution : type_of% @OMA.S_mo_240116.main := by
  refine ⟨Fin 50, inferInstance, HS, by simp, hs_cliqueFree, ?_⟩
  have hbdd : BddAbove (OMA.S_mo_240116.feasibleValues HSᶜ) := by
    refine ⟨50, ?_⟩
    rintro r ⟨Y, hY, htr, -, rfl⟩
    have := psd_sum_le hY
    rw [htr] at this
    linarith
  have hmem : (10/3 : ℝ) ∈ OMA.S_mo_240116.feasibleValues HSᶜ :=
    ⟨X, X_psd, X_trace, X_zero, X_sum.symm⟩
  exact lt_csSup_of_lt hbdd hmem (by norm_num)
