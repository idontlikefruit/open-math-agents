import OMAStatements.S_mo_452110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let X : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) := fun i j => MvPolynomial.X (i, j)
  let D : (Σ k : Fin (m + 1), (Fin k ↪ Fin m) × (Fin k ↪ Fin n)) → MvPolynomial (Fin m × Fin n) K :=
    fun c => (X.submatrix c.2.1 c.2.2).det
  have hD : ∀ c, D c ≠ 0 := by
    rintro ⟨k, r, s⟩ h0
    let x0 : Fin m × Fin n → K := fun ij => if ∃ a, r a = ij.1 ∧ s a = ij.2 then 1 else 0
    have h1 := congrArg (MvPolynomial.eval x0) h0
    simp only [D] at h1
    rw [map_zero, RingHom.map_det] at h1
    have hm : (RingHom.mapMatrix (MvPolynomial.eval x0)) (X.submatrix r s) = 1 := by
      ext a b
      have hiff : (∃ a', r a' = r a ∧ s a' = s b) ↔ a = b :=
        ⟨fun ⟨a', h1, h2⟩ => (r.injective h1).symm.trans (s.injective h2),
          fun h => ⟨a, rfl, h ▸ rfl⟩⟩
      show MvPolynomial.eval x0 (MvPolynomial.X (r a, s b)) = (1 : Matrix (Fin k) (Fin k) K) a b
      rw [MvPolynomial.eval_X, Matrix.one_apply]
      show (if ∃ a', r a' = r a ∧ s a' = s b then (1 : K) else 0) = if a = b then 1 else 0
      by_cases hab : a = b
      · rw [if_pos (hiff.mpr hab), if_pos hab]
      · rw [if_neg (fun h => hab (hiff.mp h)), if_neg hab]
    rw [hm, Matrix.det_one] at h1
    exact one_ne_zero h1
  have hP : ∏ c, D c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hD c
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (∏ c, D c) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [hcon x, map_zero]
  refine ⟨fun i j => x (i, j), fun k r s => ?_⟩
  have hk : k ≤ m := by simpa using Fintype.card_le_of_embedding r
  rw [map_prod] at hx
  have h2 := (Finset.prod_ne_zero_iff.mp hx) ⟨⟨k, by omega⟩, r, s⟩ (Finset.mem_univ _)
  simp only [D] at h2
  rw [RingHom.map_det] at h2
  have hm : (RingHom.mapMatrix (MvPolynomial.eval x)) (X.submatrix r s) =
      (Matrix.of fun i j => x (i, j)).submatrix r s := by
    ext a b
    show MvPolynomial.eval x (MvPolynomial.X (r a, s b)) = x (r a, s b)
    rw [MvPolynomial.eval_X]
  convert h2 using 2
  exact hm.symm
