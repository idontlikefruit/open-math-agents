import OMAStatements.S_mo_304776
import Mathlib

namespace OMA.P304776

open OMA.S_mo_304776

def ind {V : Type} (adj : V → V → Prop) [DecidableRel adj] [DecidableEq V] (n : ℕ) (i j : V)
    (w : Fin (n + 1) → V) : ℕ :=
  if w 0 = i ∧ w (Fin.last n) = j ∧ ∀ t : Fin n, adj (w t.castSucc) (w t.succ) then 1 else 0

theorem key {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] :
    ∀ (n : ℕ) (i j : V), (adjMat adj ^ n) i j = ∑ w : Fin (n + 1) → V, ind adj n i j w := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero]
    rw [← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
    have : ∀ x : V, ind adj 0 i j ((Equiv.funUnique (Fin 1) V).symm x) =
        if x = i ∧ x = j then 1 else 0 := by
      intro x
      simp [ind, Fin.last]
    simp_rw [this]
    by_cases h : i = j
    · subst h
      simp
    · rw [Matrix.one_apply_ne h]
      symm
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with h2
      · exact absurd (h2.1.symm.trans h2.2) h
      · rfl
  | succ n ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    have e1 : ∀ k, adjMat adj i k * (adjMat adj ^ n) k j =
        ∑ w : Fin (n + 1) → V, adjMat adj i k * ind adj n k j w := by
      intro k
      rw [ih k j, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun k _ => e1 k)]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => V)).sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (w 0), Finset.sum_eq_single i]
    · have hw : (∀ t : Fin (n + 1), adj ((Fin.cons i w : Fin (n + 2) → V) t.castSucc)
          ((Fin.cons i w : Fin (n + 2) → V) t.succ)) ↔
          adj i (w 0) ∧ ∀ t : Fin n, adj (w t.castSucc) (w t.succ) := by
        rw [Fin.forall_fin_succ]
        apply and_congr
        · rfl
        · apply forall_congr'
          intro t
          have : (t.succ).castSucc = (t.castSucc).succ := rfl
          rw [this, Fin.cons_succ, Fin.cons_succ]
      simp only [ind, adjMat, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_last, hw]
      by_cases h1 : adj i (w 0) <;> by_cases h2 : w (Fin.last n) = j <;> simp [h1, h2]
    · intro b _ hb
      simp [ind, hb]
    · simp
    · intro b _ hb
      simp [ind, Ne.symm hb]
    · simp

end OMA.P304776

theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  rw [Matrix.trace]
  simp only [Matrix.diag, OMA.P304776.key]
  rw [Finset.sum_comm, OMA.S_mo_304776.closedWalks, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (w 0)]
  · simp [OMA.P304776.ind, eq_comm]
  · intro b _ hb
    simp [OMA.P304776.ind, Ne.symm hb]
  · simp

