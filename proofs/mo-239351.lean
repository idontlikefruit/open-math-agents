import OMAStatements.S_mo_239351
import Mathlib

namespace OMA.Aux_mo239351

theorem le_aux (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    q^((n+1)^2) ≤ q * q^n := by
  have : q^((n+1)^2) ≤ q^(n+1) :=
    pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  calc q^((n+1)^2) ≤ q^(n+1) := this
    _ = q * q^n := by ring

end OMA.Aux_mo239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have hs : Summable (fun n : ℕ => q * q^n) :=
    (summable_geometric_of_lt_one h0 h1).mul_left q
  have hsum : Summable (fun n : ℕ => q^((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _)
      (OMA.Aux_mo239351.le_aux q h0 h1) hs
  refine ⟨hsum, ?_⟩
  calc (∑' n : ℕ, q^((n+1)^2)) ≤ ∑' n : ℕ, q * q^n :=
        hsum.tsum_le_tsum (OMA.Aux_mo239351.le_aux q h0 h1) hs
    _ = q/(1-q) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]; ring
