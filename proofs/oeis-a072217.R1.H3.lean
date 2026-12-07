import OMAReductions.R_oeis_a072217_R1

namespace OMA.F1A072217
open OMA.S_oeis_a072217

/-- Decimal digits with explicit fuel (kernel-evaluable). -/
def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dg f (n / 10)

theorem dg_eq : ∀ f n, n < 10 ^ f → dg f n = Nat.digits 10 n
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    simp [dg]
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [dg]
    · have h' : n / 10 < 10 ^ f := by
        rw [pow_succ] at h
        omega
      rw [dg, if_neg hn, dg_eq f (n / 10) h',
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn)]

def st (m : ℕ) : ℕ := m + Nat.ofDigits 10 (dg 32 m).reverse

theorem step_eq (m : ℕ) (h : m < 10 ^ 32) : step m = st m := by
  unfold step st
  rw [dg_eq 32 m h]

theorem isPal_iff (m : ℕ) (h : m < 10 ^ 32) : IsPal m ↔ (dg 32 m).reverse = dg 32 m := by
  unfold IsPal
  rw [dg_eq 32 m h]

theorem iter_eq (N k : ℕ) (hb : ∀ j ≤ k, st^[j] N < 10 ^ 32) :
    ∀ j ≤ k, step^[j] N = st^[j] N := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      step_eq _ (hb j (by omega))]

theorem takes (N k : ℕ) (hk : 1 ≤ k) (hb : ∀ j ≤ k, st^[j] N < 10 ^ 32)
    (hpal : (dg 32 (st^[k] N)).reverse = dg 32 (st^[k] N))
    (hnot : ∀ j < k, 1 ≤ j → (dg 32 (st^[j] N)).reverse ≠ dg 32 (st^[j] N)) :
    TakesSteps N k := by
  have e := iter_eq N k hb
  refine ⟨hk, ?_, fun j hj1 hjk => ?_⟩
  · rw [e k le_rfl, isPal_iff _ (hb k le_rfl)]
    exact hpal
  · rw [e j hjk.le, isPal_iff _ (hb j hjk.le)]
    exact hnot j hjk hj1

theorem H3_holds : OMA.R_oeis_a072217_R1.H3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact takes _ _ (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.F1A072217

theorem OMA.solution : OMA.R_oeis_a072217_R1.H3 := OMA.F1A072217.H3_holds
