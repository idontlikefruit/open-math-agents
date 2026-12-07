import OMAReductions.R_oeis_a000959_R5
import Mathlib.Tactic

open OMA.S_oeis_a000959

def R : ℕ → List ℤ
  | 0 => (List.range 202).map (b 2)
  | t + 1 => (R t).zipWith (fun a c => |c - a|) (R t).tail

lemma L (t : ℕ) : (R t).length = 202 - t := by
  induction t <;> simp [R, *]; omega

lemma G (t i : ℕ) (h : i + t ≤ 200) : gilbreath (b 2) t i = (R t).getD i 0 := by
  induction t generalizing i with
  | zero => simp [R, gilbreath, show i < 202 by omega]
  | succ t ih =>
    have := L t
    rw [gilbreath, ih _ (by omega), ih _ (by omega)]
    simp [R, List.getElem?_zipWith, List.getElem?_eq_getElem (show i + 1 < (R t).length by omega), List.getElem?_eq_getElem (show i < (R t).length by omega)]

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a000959_R5.H2 := by
  intro t h1 h2
  rw [G t 1 (by omega)]
  revert t
  decide
