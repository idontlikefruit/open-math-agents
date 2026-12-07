import OMAStatements.S_mo_478609
import Mathlib

namespace OMA.P478609
open OMA.S_mo_478609

theorem lower (k N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t) (hk : ∀ m : ℕ, (m : ℝ) ≤ k * t → (m : ℝ) * (2 * t - 1) < t)
    {i l : ℕ} {w : ℝ} (h : Walk k N (t / N) i l w) :
    2 * (t / N) * |(i : ℝ) - l| ≤ w := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < t / N := div_pos ht hNr
  induction h with
  | nil i hi => simp
  | @step i j l w hi hj hij close rest ih =>
    set M : ℕ := ((i : ℤ) - j).natAbs with hM
    have hMeq : |(i : ℝ) - j| = (M : ℝ) := by
      rw [hM, Nat.cast_natAbs]; push_cast; rfl
    have hg : gridDist N i j / (t / N) = (M : ℝ) / t := by
      simp only [gridDist, hMeq]; field_simp
    have hclose : (M : ℝ) ≤ k * t := by
      have := close; simp only [gridDist, hMeq] at this
      rw [div_le_iff₀ hNr] at this
      have e : (k : ℝ) * (t / N) * N = k * t := by field_simp
      linarith
    have hm := hk M hclose
    have hceil : (2 * M : ℝ) ≤ (⌈(M : ℝ) / t⌉₊ : ℝ) := by
      have h1 : (M : ℝ) / t ≤ ⌈(M : ℝ) / t⌉₊ := Nat.le_ceil _
      have h2 : 2 * (M : ℝ) - 1 < (M : ℝ) / t := by
        rw [lt_div_iff₀ ht]; nlinarith
      have h3 : (2 * M : ℕ) < ⌈(M : ℝ) / t⌉₊ + 1 := by
        have : ((2 * M : ℕ) : ℝ) < ((⌈(M : ℝ) / t⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h4 : 2 * M ≤ ⌈(M : ℝ) / t⌉₊ := by omega
      exact_mod_cast h4
    rw [hg]
    have tri : |(i : ℝ) - l| ≤ |(i : ℝ) - j| + |(j : ℝ) - l| := abs_sub_le _ _ _
    rw [hMeq] at tri
    have e1 : 2 * (t / N) * (M : ℝ) ≤ (⌈(M : ℝ) / t⌉₊ : ℝ) * (t / N) := by nlinarith
    nlinarith

theorem upper (k N : ℕ) (hN : 0 < N) (t : ℝ) (ht1 : 1 / 2 < t) (ht2 : t < 1) (hkt : 1 ≤ (k : ℝ) * t) :
    ∀ s : ℕ, s ≤ N → Walk k N (t / N) (N - s) N (2 * (t / N) * s) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  intro s
  induction s with
  | zero => intro _; simpa using Walk.nil N le_rfl
  | succ s ih =>
    intro hs
    have hw := ih (by omega)
    have hij : N - (s + 1) ≠ N - s := by omega
    have hgd : gridDist N (N - (s + 1)) (N - s) = 1 / N := by
      simp only [gridDist]
      rw [show ((N - (s + 1) : ℕ) : ℝ) - ((N - s : ℕ) : ℝ) = -1 by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]
      simp
    have hclose : gridDist N (N - (s + 1)) (N - s) ≤ k * (t / N) := by
      rw [hgd, div_le_iff₀ hNr]; field_simp; linarith
    have := Walk.step (by omega) (by omega) hij hclose hw
    have hc : ⌈gridDist N (N - (s + 1)) (N - s) / (t / N)⌉₊ = 2 := by
      rw [hgd, show 1 / (N : ℝ) / (t / N) = 1 / t by field_simp, Nat.ceil_eq_iff (by norm_num)]
      constructor
      · rw [lt_div_iff₀ (by linarith)]; norm_num; linarith
      · rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    rw [hc] at this
    convert this using 1
    push_cast; ring

end OMA.P478609

theorem OMA.solution : type_of% @OMA.S_mo_478609.main := by
  intro k hk
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := 2 * k / (4 * k - 1) with htdef
  have hden : (0:ℝ) < 4 * k - 1 := by linarith
  have ht1 : 1 / 2 < t := by rw [htdef, lt_div_iff₀ hden]; linarith
  have ht2 : t < 1 := by rw [htdef, div_lt_iff₀ hden]; linarith
  have ht0 : 0 < t := by linarith
  refine ⟨2 * t, by linarith, fun N hN => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  refine ⟨t / N, div_pos ht0 hNr, by rw [div_le_div_iff_of_pos_right hNr]; linarith, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ hij
    simp only [OMA.S_mo_478609.gridDist]
    rw [div_lt_div_iff_of_pos_right hNr]
    have : (1:ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  · intro x hx
    refine ⟨⌊x * N + 1 / 2⌋₊, ?_, ?_⟩
    · have hxN : x * N ≤ N := by nlinarith [mul_le_mul_of_nonneg_right hx.2 hNr.le]
      have : x * N + 1 / 2 < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h := (Nat.floor_lt (by nlinarith [mul_nonneg hx.1 hNr.le])).mpr this
      omega
    · have h0 : 0 ≤ x * N + 1 / 2 := by nlinarith [mul_nonneg hx.1 hNr.le]
      have f1 := Nat.floor_le h0
      have f2 := Nat.lt_floor_add_one (x * N + 1 / 2)
      have key : |x * N - (⌊x * N + 1 / 2⌋₊ : ℝ)| < t := by rw [abs_lt]; constructor <;> linarith
      have e : x - (⌊x * N + 1 / 2⌋₊ : ℝ) / N = (x * N - (⌊x * N + 1 / 2⌋₊ : ℝ)) / N := by
        field_simp
      rw [Real.dist_eq, e, abs_div, abs_of_pos hNr, div_lt_div_iff_of_pos_right hNr]; exact key
  · have := OMA.P478609.upper k N hN t ht1 ht2 (by nlinarith) N le_rfl
    rw [Nat.sub_self] at this
    convert this using 1
    field_simp
  · intro w hw
    have := OMA.P478609.lower k N hN t ht0 (fun m hm => by
      have hmk : (m : ℝ) < 2 * k := by nlinarith
      rw [htdef] at hm ⊢
      rw [show (2 * (2 * (k:ℝ) / (4 * k - 1)) - 1) = 1 / (4 * k - 1) by
        rw [eq_div_iff hden.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ hden.ne']; ring]
      rw [mul_one_div, div_lt_div_iff_of_pos_right hden]; exact hmk) hw
    simp at this
    convert this using 1
    field_simp
