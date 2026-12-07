import OMAStatements.S_mo_59886
import Mathlib

namespace OMA.P59886
open OMA.S_mo_59886

/-- the punctured Hadamard code of length 15: pairwise independent uniform bits -/
def code (a : Fin 4 → Bool) (i : Fin 15) : Bool :=
  xor (xor (a 0 && (i.val+1).testBit 0) (a 1 && (i.val+1).testBit 1))
      (xor (a 2 && (i.val+1).testBit 2) (a 3 && (i.val+1).testBit 3))

theorem code_inj : Function.Injective code := by
  intro a b h
  have : ∀ a b : Fin 4 → Bool, code a = code b → a = b := by decide +kernel
  exact this a b h

theorem c1 : ∀ (i : Fin 15) (bi : Bool),
    (Finset.univ.filter (fun a => code a i = bi)).card = 8 := by decide +kernel

theorem c2 : ∀ (i j : Fin 15), i ≠ j → ∀ bi bj : Bool,
    (Finset.univ.filter (fun a => code a i = bi ∧ code a j = bj)).card = 4 := by decide +kernel

theorem c3 : ∀ a : Fin 4 → Bool, (Finset.univ.filter (fun i => code a i = true)).card =
    if a = (fun _ => false) then 0 else 8 := by decide +kernel

noncomputable def w (x : Fin 15 → Bool) : ℝ :=
  if x ∈ Finset.univ.image code then 1/16 else 0

theorem sum_w (P : (Fin 15 → Bool) → Prop) {dec : DecidablePred P} :
    ∑ x, (if P x then w x else 0) =
      ((Finset.univ.filter (fun a => P (code a))).card : ℝ) / 16 := by
  have h1 := Finset.sum_subset (Finset.subset_univ (Finset.univ.image code))
    (f := fun x => if P x then w x else 0) (by intro x _ hx; simp [w, hx])
  rw [← h1]
  rw [Finset.sum_congr rfl (g := fun x => if P x then (1/16 : ℝ) else 0)
    (by intro x hx; simp [w, hx])]
  rw [Finset.sum_image (fun a _ b _ h => code_inj h), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

noncomputable def F (y : EuclideanSpace ℝ (Fin 15)) : ℝ := (8 - ∑ i, y i) / Real.sqrt 15

theorem sum_pt (x : Fin 15 → Bool) :
    ∑ i, (pt x) i = ((Finset.univ.filter (fun i => x i = true)).card : ℝ) := by
  simp [pt, Finset.sum_boole]

theorem F_code (a : Fin 4 → Bool) :
    F (pt (code a)) = if a = (fun _ => false) then 8 / Real.sqrt 15 else 0 := by
  rw [F, sum_pt, c3 a]
  split_ifs <;> simp

theorem F_conv : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  have hs : ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [F, smul_eq_mul]
  rw [hs, show a * ((8 - ∑ i, x i) / Real.sqrt 15) + b * ((8 - ∑ i, y i) / Real.sqrt 15) =
    (8 * (a + b) - (a * ∑ i, x i + b * ∑ i, y i)) / Real.sqrt 15 by ring, hab, mul_one]

theorem F_lip : LipschitzWith 1 F := by
  refine LipschitzWith.of_dist_le_mul (fun y y' => ?_)
  have h15 : (0 : ℝ) < Real.sqrt 15 := by positivity
  rw [Real.dist_eq, EuclideanSpace.dist_eq, NNReal.coe_one, one_mul, F, F,
    show (8 - ∑ i, y i) / Real.sqrt 15 - (8 - ∑ i, y' i) / Real.sqrt 15 =
      (∑ i, (y' i - y i)) / Real.sqrt 15 by rw [Finset.sum_sub_distrib]; ring,
    abs_div, abs_of_pos h15, div_le_iff₀ h15]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => y' i - y i)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have e : ∑ i, dist (y i) (y' i) ^ 2 = ∑ i, (y' i - y i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.dist_eq, sq_abs]
    ring
  rw [e, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  apply Real.sqrt_le_sqrt
  push_cast at hcs
  linarith

end OMA.P59886

open OMA.P59886 OMA.S_mo_59886 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro h
  have h15 : (0 : ℝ) < Real.sqrt 15 := by positivity
  have h4 : Real.sqrt 15 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbig : 2 < 8 / Real.sqrt 15 := by rw [lt_div_iff₀ h15]; linarith
  have z0 : (Finset.univ.filter (fun a : Fin 4 → Bool => a = (fun _ => false))).card = 1 := by
    decide +kernel
  have z1 : (Finset.univ.filter (fun a : Fin 4 → Bool => ¬ a = (fun _ => false))).card = 15 := by
    decide +kernel
  have hw0 : ∀ x, 0 ≤ w x := by intro x; unfold w; split_ifs <;> norm_num
  have hw1 : ∑ x, w x = 1 := by
    have := sum_w (fun _ => True) (dec := fun _ => instDecidableTrue)
    simp only [if_true] at this
    rw [this]
    simp <;> norm_num
  have hind : ∀ (S : Finset (Fin 15)) (b : Fin 15 → Bool), S.card ≤ 2 →
      ∑ x, (if ∀ i ∈ S, x i = b i then w x else 0) =
        ∏ i ∈ S, ∑ x, (if x i = b i then w x else 0) := by
    intro S b hS
    rcases Nat.lt_or_ge S.card 2 with hlt | hge
    · rcases Nat.lt_or_ge S.card 1 with hlt' | hge'
      · have : S = ∅ := Finset.card_eq_zero.1 (show S.card = 0 by omega)
        subst this
        simpa using hw1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
        simp
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
      rw [Finset.prod_pair hij]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [sum_w, sum_w, sum_w]
      have e1 := c1 i (b i)
      have e2 := c1 j (b j)
      have e3 := c2 i j hij (b i) (b j)
      simp only [e1, e2, e3]
      norm_num
  have hM1 : (1 / 2 : ℝ) ≤ ∑ x, (if F (pt x) ≤ 0 then w x else 0) := by
    rw [sum_w]
    rw [Finset.filter_congr (q := fun a => ¬ a = (fun _ => false)) (by
      intro a _
      rw [F_code]
      split_ifs with ha
      · simp only [ha, not_true_eq_false, iff_false, not_le]; positivity
      · simp [ha])]
    rw [z1]; norm_num
  have hM2 : (1 / 2 : ℝ) ≤ ∑ x, (if 0 ≤ F (pt x) then w x else 0) := by
    rw [sum_w]
    rw [Finset.filter_congr (q := fun _ => True) (by
      intro a _
      rw [F_code]
      split_ifs <;> simp [h15.le, div_nonneg])]
    simp <;> norm_num
  have hc := h 15 2 le_rfl w hw0 hw1 hind F F_conv F_lip 0 hM1 hM2 2 (by norm_num)
  rw [sum_w] at hc
  rw [Finset.filter_congr (q := fun a => a = (fun _ => false)) (by
    intro a _
    rw [F_code]
    split_ifs with ha
    · simp only [ha, sub_zero, iff_true]; rw [abs_of_pos (by positivity)]; exact hbig
    · simp [ha])] at hc
  rw [z0] at hc
  have he1 := Real.exp_one_gt_d9
  have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos 4
  have hexp : Real.exp (-(2 : ℝ) ^ 2) = (Real.exp 4)⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [hexp] at hc
  have h54 : 32 < Real.exp 4 := by
    rw [he4]
    have h3 : (2.7 : ℝ) < Real.exp 1 := by linarith
    have := pow_lt_pow_left₀ h3 (by norm_num) (show (4 : ℕ) ≠ 0 by norm_num)
    norm_num at this
    linarith
  have : 2 * (Real.exp 4)⁻¹ < 1 / 16 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]; linarith
  norm_num at hc
  linarith
