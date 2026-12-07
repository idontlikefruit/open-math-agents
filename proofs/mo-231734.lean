import OMAStatements.S_mo_231734
import Mathlib

open OMA.S_mo_231734

namespace MO231734

variable {G : Type*} [Group G] {x y : G}

lemma yyxx (hs : x * y * y * x = 1) : y * y * x * x = 1 := by
  calc y * y * x * x = x⁻¹ * (x * y * y * x) * x := by group
    _ = 1 := by rw [hs]; group

lemma yxxy (hs : x * y * y * x = 1) : y * x * x * y = 1 := by
  have h1 : x * x * y * y = 1 := by
    calc x * x * y * y = x * x * (y * y * x * x) * (x * x)⁻¹ := by group
      _ = 1 := by rw [yyxx hs]; group
  calc y * x * x * y = y * (x * x * y * y) * y⁻¹ := by group
    _ = 1 := by rw [h1]; group

/-- `c x c = x` for `c = y x`. -/
lemma cxc (hs : x * y * y * x = 1) : (y * x) * x * (y * x) = x := by
  calc (y * x) * x * (y * x) = (y * x * x * y) * x := by group
    _ = x := by rw [yxxy hs, one_mul]

lemma c3 (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) : (y * x) ^ 3 = x * x := by
  calc (y * x) ^ 3 = y * x * (y * x * y) * x := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = y * x * (x * y * x) * x := by rw [hb]
    _ = (y * x * x * y) * (x * x) := by simp only [mul_assoc]
    _ = x * x := by rw [yxxy hs, one_mul]

lemma ckxck (hs : x * y * y * x = 1) (k : ℕ) : (y * x) ^ k * x * (y * x) ^ k = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : (y * x) ^ (k + 1) = (y * x) * (y * x) ^ k := pow_succ' _ k
    have e2 : (y * x) ^ (k + 1) = (y * x) ^ k * (y * x) := pow_succ _ k
    calc (y * x) ^ (k + 1) * x * (y * x) ^ (k + 1)
        = ((y * x) * (y * x) ^ k) * x * ((y * x) ^ k * (y * x)) := by rw [← e1, ← e2]
      _ = (y * x) * ((y * x) ^ k * x * (y * x) ^ k) * (y * x) := by simp only [mul_assoc]
      _ = x := by rw [ih, cxc hs]

lemma x4 (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) : x ^ 4 = 1 := by
  have h := ckxck hs 3
  rw [c3 hb hs] at h
  have : x ^ 4 * x = 1 * x := by
    rw [one_mul]
    calc x ^ 4 * x = x * x * x * (x * x) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = x := h
  exact mul_right_cancel this

lemma c6 (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) : (y * x) ^ 6 = 1 := by
  rw [show 6 = 3 * 2 by rfl, pow_mul, c3 hb hs, ← x4 hb hs]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma pm (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) (n : ℕ) :
    (y * x) ^ n = (y * x) ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, c6 hb hs, one_pow, one_mul]

/-- The candidate list of all elements. -/
def f (x c : G) (q : Fin 2 × Fin 6) : G := x ^ (q.1 : ℕ) * c ^ (q.2 : ℕ)

lemma ck_x (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) (k : ℕ) (hk : k < 6) :
    (y * x) ^ k * x = x * (y * x) ^ ((6 - k) % 6) := by
  have h := ckxck hs k
  have e : (y * x) ^ k * (y * x) ^ (6 - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk.le, c6 hb hs]
  rw [← pm hb hs]
  calc (y * x) ^ k * x = (y * x) ^ k * x * ((y * x) ^ k * (y * x) ^ (6 - k)) := by
        rw [e, mul_one]
    _ = ((y * x) ^ k * x * (y * x) ^ k) * (y * x) ^ (6 - k) := by group
    _ = x * (y * x) ^ (6 - k) := by rw [h]

lemma clos_c (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) (q : Fin 2 × Fin 6) :
    ∃ q', f x (y * x) q * (y * x) = f x (y * x) q' := by
  refine ⟨(q.1, q.2 + 1), ?_⟩
  simp only [f, mul_assoc, ← pow_succ]
  rw [pm hb hs ((q.2 : ℕ) + 1), Fin.val_add]
  rfl

lemma clos_x (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1) (q : Fin 2 × Fin 6) :
    ∃ q', f x (y * x) q * x = f x (y * x) q' := by
  obtain ⟨e, k⟩ := q
  fin_cases e
  · refine ⟨(1, ⟨(6 - k) % 6, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    simp only [f, pow_zero, one_mul, Fin.val_one, pow_one]
    exact ck_x hb hs k k.2
  · refine ⟨(0, ⟨(3 + (6 - k) % 6) % 6, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    simp only [f, Fin.val_zero, pow_zero, one_mul, Fin.mk_one, Fin.isValue, Fin.val_one, pow_one]
    rw [mul_assoc, ck_x hb hs k k.2, ← mul_assoc, ← c3 hb hs, ← pow_add, ← pm hb hs]

lemma surj (hb : x * y * x = y * x * y) (hs : x * y * y * x = 1)
    (hgen : ∀ g : G, g ∈ Subgroup.closure ({x, y} : Set G)) :
    Function.Surjective (f x (y * x)) := by
  let P : G → Prop := fun g => ∀ q, ∃ q', f x (y * x) q * g = f x (y * x) q'
  have Pmul : ∀ g h, P g → P h → P (g * h) := by
    intro g h hg hh q
    obtain ⟨q1, h1⟩ := hg q
    obtain ⟨q2, h2⟩ := hh q1
    exact ⟨q2, by rw [← mul_assoc, h1, h2]⟩
  have Px : P x := clos_x hb hs
  have Pc : P (y * x) := clos_c hb hs
  have hxi : x⁻¹ = x * x * x := by
    rw [inv_eq_iff_mul_eq_one, ← x4 hb hs]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have Pxi : P x⁻¹ := by rw [hxi]; exact Pmul _ _ (Pmul _ _ Px Px) Px
  have Py : P y := by
    have : y = (y * x) * x⁻¹ := by group
    rw [this]; exact Pmul _ _ Pc Pxi
  have Pyi : P y⁻¹ := by
    have : y⁻¹ = x * ((y * x) * (y * x) * (y * x) * (y * x) * (y * x)) := by
      have h6 := c6 hb hs
      rw [inv_eq_iff_mul_eq_one, ← h6]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this]
    exact Pmul _ _ Px (Pmul _ _ (Pmul _ _ (Pmul _ _ (Pmul _ _ Pc Pc) Pc) Pc) Pc)
  have P1 : P 1 := fun q => ⟨q, mul_one _⟩
  have hall : ∀ g, P g := by
    intro g
    induction hgen g using Subgroup.closure_induction'' with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact Px
      · exact Py
    | inv_mem z hz =>
      rcases hz with rfl | rfl
      · exact Pxi
      · exact Pyi
    | one => exact P1
    | mul a b _ _ ha hb' => exact Pmul _ _ ha hb'
  intro g
  obtain ⟨q', h⟩ := hall g (0, 0)
  exact ⟨q', by rw [← h]; simp [f]⟩

end MO231734

open MO231734 QuaternionGroup

lemma hrels : ∀ r ∈ rels, FreeGroup.lift ![(xa 0 : QuaternionGroup 3), xa 2] r = 1 := by
  intro r hr
  rcases hr with rfl | rfl <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_231734.main := by
  let x : B3S2 := PresentedGroup.of 0
  let y : B3S2 := PresentedGroup.of 1
  have hb : x * y * x = y * x * y := by
    have := PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert _ _)
    simp only [map_mul, map_inv] at this
    exact mul_inv_eq_one.mp this
  have hs : x * y * y * x = 1 := by
    have := PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert_of_mem _ rfl)
    simp only [map_mul] at this
    exact this
  have hgen : ∀ g : B3S2, g ∈ Subgroup.closure ({x, y} : Set B3S2) := by
    intro g
    have : Set.range (PresentedGroup.of : Fin 2 → B3S2) = {x, y} := by
      ext z; simp [Fin.exists_fin_two, x, y, eq_comm]
    rw [← this, PresentedGroup.closure_range_of]; trivial
  have hsurj := surj hb hs hgen
  have : Finite B3S2 := Finite.of_surjective _ hsurj
  let φ : B3S2 →* QuaternionGroup 3 := PresentedGroup.toGroup hrels
  have hφ : Function.Surjective φ := by
    intro q
    have hx : φ x = xa 0 := PresentedGroup.toGroup.of hrels
    have hy : φ y = xa 2 := PresentedGroup.toGroup.of hrels
    have hc : φ (y * x) = a 1 := by rw [map_mul, hx, hy]; decide
    rcases q with i | i
    · refine ⟨(y * x) ^ i.val, ?_⟩
      rw [map_pow, hc, a_one_pow, ZMod.natCast_zmod_val]
    · refine ⟨x * (y * x) ^ i.val, ?_⟩
      rw [map_mul, map_pow, hc, a_one_pow, ZMod.natCast_zmod_val, hx, xa_mul_a, zero_add]
  have hle : Nat.card B3S2 ≤ 12 := by
    have := Nat.card_le_card_of_surjective _ hsurj
    simpa using this
  have hge : 12 ≤ Nat.card B3S2 := by
    have := Nat.card_le_card_of_surjective _ hφ
    rwa [Nat.card_eq_fintype_card, QuaternionGroup.card] at this
  have hcard : Nat.card B3S2 = 12 := le_antisymm hle hge
  refine ⟨hcard, ⟨MulEquiv.ofBijective φ (hφ.bijective_of_nat_card_le ?_)⟩⟩
  rw [hcard, Nat.card_eq_fintype_card, QuaternionGroup.card]
