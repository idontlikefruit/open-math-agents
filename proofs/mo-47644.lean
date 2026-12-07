import OMAStatements.S_mo_47644
import Mathlib

open scoped InnerProductSpace

/-- partial order on ℂ with `-1` as the bottom and otherwise discrete -/
def mo47644Order : PartialOrder ℂ where
  le c d := c = d ∨ c = -1
  le_refl c := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h
    · exact hbc
    · exact Or.inr h
  le_antisymm a b hab hba := by
    rcases hab with h | h
    · exact h
    · rcases hba with h' | h'
      · exact h'.symm
      · rw [h, h']

theorem mo47644_neg_one_ne_one : (-1 : ℂ) ≠ 1 := by norm_num

/-- null monoid with adjoined unit `1` and zero `-1` -/
noncomputable def mo47644Base : OMA.S_mo_47644.ComplexBase where
  order := mo47644Order
  tensor a b := if a = 1 then b else if b = 1 then a else -1
  unit := 1
  assoc a b c := by
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hc : c = 1 <;>
      simp [ha, hb, hc, mo47644_neg_one_ne_one]
  unit_left a := by simp
  unit_right a := by by_cases ha : a = 1 <;> simp [ha]
  mono a b c d hab hcd := by
    rcases hab with rfl | ha
    · rcases hcd with rfl | hc
      · exact Or.inl rfl
      · right
        subst hc
        by_cases ha : a = 1 <;> simp [ha, mo47644_neg_one_ne_one]
    · right
      subst ha
      by_cases hc : c = 1 <;> simp [hc, mo47644_neg_one_ne_one]

theorem mo47644_key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) (w : H)
    (h : ‖⟪u, v⟫_ℂ‖ / (‖u‖ * ‖v‖) = 1) :
    ‖⟪v, w⟫_ℂ‖ / (‖v‖ * ‖w‖) = ‖⟪u, w⟫_ℂ‖ / (‖u‖ * ‖w‖) := by
  have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
  have h1 : ‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ := by
    rw [div_eq_one_iff_eq hpos.ne'] at h
    exact h
  obtain ⟨r, hr, rfl⟩ := (norm_inner_eq_norm_iff hu hv).mp h1
  rw [inner_smul_left, norm_mul, RCLike.norm_conj, norm_smul, mul_assoc,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hr)]

open OMA.S_mo_47644 in
theorem OMA.solution : type_of% @OMA.S_mo_47644.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C, h1, h2⟩
    letI := C.order
    have hin : ∀ x y : ℂ, ⟪x, y⟫_ℂ = (starRingEnd ℂ) x * y := fun x y => by
      simp [mul_comm]
    have hbot : ∀ w : ℂ, C.tensor 0 0 ≤ w := by
      intro w
      have := h2 1 0 w
      simpa [hin] using this
    have hu0 : C.unit ≤ 0 := by simpa [hin] using h1 0
    have hum : C.unit ≤ C.tensor 0 0 := by
      have := C.mono _ _ _ _ hu0 hu0
      rwa [C.unit_left] at this
    have hub : ∀ w : ℂ, C.unit ≤ w := fun w => le_trans hum (hbot w)
    have hle : ∀ x y : ℂ, (starRingEnd ℂ) y ≤ (starRingEnd ℂ) x := by
      intro x y
      have h3 := h2 x y 1
      have h4 := C.mono _ _ _ _ (hub ⟪x, y⟫_ℂ) (le_refl ⟪y, (1 : ℂ)⟫_ℂ)
      rw [C.unit_left] at h4
      have h5 := le_trans h4 h3
      simpa [hin] using h5
    have h01 := le_antisymm (by simpa using hle 0 1) (by simpa using hle 1 0)
    exact zero_ne_one h01.symm
  · refine ⟨mo47644Base, ?_⟩
    intro H _ _ _
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · left
      show (1 : ℂ) = rayHom x x
      unfold rayHom
      have hx := x.rep_nonzero
      have : ‖⟪x.rep, x.rep⟫_ℂ‖ = ‖x.rep‖ * ‖x.rep‖ := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      rw [this, div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))]
      simp
    · have key : ∀ a b : Projectivization ℂ H, rayHom a b = 1 → ∀ c, rayHom b c = rayHom a c := by
        intro a b hab c
        unfold rayHom at hab ⊢
        rw [Complex.ofReal_eq_one] at hab
        rw [mo47644_key a.rep_nonzero b.rep_nonzero c.rep hab]
      have hsymm : ∀ a b : Projectivization ℂ H, rayHom a b = rayHom b a := by
        intro a b; unfold rayHom; rw [norm_inner_symm, mul_comm]
      show (if rayHom x y = 1 then rayHom y z else if rayHom y z = 1 then rayHom x y else -1) =
          rayHom x z ∨
        (if rayHom x y = 1 then rayHom y z else if rayHom y z = 1 then rayHom x y else -1) = -1
      split_ifs with h1 h2
      · left; exact key x y h1 z
      · left
        rw [hsymm x y, hsymm x z]
        exact key z y (by rw [hsymm]; exact h2) x
      · right; rfl
