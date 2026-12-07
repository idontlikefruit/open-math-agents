import OMAStatements.S_mo_75395
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b
  classical
  let S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}
  let c : S → (Fin n → ZMod 2) := fun x i => (b.repr x.1 i : ZMod 2)
  have hc_ne : ∀ x : S, c x ≠ 0 := by
    intro x h0
    have hdvd : ∀ i : Fin n, (2 : ℤ) ∣ b.repr x.1 i := by
      intro i
      have hi : ((b.repr x.1 i : ℤ) : ZMod 2) = 0 := congrFun h0 i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
    let y : L := b.equivFun.symm (fun i => b.repr x.1 i / 2)
    have h2y : (2 : ℤ) • y = x.1 := by
      apply b.equivFun.injective
      ext i
      have hyi : b.equivFun y i = b.repr x.1 i / 2 := congrFun (b.equivFun.apply_symm_apply _) i
      simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, hyi]
      exact Int.mul_ediv_cancel' (hdvd i)
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, smul_zero] at h2y
      exact x.2.1 h2y.symm
    have hnorm_x : ‖(x.1 : E)‖ = 2 * ‖(y : E)‖ := by
      have hval : (x.1 : E) = (2 : ℝ) • (y : E) := by
        have h1 : (x.1 : E) = (2 : ℤ) • (y : E) := by
          have := congrArg (fun z : L => (z : E)) h2y.symm
          simpa [AddSubgroupClass.coe_zsmul] using this
        rw [h1, two_zsmul, two_smul]
      rw [hval, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hy_pos : 0 < ‖(y : E)‖ := norm_pos_iff.mpr (by intro h; exact hy_ne (Subtype.ext h))
    have hle : ‖(x.1 : E)‖ ≤ ‖(y : E)‖ := x.2.2 y hy_ne
    linarith
  have heq_or_neg : ∀ x y : S, c x = c y → x = y ∨ x.1 = -y.1 := by
    intro x y hxy
    by_contra hnot
    push Not at hnot
    have hxy_ne : x.1 ≠ y.1 := fun h => hnot.1 (Subtype.ext h)
    have hxy_neg : x.1 ≠ -y.1 := hnot.2
    have hsum_ne : x.1 + y.1 ≠ 0 := fun h => hxy_neg (eq_neg_of_add_eq_zero_left h)
    have hsub_ne : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hxy_ne
    have hdiv_sum : ∀ i : Fin n, (2 : ℤ) ∣ b.repr (x.1 + y.1) i := by
      intro i
      have hz : ((b.repr (x.1 + y.1) i : ℤ) : ZMod 2) = 0 := by
        rw [map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]
        have hi : ((b.repr x.1 i : ℤ) : ZMod 2) = ((b.repr y.1 i : ℤ) : ZMod 2) := congrFun hxy i
        rw [hi]
        exact CharTwo.add_self_eq_zero _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    have hdiv_sub : ∀ i : Fin n, (2 : ℤ) ∣ b.repr (x.1 - y.1) i := by
      intro i
      have hz : ((b.repr (x.1 - y.1) i : ℤ) : ZMod 2) = 0 := by
        rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, Int.cast_sub]
        have hi : ((b.repr x.1 i : ℤ) : ZMod 2) = ((b.repr y.1 i : ℤ) : ZMod 2) := congrFun hxy i
        rw [hi, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    let u : L := b.equivFun.symm (fun i => b.repr (x.1 + y.1) i / 2)
    let v : L := b.equivFun.symm (fun i => b.repr (x.1 - y.1) i / 2)
    have h2u : (2 : ℤ) • u = x.1 + y.1 := by
      apply b.equivFun.injective
      ext i
      have hui : b.equivFun u i = b.repr (x.1 + y.1) i / 2 := congrFun (b.equivFun.apply_symm_apply _) i
      simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, hui]
      exact Int.mul_ediv_cancel' (hdiv_sum i)
    have h2v : (2 : ℤ) • v = x.1 - y.1 := by
      apply b.equivFun.injective
      ext i
      have hvi : b.equivFun v i = b.repr (x.1 - y.1) i / 2 := congrFun (b.equivFun.apply_symm_apply _) i
      simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, hvi]
      exact Int.mul_ediv_cancel' (hdiv_sub i)
    have hu_ne : u ≠ 0 := by intro h; rw [h, smul_zero] at h2u; exact hsum_ne h2u.symm
    have hv_ne : v ≠ 0 := by intro h; rw [h, smul_zero] at h2v; exact hsub_ne h2v.symm
    set m : ℝ := ‖(x.1 : E)‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (by intro h; exact x.2.1 (Subtype.ext h))
    have hy_eq : ‖(y.1 : E)‖ = m := le_antisymm (y.2.2 x.1 x.2.1) (x.2.2 y.1 y.2.1)
    have hsum_norm : ‖(x.1 : E) + (y.1 : E)‖ = 2 * ‖(u : E)‖ := by
      have hval : (x.1 : E) + (y.1 : E) = (2 : ℝ) • (u : E) := by
        have h1 : (x.1 : E) + (y.1 : E) = (2 : ℤ) • (u : E) := by
          have := congrArg (fun z : L => (z : E)) h2u.symm
          simpa [AddSubgroupClass.coe_zsmul] using this
        rw [h1, two_zsmul, two_smul]
      rw [hval, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsub_norm : ‖(x.1 : E) - (y.1 : E)‖ = 2 * ‖(v : E)‖ := by
      have hval : (x.1 : E) - (y.1 : E) = (2 : ℝ) • (v : E) := by
        have h1 : (x.1 : E) - (y.1 : E) = (2 : ℤ) • (v : E) := by
          have := congrArg (fun z : L => (z : E)) h2v.symm
          simpa [AddSubgroupClass.coe_zsmul] using this
        rw [h1, two_zsmul, two_smul]
      rw [hval, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hu_ge : m ≤ ‖(u : E)‖ := x.2.2 u hu_ne
    have hv_ge : m ≤ ‖(v : E)‖ := x.2.2 v hv_ne
    have hpar := parallelogram_law_with_norm ℝ (x.1 : E) (y.1 : E)
    rw [hsum_norm, hsub_norm, hy_eq] at hpar
    nlinarith
  let T := {v : Fin n → ZMod 2 // v ≠ 0}
  let φ : S → T := fun x => ⟨c x, hc_ne x⟩
  let ψ : S → T × Bool := fun x =>
    let r : S := (show ∃ y : S, φ y = φ x from ⟨x, rfl⟩).choose
    (φ x, decide (x = r))
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    have hφ : φ x = φ y := congrArg Prod.fst hxy
    have hbool : decide (x = (show ∃ z : S, φ z = φ x from ⟨x, rfl⟩).choose) =
        decide (y = (show ∃ z : S, φ z = φ y from ⟨y, rfl⟩).choose) := congrArg Prod.snd hxy
    set rx : S := (show ∃ z : S, φ z = φ x from ⟨x, rfl⟩).choose
    set ry : S := (show ∃ z : S, φ z = φ y from ⟨y, rfl⟩).choose
    have hr_eq : rx = ry := by
      dsimp only [rx, ry]
      congr 1
      exact funext fun z => by rw [hφ]
    have hrx_φ : φ rx = φ x := (show ∃ z : S, φ z = φ x from ⟨x, rfl⟩).choose_spec
    rw [← hr_eq] at hbool
    by_cases hx : x = rx
    · have hy : y = rx := by
        simp [hx] at hbool
        exact hbool
      exact hx.trans hy.symm
    · have hy : y ≠ rx := by
        intro hy'
        simp [hx, hy'] at hbool
      have hxneg : x.1 = -rx.1 := (heq_or_neg x rx (congrArg Subtype.val hrx_φ.symm)).resolve_left hx
      have hyneg : y.1 = -rx.1 :=
        (heq_or_neg y rx (congrArg Subtype.val (hφ.symm.trans hrx_φ.symm))).resolve_left hy
      exact Subtype.ext (hxneg.trans hyneg.symm)
  have hfin : Finite S := Finite.of_injective ψ hψ_inj
  refine ⟨hfin, ?_⟩
  have hcard_le : Nat.card S ≤ Nat.card (T × Bool) :=
    Nat.card_le_card_of_injective ψ hψ_inj
  have hcard_T : Nat.card T = 2 ^ n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [ZMod.card]
  have hcard_prod : Nat.card (T × Bool) = 2 * (2 ^ n - 1) := by
    rw [Nat.card_prod, hcard_T, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  exact hcard_prod ▸ hcard_le
