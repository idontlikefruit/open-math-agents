import OMAStatements.S_mo_380698

/-!
# Proof for MO 380698

Verifies that `Prod.swap` on `X × X` is an involution whose fixed-point set is the
diagonal `{p : X × X | p.1 = p.2}`, and constructs the explicit homeomorphism
`x ↦ (x, x)` from `X` onto `{p : X × X // p.1 = p.2}` with inverse `p ↦ p.1.1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact Prod.swap_swap p
  · rintro ⟨x, y⟩
    simp [Prod.swap, eq_comm]
  · refine ⟨
      { toFun := fun x => ⟨(x, x), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
        continuous_toFun := (continuous_id.prodMk continuous_id).subtype_mk _
        continuous_invFun := continuous_fst.comp continuous_subtype_val }⟩
