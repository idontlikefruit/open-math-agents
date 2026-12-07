import OMAStatements.S_mo_439793

/-!
# Linearly independent 2-tuples of columns in binary matrices (MathOverflow 439793)

We prove `OMA.S_mo_439793.main`: a `2 × 4` matrix over `ZMod 2` cannot have every pair
of distinct columns linearly independent, because pairwise linear independence forces all
four columns to be distinct nonzero elements of `Fin 2 → ZMod 2`, which only has three
nonzero vectors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have hne0 : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    have hij : i ≠ i + 1 := by fin_cases i <;> decide
    exact (hA i (i + 1) hij).ne_zero 0
  have hinj : Function.Injective (fun i : Fin 4 => (⟨A.col i, hne0 i⟩ : {v : Fin 2 → ZMod 2 // v ≠ 0})) := by
    intro i j hij
    by_contra hne
    have hcol : A.col i = A.col j := congrArg Subtype.val hij
    exact (by decide : (0 : Fin 2) ≠ 1) ((hA i j hne).injective (by simpa using hcol))
  have hcard := Fintype.card_le_of_injective _ hinj
  have h4 : Fintype.card (Fin 4) = 4 := by decide
  have h3 : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by decide
  omega
