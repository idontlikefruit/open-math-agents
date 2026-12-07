import OMAStatements.S_mo_289993

/-!
# Lack of uniform Morse box from fixed nondegenerate Hessian (Proof)

We prove `OMA.S_mo_289993.main` by choosing `x = eps / 2` and `a = 2 / (3 * x)` for any
`eps > 0`, so `z^2 - a z^3` has critical points at `0` and `x in (0, eps)` and second
derivative `2` at `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  let x : ℝ := ε / 2
  let a : ℝ := 2 / (3 * x)
  have hx_pos : 0 < x := by positivity
  have hx_lt : x < ε := by dsimp only [x]; linarith
  have hderiv : ∀ z : ℝ, HasDerivAt (fun w : ℝ => w ^ 2 - a * w ^ 3)
      (2 * z - 3 * a * z ^ 2) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2) (((2 : ℕ) : ℝ) * z ^ (2 - 1)) z :=
      hasDerivAt_pow 2 z
    have h2 : HasDerivAt (fun w : ℝ => a * w ^ 3) (a * (((3 : ℕ) : ℝ) * z ^ (3 - 1))) z :=
      (hasDerivAt_pow 3 z).const_mul a
    have hsub := h1.sub h2
    have hval : ((2 : ℕ) : ℝ) * z ^ (2 - 1) - a * (((3 : ℕ) : ℝ) * z ^ (3 - 1)) =
        2 * z - 3 * a * z ^ 2 := by
      norm_num
      ring
    rwa [hval] at hsub
  refine ⟨a, x, hx_pos, hx_lt, ?_, ?_, ?_⟩
  · simpa using hderiv 0
  · have hx_zero : 2 * x - 3 * a * x ^ 2 = 0 := by
      dsimp only [a]
      field_simp [hx_pos.ne']
      ring
    simpa [hx_zero] using hderiv x
  · have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ => 3 * a * z ^ 2) (3 * a * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 0).const_mul (3 * a)
    have hsub : HasDerivAt (fun z : ℝ => 2 * z - 3 * a * z ^ 2)
        (2 - 3 * a * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1))) 0 := h1.sub h2
    simpa using hsub
