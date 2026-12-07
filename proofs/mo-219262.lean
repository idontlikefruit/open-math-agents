import OMAStatements.S_mo_219262

/-!
# Proof for MathOverflow 219262

Proves the root-of-unity orthogonality identity
`∑ k ∈ Finset.range N, ζ ^ (d * k) = 0` whenever `ζ ^ N = 1` and `ζ ^ d ≠ 1`,
by rewriting `ζ ^ (d * k) = (ζ ^ d) ^ k` and applying `geom_sum_mul`.
-/

/-- Finite geometric-sum orthogonality for roots of unity. -/
theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have hpow : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k :=
    Finset.sum_congr rfl fun k _ => pow_mul ζ d k
  rw [hpow]
  have hmul : (∑ k ∈ Finset.range N, (ζ ^ d) ^ k) * (ζ ^ d - 1) = 0 := by
    rw [geom_sum_mul, pow_right_comm, hN, one_pow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hd)
