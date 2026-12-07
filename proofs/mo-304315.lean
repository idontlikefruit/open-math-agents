import OMAStatements.S_mo_304315
import Mathlib

namespace OMA.X304315
open MvPolynomial

def J (k σ : Type) [Field k] : Ideal (MvPolynomial σ k) where
  carrier := {p | ∀ d, coeff d p ≠ 0 → 2 ≤ Finsupp.weight (1 : σ → ℕ) d}
  add_mem' := by
    intro p q hp hq d hd
    rw [coeff_add] at hd
    by_cases h : coeff d p = 0
    · rw [h, zero_add] at hd
      exact hq d hd
    · exact hp d h
  zero_mem' := by
    intro d hd
    simp at hd
  smul_mem' := by
    intro c p hp d hd
    classical
    rw [smul_eq_mul, coeff_mul] at hd
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have h2 : coeff x.2 p ≠ 0 := right_ne_zero_of_mul hne
    have h3 := hp x.2 h2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, map_add]
    omega

theorem memJ {k σ : Type} [Field k] (p : MvPolynomial σ k) (hp : p ∈ J k σ) :
    ∀ d, coeff d p ≠ 0 → 2 ≤ Finsupp.weight (1 : σ → ℕ) d := hp

theorem memJ' {k σ : Type} [Field k] (p : MvPolynomial σ k)
    (hp : ∀ d, coeff d p ≠ 0 → 2 ≤ Finsupp.weight (1 : σ → ℕ) d) : p ∈ J k σ := hp

theorem not_memJ {k σ : Type} [Field k] (u : MvPolynomial σ k) (hu : u.IsHomogeneous 1)
    (hu0 : u ≠ 0) : u ∉ J k σ := by
  intro h
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hu0
  have h1 := memJ u h d hd
  have h2 : Finsupp.weight (1 : σ → ℕ) d = 1 := hu hd
  omega

end OMA.X304315

theorem OMA.solution : type_of% @OMA.S_mo_304315.main := by
  intro k σ _ q₁ q₂ h1 h2 hP a b u v hu hv hu0 hv0 heq
  have hle : Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) ≤ OMA.X304315.J k σ := by
    rw [Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · apply OMA.X304315.memJ'
      intro d hd
      have := h1 hd
      omega
    · apply OMA.X304315.memJ'
      intro d hd
      have := h2 hd
      omega
  have hmem : u * v ∈ Ideal.span ({q₁, q₂} : Set (MvPolynomial σ k)) := by
    rw [← heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  rcases hP.mem_or_mem hmem with h | h
  · exact OMA.X304315.not_memJ u hu hu0 (hle h)
  · exact OMA.X304315.not_memJ v hv hv0 (hle h)
