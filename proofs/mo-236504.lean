import OMAStatements.S_mo_236504
import Mathlib

/-!
# Proof for MO 236504

Proves that any `P : MvPolynomial (Fin 2) ℝ` vanishing on `{(x, cos x) | x : ℝ}`
is identically zero—by periodicity `cos (t + 2πk) = cos t` reducing to vanishing
for all `(x, cos t)`, and then surjectivity of `cos` onto `[0, 1]` reducing to
vanishing on all of `ℝ²`—and concludes no real algebraic curve equals the graph
of `cos`.
-/

/-- A univariate polynomial over `ℝ` with infinitely many distinct roots is zero. -/
private lemma poly_eq_zero_of_injective_roots (p : Polynomial ℝ) (f : ℕ → ℝ)
    (hf : Function.Injective f) (hroots : ∀ k : ℕ, p.IsRoot (f k)) : p = 0 := by
  by_contra hne
  let g : ℕ → p.roots.toFinset := fun k =>
    ⟨f k, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots k))⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ hk =>
    hf (congrArg (fun z : p.roots.toFinset => z.1) hk)
  haveI : Finite ℕ := Finite.of_injective g hg_inj
  exact not_finite ℕ

/-- Evaluating a polynomial after substituting `![a, b]` into `P : MvPolynomial (Fin 2) ℝ`. -/
private lemma eval_mv_eval₂ (P : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → Polynomial ℝ) (u : ℝ) :
    (MvPolynomial.eval₂ Polynomial.C f P).eval u =
      MvPolynomial.eval (fun i => (f i).eval u) P := by
  change (Polynomial.evalRingHom u) (MvPolynomial.eval₂ Polynomial.C f P) = _
  rw [MvPolynomial.hom_eval₂]
  have hcomp : (Polynomial.evalRingHom u).comp Polynomial.C = RingHom.id ℝ := by
    ext r
    simp
  rw [hcomp]
  rfl

/-- Proof of `OMA.S_mo_236504.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  have hzero :
      ∀ P : MvPolynomial (Fin 2) ℝ,
        (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) → P = 0 := by
    intro P hP
    have hxt : ∀ t x : ℝ, MvPolynomial.eval ![x, Real.cos t] P = 0 := by
      intro t x
      let q : Polynomial ℝ :=
        MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (Real.cos t)] P
      have hq_eval : ∀ u : ℝ, q.eval u = MvPolynomial.eval ![u, Real.cos t] P := by
        intro u
        have hg :
            (fun i => Polynomial.eval u (![Polynomial.X, Polynomial.C (Real.cos t)] i)) =
              ![u, Real.cos t] := by
          funext i
          fin_cases i <;> simp
        rw [eval_mv_eval₂, hg]
      have hq_zero : q = 0 := by
        refine poly_eq_zero_of_injective_roots q (fun k : ℕ => t + 2 * (k : ℝ) * Real.pi) ?_ ?_
        · intro k₁ k₂ hk
          have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
          have hk' : (k₁ : ℝ) = (k₂ : ℝ) := by
            have : (k₁ : ℝ) * (2 * Real.pi) = (k₂ : ℝ) * (2 * Real.pi) := by linarith
            exact mul_right_cancel₀ hpi this
          exact_mod_cast hk'
        · intro k
          rw [Polynomial.IsRoot, hq_eval]
          have hcos : Real.cos (t + 2 * (k : ℝ) * Real.pi) = Real.cos t := by
            have hmul : t + 2 * (k : ℝ) * Real.pi = t + (k : ℝ) * (2 * Real.pi) := by ring
            rw [hmul, Real.cos_add_nat_mul_two_pi]
          rw [← hcos]
          exact hP _
      have := congrArg (Polynomial.eval x) hq_zero
      simpa [hq_eval x] using this
    have hxy : ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 := by
      intro x y
      let r : Polynomial ℝ :=
        MvPolynomial.eval₂ Polynomial.C ![Polynomial.C x, Polynomial.X] P
      have hr_eval : ∀ v : ℝ, r.eval v = MvPolynomial.eval ![x, v] P := by
        intro v
        have hg :
            (fun i => Polynomial.eval v (![Polynomial.C x, Polynomial.X] i)) = ![x, v] := by
          funext i
          fin_cases i <;> simp
        rw [eval_mv_eval₂, hg]
      have hr_zero : r = 0 := by
        refine poly_eq_zero_of_injective_roots r (fun k : ℕ => 1 / ((k : ℝ) + 1)) ?_ ?_
        · intro k₁ k₂ hk
          have h1 : ((k₁ : ℝ) + 1)⁻¹ = ((k₂ : ℝ) + 1)⁻¹ := by simpa using hk
          exact_mod_cast add_right_cancel (inv_inj.mp h1)
        · intro k
          rw [Polynomial.IsRoot, hr_eval]
          have hnonneg : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          have hmem1 : -(1 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by linarith
          have hmem2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          have hcos : Real.cos (Real.arccos (1 / ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) :=
            Real.cos_arccos hmem1 hmem2
          rw [← hcos]
          exact hxt _ _
      have := congrArg (Polynomial.eval y) hr_zero
      simpa [hr_eval y] using this
    apply MvPolynomial.funext
    intro x
    have hx : x = ![x 0, x 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hx]
    exact hxy (x 0) (x 1)
  refine ⟨hzero, ?_⟩
  rintro ⟨P, hP⟩
  have hP0 : P = 0 := hzero P (fun x => (hP x (Real.cos x)).mpr rfl)
  have h00 : Real.cos 0 = 0 := by
    have : (0 : ℝ) = Real.cos 0 := (hP 0 0).mp (by simp [hP0])
    exact this.symm
  rw [Real.cos_zero] at h00
  norm_num at h00
