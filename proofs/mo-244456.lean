import OMAStatements.S_mo_244456
import Mathlib

theorem Y244456_entry (n : ℕ) (t : ℝ) (A : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ)) (i j : Fin n) :
    ((OMA.S_mo_244456.evaluate n t A : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
      Polynomial.eval t ((A : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j) := rfl

theorem Y244456_cont (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ)) :
    Continuous (fun t : ℝ => OMA.S_mo_244456.evaluate n t A) := by
  rw [Units.continuous_iff]
  constructor
  · exact continuous_pi fun i => continuous_pi fun j =>
      Polynomial.continuous ((A : Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j)
  · have : ∀ t, (OMA.S_mo_244456.evaluate n t A)⁻¹ = OMA.S_mo_244456.evaluate n t A⁻¹ :=
      fun t => (map_inv _ _).symm
    have e : (fun t => (((OMA.S_mo_244456.evaluate n t A)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ)) = fun t => ((OMA.S_mo_244456.evaluate n t A⁻¹ :
        Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      funext fun t => by rw [this t]
    rw [e]
    exact continuous_pi fun i => continuous_pi fun j =>
      Polynomial.continuous (((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ))  :
        Matrix (Fin n) (Fin n) (Polynomial ℝ)) i j)

theorem Y244456_bdd (g : ℝ → ℝ) (hg : Continuous g) :
    BddAbove (Set.range fun t : Set.Icc (0:ℝ) 1 => g t) := by
  have := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hg.continuousOn
  rwa [Set.image_eq_range] at this

theorem Y244456_const (n : ℕ) (t : ℝ) (A : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    OMA.S_mo_244456.evaluate n t (OMA.S_mo_244456.constants n A) = A := by
  ext i j
  rw [Y244456_entry]
  show Polynomial.eval t (Polynomial.C _) = _
  rw [Polynomial.eval_C]

theorem OMA.solution : type_of% @OMA.S_mo_244456.main := by
  intro n m hc hinv
  have hcont : ∀ A B : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ),
      Continuous (fun t : ℝ => @dist _ m.toDist (OMA.S_mo_244456.evaluate n t A)
        (OMA.S_mo_244456.evaluate n t B)) :=
    fun A B => hc.comp ((Y244456_cont n A).prodMk (Y244456_cont n B))
  have hb := fun A B => Y244456_bdd _ (hcont A B)
  haveI : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let D : Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ) →
      Matrix.GeneralLinearGroup (Fin n) (Polynomial ℝ) → ℝ := fun A B =>
    ⨆ t : Set.Icc (0:ℝ) 1, @dist _ m.toDist (OMA.S_mo_244456.evaluate n t A)
      (OMA.S_mo_244456.evaluate n t B)
  refine ⟨{ dist := D, dist_self := ?_, dist_comm := ?_, dist_triangle := ?_,
             eq_of_dist_eq_zero := ?_ }, fun A B => rfl, ?_, ?_⟩
  · intro A
    simp only [D, @dist_self _ m.toPseudoMetricSpace, ciSup_const]
  · intro A B
    simp only [D, @dist_comm _ m.toPseudoMetricSpace]
  · intro A B C
    apply ciSup_le
    intro t
    calc @dist _ m.toDist (OMA.S_mo_244456.evaluate n t A) (OMA.S_mo_244456.evaluate n t C)
        ≤ @dist _ m.toDist (OMA.S_mo_244456.evaluate n t A) (OMA.S_mo_244456.evaluate n t B) +
          @dist _ m.toDist (OMA.S_mo_244456.evaluate n t B) (OMA.S_mo_244456.evaluate n t C) :=
          @dist_triangle _ m.toPseudoMetricSpace _ _ _
      _ ≤ D A B + D B C := add_le_add (le_ciSup (hb A B) t) (le_ciSup (hb B C) t)
  · intro A B h
    have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, OMA.S_mo_244456.evaluate n t A = OMA.S_mo_244456.evaluate n t B := by
      intro t ht
      have h1 := le_ciSup (hb A B) ⟨t, ht⟩
      have h2 := @dist_nonneg _ m.toPseudoMetricSpace (OMA.S_mo_244456.evaluate n t A)
        (OMA.S_mo_244456.evaluate n t B)
      have h3 : D A B = 0 := h
      exact @eq_of_dist_eq_zero _ m _ _ (le_antisymm (h3 ▸ h1) h2)
    refine Units.ext (Matrix.ext fun i j => ?_)
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (zero_lt_one' ℝ)).mono
    intro t ht
    have := congrArg (fun U : Matrix.GeneralLinearGroup (Fin n) ℝ =>
      (U : Matrix (Fin n) (Fin n) ℝ) i j) (hz t ht)
    exact this
  · intro A B C
    show D (A * B) (A * C) = D B C
    simp only [D, map_mul, hinv]
  · intro A B
    show D _ _ = _
    simp only [D, Y244456_const, ciSup_const]
