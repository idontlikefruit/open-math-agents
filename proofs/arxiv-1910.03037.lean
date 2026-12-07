import OMAStatements.S_arxiv_1910_03037
import Mathlib

theorem OMA.ar191003_sqrt {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (u : PowerSeries k) (c : k)
    (hc : c ≠ 0) (hu : PowerSeries.constantCoeff u = c ^ 2) : ∃ a : PowerSeries k, a ^ 2 = u := by
  let f : Polynomial (PowerSeries k) := Polynomial.X ^ 2 - Polynomial.C u
  have hmon : f.Monic := by
    apply Polynomial.monic_X_pow_sub_C
    norm_num
  have h1 : f.eval (PowerSeries.C c) ∈ (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [f, hu]
  have h3 : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k))
      (f.derivative.eval (PowerSeries.C c))) := by
    apply IsUnit.map
    have : f.derivative.eval (PowerSeries.C c) = PowerSeries.C (2 * c) := by
      simp [f, Polynomial.derivative_X_pow, map_mul]
      left
      rw [map_ofNat]
      norm_num
    rw [this, PowerSeries.isUnit_iff_constantCoeff]
    simp only [PowerSeries.constantCoeff_C]
    exact (mul_ne_zero h2 hc).isUnit
  obtain ⟨a, ha, _⟩ := HenselianRing.is_henselian f hmon (PowerSeries.C c) h1 h3
  refine ⟨a, ?_⟩
  have := ha
  simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hk
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  intro squares seriesSquares reduction
  have hred : ∀ v : (PowerSeries k)ˣ, ((reduction v : kˣ) : k) = PowerSeries.constantCoeff (v : PowerSeries k) := fun v => rfl
  have hEq : seriesSquares = squares.comap reduction := by
    ext v
    simp only [seriesSquares, squares, Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨reduction w, by rw [map_pow]⟩
    · rintro ⟨c, hc⟩
      have hcv : PowerSeries.constantCoeff (v : PowerSeries k) = (c : k) ^ 2 := by
        rw [← hred, ← hc]; rfl
      obtain ⟨a, ha⟩ := OMA.ar191003_sqrt h2 (v : PowerSeries k) (c : k) c.ne_zero hcv
      have hau : IsUnit a := by
        have : IsUnit (a ^ 2) := by rw [ha]; exact v.isUnit
        exact isUnit_of_mul_isUnit_left (by rw [← pow_two]; exact this)
      refine ⟨hau.unit, ?_⟩
      ext
      simp [ha]
  refine ⟨hEq, ?_⟩
  have hsurj : Function.Surjective reduction := by
    intro c
    refine ⟨Units.map (PowerSeries.C (R := k)).toMonoidHom c, ?_⟩
    ext
    simp [reduction]
  rw [hEq, Subgroup.index_comap_of_surjective _ hsurj]
  show (powMonoidHom 2 : kˣ →* kˣ).range.index = 2
  rw [Subgroup.index_range]
  rw [Nat.card_eq_two_iff]
  have hne : (-1 : kˣ) ≠ 1 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hk
    have := congrArg Units.val h
    simpa using this
  refine ⟨⟨1, by simp⟩, ⟨-1, by simp⟩, fun h => hne (congrArg Subtype.val h).symm, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
  have hx2 : (x : k) * x = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hx)
    simpa [pow_two] using this
  rcases mul_self_eq_one_iff.1 hx2 with h | h
  · left; ext; simpa using h
  · right; ext; simpa using h
