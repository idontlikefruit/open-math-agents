import OMAStatements.S_arxiv_2208_06237
import Mathlib

namespace A2208P

open OMA.S_arxiv_2208_06237

theorem hval {K : Type*} [Field K] {k : ℕ} (v : AddValuation K (Value k)) (g : Kˣ) :
    v (g : K) = ((toLex (eval v g) : Lex (Fin k → ℝ)) : WithTop _) := by
  have hne : v (g : K) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact g.ne_zero
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hx]
  simp [eval, ← hx]

end A2208P

open A2208P OMA.S_arxiv_2208_06237 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  letI := tropicalTopology S
  have hπ : Continuous (fun w : S => fun g : Kˣ => eval w.val g) := continuous_induced_dom
  have hev : ∀ g : Kˣ, Continuous (fun w : S => eval w.val g) :=
    fun g => (continuous_apply g).comp hπ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hv
  have ha : (0 : Lex (Fin k → ℝ)) < toLex (eval v.val f) := by
    rw [hval] at hv
    exact WithTop.coe_lt_coe.1 hv
  have ha0 : eval v.val f ≠ 0 := by
    intro h
    rw [h] at ha
    exact lt_irrefl _ ha
  have h1 : v.val (1 + (f : K)) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left _ (by rw [AddValuation.map_one]; exact hv),
      AddValuation.map_one]
  have hf1 : (1 : K) + f ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at h1
    exact WithTop.top_ne_coe h1
  set u : Kˣ := Units.mk0 (1 + (f : K)) hf1 with hu
  have hu0 : eval v.val u = 0 := by
    have := hval v.val u
    rw [hu, Units.val_mk0, h1] at this
    have h2 : (0 : Lex (Fin k → ℝ)) = toLex (eval v.val u) := WithTop.coe_injective this
    rw [hu] at h2
    exact (congrArg ofLex h2).symm
  set δ := ‖eval v.val f‖ / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (norm_pos_iff.2 ha0)
  refine ⟨{w | dist (eval w.val f) (eval v.val f) < δ ∧ dist (eval w.val u) 0 < δ}, ?_, ?_, ?_⟩
  · rintro w ⟨hw1, hw2⟩
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    by_contra hle
    rw [not_lt] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h3 : w.val (1 + (f : K)) = w.val f := by
        rw [add_comm]
        exact AddValuation.map_add_eq_of_lt_left _ (by rw [AddValuation.map_one]; exact hlt)
      have h4 : eval w.val u = eval w.val f := by
        have e1 := hval w.val u
        have e2 := hval w.val f
        rw [hu, Units.val_mk0, h3, e2] at e1
        have := WithTop.coe_injective e1
        exact (congrArg ofLex this).symm
      rw [h4] at hw2
      have := dist_triangle (eval v.val f) (eval w.val f) 0
      rw [dist_zero_right, dist_comm] at this
      linarith
    · have h4 : eval w.val f = 0 := by
        rw [hval] at heq
        have := WithTop.coe_injective heq
        exact congrArg ofLex this
      rw [h4, dist_comm, dist_zero_right] at hw1
      linarith
  · exact ((hev f).dist continuous_const).isOpen_preimage _ isOpen_Iio |>.inter
      (((hev u).dist continuous_const).isOpen_preimage _ isOpen_Iio)
  · refine ⟨by rw [dist_self]; exact hδ0, by rw [hu0, dist_self]; exact hδ0⟩
