import OMAStatements.S_mo_383427

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x
  let E (s : ℝ) := Real.exp (-s)
  let A (s y : ℝ) := (1 + y) * E s - 1
  change ∃ ut ux : ℝ, HasDerivAt (fun s => E s * f (A s x)) ut t ∧
    HasDerivAt (fun y => (1 + y) * (E t * f (A t y))) ux x ∧ ut + ux = 0
  have hE : HasDerivAt E (-E t) t := by
    simpa [E] using (hasDerivAt_id t).neg.exp
  have ht : HasDerivAt (fun s => A s x) ((1 + x) * (-E t)) t :=
    (hE.const_mul (1 + x)).sub_const 1
  have hp : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    exact (hasDerivAt_id x).const_add (1 : ℝ)
  have hx : HasDerivAt (A t) (E t) x := by
    simpa [A] using (hp.mul_const (E t)).sub_const 1
  have htime := hE.mul ((hf (A t x)).comp t ht)
  have hspace := hp.mul (((hf (A t x)).comp x hx).const_mul (E t))
  refine ⟨_, _, htime, hspace, ?_⟩
  simp only [Function.comp_apply]
  ring
