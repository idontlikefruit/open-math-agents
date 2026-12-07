import OMAStatements.S_mo_288187
import Mathlib

open OMA.S_mo_288187 in
theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  have a0 : ∀ (t : K) (u : Fin 3 → K), act t u 0 = u 0 + t := fun _ _ => rfl
  have a1 : ∀ (t : K) (u : Fin 3 → K), act t u 1 = u 1 := fun _ _ => rfl
  have a2 : ∀ (t : K) (u : Fin 3 → K), act t u 2 = u 2 := fun _ _ => rfl
  have hext : ∀ u w : Fin 3 → K, u 0 = w 0 → u 1 = w 1 → u 2 = w 2 → u = w := by
    intro u w h0 h1 h2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨h1, h2⟩
    show v 1 ^ 2 = v 2 ^ 3
    rw [h1, h2]
    ring
  · intro t v hv
    show act t v 1 ^ 2 = act t v 2 ^ 3
    rw [a1, a2]
    exact hv
  · intro v w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨a1 t v, a2 t v⟩
    · rintro ⟨h1, h2⟩
      refine ⟨w 0 - v 0, hext _ _ ?_ ?_ ?_⟩
      · rw [a0]
        ring
      · rw [a1]
        exact h1
      · rw [a2]
        exact h2
  · intro v hv
    have hv' : v 1 ^ 2 = v 2 ^ 3 := hv
    obtain ⟨s, hs3, hs2⟩ : ∃ s : K, s ^ 3 = v 1 ∧ s ^ 2 = v 2 := by
      by_cases h2 : v 2 = 0
      · have h1 : v 1 = 0 := by
          have h : v 1 ^ 2 = 0 := by
            rw [hv', h2]
            ring
          exact (pow_eq_zero_iff two_ne_zero).mp h
        exact ⟨0, by rw [h1]; ring, by rw [h2]; ring⟩
      · have hsq : (v 1 / v 2) ^ 2 = v 2 := by
          rw [div_pow, hv', div_eq_iff (pow_ne_zero 2 h2)]
          ring
        refine ⟨v 1 / v 2, ?_, hsq⟩
        calc (v 1 / v 2) ^ 3 = (v 1 / v 2) * (v 1 / v 2) ^ 2 := by ring
          _ = (v 1 / v 2) * v 2 := by rw [hsq]
          _ = v 1 := div_mul_cancel₀ _ h2
    refine ⟨![s, v 1, v 2], ⟨⟨hs3.symm, hs2.symm⟩, ⟨s - v 0, hext _ _ ?_ ?_ ?_⟩⟩, ?_⟩
    · show s = act (s - v 0) v 0
      rw [a0]
      ring
    · show v 1 = act (s - v 0) v 1
      rw [a1]
    · show v 2 = act (s - v 0) v 2
      rw [a2]
    · rintro w ⟨⟨hw1, hw2⟩, t, rfl⟩
      have hw1' : v 1 = (v 0 + t) ^ 3 := hw1
      have hw2' : v 2 = (v 0 + t) ^ 2 := hw2
      have hu : v 0 + t = s := by
        by_cases hs0 : s = 0
        · have h : (v 0 + t) ^ 2 = 0 := by
            rw [← hw2', ← hs2, hs0]
            ring
          rw [hs0]
          exact (pow_eq_zero_iff two_ne_zero).mp h
        · have h : (v 0 + t) * s ^ 2 = s * s ^ 2 := by
            calc (v 0 + t) * s ^ 2 = (v 0 + t) * (v 0 + t) ^ 2 := by rw [hs2, hw2']
              _ = (v 0 + t) ^ 3 := by ring
              _ = s ^ 3 := by rw [← hw1', hs3]
              _ = s * s ^ 2 := by ring
          exact mul_right_cancel₀ (pow_ne_zero 2 hs0) h
      refine hext _ _ ?_ ?_ ?_
      · show act t v 0 = s
        rw [a0]
        exact hu
      · show act t v 1 = v 1
        rw [a1]
      · show act t v 2 = v 2
        rw [a2]
  · rintro ⟨P, hinv, hX'⟩
    have hs : ∀ s : K, MvPolynomial.eval (![0, s ^ 3, s ^ 2] : Fin 3 → K) P = s := by
      intro s
      have hv' : (![s, s ^ 3, s ^ 2] : Fin 3 → K) ∈ X' K := ⟨rfl, rfl⟩
      have hv : (![s, s ^ 3, s ^ 2] : Fin 3 → K) ∈ X K := by
        show (s ^ 3) ^ 2 = (s ^ 2) ^ 3
        ring
      have h1 := hinv (-s) _ hv
      have h2 := hX' _ hv'
      have e : act (-s) (![s, s ^ 3, s ^ 2] : Fin 3 → K) = ![0, s ^ 3, s ^ 2] := by
        refine hext _ _ ?_ rfl rfl
        show s + -s = 0
        ring
      rw [e] at h1
      rw [h1, h2]
      rfl
    obtain ⟨f, hf⟩ : ∃ f : Fin 3 → Polynomial K,
        f = ![0, Polynomial.X ^ 3, Polynomial.X ^ 2] := ⟨_, rfl⟩
    have hQ : MvPolynomial.aeval f P = (Polynomial.X : Polynomial K) := by
      apply Polynomial.funext
      intro s
      have h4 := DFunLike.congr_fun
        (MvPolynomial.comp_aeval (f := f) (Polynomial.aeval s : Polynomial K →ₐ[K] K)) P
      have hfs : (fun i => (Polynomial.aeval s : Polynomial K →ₐ[K] K) (f i))
          = ![0, s ^ 3, s ^ 2] := by
        funext i
        rw [hf]
        fin_cases i <;> simp
      rw [hfs] at h4
      have h5 : ((Polynomial.aeval s : Polynomial K →ₐ[K] K).comp (MvPolynomial.aeval f)) P
          = Polynomial.eval s (MvPolynomial.aeval f P) := by
        simp
      rw [← h5, h4, Polynomial.eval_X]
      exact hs s
    have e2 : (DualNumber.eps : DualNumber K) ^ 2 = 0 := by
      rw [pow_two, DualNumber.eps_mul_eps]
    have e3 : (DualNumber.eps : DualNumber K) ^ 3 = 0 := by
      rw [pow_succ, e2, zero_mul]
    have h6 := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (f := f)
        (Polynomial.aeval (DualNumber.eps : DualNumber K) : Polynomial K →ₐ[K] DualNumber K)) P
    have hfe : (fun i => (Polynomial.aeval (DualNumber.eps : DualNumber K) :
        Polynomial K →ₐ[K] DualNumber K) (f i)) = fun _ => 0 := by
      funext i
      rw [hf]
      fin_cases i <;> simp [e2, e3]
    rw [hfe, MvPolynomial.aeval_zero', AlgHom.comp_apply, hQ, Polynomial.aeval_X] at h6
    have h7 := congrArg TrivSqZeroExt.snd h6
    simp [TrivSqZeroExt.algebraMap_eq_inl] at h7
