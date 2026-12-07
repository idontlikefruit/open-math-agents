import OMAStatements.S_mo_458240
import Mathlib

/-!
A null-homotopy `H` of the identity of `X` acts coordinatewise on `Fin n → X`; it commutes with
permutations of the coordinates, so it descends to the quotient. Continuity on `I × quotient`
follows since `I` is locally compact (`IsQuotientMap.continuous_lift_prod_right`). For the plane,
the quotient is then contractible, hence simply connected, so its fundamental groups are trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => ?_, fun x => ?_⟩
  · obtain ⟨x0, ⟨H⟩⟩ := id_nullhomotopic X
    let S := OMA.S_mo_458240.permutationSetoid X n
    let q : (Fin n → X) → Quotient S := Quotient.mk S
    have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
    let g : unitInterval × Quotient S → Quotient S := fun p =>
      Quotient.lift (fun v => q (fun i => H (p.1, v i))) (by
        rintro v w ⟨σ, hσ⟩
        apply Quotient.sound
        exact ⟨σ, fun i => congrArg (fun y => H (p.1, y)) (hσ i)⟩) p.2
    have hc : Continuous g := hq.continuous_lift_prod_right (by
      show Continuous fun p : unitInterval × (Fin n → X) => q (fun i => H (p.1, p.2 i))
      exact continuous_quotient_mk'.comp (continuous_pi fun i =>
        H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨q (fun _ => x0), ⟨⟨⟨g, hc⟩, fun z => ?_, fun z => ?_⟩⟩⟩
    · refine Quotient.inductionOn z (fun v => ?_)
      exact congrArg q (funext fun i => H.apply_zero (v i))
    · refine Quotient.inductionOn z (fun v => ?_)
      exact congrArg q (funext fun i => H.apply_one (v i))
  · have : ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid (ℝ × ℝ) n)) := by
      obtain ⟨x0, ⟨H⟩⟩ := id_nullhomotopic (ℝ × ℝ)
      let S := OMA.S_mo_458240.permutationSetoid (ℝ × ℝ) n
      let q : (Fin n → ℝ × ℝ) → Quotient S := Quotient.mk S
      have hq : Topology.IsQuotientMap q := isQuotientMap_quotient_mk'
      let g : unitInterval × Quotient S → Quotient S := fun p =>
        Quotient.lift (fun v => q (fun i => H (p.1, v i))) (by
          rintro v w ⟨σ, hσ⟩
          apply Quotient.sound
          exact ⟨σ, fun i => congrArg (fun y => H (p.1, y)) (hσ i)⟩) p.2
      have hc : Continuous g := hq.continuous_lift_prod_right (by
        show Continuous fun p : unitInterval × (Fin n → ℝ × ℝ) => q (fun i => H (p.1, p.2 i))
        exact continuous_quotient_mk'.comp (continuous_pi fun i =>
          H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
      rw [contractible_iff_id_nullhomotopic]
      refine ⟨q (fun _ => x0), ⟨⟨⟨g, hc⟩, fun z => ?_, fun z => ?_⟩⟩⟩
      · refine Quotient.inductionOn z (fun v => ?_)
        exact congrArg q (funext fun i => H.apply_zero (v i))
      · refine Quotient.inductionOn z (fun v => ?_)
        exact congrArg q (funext fun i => H.apply_one (v i))
    infer_instance
