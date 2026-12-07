import OMAStatements.S_mo_306797
import Mathlib

-- mo-306797: the constant form 1 of weight 0 on Gamma1(1) has q-expansion 1, so a_p = 0 for every prime p.
-- (Oldforms such as E4(2z) on Gamma1(2) give positive-weight examples as well: a_p = 0 for odd p.)
namespace OMA.P306797
open UpperHalfPlane CongruenceSubgroup

theorem cusp_one :
    UpperHalfPlane.cuspFunction 1 (⇑(1 : ModularForm (Gamma1 1) 0)) = fun _ => 1 := by
  have h1 : (⇑(1 : ModularForm (Gamma1 1) 0)) ∘ UpperHalfPlane.ofComplex = fun _ => 1 := by
    funext z; simp [ModularForm.one_coe_eq_one]
  unfold UpperHalfPlane.cuspFunction
  rw [h1]
  funext q
  unfold Function.Periodic.cuspFunction
  have h2 : ((fun _ : ℂ => (1 : ℂ)) ∘ Function.Periodic.invQParam 1) = fun _ => 1 := by
    funext z; rfl
  rw [h2, (tendsto_const_nhds (x := (1 : ℂ)) (f := nhdsWithin (0 : ℂ) {0}ᶜ)).limUnder_eq]
  by_cases hq : q = 0
  · subst hq; simp
  · simp [hq]

theorem coeff_one (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (⇑(1 : ModularForm (Gamma1 1) 0))).coeff n =
      ((if n = 0 then 1 else 0 : ℤ) : ℂ) := by
  rw [UpperHalfPlane.qExpansion_coeff, cusp_one]
  rcases n with _ | n
  · simp
  · simp [iteratedDeriv_const]

end OMA.P306797

open OMA.P306797 CongruenceSubgroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  apply h 1 0 one_pos
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, coeff_one, ⟨2, fun p hp _ => ?_⟩⟩
  · intro h1
    have := congrArg (fun g : ModularForm (Gamma1 1) 0 => g UpperHalfPlane.I) h1
    simp [ModularForm.one_coe_eq_one] at this
  · have : p ≠ 0 := by omega
    simp [this]
