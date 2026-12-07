import OMAStatements.S_mo_295569
import Mathlib

namespace OMA.P_mo_295569

open scoped Manifold ContDiff

abbrev FF : Type := Fin 3 → ℝ

def vv : FF := fun _ => 1

def ff (x : ℝ) : FF := x ^ 3 • vv

lemma ff_contDiff : ContDiff ℝ ∞ ff := by
  unfold ff
  exact (contDiff_id.pow 3).smul contDiff_const

lemma cube_emb : Topology.IsEmbedding (fun x : ℝ => x ^ 3) := by
  apply StrictMono.isEmbedding_of_ordConnected (Odd.strictMono_pow (by decide))
  exact isPreconnected_iff_ordConnected.mp (isPreconnected_range (by fun_prop))

lemma line_emb : Topology.IsEmbedding (fun y : ℝ => y • vv) := by
  have hc : Continuous (fun y : ℝ => y • vv) := by fun_prop
  have hl : Function.LeftInverse (fun p : FF => p 0) (fun y : ℝ => y • vv) := by
    intro y; simp [vv]
  exact Function.LeftInverse.isEmbedding hl (continuous_apply 0) hc

lemma ff_emb : Topology.IsEmbedding ff := line_emb.comp cube_emb

lemma ff_hasDeriv : HasDerivAt ff 0 0 := by
  have := (hasDerivAt_pow 3 (0:ℝ)).smul_const vv
  have e : (((3:ℕ):ℝ) * (0:ℝ) ^ (3 - 1)) • vv = 0 := by simp
  rw [e] at this
  exact this

lemma ff_fderiv : fderiv ℝ ff 0 = 0 := by
  rw [ff_hasDeriv.hasFDerivAt.fderiv]
  ext1
  simp

end OMA.P_mo_295569

open OMA.P_mo_295569 in
open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569.main) := by
  intro h
  have hdim : 2 * Module.finrank ℝ ℝ < Module.finrank ℝ FF := by simp
  have hf : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, FF)) ∞ ff := contMDiff_iff_contDiff.mpr ff_contDiff
  have hemb : Topology.IsEmbedding (fun x : (Set.univ : Set ℝ) => ff x) :=
    ff_emb.comp Topology.IsEmbedding.subtypeVal
  obtain ⟨g, hg, _, hinj, heq, _⟩ := h ℝ FF ℝ FF hdim Set.univ isClosed_univ ff hf hemb
  have hgf : g = ff := funext fun x => heq (Set.mem_univ x)
  subst hgf
  have h0 := hinj 0
  rw [mfderiv_eq_fderiv, ff_fderiv] at h0
  have h1 : (1:ℝ) = 0 := h0 (a₁ := (1:ℝ)) (a₂ := (0:ℝ)) rfl
  exact one_ne_zero h1
