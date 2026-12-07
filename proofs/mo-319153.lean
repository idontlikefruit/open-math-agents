import OMAStatements.S_mo_319153
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace MO319153

abbrev BB : TopCat.{0} := TopCat.of (Set.Iic (0:ℝ) ⊕ Set.Ici (0:ℝ))
abbrev RR : TopCat.{0} := TopCat.of ℝ

def piB : BB ⟶ RR := TopCat.ofHom ⟨Sum.elim (fun x => x.1) (fun x => x.1), by
  apply Continuous.sumElim <;> fun_prop⟩

abbrev AA : TopCat.{0} := TopCat.of {p : BB × BB // piB p.1 = piB p.2}

def ff : AA ⟶ BB := TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩
def gg : AA ⟶ BB := TopCat.ofHom ⟨fun p => p.1.2, by fun_prop⟩
def ss : BB ⟶ AA := TopCat.ofHom ⟨fun b => ⟨(b, b), rfl⟩, by fun_prop⟩

instance : IsReflexivePair ff gg := IsReflexivePair.mk' ss (by ext; rfl) (by ext; rfl)

lemma cond : ff ≫ piB = gg ≫ piB := by
  ext p
  exact p.2

lemma piB_inl (x : Set.Iic (0:ℝ)) : piB (Sum.inl x) = x.1 := rfl
lemma piB_inr (x : Set.Ici (0:ℝ)) : piB (Sum.inr x) = x.1 := rfl

section
variable {Z : TopCat.{0}} (s : Cofork ff gg) 

lemma eq0 (s : Cofork ff gg) :
    s.π (Sum.inl ⟨0, Set.mem_Iic.2 le_rfl⟩) = s.π (Sum.inr ⟨0, Set.mem_Ici.2 le_rfl⟩) := by
  have := congrArg (fun k => k (⟨(Sum.inl ⟨0, Set.mem_Iic.2 le_rfl⟩, Sum.inr ⟨0, Set.mem_Ici.2 le_rfl⟩), rfl⟩ : AA)) (Cofork.condition s)
  simpa [ff, gg] using this

noncomputable def descFun (s : Cofork ff gg) : ℝ → s.pt := fun x =>
  if x ≤ 0 then s.π (Sum.inl ⟨min x 0, Set.mem_Iic.2 (min_le_right x 0)⟩) else s.π (Sum.inr ⟨max x 0, Set.mem_Ici.2 (le_max_right x 0)⟩)

lemma descCont (s : Cofork ff gg) : Continuous (descFun s) := by
  have h1 : Continuous (fun x : ℝ => s.π (Sum.inl ⟨min x 0, Set.mem_Iic.2 (min_le_right x 0)⟩ : BB)) := by
    have : Continuous (fun x : ℝ => (Sum.inl ⟨min x 0, Set.mem_Iic.2 (min_le_right x 0)⟩ : BB)) := by fun_prop
    exact s.π.hom.continuous.comp this
  have h2 : Continuous (fun x : ℝ => s.π (Sum.inr ⟨max x 0, Set.mem_Ici.2 (le_max_right x 0)⟩ : BB)) := by
    have : Continuous (fun x : ℝ => (Sum.inr ⟨max x 0, Set.mem_Ici.2 (le_max_right x 0)⟩ : BB)) := by fun_prop
    exact s.π.hom.continuous.comp this
  unfold descFun
  refine Continuous.if_le h1 h2 continuous_id continuous_const ?_
  intro x hx
  have hx' : x = 0 := hx
  subst hx'
  simpa using eq0 s


lemma descFun_inl (s : Cofork ff gg) (x : Set.Iic (0:ℝ)) : descFun s x.1 = s.π (Sum.inl x) := by
  rw [descFun, if_pos (show (x.1:ℝ) ≤ 0 from x.2)]
  congr 2
  exact Subtype.ext (min_eq_left x.2)

lemma descFun_inr (s : Cofork ff gg) (x : Set.Ici (0:ℝ)) : descFun s x.1 = s.π (Sum.inr x) := by
  by_cases h : x.1 ≤ 0
  · have hx0 : x.1 = 0 := le_antisymm h x.2
    rw [descFun, if_pos h]
    have : s.π (Sum.inl ⟨min x.1 0, Set.mem_Iic.2 (min_le_right x.1 0)⟩) = s.π (Sum.inl ⟨0, Set.mem_Iic.2 le_rfl⟩) := by
      congr 2
      exact Subtype.ext (by simp [hx0])
    rw [this, eq0 s]
    congr 2
    exact Subtype.ext hx0.symm
  · rw [descFun, if_neg h]
    congr 2
    exact Subtype.ext (max_eq_left x.2)

end

noncomputable def cc : Cofork ff gg := Cofork.ofπ piB cond

noncomputable def isCol : IsColimit cc :=
  Cofork.IsColimit.mk cc (fun s => TopCat.ofHom ⟨descFun s, descCont s⟩)
    (by
      intro s
      ext b
      rcases b with x | x
      · exact descFun_inl s x
      · exact descFun_inr s x)
    (by
      intro s m hm
      apply ConcreteCategory.hom_ext
      intro (x : ℝ)
      have key : ∀ b : BB, m (piB b) = s.π b := fun b => by
        have := congrArg (fun k => k b) hm
        exact this
      show m x = descFun s x
      by_cases h : x ≤ 0
      · have := key (Sum.inl ⟨x, h⟩)
        rw [piB_inl] at this
        rw [this]
        exact (descFun_inl s ⟨x, h⟩).symm
      · have hx : 0 ≤ x := le_of_lt (not_le.1 h)
        have := key (Sum.inr ⟨x, hx⟩)
        rw [piB_inr] at this
        rw [this]
        exact (descFun_inr s ⟨x, hx⟩).symm)


open Opposite in
theorem noPres : ¬ PreservesColimit (parallelPair ff gg) TopCat.toSSet := by
  intro hP
  let F : TopCat.{0} ⥤ Type := TopCat.toSSet ⋙ (evaluation SimplexCategoryᵒᵖ (Type)).obj (op (SimplexCategory.mk 1))
  have : PreservesColimit (parallelPair ff gg) F := inferInstance
  have hc := isColimitOfPreserves F isCol
  let γ : C(stdSimplex ℝ (Fin ((SimplexCategory.mk 1).len + 1)), RR) :=
    ⟨fun p => (p : Fin 2 → ℝ) 1 - 1 / 2,
      Continuous.sub ((continuous_apply 1).comp continuous_subtype_val) continuous_const⟩
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc ((TopCat.toSSetObjEquiv RR (op (SimplexCategory.mk 1))).symm γ)
  have key : ∃ y' : (TopCat.toSSet.obj BB).obj (op (SimplexCategory.mk 1)),
      (TopCat.toSSet.map piB).app (op (SimplexCategory.mk 1)) y' =
        (TopCat.toSSetObjEquiv RR (op (SimplexCategory.mk 1))).symm γ := by
    cases j
    · refine ⟨(TopCat.toSSet.map ff).app (op (SimplexCategory.mk 1)) y, ?_⟩
      rw [← hy]
      rfl
    · exact ⟨y, hy⟩
  obtain ⟨y', hy'⟩ := key
  let h : C(stdSimplex ℝ (Fin ((SimplexCategory.mk 1).len + 1)), BB) := TopCat.toSSetObjEquiv BB _ y'
  have hp : ∀ p, piB (h p) = (p : Fin 2 → ℝ) 1 - 1 / 2 := fun p => by
    have := congrArg (fun z => TopCat.toSSetObjEquiv RR (op (SimplexCategory.mk 1)) z p) hy'
    exact this
  let p0 : stdSimplex ℝ (Fin 2) := stdSimplex.vertex (S := ℝ) (0 : Fin 2)
  let p1 : stdSimplex ℝ (Fin 2) := stdSimplex.vertex (S := ℝ) (1 : Fin 2)
  have v0 : (p0 : Fin 2 → ℝ) 1 = 0 := by simp [p0, stdSimplex.vertex_coe]
  have v1 : (p1 : Fin 2 → ℝ) 1 = 1 := by simp [p1, stdSimplex.vertex_coe]
  let U : Set (stdSimplex ℝ (Fin 2)) := h ⁻¹' (Set.range (@Sum.inl (Set.Iic (0:ℝ)) (Set.Ici (0:ℝ))))
  have hU : IsClopen U := ⟨isClosed_range_inl.preimage h.continuous, isOpen_range_inl.preimage h.continuous⟩
  have h0 : p0 ∈ U := by
    have e := hp p0
    show h p0 ∈ Set.range (@Sum.inl (Set.Iic (0:ℝ)) (Set.Ici (0:ℝ)))
    rcases hh : h p0 with x | x
    · exact ⟨x, rfl⟩
    · rw [hh] at e
      have e2 : (x : ℝ) = (p0 : Fin 2 → ℝ) 1 - 1 / 2 := e
      have hx : 0 ≤ (x : ℝ) := x.2
      rw [v0] at e2
      linarith
  have h1 : p1 ∉ U := by
    intro hm
    obtain ⟨x, hx⟩ := hm
    have e := hp p1
    rw [← hx] at e
    have e2 : (x : ℝ) = (p1 : Fin 2 → ℝ) 1 - 1 / 2 := e
    have hx' : (x : ℝ) ≤ 0 := x.2
    rw [v1] at e2
    linarith
  rcases isClopen_iff.1 hU with hE | hE
  · exact (hE ▸ h0 : p0 ∈ (∅ : Set _))
  · exact h1 (hE ▸ Set.mem_univ p1)

end MO319153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro H
  exact MO319153.noPres (H _ _ MO319153.ff MO319153.gg inferInstance)
