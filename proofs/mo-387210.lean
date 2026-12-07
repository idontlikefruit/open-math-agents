import OMAStatements.S_mo_387210

open CategoryTheory Opposite

namespace OMA.P387210

universe u v

def unitCat : Category.{v} PUnit.{v + 2} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem part2 (C D : Type u) [Category.{v} C] [Category.{v} D] (L : C ⥤ D) (R : D ⥤ C)
    [Category.{v} PUnit.{v + 2}]
    (A : (Functor.whiskeringRight PUnit.{v + 2} C D).obj L ⊣
      (Functor.whiskeringRight PUnit.{v + 2} D C).obj R) :
    Nonempty (L ⊣ R) := by
  let tc : ∀ {c : C} {d : D}, (L.obj c ⟶ d) →
      (((Functor.whiskeringRight PUnit.{v + 2} C D).obj L).obj
        ((Functor.const PUnit.{v + 2}).obj c) ⟶ (Functor.const PUnit.{v + 2}).obj d) :=
    fun g => { app := fun _ => g, naturality := by intros; simp }
  let tc' : ∀ {c : C} {d : D}, (c ⟶ R.obj d) →
      ((Functor.const PUnit.{v + 2}).obj c ⟶
        ((Functor.whiskeringRight PUnit.{v + 2} D C).obj R).obj
          ((Functor.const PUnit.{v + 2}).obj d)) :=
    fun g => { app := fun _ => g, naturality := by intros; simp }
  have eta1 : ∀ {c : C} {d : D} (α : ((Functor.whiskeringRight PUnit.{v + 2} C D).obj L).obj
        ((Functor.const PUnit.{v + 2}).obj c) ⟶ (Functor.const PUnit.{v + 2}).obj d),
      tc (α.app PUnit.unit) = α := by
    intro c d α; ext ⟨⟩; rfl
  have eta2 : ∀ {c : C} {d : D} (α : (Functor.const PUnit.{v + 2}).obj c ⟶
        ((Functor.whiskeringRight PUnit.{v + 2} D C).obj R).obj
          ((Functor.const PUnit.{v + 2}).obj d)),
      tc' (α.app PUnit.unit) = α := by
    intro c d α; ext ⟨⟩; rfl
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun g => (A.homEquiv _ _ (tc g)).app PUnit.unit
          invFun := fun f => ((A.homEquiv _ _).symm (tc' f)).app PUnit.unit
          left_inv := fun g => by
            simp only [eta2, Equiv.symm_apply_apply]
            rfl
          right_inv := fun f => by
            simp only [eta1, Equiv.apply_symm_apply]
            rfl }
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro c' c d f g
    dsimp only [Equiv.coe_fn_symm_mk]
    have h1 : tc' (f ≫ g) = (Functor.const PUnit.{v + 2}).map f ≫ tc' g := by
      ext ⟨⟩; simp [tc']
    rw [h1, Adjunction.homEquiv_naturality_left_symm]
    simp
  · intro c d d' f g
    dsimp only [Equiv.coe_fn_mk]
    have h1 : tc (f ≫ g) = tc f ≫ (Functor.const PUnit.{v + 2}).map g := by
      ext ⟨⟩; simp [tc]
    rw [h1, Adjunction.homEquiv_naturality_right]
    simp

theorem part3 (C D : Type u) [Category.{v} C] [Category.{v} D] (L : C ⥤ D) (R : D ⥤ C)
    (A : (Functor.whiskeringLeft D C (Type v)).obj R ⊣
      (Functor.whiskeringLeft C D (Type v)).obj L) :
    Nonempty (L ⊣ R) := by
  -- the unit-like maps
  let eta : ∀ c : C, c ⟶ R.obj (L.obj c) := fun c =>
    coyonedaEquiv (A.unit.app (coyoneda.obj (op c)))
  -- the corepresenting maps
  let th : ∀ c : C, R ⋙ coyoneda.obj (op c) ⟶ coyoneda.obj (op (L.obj c)) := fun c =>
    (A.homEquiv _ _).symm (coyonedaEquiv.symm (𝟙 (L.obj c) : (L ⋙ coyoneda.obj (op (L.obj c))).obj c))
  have K1 : ∀ (c : C) {G G' : D ⥤ Type v} (α : R ⋙ coyoneda.obj (op c) ⟶ G) (β : G ⟶ G'),
      coyonedaEquiv (F := L ⋙ G') (A.homEquiv _ _ (α ≫ β)) =
        β.app (L.obj c) (coyonedaEquiv (F := L ⋙ G) (A.homEquiv _ _ α)) := by
    intro c G G' α β
    rw [Adjunction.homEquiv_naturality_right, coyonedaEquiv_comp]
    rfl
  have K2 : ∀ c : C, coyonedaEquiv (A.homEquiv _ _ (𝟙 (R ⋙ coyoneda.obj (op c)))) = eta c := by
    intro c
    simp only [eta, Adjunction.homEquiv_id]
    rfl
  have K3 : ∀ c : C, coyonedaEquiv (A.homEquiv _ _ (th c)) = 𝟙 (L.obj c) := by
    intro c
    simp only [th, Equiv.apply_symm_apply]
  have K4 : ∀ c : C, (th c).app (L.obj c) (eta c) = 𝟙 (L.obj c) := by
    intro c
    have := K1 c (𝟙 _) (th c)
    rw [K2] at this
    erw [Category.id_comp] at this
    rw [K3] at this
    exact this.symm
  have K5 : ∀ (c : C) (d : D) (f : c ⟶ R.obj d), eta c ≫ R.map ((th c).app d f) = f := by
    intro c d f
    let κ : coyoneda.obj (op (L.obj c)) ⟶ R ⋙ coyoneda.obj (op c) :=
      coyonedaEquiv.symm (eta c : (R ⋙ coyoneda.obj (op c)).obj (L.obj c))
    have hk : th c ≫ κ = 𝟙 _ := by
      apply ((A.homEquiv _ _).trans coyonedaEquiv).injective
      simp only [Equiv.trans_apply]
      rw [K1, K2, K3]
      exact Equiv.apply_symm_apply
        (coyonedaEquiv (F := R ⋙ coyoneda.obj (op c)) (X := L.obj c)) (eta c)
    have := congrArg (fun t => t.app d f) hk
    simp only [NatTrans.comp_app_apply, NatTrans.id_app, types_id_apply] at this
    refine Eq.trans ?_ this
    rfl
  have K6 : ∀ (c : C) (d : D) (g : L.obj c ⟶ d), (th c).app d (eta c ≫ R.map g) = g := by
    intro c d g
    show (th c).app d ((R ⋙ coyoneda.obj (op c)).map g (eta c)) = g
    rw [NatTrans.naturality_apply, K4]
    simp
  have K7 : ∀ (c' c : C) (f : c' ⟶ c), eta c' ≫ R.map (L.map f) = f ≫ eta c := by
    intro c' c f
    have h := congrArg (fun t => t.app c (𝟙 c)) (A.unit.naturality (coyoneda.map f.op))
    simp at h
    have h2 := map_coyonedaEquiv (A.unit.app (coyoneda.obj (op c'))) f
    simp at h2
    exact h2.trans h
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun c d =>
        { toFun := fun g => eta c ≫ R.map g
          invFun := fun f => (th c).app d f
          left_inv := fun g => K6 c d g
          right_inv := fun f => K5 c d f }
      homEquiv_naturality_left_symm := ?_
      homEquiv_naturality_right := ?_ }⟩
  · intro c' c d f g
    simp only [Equiv.coe_fn_symm_mk]
    apply (show Function.Injective (fun h : L.obj c' ⟶ d => eta c' ≫ R.map h) from
      fun x y hxy => by rw [← K6 c' d x, ← K6 c' d y]; exact congrArg _ hxy)
    simp only
    rw [K5, R.map_comp, ← Category.assoc, K7, Category.assoc, K5]
  · intro c d d' f g
    simp

end OMA.P387210

theorem OMA.solution : type_of% @OMA.S_mo_387210.main := by
  intro C D _ _ L R
  refine ⟨⟨fun ⟨adj⟩ K _ => ⟨adj.whiskerRight K⟩, fun h => ?_⟩,
    ⟨fun ⟨adj⟩ E _ => ⟨adj.whiskerLeft E⟩, fun h => ?_⟩⟩
  · letI : Category.{_} PUnit := OMA.P387210.unitCat
    exact OMA.P387210.part2 C D L R (h _).some
  · exact OMA.P387210.part3 C D L R (h (Type _)).some
