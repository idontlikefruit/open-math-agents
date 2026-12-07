import OMAStatements.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  constructor
  · intro hS A B f g _ _ _ _
    rw [isInitial_iff_isEmpty, isInitial_iff_isEmpty, isInitial_iff_isEmpty]
    constructor
    · intro hP
      by_contra h
      push_neg at h
      obtain ⟨⟨a⟩, ⟨b⟩⟩ := h
      have hU : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
      have hV : IsOpen (Set.range g) := g.isOpenMap.isOpen_range
      have ⟨_, _, ⟨a', ha'⟩, ⟨b', hb'⟩⟩ :=
        hS.isPreirreducible_univ _ _ hU hV ⟨f a, Set.mem_univ _, a, rfl⟩ ⟨g b, Set.mem_univ _, b, rfl⟩
      obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) a' b' (ha'.trans hb'.symm)
      exact hP.false z
    · rintro (hA | hB)
      · exact Function.isEmpty (pullback.fst f g)
      · exact Function.isEmpty (pullback.snd f g)
  · intro h
    refine ⟨fun U V hU hV ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦ ?_⟩
    let U' : S.Opens := ⟨U, hU⟩
    let V' : S.Opens := ⟨V, hV⟩
    have hspec := h U' V' U'.ι V'.ι
    rw [isInitial_iff_isEmpty, isInitial_iff_isEmpty, isInitial_iff_isEmpty] at hspec
    have hnot : ¬ IsEmpty (pullback U'.ι V'.ι : Scheme) := by
      rw [hspec]
      push_neg
      exact ⟨⟨⟨x, hx⟩⟩, ⟨⟨y, hy⟩⟩⟩
    rw [not_isEmpty_iff] at hnot
    obtain ⟨z⟩ := hnot
    refine ⟨(pullback.fst U'.ι V'.ι ≫ U'.ι) z, Set.mem_univ _, ?_, ?_⟩
    · exact (pullback.fst U'.ι V'.ι z).2
    · have hc : (pullback.fst U'.ι V'.ι ≫ U'.ι) z = (pullback.snd U'.ι V'.ι ≫ V'.ι) z := by
        rw [pullback.condition]
      rw [hc]
      exact (pullback.snd U'.ι V'.ι z).2
