import OMAStatements.S_mo_488962

namespace OMA.P_mo_488962

open OMA.S_mo_488962

private abbrev Q3 := Fin 3 → Bool

private def toInt (v : Q3) : Voxel := fun i => if v i then 2 else 1

private def nearFace (v : Q3) (i : Fin 3) : Voxel :=
  Function.update (toInt v) i (if v i then 3 else 0)

private def coreEmbed : Q3 ⊕ (Q3 × Fin 3) → Voxel
  | .inl v => toInt v
  | .inr (v, i) => nearFace v i

private lemma coreEmbed_inj : Function.Injective coreEmbed := by
  intro a b h
  revert a b h
  decide

private def coreSet : Finset Voxel :=
  Finset.univ.image coreEmbed

private abbrev EdgeVoxel := {x : Voxel // x ∉ coreSet}

private lemma coreSet_card : coreSet.card = 32 := by
  rw [coreSet, Finset.card_image_of_injective _ coreEmbed_inj]
  decide

private lemma edgeVoxel_card : Fintype.card EdgeVoxel = 32 := by
  have h : Fintype.card Voxel = 64 := by decide
  rw [Fintype.card_subtype_compl, h, Fintype.card_coe, coreSet_card]

private def voxelOfSum : Q3 ⊕ (Q3 × Fin 3) ⊕ EdgeVoxel → Voxel
  | .inl v => toInt v
  | .inr (.inl (v, i)) => nearFace v i
  | .inr (.inr e) => e.1

private lemma voxelOfSum_bijective : Function.Bijective voxelOfSum := by
  constructor
  · intro a b hab
    cases a with
    | inl v =>
      cases b with
      | inl w =>
        congr 1
        exact Sum.inl.inj (coreEmbed_inj hab)
      | inr b =>
        cases b with
        | inl p =>
          have : Sum.inl v = Sum.inr p := coreEmbed_inj hab
          cases this
        | inr e =>
          exfalso
          apply e.2
          dsimp only [voxelOfSum] at hab
          rw [← hab]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl v))
    | inr a =>
      cases a with
      | inl p =>
        cases b with
        | inl w =>
          have : Sum.inr p = Sum.inl w := coreEmbed_inj hab
          cases this
        | inr b =>
          cases b with
          | inl q =>
            congr 1
            congr 1
            exact Sum.inr.inj (coreEmbed_inj hab)
          | inr e =>
            exfalso
            apply e.2
            dsimp only [voxelOfSum] at hab
            rw [← hab]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr p))
      | inr e =>
        cases b with
        | inl w =>
          exfalso
          apply e.2
          dsimp only [voxelOfSum] at hab
          rw [hab]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl w))
        | inr b =>
          cases b with
          | inl q =>
            exfalso
            apply e.2
            dsimp only [voxelOfSum] at hab
            rw [hab]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inr q))
          | inr e' =>
            congr 1
            congr 1
            exact Subtype.ext hab
  · intro x
    by_cases hx : x ∈ coreSet
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hx
      cases p with
      | inl v => exact ⟨.inl v, hp⟩
      | inr q => exact ⟨.inr (.inl q), hp⟩
    · exact ⟨.inr (.inr ⟨x, hx⟩), rfl⟩

private noncomputable def voxelEquiv : Q3 ⊕ (Q3 × Fin 3) ⊕ EdgeVoxel ≃ Voxel :=
  Equiv.ofBijective voxelOfSum voxelOfSum_bijective

private noncomputable def fillingEquiv :
    Filling ≃ (Q3 → Bool) × (Q3 × Fin 3 → Bool) × (EdgeVoxel → Bool) where
  toFun f := (fun v => f (toInt v), fun p => f (nearFace p.1 p.2), fun e => f e.1)
  invFun t x :=
    match voxelEquiv.symm x with
    | .inl v => t.1 v
    | .inr (.inl p) => t.2.1 p
    | .inr (.inr e) => t.2.2 e
  left_inv f := by
    funext x
    dsimp only
    have hx : voxelOfSum (voxelEquiv.symm x) = x := voxelEquiv.apply_symm_apply x
    cases h : voxelEquiv.symm x with
    | inl v =>
      rw [h] at hx
      exact congrArg f hx
    | inr r =>
      cases r with
      | inl p =>
        rw [h] at hx
        exact congrArg f hx
      | inr e =>
        rw [h] at hx
        exact congrArg f hx
  right_inv t := by
    rcases t with ⟨y, b, e⟩
    ext x
    · have hs : voxelEquiv.symm (toInt x) = .inl x := voxelEquiv.symm_apply_apply (.inl x)
      dsimp only
      rw [hs]
    · have hs : voxelEquiv.symm (nearFace x.1 x.2) = .inr (.inl x) :=
        voxelEquiv.symm_apply_apply (.inr (.inl x))
      dsimp only
      rw [hs]
    · have hs : voxelEquiv.symm x.1 = .inr (.inr x) :=
        voxelEquiv.symm_apply_apply (.inr (.inr x))
      dsimp only
      rw [hs]

private lemma surface_boundary (f : Filling) (x : Voxel) (h : ∃ i : Fin 3, x i = 0 ∨ x i = 3) :
    surface f x = f x := by
  obtain ⟨i, hi⟩ := h
  unfold surface
  classical
  have hc : Clear f x i (decide (x i = 3)) := by
    intro a ha
    rcases hi with h0 | h3
    · rw [h0] at ha
      simp only [Fin.reduceEq, decide_false, Bool.false_eq_true, ↓reduceIte] at ha
      exact absurd ha (Fin.not_lt_zero a)
    · rw [h3] at ha
      simp only [decide_true, ↓reduceIte] at ha
      omega
  cases hfx : f x
  · simp
  · simp only [decide_eq_true_eq, true_and]
    exact ⟨i, decide (x i = 3), hc⟩

private lemma edge_is_boundary (e : EdgeVoxel) : ∃ i : Fin 3, e.1 i = 0 ∨ e.1 i = 3 := by
  have h : ∀ x : Voxel, x ∉ coreSet → ∃ i : Fin 3, x i = 0 ∨ x i = 3 := by
    decide
  exact h e.1 e.2

private lemma nearFace_is_boundary (v : Q3) (i : Fin 3) :
    ∃ j : Fin 3, nearFace v i j = 0 ∨ nearFace v i j = 3 := by
  refine ⟨i, ?_⟩
  simp only [nearFace, Function.update_self]
  cases v i <;> simp

private def visInt (b : Q3 × Fin 3 → Bool) (y : Q3 → Bool) : Q3 → Bool :=
  fun v => y v && decide (∃ i : Fin 3,
    b (v, i) = false ∨
    (y (Function.update v i (!v i)) = false ∧ b (Function.update v i (!v i), i) = false))

private lemma clear_near_iff (b : Bool) (a : Fin 4) :
    (if b then (if b then (2 : Fin 4) else 1) < a else a < (if b then 2 else 1)) ↔
      a = (if b then 3 else 0) := by
  revert b a
  decide

private lemma clear_far_iff (b : Bool) (a : Fin 4) :
    (if !b then (if b then (2 : Fin 4) else 1) < a else a < (if b then 2 else 1)) ↔
      a = (if !b then 2 else 1) ∨ a = (if !b then 3 else 0) := by
  revert b a
  decide

private lemma update_toInt_mid (v : Q3) (i : Fin 3) :
    Function.update (toInt v) i (if !v i then 2 else 1) = toInt (Function.update v i (!v i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [toInt]
  · simp [Function.update_of_ne hj, toInt]

private lemma update_toInt_far (v : Q3) (i : Fin 3) :
    Function.update (toInt v) i (if !v i then 3 else 0) = nearFace (Function.update v i (!v i)) i := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [nearFace]
  · simp [nearFace, Function.update_of_ne hj, toInt]

private lemma clear_toInt_iff (f : Filling) (v : Q3) (i : Fin 3) (high : Bool) :
    Clear f (toInt v) i high ↔
      ((high = v i ∧ f (nearFace v i) = false) ∨
       (high = !v i ∧ f (toInt (Function.update v i (!v i))) = false ∧
         f (nearFace (Function.update v i (!v i)) i) = false)) := by
  unfold Clear
  have hvi : toInt v i = if v i then (2 : Fin 4) else 1 := rfl
  rcases eq_or_ne high (v i) with hsame | hdiff
  · subst hsame
    have hne : ¬ (v i = !v i) := by cases v i <;> decide
    simp only [true_and, hne, false_and, or_false]
    constructor
    · intro h
      have ha := h (if v i then 3 else 0) ((clear_near_iff (v i) _).mpr rfl)
      simpa [nearFace] using ha
    · intro h a ha
      have ha' := (clear_near_iff (v i) a).mp (by simpa [hvi] using ha)
      subst ha'
      simpa [nearFace] using h
  · have hnot : high = !v i := by
      cases h1 : high <;> cases h2 : v i <;> simp_all
    subst hnot
    have hne : ¬ ((!v i) = v i) := by cases v i <;> decide
    simp only [hne, false_and, true_and, false_or]
    constructor
    · intro h
      have hm := h (if !v i then 2 else 1) ((clear_far_iff (v i) _).mpr (.inl rfl))
      have hf := h (if !v i then 3 else 0) ((clear_far_iff (v i) _).mpr (.inr rfl))
      rw [update_toInt_mid] at hm
      rw [update_toInt_far] at hf
      exact ⟨hm, hf⟩
    · intro ⟨hm, hf⟩ a ha
      rcases (clear_far_iff (v i) a).mp (by simpa [hvi] using ha) with rfl | rfl
      · rwa [update_toInt_mid]
      · rwa [update_toInt_far]

private lemma surface_toInt (f : Filling) (v : Q3) :
    surface f (toInt v) =
      visInt (fun p => f (nearFace p.1 p.2)) (fun w => f (toInt w)) v := by
  by_cases hfv : f (toInt v) = true
  · have h1 : surface f (toInt v) = true ↔ ∃ i high, Clear f (toInt v) i high := by
      simp [surface, hfv]
    have h2 : visInt (fun p => f (nearFace p.1 p.2)) (fun w => f (toInt w)) v = true ↔
        ∃ i : Fin 3, f (nearFace v i) = false ∨
          (f (toInt (Function.update v i (!v i))) = false ∧
            f (nearFace (Function.update v i (!v i)) i) = false) := by
      simp [visInt, hfv]
    apply Bool.eq_iff_iff.mpr
    rw [h1, h2]
    constructor
    · rintro ⟨i, high, hc⟩
      refine ⟨i, ?_⟩
      rcases (clear_toInt_iff f v i high).mp hc with ⟨_, h⟩ | ⟨_, ha, hb⟩
      · exact .inl h
      · exact .inr ⟨ha, hb⟩
    · rintro ⟨i, h | ⟨ha, hb⟩⟩
      · exact ⟨i, v i, (clear_toInt_iff f v i (v i)).mpr (.inl ⟨rfl, h⟩)⟩
      · exact ⟨i, !v i, (clear_toInt_iff f v i (!v i)).mpr (.inr ⟨rfl, ha, hb⟩)⟩
  · have hfv' : f (toInt v) = false := Bool.eq_false_iff.mpr hfv
    simp [surface, visInt, hfv']

private lemma fillingEquiv_surface (f : Filling) :
    fillingEquiv (surface f) =
      (visInt (fillingEquiv f).2.1 (fillingEquiv f).1,
       (fillingEquiv f).2.1,
       (fillingEquiv f).2.2) := by
  ext v
  · exact surface_toInt f v
  · exact surface_boundary f (nearFace v.1 v.2) (nearFace_is_boundary v.1 v.2)
  · exact surface_boundary f v.1 (edge_is_boundary v)

private lemma visInt_idem (b : Q3 × Fin 3 → Bool) (y : Q3 → Bool) :
    visInt b (visInt b y) = visInt b y := by
  funext v
  dsimp only [visInt]
  cases hy : y v
  · simp
  · simp only [Bool.true_and]
    by_cases hv : ∃ i : Fin 3, b (v, i) = false ∨
        (y (Function.update v i (!v i)) = false ∧ b (Function.update v i (!v i), i) = false)
    · have hdt : decide (∃ i : Fin 3, b (v, i) = false ∨
          (y (Function.update v i (!v i)) = false ∧ b (Function.update v i (!v i), i) = false)) = true :=
        decide_eq_true hv
      rw [hdt, Bool.true_and]
      apply decide_eq_true
      obtain ⟨i, hi | ⟨h1, h2⟩⟩ := hv
      · exact ⟨i, .inl hi⟩
      · refine ⟨i, .inr ⟨?_, h2⟩⟩
        simp [h1]
    · have hdf : decide (∃ i : Fin 3, b (v, i) = false ∨
          (y (Function.update v i (!v i)) = false ∧ b (Function.update v i (!v i), i) = false)) = false :=
        decide_eq_false hv
      rw [hdf]
      rfl

private lemma range_surface_eq :
    Set.range (fun t : (Q3 → Bool) × (Q3 × Fin 3 → Bool) × (EdgeVoxel → Bool) =>
      (visInt t.2.1 t.1, t.2.1, t.2.2)) =
    {q | visInt q.2.1 q.1 = q.1} := by
  ext ⟨y, b, e⟩
  constructor
  · rintro ⟨⟨y₀, b₀, e₀⟩, h⟩
    cases h
    exact visInt_idem b₀ y₀
  · intro h
    have h' : visInt b y = y := h
    exact ⟨⟨y, b, e⟩, by simp [h']⟩

private abbrev GoodPair : Type :=
  {p : (Q3 → Bool) × (Q3 × Fin 3 → Bool) // visInt p.2 p.1 = p.1}

private def bits (y : Q3 → Bool) (v : Q3) : Finset (Q3 × Fin 3) :=
  (Finset.univ.image fun i : Fin 3 => (v, i)) ∪
    ((Finset.univ.filter fun i : Fin 3 => y (Function.update v i (!v i)) = false).image
      fun i : Fin 3 => (Function.update v i (!v i), i))

private lemma visInt_eq_iff (b : Q3 × Fin 3 → Bool) (y : Q3 → Bool) :
    visInt b y = y ↔ ∀ v : Q3, y v = true → ∃ p ∈ bits y v, b p = false := by
  constructor
  · intro h v hv
    have hv' := congrFun h v
    dsimp only [visInt] at hv'
    rw [hv, Bool.true_and, decide_eq_true_iff] at hv'
    obtain ⟨i, hi | ⟨h1, h2⟩⟩ := hv'
    · refine ⟨(v, i), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩
    · refine ⟨(Function.update v i (!v i), i), Finset.mem_union_right _ ?_, h2⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
  · intro h
    funext v
    dsimp only [visInt]
    cases hv : y v
    · rfl
    · rw [Bool.true_and, decide_eq_true_iff]
      obtain ⟨p, hp, hbp⟩ := h v hv
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp1
        exact ⟨i, .inl hbp⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
        exact ⟨i, .inr ⟨(Finset.mem_filter.mp hi).2, hbp⟩⟩

private lemma update_flip_inj (i : Fin 3) {v₁ v₂ : Q3}
    (h : Function.update v₁ i (!v₁ i) = Function.update v₂ i (!v₂ i)) : v₁ = v₂ := by
  have hi := congrFun h i
  simp only [Function.update_self, Bool.not_inj_iff] at hi
  funext j
  by_cases hj : j = i
  · exact hj ▸ hi
  · have hj' := congrFun h j
    simpa [Function.update_of_ne hj] using hj'

private lemma bits_disjoint (y : Q3 → Bool) {v₁ v₂ : Q3}
    (hv₁ : y v₁ = true) (hv₂ : y v₂ = true) (hne : v₁ ≠ v₂) :
    Disjoint (bits y v₁) (bits y v₂) := by
  rw [Finset.disjoint_left]
  intro ⟨w, j⟩ h1 h2
  rcases Finset.mem_union.mp h1 with h1a | h1b <;>
    rcases Finset.mem_union.mp h2 with h2a | h2b
  · obtain ⟨i₁, _, e1⟩ := Finset.mem_image.mp h1a
    obtain ⟨i₂, _, e2⟩ := Finset.mem_image.mp h2a
    have hw1 : v₁ = w := (Prod.ext_iff.mp e1).1
    have hw2 : v₂ = w := (Prod.ext_iff.mp e2).1
    exact hne (hw1.trans hw2.symm)
  · obtain ⟨i₁, _, e1⟩ := Finset.mem_image.mp h1a
    obtain ⟨i₂, hi₂, e2⟩ := Finset.mem_image.mp h2b
    have hw1 : v₁ = w := (Prod.ext_iff.mp e1).1
    have hw2 : Function.update v₂ i₂ (!v₂ i₂) = w := (Prod.ext_iff.mp e2).1
    have hf : y w = false := hw2 ▸ (Finset.mem_filter.mp hi₂).2
    rw [← hw1, hv₁] at hf
    cases hf
  · obtain ⟨i₁, hi₁, e1⟩ := Finset.mem_image.mp h1b
    obtain ⟨i₂, _, e2⟩ := Finset.mem_image.mp h2a
    have hw1 : Function.update v₁ i₁ (!v₁ i₁) = w := (Prod.ext_iff.mp e1).1
    have hw2 : v₂ = w := (Prod.ext_iff.mp e2).1
    have hf : y w = false := hw1 ▸ (Finset.mem_filter.mp hi₁).2
    rw [← hw2, hv₂] at hf
    cases hf
  · obtain ⟨i₁, _, e1⟩ := Finset.mem_image.mp h1b
    obtain ⟨i₂, _, e2⟩ := Finset.mem_image.mp h2b
    have e12 := e1.trans e2.symm
    obtain ⟨hw, hij⟩ := Prod.ext_iff.mp e12
    subst hij
    exact hne (update_flip_inj i₁ hw)

private lemma bits_card (y : Q3 → Bool) {v : Q3} (hv : y v = true) :
    (bits y v).card = 3 + (Finset.univ.filter fun i : Fin 3 => y (Function.update v i (!v i)) = false).card := by
  unfold bits
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp h).2),
      Finset.card_image_of_injective _ (fun i j h => (Prod.ext_iff.mp h).2)]
    simp
  · rw [Finset.disjoint_left]
    intro ⟨w, j⟩ h1 h2
    obtain ⟨i₁, _, e1⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, e2⟩ := Finset.mem_image.mp h2
    have hw1 : v = w := (Prod.ext_iff.mp e1).1
    have hw2 : Function.update v i₂ (!v i₂) = w := (Prod.ext_iff.mp e2).1
    have hf : y w = false := hw2 ▸ (Finset.mem_filter.mp hi₂).2
    rw [← hw1, hv] at hf
    cases hf

private lemma card_sub_filter {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (k : Finset ι) (S : ι → Finset α)
    (hsub : ∀ v ∈ k, S v ⊆ U)
    (hdisj : ∀ v₁ ∈ k, ∀ v₂ ∈ k, v₁ ≠ v₂ → Disjoint (S v₁) (S v₂)) :
    Nat.card {b : U → Bool // ∀ v ∈ k, ∃ p : U, p.1 ∈ S v ∧ b p = false} =
      2 ^ (U.card - ∑ v ∈ k, (S v).card) * ∏ v ∈ k, (2 ^ (S v).card - 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  induction k using Finset.induction generalizing U with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty,
      Nat.sub_zero, Finset.prod_empty, mul_one]
    have hcard : Fintype.card {b : U → Bool // True} = Fintype.card (U → Bool) :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
    rw [hcard, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  | insert v k hvk ih =>
    have hvsub : S v ⊆ U := hsub v (Finset.mem_insert_self v k)
    have hUdisj : ∀ u ∈ k, Disjoint (S u) (S v) := fun u hu =>
      hdisj u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_self v k) (fun h => hvk (h ▸ hu))
    have hksub : ∀ u ∈ k, S u ⊆ U \ S v := fun u hu p hp =>
      Finset.mem_sdiff.mpr ⟨hsub u (Finset.mem_insert_of_mem hu) hp,
        Finset.disjoint_left.mp (hUdisj u hu) hp⟩
    have hkdisj : ∀ v₁ ∈ k, ∀ v₂ ∈ k, v₁ ≠ v₂ → Disjoint (S v₁) (S v₂) := fun v₁ hv₁ v₂ hv₂ =>
      hdisj v₁ (Finset.mem_insert_of_mem hv₁) v₂ (Finset.mem_insert_of_mem hv₂)
    let splitEquiv : (U → Bool) ≃ ((S v → Bool) × ((U \ S v : Finset α) → Bool)) :=
      { toFun := fun b =>
          (fun p => b ⟨p.1, hvsub p.2⟩, fun p => b ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
        invFun := fun ⟨b₁, b₂⟩ p =>
          if hp : p.1 ∈ S v then b₁ ⟨p.1, hp⟩ else b₂ ⟨p.1, Finset.mem_sdiff.mpr ⟨p.2, hp⟩⟩
        left_inv := fun b => by
          funext p
          by_cases hp : p.1 ∈ S v <;> simp [hp]
        right_inv := fun ⟨b₁, b₂⟩ => by
          ext p
          · simp [p.2]
          · have hp : p.1 ∉ S v := (Finset.mem_sdiff.mp p.2).2
            simp [hp] }
    let subEquiv :
        {b : U → Bool // ∀ u ∈ insert v k, ∃ p : U, p.1 ∈ S u ∧ b p = false} ≃
          {b₁ : S v → Bool // ∃ p : S v, b₁ p = false} ×
          {b₂ : (U \ S v : Finset α) → Bool //
            ∀ u ∈ k, ∃ p : (U \ S v : Finset α), p.1 ∈ S u ∧ b₂ p = false} :=
      { toFun := fun ⟨b, hb⟩ =>
          (⟨(splitEquiv b).1, by
            obtain ⟨p, hp, hbp⟩ := hb v (Finset.mem_insert_self v k)
            exact ⟨⟨p.1, hp⟩, hbp⟩⟩,
           ⟨(splitEquiv b).2, by
            intro u hu
            obtain ⟨p, hp, hbp⟩ := hb u (Finset.mem_insert_of_mem hu)
            exact ⟨⟨p.1, hksub u hu hp⟩, hp, hbp⟩⟩)
        invFun := fun ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ =>
          ⟨splitEquiv.symm (b₁, b₂), by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · obtain ⟨p, hp⟩ := hb₁
              refine ⟨⟨p.1, hvsub p.2⟩, p.2, ?_⟩
              simp [splitEquiv, p.2, hp]
            · obtain ⟨p, hp, hbp⟩ := hb₂ u hu'
              refine ⟨⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩, hp, ?_⟩
              have hnp : p.1 ∉ S v := (Finset.mem_sdiff.mp p.2).2
              simp [splitEquiv, hnp, hbp]⟩
        left_inv := fun ⟨b, hb⟩ => by
          ext p
          exact congrFun (splitEquiv.left_inv b) p
        right_inv := fun ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ => by
          ext p
          · simp [splitEquiv]
          · have hnp : p.1 ∉ S v := (Finset.mem_sdiff.mp p.2).2
            simp [splitEquiv, hnp] }
    have hfactor1 : Fintype.card {b₁ : S v → Bool // ∃ p : S v, b₁ p = false} = 2 ^ (S v).card - 1 := by
      have hcomp : Fintype.card {b₁ : S v → Bool // ∀ p : S v, b₁ p = true} = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => true, fun _ => rfl⟩, fun ⟨b₁, hb₁⟩ => by ext p; exact hb₁ p⟩
      have hcompl := Fintype.card_subtype_compl (fun b₁ : S v → Bool => ∀ p : S v, b₁ p = true)
      have htot : Fintype.card (S v → Bool) = 2 ^ (S v).card := by
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
      have hcongr : Fintype.card {b₁ : S v → Bool // ∃ p : S v, b₁ p = false} =
          Fintype.card {b₁ : S v → Bool // ¬ ∀ p : S v, b₁ p = true} := by
        apply Fintype.card_congr
        refine Equiv.subtypeEquivRight ?_
        intro b₁
        simp
      rw [hcongr, hcompl, htot, hcomp]
    have hfactor2 := ih (U \ S v) hksub hkdisj
    rw [Fintype.card_congr subEquiv, Fintype.card_prod, hfactor1, hfactor2]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hvsub, Finset.sum_insert hvk, Finset.prod_insert hvk]
    rw [Nat.sub_sub]
    ring

private lemma card_good_fixed_y (y : Q3 → Bool) :
    Nat.card {b : Q3 × Fin 3 → Bool // visInt b y = y} =
      2 ^ (24 - ∑ v ∈ Finset.univ.filter (fun v => y v = true), (bits y v).card) *
        ∏ v ∈ Finset.univ.filter (fun v => y v = true), (2 ^ (bits y v).card - 1) := by
  let U : Finset (Q3 × Fin 3) := Finset.univ
  let e1 : {b : Q3 × Fin 3 → Bool // visInt b y = y} ≃
      {b : U → Bool //
        ∀ v ∈ Finset.univ.filter (fun v => y v = true),
          ∃ p : U, p.1 ∈ bits y v ∧ b p = false} :=
    { toFun := fun ⟨b, hb⟩ =>
        ⟨fun p => b p.1, by
          intro v hv
          obtain ⟨p, hp, hbp⟩ := (visInt_eq_iff b y).mp hb v (Finset.mem_filter.mp hv).2
          exact ⟨⟨p, Finset.mem_univ p⟩, hp, hbp⟩⟩
      invFun := fun ⟨b, hb⟩ =>
        ⟨fun p => b ⟨p, Finset.mem_univ p⟩, by
          rw [visInt_eq_iff]
          intro v hv
          obtain ⟨p, hp, hbp⟩ := hb v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
          exact ⟨p.1, hp, hbp⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e1]
  have h := card_sub_filter U
    (Finset.univ.filter fun v => y v = true) (bits y)
    (fun v _ => Finset.subset_univ _)
    (fun v₁ hv₁ v₂ hv₂ hne =>
      bits_disjoint y (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 hne)
  have h24 : U.card = 24 := by decide
  rwa [h24] at h

private lemma testBit_eq_div_mod (m k : ℕ) :
    Nat.testBit m k = decide ((m / 2 ^ k) % 2 = 1) := by
  induction k generalizing m with
  | zero => simp [Nat.testBit_zero]
  | succ k ih =>
    rw [Nat.testBit_succ, ih (m / 2), Nat.div_div_eq_div_mul, pow_succ']

private def pack8 (f : Fin 8 → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * (
  (if f 1 then 1 else 0) + 2 * (
  (if f 2 then 1 else 0) + 2 * (
  (if f 3 then 1 else 0) + 2 * (
  (if f 4 then 1 else 0) + 2 * (
  (if f 5 then 1 else 0) + 2 * (
  (if f 6 then 1 else 0) + 2 * ((if f 7 then 1 else 0) + 2 * 0)))))))

private lemma pack8_lt (f : Fin 8 → Bool) : pack8 f < 256 := by
  dsimp only [pack8]
  have hb : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  have h0 := hb (f 0); have h1 := hb (f 1); have h2 := hb (f 2); have h3 := hb (f 3)
  have h4 := hb (f 4); have h5 := hb (f 5); have h6 := hb (f 6); have h7 := hb (f 7)
  linarith

private lemma testBit_two_mul_add_zero (b : Bool) (q : ℕ) :
    Nat.testBit ((if b then 1 else 0) + 2 * q) 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp

private lemma testBit_two_mul_add_succ (b : Bool) (q k : ℕ) :
    Nat.testBit ((if b then 1 else 0) + 2 * q) (k + 1) = Nat.testBit q k := by
  rw [Nat.testBit_succ]
  have hdiv : ((if b then 1 else 0) + 2 * q) / 2 = q := by
    cases b
    · simp
    · simp; omega
  rw [hdiv]

private lemma testBit_two_mul_add_pos (b : Bool) (q k : ℕ) (hk : 1 ≤ k) :
    Nat.testBit ((if b then 1 else 0) + 2 * q) k = Nat.testBit q (k - 1) := by
  cases k with
  | zero => omega
  | succ k => exact testBit_two_mul_add_succ b q k

private lemma testBit_pack8 (f : Fin 8 → Bool) (i : Fin 8) :
    Nat.testBit (pack8 f) i.1 = f i := by
  fin_cases i
  · exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; rw [testBit_two_mul_add_pos _ _ _ (by decide)]; exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _
  · dsimp only [pack8]; repeat (rw [testBit_two_mul_add_pos _ _ _ (by decide)]; simp only [Nat.reduceSub])
    exact testBit_two_mul_add_zero _ _

private def maskToQ3Fun (m : ℕ) : Q3 → Bool :=
  fun v => Nat.testBit m ((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0))

private def q3FunToMask (y : Q3 → Bool) : Fin 256 :=
  ⟨pack8 (fun i => y (fun k => Nat.testBit i.1 k.1)), pack8_lt _⟩

private lemma q3Index_bit_lt (v : Q3) :
    (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) < 8 := by
  cases v 0 <;> cases v 1 <;> cases v 2 <;> simp

private lemma q3Index_roundtrip (i : Fin 8) :
    (if Nat.testBit i.1 0 then 1 else 0) +
      (if Nat.testBit i.1 1 then 2 else 0) +
      (if Nat.testBit i.1 2 then 4 else 0) = i.1 := by
  fin_cases i <;> decide

private lemma q3Fun_roundtrip (v : Q3) :
    (fun k : Fin 3 =>
      Nat.testBit ((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) k.1) = v := by
  have h : ∀ v : Q3, (fun k : Fin 3 =>
      Nat.testBit ((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) k.1) = v := by
    decide
  exact h v

private lemma q3MaskEquiv_left (y : Q3 → Bool) :
    maskToQ3Fun (q3FunToMask y).1 = y := by
  funext v
  dsimp only [maskToQ3Fun, q3FunToMask]
  let idx : Fin 8 := ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0),
    q3Index_bit_lt v⟩
  change Nat.testBit (pack8 (fun i => y (fun k => Nat.testBit i.1 k.1))) idx.1 = y v
  rw [testBit_pack8, q3Fun_roundtrip v]

private lemma q3MaskEquiv_right (m : Fin 256) :
    q3FunToMask (maskToQ3Fun m.1) = m := by
  apply Fin.ext
  dsimp only [q3FunToMask, maskToQ3Fun]
  have h1 : (fun i : Fin 8 => Nat.testBit m.1
      ((if Nat.testBit i.1 0 then 1 else 0) +
       (if Nat.testBit i.1 1 then 2 else 0) +
       (if Nat.testBit i.1 2 then 4 else 0))) =
      fun i : Fin 8 => Nat.testBit m.1 i.1 := by
    funext i
    rw [q3Index_roundtrip i]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h1]
  dsimp only [pack8]
  simp only [testBit_eq_div_mod, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hm : m.1 < 256 := m.2
  have bit_decomp : ∀ k : ℕ, (if decide (k % 2 = 1) then 1 else 0) + 2 * (k / 2) = k := fun k => by
    by_cases h : k % 2 = 1 <;> simp [h] <;> omega
  have hpow0 : (2 ^ 0 : ℕ) = 1 := rfl
  have hpow1 : (2 ^ 1 : ℕ) = 2 := rfl
  have hpow2 : (2 ^ 2 : ℕ) = 4 := rfl
  have hpow3 : (2 ^ 3 : ℕ) = 8 := rfl
  have hpow4 : (2 ^ 4 : ℕ) = 16 := rfl
  have hpow5 : (2 ^ 5 : ℕ) = 32 := rfl
  have hpow6 : (2 ^ 6 : ℕ) = 64 := rfl
  have hpow7 : (2 ^ 7 : ℕ) = 128 := rfl
  change (if decide (m.1 / 2 ^ 0 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 1 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 2 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 3 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 4 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 5 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 6 % 2 = 1) then 1 else 0) + 2 * (
    (if decide (m.1 / 2 ^ 7 % 2 = 1) then 1 else 0) + 2 * 0))))))) = m.1
  rw [hpow0, hpow1, hpow2, hpow3, hpow4, hpow5, hpow6, hpow7, Nat.div_one]
  have hd7 : (2 : ℕ) * 0 = 2 * ((m.1 / 128) / 2) := by omega
  have hd6 : m.1 / 128 = (m.1 / 64) / 2 := by omega
  have hd5 : m.1 / 64 = (m.1 / 32) / 2 := by omega
  have hd4 : m.1 / 32 = (m.1 / 16) / 2 := by omega
  have hd3 : m.1 / 16 = (m.1 / 8) / 2 := by omega
  have hd2 : m.1 / 8 = (m.1 / 4) / 2 := by omega
  have hd1 : m.1 / 4 = (m.1 / 2) / 2 := by omega
  rw [hd7, bit_decomp (m.1 / 128), hd6, bit_decomp (m.1 / 64), hd5, bit_decomp (m.1 / 32),
    hd4, bit_decomp (m.1 / 16), hd3, bit_decomp (m.1 / 8), hd2, bit_decomp (m.1 / 4),
    hd1, bit_decomp (m.1 / 2), bit_decomp m.1]

private def q3MaskEquiv : (Q3 → Bool) ≃ Fin 256 where
  toFun := q3FunToMask
  invFun := fun m => maskToQ3Fun m.1
  left_inv := q3MaskEquiv_left
  right_inv := q3MaskEquiv_right

private def freeDeg (m i : ℕ) : ℕ :=
  (if Nat.testBit m (i ^^^ 1) then 0 else 1) +
    (if Nat.testBit m (i ^^^ 2) then 0 else 1) +
    (if Nat.testBit m (i ^^^ 4) then 0 else 1)

private def bitDeg (m i : ℕ) : ℕ :=
  if Nat.testBit m i then 3 + freeDeg m i else 0

private def bitFactor (m i : ℕ) : ℕ :=
  if Nat.testBit m i then 2 ^ (3 + freeDeg m i) - 1 else 1

private def fastDegSum (m : ℕ) : ℕ :=
  bitDeg m 0 + bitDeg m 1 + bitDeg m 2 + bitDeg m 3 +
  bitDeg m 4 + bitDeg m 5 + bitDeg m 6 + bitDeg m 7

private def fastProd (m : ℕ) : ℕ :=
  bitFactor m 0 * bitFactor m 1 * bitFactor m 2 * bitFactor m 3 *
  bitFactor m 4 * bitFactor m 5 * bitFactor m 6 * bitFactor m 7

private lemma q3_xor_idx (i : Fin 8) (j : Fin 3) :
    (if (Function.update (fun k : Fin 3 => Nat.testBit i.1 k.1) j (!Nat.testBit i.1 j.1)) 0 then 1 else 0) +
      (if (Function.update (fun k : Fin 3 => Nat.testBit i.1 k.1) j (!Nat.testBit i.1 j.1)) 1 then 2 else 0) +
      (if (Function.update (fun k : Fin 3 => Nat.testBit i.1 k.1) j (!Nat.testBit i.1 j.1)) 2 then 4 else 0) =
      i.1 ^^^ (1 <<< j.1) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma filter_freeDeg_card (m : ℕ) (i : Fin 8) :
    (Finset.univ.filter fun j : Fin 3 =>
      Nat.testBit m (i.1 ^^^ (1 <<< j.1)) = false).card = freeDeg m i.1 := by
  rw [Finset.card_filter, Fin.sum_univ_three]
  have h0 : (1 <<< (0 : Fin 3).1) = 1 := rfl
  have h1 : (1 <<< (1 : Fin 3).1) = 2 := rfl
  have h2 : (1 <<< (2 : Fin 3).1) = 4 := rfl
  rw [h0, h1, h2]
  dsimp only [freeDeg]
  cases Nat.testBit m (i.1 ^^^ 1) <;>
    cases Nat.testBit m (i.1 ^^^ 2) <;>
    cases Nat.testBit m (i.1 ^^^ 4) <;> rfl

private lemma maskToQ3Fun_update (m : ℕ) (v : Q3) (j : Fin 3) :
    maskToQ3Fun m (Function.update v j (!v j)) =
      Nat.testBit m
        (((if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)) ^^^ (1 <<< j.1)) := by
  dsimp only [maskToQ3Fun]
  congr 1
  revert v j
  decide

private lemma mask_sum_eq (m : Fin 256) :
    (∑ v ∈ Finset.univ.filter (fun v => maskToQ3Fun m.1 v = true), (bits (maskToQ3Fun m.1) v).card) =
      fastDegSum m.1 := by
  rw [Finset.sum_filter]
  let e : Q3 ≃ Fin 8 :=
    { toFun := fun v => ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0),
        q3Index_bit_lt v⟩
      invFun := fun i k => Nat.testBit i.1 k.1
      left_inv := q3Fun_roundtrip
      right_inv := fun i => Fin.ext (q3Index_roundtrip i) }
  rw [Fintype.sum_equiv e
    (fun v => if maskToQ3Fun m.1 v = true then (bits (maskToQ3Fun m.1) v).card else 0)
    (fun i => bitDeg m.1 i.1)]
  · rw [Fin.sum_univ_eight]
    rfl
  · intro v
    dsimp only [bitDeg]
    by_cases hv : maskToQ3Fun m.1 v = true
    · have hbit : Nat.testBit m.1 (e v).1 = true := hv
      rw [if_pos hv, if_pos hbit, bits_card (maskToQ3Fun m.1) hv]
      congr 1
      rw [← filter_freeDeg_card m.1 (e v)]
      apply congrArg Finset.card
      exact Finset.filter_congr (fun j _ => by rw [maskToQ3Fun_update]; rfl)
    · have hbit : Nat.testBit m.1 (e v).1 = false := Bool.eq_false_iff.mpr hv
      rw [if_neg hv, hbit]
      simp

private lemma mask_prod_eq (m : Fin 256) :
    (∏ v ∈ Finset.univ.filter (fun v => maskToQ3Fun m.1 v = true), (2 ^ (bits (maskToQ3Fun m.1) v).card - 1)) =
      fastProd m.1 := by
  rw [Finset.prod_filter]
  let e : Q3 ≃ Fin 8 :=
    { toFun := fun v => ⟨(if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0),
        q3Index_bit_lt v⟩
      invFun := fun i k => Nat.testBit i.1 k.1
      left_inv := q3Fun_roundtrip
      right_inv := fun i => Fin.ext (q3Index_roundtrip i) }
  rw [Fintype.prod_equiv e
    (fun v => if maskToQ3Fun m.1 v = true then 2 ^ (bits (maskToQ3Fun m.1) v).card - 1 else 1)
    (fun i => bitFactor m.1 i.1)]
  · rw [Fin.prod_univ_eight]
    rfl
  · intro v
    dsimp only [bitFactor]
    by_cases hv : maskToQ3Fun m.1 v = true
    · have hbit : Nat.testBit m.1 (e v).1 = true := hv
      rw [if_pos hv, if_pos hbit, bits_card (maskToQ3Fun m.1) hv]
      congr 2
      congr 1
      rw [← filter_freeDeg_card m.1 (e v)]
      apply congrArg Finset.card
      exact Finset.filter_congr (fun j _ => by rw [maskToQ3Fun_update]; rfl)
    · have hbit : Nat.testBit m.1 (e v).1 = false := Bool.eq_false_iff.mpr hv
      rw [if_neg hv, hbit]
      simp

private def fastCoreTerm (m : ℕ) : ℕ :=
  let b0 := decide (m % 2 = 1)
  let b1 := decide ((m / 2) % 2 = 1)
  let b2 := decide ((m / 4) % 2 = 1)
  let b3 := decide ((m / 8) % 2 = 1)
  let b4 := decide ((m / 16) % 2 = 1)
  let b5 := decide ((m / 32) % 2 = 1)
  let b6 := decide ((m / 64) % 2 = 1)
  let b7 := decide ((m / 128) % 2 = 1)
  let c (x : Bool) : ℕ := if x then 0 else 1
  let deg (k n1 n2 n3 : Bool) := if k then 3 + (c n1 + c n2 + c n3) else 0
  let fac (k n1 n2 n3 : Bool) := if k then 2 ^ (3 + (c n1 + c n2 + c n3)) - 1 else 1
  let ds :=
    deg b0 b1 b2 b4 + deg b1 b0 b3 b5 + deg b2 b3 b0 b6 + deg b3 b2 b1 b7 +
    deg b4 b5 b6 b0 + deg b5 b4 b7 b1 + deg b6 b7 b4 b2 + deg b7 b6 b5 b3
  let pr :=
    fac b0 b1 b2 b4 * fac b1 b0 b3 b5 * fac b2 b3 b0 b6 * fac b3 b2 b1 b7 *
    fac b4 b5 b6 b0 * fac b5 b4 b7 b1 * fac b6 b7 b4 b2 * fac b7 b6 b5 b3
  2 ^ (24 - ds) * pr

private def coreTerm (m : ℕ) : ℕ :=
  2 ^ (24 - fastDegSum m) * fastProd m

private lemma coreTerm_eq_fastCoreTerm (m : ℕ) : coreTerm m = fastCoreTerm m := by
  have h12 : (1 ^^^ 2 : ℕ) = 3 := by decide
  have h14 : (1 ^^^ 4 : ℕ) = 5 := by decide
  have h24 : (2 ^^^ 4 : ℕ) = 6 := by decide
  have h32 : (3 ^^^ 2 : ℕ) = 1 := by decide
  have h34 : (3 ^^^ 4 : ℕ) = 7 := by decide
  have h42 : (4 ^^^ 2 : ℕ) = 6 := by decide
  have h52 : (5 ^^^ 2 : ℕ) = 7 := by decide
  have h54 : (5 ^^^ 4 : ℕ) = 1 := by decide
  have h62 : (6 ^^^ 2 : ℕ) = 4 := by decide
  have h64 : (6 ^^^ 4 : ℕ) = 2 := by decide
  have h72 : (7 ^^^ 2 : ℕ) = 5 := by decide
  have h74 : (7 ^^^ 4 : ℕ) = 3 := by decide
  have h01 : (0 ^^^ 1 : ℕ) = 1 := by decide
  have h02 : (0 ^^^ 2 : ℕ) = 2 := by decide
  have h04 : (0 ^^^ 4 : ℕ) = 4 := by decide
  have h11 : (1 ^^^ 1 : ℕ) = 0 := by decide
  have h21 : (2 ^^^ 1 : ℕ) = 3 := by decide
  have h22 : (2 ^^^ 2 : ℕ) = 0 := by decide
  have h31 : (3 ^^^ 1 : ℕ) = 2 := by decide
  have h41 : (4 ^^^ 1 : ℕ) = 5 := by decide
  have h44 : (4 ^^^ 4 : ℕ) = 0 := by decide
  have h51 : (5 ^^^ 1 : ℕ) = 4 := by decide
  have h61 : (6 ^^^ 1 : ℕ) = 7 := by decide
  have h71 : (7 ^^^ 1 : ℕ) = 6 := by decide
  dsimp only [coreTerm, fastDegSum, fastProd, bitDeg, bitFactor, freeDeg, fastCoreTerm]
  simp only [h01, h02, h04, h11, h12, h14, h21, h22, h24, h31, h32, h34,
    h41, h42, h44, h51, h52, h54, h61, h62, h64, h71, h72, h74, testBit_eq_div_mod]
  norm_num

private def sumTree : ℕ → ℕ → ℕ
  | 0, lo => fastCoreTerm lo
  | d + 1, lo => sumTree d lo + sumTree d (lo + 2 ^ d)

private lemma sumTree_succ (d lo : ℕ) :
    sumTree (d + 1) lo = sumTree d lo + sumTree d (lo + 2 ^ d) := rfl

private lemma sum_range_eq_sumTree (d lo : ℕ) :
    (∑ m ∈ Finset.range (2 ^ d), fastCoreTerm (lo + m)) = sumTree d lo := by
  induction d generalizing lo with
  | zero =>
    simp [sumTree]
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    rw [hpow, Finset.sum_range_add, ih lo]
    have hshift : (∑ x ∈ Finset.range (2 ^ d), fastCoreTerm (lo + (2 ^ d + x))) =
        ∑ x ∈ Finset.range (2 ^ d), fastCoreTerm ((lo + 2 ^ d) + x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring_nf
    rw [hshift, ih (lo + 2 ^ d), sumTree]

private lemma sumTree_4_0 : sumTree 4 0 = 250335488 := by decide
private lemma sumTree_4_16 : sumTree 4 16 = 240324608 := by decide
private lemma sumTree_4_32 : sumTree 4 32 = 240324608 := by decide
private lemma sumTree_4_48 : sumTree 4 48 = 220044236 := by decide
private lemma sumTree_4_64 : sumTree 4 64 = 240324608 := by decide
private lemma sumTree_4_80 : sumTree 4 80 = 220044236 := by decide
private lemma sumTree_4_96 : sumTree 4 96 = 230729320 := by decide
private lemma sumTree_4_112 : sumTree 4 112 = 196415329 := by decide
private lemma sumTree_4_128 : sumTree 4 128 = 240324608 := by decide
private lemma sumTree_4_144 : sumTree 4 144 = 230729320 := by decide
private lemma sumTree_4_160 : sumTree 4 160 = 220044236 := by decide
private lemma sumTree_4_176 : sumTree 4 176 = 196415329 := by decide
private lemma sumTree_4_192 : sumTree 4 192 = 220044236 := by decide
private lemma sumTree_4_208 : sumTree 4 208 = 196415329 := by decide
private lemma sumTree_4_224 : sumTree 4 224 = 196415329 := by decide
private lemma sumTree_4_240 : sumTree 4 240 = 158890351 := by decide

private lemma sumTree_8_0 : sumTree 8 0 = 3497821171 := by
  rw [sumTree_succ 7 0, sumTree_succ 6 0, sumTree_succ 6 _,
    sumTree_succ 5 0, sumTree_succ 5 _, sumTree_succ 5 _, sumTree_succ 5 _,
    sumTree_succ 4 0, sumTree_succ 4 _, sumTree_succ 4 _, sumTree_succ 4 _,
    sumTree_succ 4 _, sumTree_succ 4 _, sumTree_succ 4 _, sumTree_succ 4 _]
  norm_num [sumTree_4_0, sumTree_4_16, sumTree_4_32, sumTree_4_48,
    sumTree_4_64, sumTree_4_80, sumTree_4_96, sumTree_4_112,
    sumTree_4_128, sumTree_4_144, sumTree_4_160, sumTree_4_176,
    sumTree_4_192, sumTree_4_208, sumTree_4_224, sumTree_4_240]

private lemma card_goodPair : Nat.card GoodPair = 3497821171 := by
  let eSig : GoodPair ≃ Σ y : (Q3 → Bool), {b : Q3 × Fin 3 → Bool // visInt b y = y} :=
    { toFun := fun ⟨⟨y, b⟩, h⟩ => ⟨y, ⟨b, h⟩⟩
      invFun := fun ⟨y, ⟨b, h⟩⟩ => ⟨⟨y, b⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr eSig, Nat.card_sigma]
  simp_rw [card_good_fixed_y]
  rw [Fintype.sum_equiv q3MaskEquiv
    (fun y => 2 ^ (24 - ∑ v ∈ Finset.univ.filter (fun v => y v = true), (bits y v).card) *
      ∏ v ∈ Finset.univ.filter (fun v => y v = true), (2 ^ (bits y v).card - 1))
    (fun m => fastCoreTerm m.1)]
  · have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    have hsum : (∑ m ∈ Finset.range (2 ^ 8), fastCoreTerm m) =
        ∑ m ∈ Finset.range (2 ^ 8), fastCoreTerm (0 + m) :=
      Finset.sum_congr rfl (fun m _ => congrArg fastCoreTerm (Nat.zero_add m).symm)
    rw [Fin.sum_univ_eq_sum_range fastCoreTerm 256, h256, hsum, sum_range_eq_sumTree 8 0, sumTree_8_0]
  · intro y
    have hy : y = maskToQ3Fun (q3MaskEquiv y).1 := (q3MaskEquiv.left_inv y).symm
    conv_lhs => rw [hy]
    rw [mask_sum_eq, mask_prod_eq]
    exact coreTerm_eq_fastCoreTerm (q3MaskEquiv y).1

end OMA.P_mo_488962

/-- Computes `Nat.card (Set.range surface) = 3497821171 * 2^32 = 15023027536701423616` by
factoring out the 32 edge/corner boundary voxels, reducing interior surface patterns to fixed
points, and evaluating the independent boundary-ray product over all 256 interior masks. -/
theorem OMA.solution : type_of% @OMA.S_mo_488962.main := by
  let g : (OMA.P_mo_488962.Q3 → Bool) × (OMA.P_mo_488962.Q3 × Fin 3 → Bool) ×
      (OMA.P_mo_488962.EdgeVoxel → Bool) →
      (OMA.P_mo_488962.Q3 → Bool) × (OMA.P_mo_488962.Q3 × Fin 3 → Bool) ×
      (OMA.P_mo_488962.EdgeVoxel → Bool) :=
    fun t => (OMA.P_mo_488962.visInt t.2.1 t.1, t.2.1, t.2.2)
  let eRange : Set.range OMA.S_mo_488962.surface ≃ Set.range g :=
    { toFun := fun ⟨y, hy⟩ =>
        ⟨OMA.P_mo_488962.fillingEquiv y, by
          rcases hy with ⟨f, rfl⟩
          exact ⟨OMA.P_mo_488962.fillingEquiv f, (OMA.P_mo_488962.fillingEquiv_surface f).symm⟩⟩
      invFun := fun ⟨z, hz⟩ =>
        ⟨OMA.P_mo_488962.fillingEquiv.symm z, by
          rcases hz with ⟨t, rfl⟩
          refine ⟨OMA.P_mo_488962.fillingEquiv.symm t, ?_⟩
          apply OMA.P_mo_488962.fillingEquiv.injective
          rw [OMA.P_mo_488962.fillingEquiv_surface,
            OMA.P_mo_488962.fillingEquiv.apply_symm_apply,
            OMA.P_mo_488962.fillingEquiv.apply_symm_apply]⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (OMA.P_mo_488962.fillingEquiv.left_inv y)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (OMA.P_mo_488962.fillingEquiv.right_inv z) }
  let eProd : Set.range g ≃ OMA.P_mo_488962.GoodPair × (OMA.P_mo_488962.EdgeVoxel → Bool) :=
    { toFun := fun ⟨⟨y, b, e⟩, h⟩ => by
        have h' := OMA.P_mo_488962.range_surface_eq ▸ h
        exact (⟨(y, b), h'⟩, e)
      invFun := fun ⟨⟨⟨y, b⟩, h⟩, e⟩ =>
        ⟨(y, b, e), OMA.P_mo_488962.range_surface_eq.symm ▸ h⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  have hEdge : Nat.card (OMA.P_mo_488962.EdgeVoxel → Bool) = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      OMA.P_mo_488962.edgeVoxel_card]
  rw [Nat.card_congr (eRange.trans eProd), Nat.card_prod, OMA.P_mo_488962.card_goodPair, hEdge]
  norm_num
