import OMAStatements.S_mo_299134

open Set OMA.S_mo_299134

/-- The Stone–Čech closure of a subset of a discrete space contains precisely
the original points of that subset among the principal points. -/
private lemma principalClosure {S : Type} [TopologicalSpace S] [DiscreteTopology S]
    (s : Set S) (y : S) : stoneCechUnit y ∈ closure (stoneCechUnit '' s) ↔ y ∈ s := by
  change y ∈ stoneCechUnit ⁻¹' closure (stoneCechUnit '' s) ↔ y ∈ s
  rw [← isInducing_stoneCechUnit.closure_eq_preimage_closure_image, (isClosed_discrete s).closure_eq]

/-- Addition on zero and one, defined exactly when the sum is at most one. -/
private def partialAdd : Bool → Bool → Option Bool
  | false, b => some b
  | true, false => some true
  | true, true => none

private lemma partialAssoc : associative partialAdd := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

private lemma addZero (a : Bool) : partialAdd a false = some a := by
  cases a <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  constructor
  · intro universal
    letI : TopologicalSpace Bool := ⊥
    letI : DiscreteTopology Bool := ⟨rfl⟩
    let op := productRelation partialAdd 1
    let allPoints : Set (Fin 1 → Bool) := univ
    have closed : closedUnder op allPoints := fun _ _ _ _ _ _ => trivial
    have adeq : adequate op allPoints := by
      intro F _
      refine ⟨fun _ => false, trivial, fun x _ => ⟨x, ?_⟩⟩
      exact fun i => addZero (x i)
    have cof : cofinalDomains op allPoints allPoints := by
      intro F hF
      exact ⟨F, hF, fun _ _ h => h⟩
    have ideal : twoSidedIdeal op allPoints allPoints :=
      ⟨Subset.rfl, fun _ _ _ _ _ _ => trivial⟩
    have inclusion := universal Bool 1 partialAdd partialAssoc allPoints allPoints
      closed adeq cof (fun _ => trivial) ideal adeq cof
    let one : Fin 1 → Bool := fun _ => true
    have h := inclusion (mem_image_of_mem stoneCechUnit (show one ∈ allPoints from trivial))
    have hprincipal := (principalClosure (rightDomain op one) one).mp (h one trivial)
    obtain ⟨z, hz⟩ := hprincipal
    have impossible : (none : Option Bool) = some (z 0) := hz 0
    cases impossible
  · intro S _ _ mul _ y
    constructor
    · intro hy x
      obtain ⟨z, hz⟩ := (principalClosure _ _).mp (hy x (mem_univ x))
      change mul x y = some z at hz
      simp [hz]
    · intro h x _
      apply (principalClosure _ _).mpr
      have hx := h x
      cases hm : mul x y with
      | none => simp [hm] at hx
      | some z => exact ⟨z, hm⟩
