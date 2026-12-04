import OMAStatements.S_mo_474637

/-! On the one-element structure in the empty language, a relation is empty or full.
Both the zero-preserving clone and the self-dual clone can define false. Every operation
in their intersection preserves true, so no formula in that intersection defines false. -/

open OMA.S_mo_474637 FirstOrder

private def zeroPreserving : BoolOpFam :=
  fun _ => {f | f (fun _ => false) = false}

private def selfDual : BoolOpFam :=
  fun _ => {f | ∀ x, f (fun i => !(x i)) = !(f x)}

private lemma zeroClone : IsClone zeroPreserving := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro m n f hf g hg
  change f (fun i => g i (fun _ => false)) = false
  have he : (fun i => g i (fun _ => false)) = (fun _ => false) :=
    funext fun i => hg i
  rw [he]
  exact hf

private lemma dualClone : IsClone selfDual := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro m n f hf g hg x
  change f (fun i => g i (fun j => !(x j))) = !(f (fun i => g i x))
  exact (congrArg f (funext fun i => hg i x)).trans (hf _)

local instance : Language.empty.Structure Unit := Language.emptyStructure
private abbrev Frm (C : BoolOpFam) (k : ℕ) := FOLCloneFormula Language.empty Unit C k
private def truth (C : BoolOpFam) (k : ℕ) : Frm C k :=
  .eq (.var (.inl ())) (.var (.inl ()))

private lemma truthValue (C : BoolOpFam) (k : ℕ) (v : Fin k → Unit) :
    evalFOLClone (truth C k) v = true := by simp [truth, evalFOLClone]

private def zeroFalse (k : ℕ) : Frm zeroPreserving k :=
  .conn (m := 1) (fun _ => false) rfl (fun _ => truth _ k)

private def dualFalse (k : ℕ) : Frm selfDual k :=
  .conn (m := 1) (fun x => !(x 0)) (fun _ => rfl) (fun _ => truth _ k)

private lemma allRelations (C : BoolOpFam) (k : ℕ) (S : Set (Fin k → Unit))
    (no : Frm C k) (hv : ∀ v, evalFOLClone no v = false) :
    IsFOLCloneDefinable Language.empty Unit C S := by
  classical
  let base : Fin k → Unit := fun _ => ()
  by_cases h : base ∈ S
  · refine ⟨truth C k, fun v => ?_⟩
    simpa only [Subsingleton.elim v base, truthValue, iff_true] using h
  · refine ⟨no, fun v => ?_⟩
    simpa only [Subsingleton.elim v base, hv, Bool.false_eq_true, iff_false] using h

private lemma meetTrue {m : ℕ} {f : (Fin m → Bool) → Bool}
    (hf : f ∈ cloneMeet selfDual zeroPreserving m) : f (fun _ => true) = true := by
  have h0 : f (fun _ => false) = false := hf.2
  have hd := hf.1 (fun _ => false)
  simpa only [Bool.not_false, h0] using hd

private lemma formulasTrue {k : ℕ} (ψ : Frm (cloneMeet selfDual zeroPreserving) k) :
    ∀ v, evalFOLClone ψ v = true := by
  induction ψ with
  | eq t u =>
    intro v
    simp [evalFOLClone, Subsingleton.elim (t.realize (Sum.elim id v)) (u.realize (Sum.elim id v))]
  | rel R ts => exact isEmptyElim R
  | conn f hf fs ih =>
    intro v
    change f (fun i => evalFOLClone (fs i) v) = true
    rw [show (fun i => evalFOLClone (fs i) v) = (fun _ => true) from funext fun i => ih i v]
    exact meetTrue hf
  | all φ ih => simp [evalFOLClone, ih]
  | ex φ ih => simp [evalFOLClone, ih]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474637.main) := by
  intro universal
  have equiv : EquiExpressive Language.empty Unit zeroPreserving selfDual := by
    intro k S
    constructor
    · intro _
      apply allRelations _ _ _ (dualFalse k)
      intro v
      simp [dualFalse, evalFOLClone, truthValue]
    · intro _
      exact allRelations _ _ _ (zeroFalse k) (fun _ => rfl)
  have h := (universal Language.empty Unit zeroPreserving selfDual zeroPreserving zeroPreserving
    zeroClone dualClone zeroClone zeroClone equiv (fun _ _ => Iff.rfl)).1
  have hEmpty : IsFOLCloneDefinable Language.empty Unit zeroPreserving (∅ : Set (Fin 0 → Unit)) :=
    allRelations _ _ _ (zeroFalse 0) (fun _ => rfl)
  obtain ⟨φ, hφ⟩ := (h 0 ∅).mp (by simpa only [cloneMeet, inf_idem] using hEmpty)
  exact (hφ (fun _ => ())).mpr (formulasTrue φ _)
