import OMAStatements.S_mo_363312
import Mathlib

namespace OMA.P363312

open OMA.S_mo_363312

theorem push_val {p q : ℕ} (f : OrdinalMap p q) (t : Delta p) (j : Fin (q + 1)) :
    (push f t).val j = ∑ i, if f i = j then t.val i else 0 := rfl

theorem push_comp {p q r : ℕ} (f : OrdinalMap p q) (g : OrdinalMap q r) (t : Delta p) :
    push (g.comp f) t = push g (push f t) := by
  apply Subtype.ext
  funext k
  simp only [push_val]
  have e : ∀ j, (if g j = k then ∑ i, (if f i = j then t.val i else 0) else 0) =
      ∑ i, (if g j = k ∧ f i = j then t.val i else 0) := by
    intro j
    split_ifs with h
    · exact Finset.sum_congr rfl fun i _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    rintro ⟨_, h⟩
    exact hj h.symm
  · simp

theorem push_id {p : ℕ} (t : Delta p) : push (OrderHom.id : OrdinalMap p p) t = t := by
  apply Subtype.ext
  funext k
  simp [push_val]

theorem push_cont {p q : ℕ} (f : OrdinalMap p q) : Continuous (push f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases h : f i = j
  · simp only [h, if_true]
    exact (continuous_apply i).comp continuous_subtype_val
  · simp only [h, if_false]
    exact continuous_const

variable (X : Space)

noncomputable def fwd0 (w : FreeCarrier X) : Fat X :=
  Quot.mk _ ⟨w.2.1, w.2.2.2.1, push w.2.2.1.1 w.2.2.2.2⟩

theorem fwd0_resp (a b : FreeCarrier X) (h : FreeRel X a b) : fwd0 X a = fwd0 X b := by
  cases h with
  | simplex g b hb c hc a ha h x t =>
    simp only [fwd0]
    rw [← push_comp, h, push_comp]
    exact Quot.sound (FatRel.face a ha x (push c t))

noncomputable def bwd0 (w : FatCarrier X) : FreeReal X :=
  Quot.mk _ ⟨w.1, w.1, ⟨OrderHom.id, Function.surjective_id⟩, w.2.1, w.2.2⟩

theorem bwd0_resp (a b : FatCarrier X) (h : FatRel X a b) : bwd0 X a = bwd0 X b := by
  cases h with
  | face a ha x t =>
    simp only [bwd0]
    exact Quot.sound (FreeRel.simplex a OrderHom.id Function.surjective_id OrderHom.id
      Function.surjective_id a ha rfl x t)

noncomputable def fwd : FreeReal X → Fat X := Quot.lift (fwd0 X) (fwd0_resp X)

noncomputable def bwd : Fat X → FreeReal X := Quot.lift (bwd0 X) (bwd0_resp X)

theorem fwd_cont : Continuous (fwd X) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro p
  apply continuous_sigma
  intro q
  apply continuous_sigma
  intro b
  exact continuous_quot_mk.comp (continuous_sigmaMk.comp
    (continuous_fst.prodMk ((push_cont b.1).comp continuous_snd)))

theorem bwd_cont : Continuous (bwd X) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro n
  have h3 : Continuous (fun a : X.X n × Delta n =>
      (⟨⟨OrderHom.id, Function.surjective_id⟩, (a.1, a.2)⟩ :
        Σ _ : {b : OrdinalMap n n // Function.Surjective b}, X.X n × Delta n)) :=
    continuous_sigmaMk.comp (continuous_fst.prodMk continuous_snd)
  have h2 : Continuous (fun a : X.X n × Delta n =>
      (⟨n, ⟨OrderHom.id, Function.surjective_id⟩, (a.1, a.2)⟩ :
        Σ q, Σ _ : {b : OrdinalMap n q // Function.Surjective b}, X.X q × Delta n)) :=
    continuous_sigmaMk.comp h3
  have h1 : Continuous (fun a : X.X n × Delta n =>
      (⟨n, n, ⟨OrderHom.id, Function.surjective_id⟩, (a.1, a.2)⟩ : FreeCarrier X)) :=
    continuous_sigmaMk.comp h2
  exact continuous_quot_mk.comp h1

theorem bwd_fwd (w : FreeReal X) : bwd X (fwd X w) = w := by
  induction w using Quot.ind with
  | mk w =>
    obtain ⟨p, q, ⟨b, hb⟩, x, t⟩ := w
    show Quot.mk _ _ = Quot.mk _ _
    have h := Quot.sound (FreeRel.simplex (X := X) b OrderHom.id Function.surjective_id b hb
      OrderHom.id Function.injective_id rfl x t)
    rw [X.ident] at h
    exact h.symm

theorem fwd_bwd (w : Fat X) : fwd X (bwd X w) = w := by
  induction w using Quot.ind with
  | mk w =>
    obtain ⟨n, x, t⟩ := w
    show Quot.mk _ _ = Quot.mk _ _
    simp only [push_id]

end OMA.P363312

open OMA.P363312 in
theorem OMA.solution : type_of% @OMA.S_mo_363312.main := by
  intro X
  let e : OMA.S_mo_363312.FreeReal X ≃ₜ OMA.S_mo_363312.Fat X :=
    { toEquiv := ⟨fwd X, bwd X, bwd_fwd X, fwd_bwd X⟩
      continuous_toFun := fwd_cont X
      continuous_invFun := bwd_cont X }
  refine ⟨e, ?_⟩
  intro p q b hb x t
  rfl
