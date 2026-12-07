import OMAStatements.S_mo_329900
import Mathlib

/-!
In `R = TrivSqZeroExt K V` every subspace `W` of `V` gives the ideal
`J W = {x | x.fst = 0 ∧ x.snd ∈ W}`. An ideal containing an element with nonzero first
component contains a unit, so it is `⊤`; any other ideal `I` equals `J W` with
`W = {v | inr v ∈ I}`. Hence `none ↦ ⊤`, `W ↦ J W` is a bijection from
`Option {W // W ≠ ⊥}` onto the nonzero ideals, and `Option {W // W ≠ ⊥} ≃ Submodule K V`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n _
  have hinr : ∀ x : TrivSqZeroExt K (Fin n → K), x.fst = 0 → TrivSqZeroExt.inr x.snd = x :=
    fun x hx => TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_inr, hx]) (TrivSqZeroExt.snd_inr _ _)
  let J : Submodule K (Fin n → K) → Ideal (TrivSqZeroExt K (Fin n → K)) := fun W =>
    { carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
      add_mem' := by
        intro a b ha hb
        obtain ⟨ha1, ha2⟩ := ha
        obtain ⟨hb1, hb2⟩ := hb
        show (a + b).fst = 0 ∧ (a + b).snd ∈ W
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ha1, hb1, add_zero]
        exact ⟨rfl, W.add_mem ha2 hb2⟩
      zero_mem' := by
        show (0 : TrivSqZeroExt K (Fin n → K)).fst = 0 ∧ (0 : TrivSqZeroExt K (Fin n → K)).snd ∈ W
        rw [TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
        exact ⟨rfl, W.zero_mem⟩
      smul_mem' := by
        intro c x hx
        obtain ⟨hx1, hx2⟩ := hx
        show (c * x).fst = 0 ∧ (c * x).snd ∈ W
        rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hx1, mul_zero, MulOpposite.op_zero,
          zero_smul, add_zero]
        exact ⟨rfl, W.smul_mem _ hx2⟩ }
  have hJ : ∀ W x, x ∈ J W ↔ x.fst = 0 ∧ x.snd ∈ W := fun _ _ => Iff.rfl
  have hJinr : ∀ W v, TrivSqZeroExt.inr v ∈ J W ↔ v ∈ W := fun W v =>
    ⟨fun h => ((hJ W _).1 h).2, fun h => (hJ W _).2 ⟨TrivSqZeroExt.fst_inr _ v, h⟩⟩
  have hJne : ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → J W ≠ ⊥ := by
    intro W hW h
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hm := (hJinr W v).2 hv
    rw [h, Submodule.mem_bot] at hm
    exact hv0 (TrivSqZeroExt.inr_injective (R := K) (by rw [hm, TrivSqZeroExt.inr_zero]))
  have hJtop : ∀ W, J W ≠ ⊤ := by
    intro W h
    have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ J W := by
      rw [h]
      exact Submodule.mem_top
    have h2 := ((hJ W 1).1 h1).1
    rw [TrivSqZeroExt.fst_one] at h2
    exact one_ne_zero h2
  have hJinj : ∀ W W', J W = J W' → W = W' := by
    intro W W' h
    ext v
    rw [← hJinr, h, hJinr]
  let f : Option {W : Submodule K (Fin n → K) // W ≠ ⊥} →
      {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥} :=
    fun o => o.elim ⟨⊤, top_ne_bot⟩ (fun W => ⟨J W.1, hJne W.1 W.2⟩)
  have hinj : Function.Injective f := by
    rintro (_ | ⟨W, _⟩) (_ | ⟨W', _⟩) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hJtop W')
    · exact absurd (congrArg Subtype.val h) (hJtop W)
    · obtain rfl := hJinj W W' (congrArg Subtype.val h)
      rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨I, hI⟩
    by_cases h : ∃ x ∈ I, x.fst ≠ 0
    · obtain ⟨x, hx, hx0⟩ := h
      have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I hx
        (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 hx0))
      exact ⟨none, Subtype.ext htop.symm⟩
    · have h0 : ∀ x ∈ I, x.fst = 0 := fun x hx => not_not.1 (fun h' => h ⟨x, hx, h'⟩)
      let W : Submodule K (Fin n → K) :=
        { carrier := {v | (TrivSqZeroExt.inr v : TrivSqZeroExt K (Fin n → K)) ∈ I}
          add_mem' := by
            intro a b ha hb
            show (TrivSqZeroExt.inr (a + b) : TrivSqZeroExt K (Fin n → K)) ∈ I
            rw [TrivSqZeroExt.inr_add]
            exact I.add_mem ha hb
          zero_mem' := by
            show (TrivSqZeroExt.inr 0 : TrivSqZeroExt K (Fin n → K)) ∈ I
            rw [TrivSqZeroExt.inr_zero]
            exact I.zero_mem
          smul_mem' := by
            intro c v hv
            show (TrivSqZeroExt.inr (c • v) : TrivSqZeroExt K (Fin n → K)) ∈ I
            rw [TrivSqZeroExt.inr_smul]
            exact I.smul_of_tower_mem c hv }
      have hIW : I = J W := by
        ext x
        rw [hJ]
        constructor
        · intro hx
          refine ⟨h0 x hx, ?_⟩
          show (TrivSqZeroExt.inr x.snd : TrivSqZeroExt K (Fin n → K)) ∈ I
          rw [hinr x (h0 x hx)]
          exact hx
        · rintro ⟨hx0, hx⟩
          rw [← hinr x hx0]
          exact hx
      have hWne : W ≠ ⊥ := by
        intro hW
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        have hs : x.snd ∈ W := by
          show (TrivSqZeroExt.inr x.snd : TrivSqZeroExt K (Fin n → K)) ∈ I
          rw [hinr x (h0 x hx)]
          exact hx
        rw [hW, Submodule.mem_bot] at hs
        apply hx0
        rw [← hinr x (h0 x hx), hs, TrivSqZeroExt.inr_zero]
      exact ⟨some ⟨W, hWne⟩, Subtype.ext hIW.symm⟩
  calc Nat.card {I : Ideal (TrivSqZeroExt K (Fin n → K)) // I ≠ ⊥}
      = Nat.card (Option {W : Submodule K (Fin n → K) // W ≠ ⊥}) :=
        (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
    _ = Nat.card (Submodule K (Fin n → K)) := Nat.card_congr (Equiv.optionSubtypeNe ⊥)
