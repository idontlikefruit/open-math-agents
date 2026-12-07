import OMAStatements.S_mo_285301
import Mathlib

namespace OMA.P_mo_285301

open OMA.S_mo_285301 Finset

variable {n t : ℕ} {G : Fin n → Finset (Fin n)}

theorem mem_inl_inl (i i' : Fin (t+1)) (v u : Fin n) :
    (Sum.inl (i', u) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔ i' = i ∧ u ∈ G v := by
  simp only [neighbors, Finset.inl_mem_disjSum, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩; exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hu⟩; exact ⟨u, hu, rfl, rfl⟩

theorem mem_inl_inr (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    (Sum.inr (h, c) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔ h.1 = v ∧ c = Cell.socket := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨j, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨h.2, rfl, rfl⟩

theorem mem_inr_inl (h : Hole t G) (c : Cell t) (i : Fin (t+1)) (u : Fin n) :
    (Sum.inl (i, u) : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔ c = Cell.socket ∧ u = h.1 := by
  simp only [neighbors, Finset.inl_mem_disjSum]
  split_ifs with hc
  · simp [hc, eq_comm]
  · simp [hc]

theorem mem_inr_inr (h h' : Hole t G) (c b : Cell t) :
    (Sum.inr (h', b) : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔ h' = h ∧ b ∈ inside t c := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨b', hb', rfl, rfl⟩; exact ⟨rfl, hb'⟩
  · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩

theorem inside_irrefl (c : Cell t) : c ∉ inside t c := by
  cases c <;> simp [inside]

theorem inside_symm (c b : Cell t) : b ∈ inside t c ↔ c ∈ inside t b := by
  cases c <;> cases b <;> simp [inside]

theorem inside_tri (a b c : Cell t) : b ∈ inside t a → c ∈ inside t a → c ∉ inside t b := by
  cases a <;> cases b <;> cases c <;> simp [inside]


theorem out_stf (hG : SimpleTriangleFree G) : SimpleTriangleFree (neighbors t G) := by
  obtain ⟨hirr, hsym, htri⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i, v⟩ | ⟨h, c⟩)
    · rw [mem_inl_inl]; exact fun hh => hirr v hh.2
    · rw [mem_inr_inr]; exact fun hh => inside_irrefl c hh.2
  · rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨i', u⟩ | ⟨h', b⟩)
    · rw [mem_inl_inl, mem_inl_inl, hsym]
      constructor <;> rintro ⟨rfl, hh⟩ <;> exact ⟨rfl, hh⟩
    · rw [mem_inl_inr, mem_inr_inl]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    · rw [mem_inr_inl, mem_inl_inr]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    · rw [mem_inr_inr, mem_inr_inr, inside_symm]
      constructor <;> rintro ⟨rfl, hh⟩ <;> exact ⟨rfl, hh⟩
  · rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨i', u⟩ | ⟨h', b⟩) hy (⟨i'', w⟩ | ⟨h'', d⟩) hz
    · rw [mem_inl_inl] at hy hz ⊢
      obtain ⟨rfl, hu⟩ := hy
      obtain ⟨rfl, hw⟩ := hz
      exact fun hh => htri v u hu w hw hh.2
    · rw [mem_inl_inl] at hy
      rw [mem_inl_inr] at hz ⊢
      obtain ⟨rfl, hu⟩ := hy
      obtain ⟨h1, rfl⟩ := hz
      rintro ⟨h2, -⟩
      rw [h1] at h2
      subst h2
      exact hirr _ hu
    · rw [mem_inl_inr] at hy
      rw [mem_inl_inl] at hz
      rw [mem_inr_inl]
      obtain ⟨h1, rfl⟩ := hy
      obtain ⟨rfl, hw⟩ := hz
      rintro ⟨-, h2⟩
      rw [h2, h1] at hw
      exact hirr _ hw
    · rw [mem_inl_inr] at hy hz
      rw [mem_inr_inr]
      obtain ⟨-, rfl⟩ := hy
      obtain ⟨-, rfl⟩ := hz
      exact fun hh => inside_irrefl _ hh.2
    · rw [mem_inr_inl] at hy hz
      rw [mem_inl_inl]
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨-, rfl⟩ := hz
      exact fun hh => hirr _ hh.2
    · rw [mem_inr_inl] at hy
      rw [mem_inr_inr] at hz
      rw [mem_inl_inr]
      obtain ⟨rfl, rfl⟩ := hy
      obtain ⟨rfl, hd⟩ := hz
      rintro ⟨-, rfl⟩
      exact inside_irrefl _ hd
    · rw [mem_inr_inr] at hy
      rw [mem_inr_inl] at hz
      rw [mem_inr_inl]
      obtain ⟨rfl, hb⟩ := hy
      obtain ⟨rfl, rfl⟩ := hz
      rintro ⟨rfl, -⟩
      exact inside_irrefl _ hb
    · rw [mem_inr_inr] at hy hz ⊢
      obtain ⟨rfl, hb⟩ := hy
      obtain ⟨rfl, hd⟩ := hz
      exact fun hh => inside_tri c b d hb hd hh.2

theorem card_inside (c : Cell t) (hc : c ≠ Cell.socket) : (inside t c).card = t + 3 := by
  have hl : (univ.image (Cell.left (t := t))).card = t + 2 := by
    rw [card_image_of_injective _ (fun a b h => Cell.left.inj h), card_univ, Fintype.card_fin]
  have hr : (univ.image (Cell.right (t := t))).card = t + 2 := by
    rw [card_image_of_injective _ (fun a b h => Cell.right.inj h), card_univ, Fintype.card_fin]
  cases c with
  | left i => simp only [inside]; rw [card_insert_of_notMem (by simp), hr]
  | right i => simp only [inside]; rw [card_insert_of_notMem (by simp), hl]
  | leftTip => simp only [inside]; rw [card_insert_of_notMem (by simp), hr]
  | rightTip => simp only [inside]; rw [card_insert_of_notMem (by simp), hl]
  | socket => exact absurd rfl hc

theorem degree (hdeg : ∀ v, (G v).card ≤ 3) (x : Output t G) :
    (neighbors t G x).card = t + 3 := by
  rcases x with ⟨i, v⟩ | ⟨h, c⟩
  · simp only [neighbors]
    rw [card_disjSum, card_image_of_injective _ (fun a b hab => by simpa using hab),
      card_image_of_injective _ (fun a b hab => by simpa using hab), card_univ, Fintype.card_fin]
    have := hdeg v
    omega
  · simp only [neighbors]
    split_ifs with hc
    · subst hc
      rw [card_disjSum, card_image_of_injective _ (fun a b hab => by simpa using hab),
        card_image_of_injective _ (fun a b hab => by simpa using hab), card_univ,
        Fintype.card_fin]
      simp [inside]
    · rw [card_disjSum, card_empty, zero_add,
        card_image_of_injective _ (fun a b hab => by simpa using hab), card_inside c hc]

def cellEquiv : Cell t ≃ (Fin (t+2) ⊕ Fin (t+2)) ⊕ Fin 3 where
  toFun
    | .left i => .inl (.inl i)
    | .right i => .inl (.inr i)
    | .leftTip => .inr 0
    | .rightTip => .inr 1
    | .socket => .inr 2
  invFun
    | .inl (.inl i) => .left i
    | .inl (.inr i) => .right i
    | .inr k => ![Cell.leftTip, Cell.rightTip, Cell.socket] k
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with (i | i) | k
    · rfl
    · rfl
    · fin_cases k <;> rfl

theorem card_cell : Fintype.card (Cell t) = 2 * (t + 3) + 1 := by
  rw [Fintype.card_congr cellEquiv]
  simp
  ring


theorem card_lefts : (univ.image (Cell.left (t := t))).card = t + 2 := by
  rw [card_image_of_injective _ (fun a b h => Cell.left.inj h), card_univ, Fintype.card_fin]

theorem card_rights : (univ.image (Cell.right (t := t))).card = t + 2 := by
  rw [card_image_of_injective _ (fun a b h => Cell.right.inj h), card_univ, Fintype.card_fin]

theorem gadget_bound (T : Finset (Cell t)) (hT : ∀ c ∈ T, ∀ b ∈ T, b ∉ inside t c) :
    T.card ≤ t + 3 := by
  by_cases hL : ∃ k, Cell.left k ∈ T
  · obtain ⟨k, hk⟩ := hL
    by_cases hlt : Cell.leftTip ∈ T
    · have hsub : T ⊆ insert Cell.leftTip (univ.image Cell.left) := by
        intro c hc
        cases c with
        | left i => simp
        | right i => exact absurd (by simp [inside]) (hT _ hk _ hc)
        | leftTip => simp
        | rightTip => exact absurd (by simp [inside]) (hT _ hk _ hc)
        | socket => exact absurd (by simp [inside]) (hT _ hlt _ hc)
      calc T.card ≤ _ := card_le_card hsub
        _ ≤ _ := card_insert_le _ _
        _ = t + 3 := by rw [card_lefts]
    · have hsub : T ⊆ insert Cell.socket (univ.image Cell.left) := by
        intro c hc
        cases c with
        | left i => simp
        | right i => exact absurd (by simp [inside]) (hT _ hk _ hc)
        | leftTip => exact absurd hc hlt
        | rightTip => exact absurd (by simp [inside]) (hT _ hk _ hc)
        | socket => simp
      calc T.card ≤ _ := card_le_card hsub
        _ ≤ _ := card_insert_le _ _
        _ = t + 3 := by rw [card_lefts]
  · by_cases hR : ∃ k, Cell.right k ∈ T
    · obtain ⟨k, hk⟩ := hR
      by_cases hrt : Cell.rightTip ∈ T
      · have hsub : T ⊆ insert Cell.rightTip (univ.image Cell.right) := by
          intro c hc
          cases c with
          | left i => exact absurd (by simp [inside]) (hT _ hk _ hc)
          | right i => simp
          | leftTip => exact absurd (by simp [inside]) (hT _ hk _ hc)
          | rightTip => simp
          | socket => exact absurd (by simp [inside]) (hT _ hrt _ hc)
        calc T.card ≤ _ := card_le_card hsub
          _ ≤ _ := card_insert_le _ _
          _ = t + 3 := by rw [card_rights]
      · have hsub : T ⊆ insert Cell.socket (univ.image Cell.right) := by
          intro c hc
          cases c with
          | left i => exact absurd (by simp [inside]) (hT _ hk _ hc)
          | right i => simp
          | leftTip => exact absurd (by simp [inside]) (hT _ hk _ hc)
          | rightTip => exact absurd hc hrt
          | socket => simp
        calc T.card ≤ _ := card_le_card hsub
          _ ≤ _ := card_insert_le _ _
          _ = t + 3 := by rw [card_rights]
    · have hsub : T ⊆ {Cell.leftTip, Cell.rightTip, Cell.socket} := by
        intro c hc
        cases c with
        | left i => exact absurd ⟨i, hc⟩ hL
        | right i => exact absurd ⟨i, hc⟩ hR
        | leftTip => simp
        | rightTip => simp
        | socket => simp
      have := (card_le_card hsub).trans card_le_three
      omega

theorem indep_num {a : ℕ} (ha : IsIndependenceNumber G a) :
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  obtain ⟨⟨s, hs, hsc⟩, hmax⟩ := ha
  set L : Finset (Cell t) := insert Cell.leftTip (univ.image Cell.left) with hL
  have hLc : L.card = t + 3 := by
    rw [hL, card_insert_of_notMem (by simp), card_lefts]
  have hLind : ∀ c ∈ L, ∀ b ∈ L, b ∉ inside t c := by
    intro c hc b hb
    simp only [hL, mem_insert, mem_image, mem_univ, true_and] at hc hb
    rcases hc with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩ <;> simp [inside]
  have hLs : Cell.socket ∉ L := by simp [hL]
  refine ⟨⟨(univ ×ˢ s).disjSum (univ ×ˢ L), ?_, ?_⟩, ?_⟩
  · rintro (⟨i, v⟩ | ⟨h, c⟩) hx (⟨i', u⟩ | ⟨h', b⟩) hy
    · rw [mem_inl_inl]; rintro ⟨-, hu⟩
      simp only [inl_mem_disjSum, mem_product] at hx hy
      exact hs v hx.2 u hy.2 hu
    · rw [mem_inl_inr]; rintro ⟨-, rfl⟩
      simp only [inr_mem_disjSum, mem_product] at hy
      exact hLs hy.2
    · rw [mem_inr_inl]; rintro ⟨rfl, -⟩
      simp only [inr_mem_disjSum, mem_product] at hx
      exact hLs hx.2
    · rw [mem_inr_inr]; rintro ⟨-, hb⟩
      simp only [inr_mem_disjSum, mem_product] at hx hy
      exact hLind c hx.2 b hy.2 hb
  · rw [card_disjSum, card_product, card_product, card_univ, card_univ, Fintype.card_fin, hsc, hLc]
  · intro J hJ
    rw [← card_toLeft_add_card_toRight (u := J)]
    have h1 : J.toLeft.card ≤ (t+1) * a := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
      calc ∑ i ∈ (univ : Finset (Fin (t+1))), (J.toLeft.filter (fun x => x.1 = i)).card
          ≤ ∑ i ∈ (univ : Finset (Fin (t+1))), a := by
            apply sum_le_sum
            intro i _
            have hinj : Set.InjOn Prod.snd (J.toLeft.filter (fun x => x.1 = i) : Set (Fin (t+1) × Fin n)) := by
              intro x hx y hy hxy
              have hx' := (mem_filter.1 (mem_coe.1 hx)).2
              have hy' := (mem_filter.1 (mem_coe.1 hy)).2
              exact Prod.ext (hx'.trans hy'.symm) hxy
            rw [← card_image_of_injOn hinj]
            apply hmax
            intro v hv u hu huv
            obtain ⟨⟨i1, v'⟩, hx, rfl⟩ := mem_image.1 hv
            obtain ⟨⟨i2, u'⟩, hy, rfl⟩ := mem_image.1 hu
            have hx1 := mem_filter.1 hx
            have hy1 := mem_filter.1 hy
            simp only at hx1 hy1
            obtain ⟨hxJ, rfl⟩ := hx1
            obtain ⟨hyJ, rfl⟩ := hy1
            apply hJ _ (mem_toLeft.1 hxJ) _ (mem_toLeft.1 hyJ)
            rw [mem_inl_inl]
            exact ⟨rfl, huv⟩
        _ = (t+1) * a := by simp
    have h2 : J.toRight.card ≤ Fintype.card (Hole t G) * (t+3) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
      calc ∑ h ∈ (univ : Finset (Hole t G)), (J.toRight.filter (fun x => x.1 = h)).card
          ≤ ∑ h ∈ (univ : Finset (Hole t G)), (t + 3) := by
            apply sum_le_sum
            intro h _
            have hinj : Set.InjOn Prod.snd (J.toRight.filter (fun x => x.1 = h) : Set (Hole t G × Cell t)) := by
              intro x hx y hy hxy
              have hx' := (mem_filter.1 (mem_coe.1 hx)).2
              have hy' := (mem_filter.1 (mem_coe.1 hy)).2
              exact Prod.ext (hx'.trans hy'.symm) hxy
            rw [← card_image_of_injOn hinj]
            apply gadget_bound
            intro c hc b hb hbc
            obtain ⟨⟨h1, c'⟩, hx, rfl⟩ := mem_image.1 hc
            obtain ⟨⟨h2, b'⟩, hy, rfl⟩ := mem_image.1 hb
            have hx1 := mem_filter.1 hx
            have hy1 := mem_filter.1 hy
            simp only at hx1 hy1
            obtain ⟨hxJ, rfl⟩ := hx1
            obtain ⟨hyJ, rfl⟩ := hy1
            apply hJ _ (mem_toRight.1 hxJ) _ (mem_toRight.1 hyJ)
            rw [mem_inr_inr]
            exact ⟨rfl, hbc⟩
        _ = Fintype.card (Hole t G) * (t + 3) := by simp
    omega

end OMA.P_mo_285301

open OMA.P_mo_285301 in
theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG hdeg ha
  refine ⟨out_stf hG, degree hdeg, ?_, indep_num ha⟩
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_cell]
