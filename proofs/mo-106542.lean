import OMAStatements.S_mo_106542

open Finset OMA.S_mo_106542

private lemma two_mul_le_two_pow (n : ℕ) (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 := ih hk
      have h2 : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ k)
        simpa using this
      calc 2 * (k + 1) = 2 * k + 2 := by ring
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add h1 h2
        _ = 2 ^ (k + 1) := by ring
    · have hk1 : k = 1 := by omega
      subst hk1
      norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  intro hmain
  obtain ⟨T, hT⟩ := hmain 1 2 2
  let t : ℕ := max T 3
  have htT : T ≤ t := le_max_left T 3
  have ht3 : 3 ≤ t := le_max_right T 3
  let s : ℕ := t - 1
  have hs_pos : 0 < s := by omega
  have hs_add : s + 1 = t := by omega
  let Y := Fin (2 ^ t)
  let X := (Fin s × Fin s) ⊕ Y
  let I := Fin s × Y
  let J := Fin s × Y
  have hcardY : Fintype.card Y = 2 ^ t := Fintype.card_fin (2 ^ t)
  have hcardX : Fintype.card X = s * s + 2 ^ t := by
    simp [X, Y, Fintype.card_sum, Fintype.card_prod]
  have hcardI : Fintype.card I = s * 2 ^ t := by
    simp [I, Y, Fintype.card_prod]
  have hcardJ : Fintype.card J = s * 2 ^ t := by
    simp [J, Y, Fintype.card_prod]
  have hK : 2 ^ t ≤ Fintype.card X ^ 1 := by
    rw [pow_one, hcardX]
    omega
  have hD : Fintype.card I + Fintype.card J ≤ Fintype.card X ^ 2 := by
    rw [hcardI, hcardX]
    have h2s : 2 * s ≤ 2 ^ t := by
      have h2t := two_mul_le_two_pow t (by omega)
      omega
    calc s * 2 ^ t + s * 2 ^ t
        = (2 * s) * 2 ^ t := by ring
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) h2s
      _ ≤ (s * s + 2 ^ t) * (s * s + 2 ^ t) := Nat.mul_le_mul (by omega) (by omega)
      _ = (s * s + 2 ^ t) ^ 2 := by ring
  let r0 : Fin s := ⟨0, hs_pos⟩
  let y0 : Y := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  let rows : I → Finset X := fun p =>
    insert (Sum.inr p.2) (univ.image fun c : Fin s => Sum.inl (p.1, c))
  let cols : J → Finset X := fun q =>
    insert (Sum.inr q.2) (univ.image fun r : Fin s => Sum.inl (r, q.1))
  let A : CrossInstance X I J t :=
    { rows := rows
      cols := cols
      rowAntichain := fun p₁ p₂ hsub => by
        rcases p₁ with ⟨r₁, y₁⟩
        rcases p₂ with ⟨r₂, y₂⟩
        have hy : Sum.inr y₁ ∈ rows (r₂, y₂) := hsub (mem_insert_self _ _)
        have hy_eq : y₁ = y₂ := by simpa [rows] using hy
        have hr : Sum.inl (r₁, r0) ∈ rows (r₂, y₂) :=
          hsub (mem_insert_of_mem (mem_image.mpr ⟨r0, mem_univ r0, rfl⟩))
        have hr_eq : r₁ = r₂ := by
          simp [rows] at hr
          exact hr.symm
        exact Prod.ext hr_eq hy_eq
      colAntichain := fun q₁ q₂ hsub => by
        rcases q₁ with ⟨c₁, y₁⟩
        rcases q₂ with ⟨c₂, y₂⟩
        have hy : Sum.inr y₁ ∈ cols (c₂, y₂) := hsub (mem_insert_self _ _)
        have hy_eq : y₁ = y₂ := by simpa [cols] using hy
        have hc : Sum.inl (r0, c₁) ∈ cols (c₂, y₂) :=
          hsub (mem_insert_of_mem (mem_image.mpr ⟨r0, mem_univ r0, rfl⟩))
        have hc_eq : c₁ = c₂ := by
          simp [cols] at hc
          exact hc.symm
        exact Prod.ext hc_eq hy_eq
      rowWidth := fun p => by
        calc (rows p).card
            ≤ (univ.image fun c : Fin s => (Sum.inl (p.1, c) : X)).card + 1 := card_insert_le _ _
          _ ≤ (univ : Finset (Fin s)).card + 1 := Nat.add_le_add_right card_image_le 1
          _ = t := by simp [hs_add]
      colWidth := fun q => by
        calc (cols q).card
            ≤ (univ.image fun r : Fin s => (Sum.inl (r, q.1) : X)).card + 1 := card_insert_le _ _
          _ ≤ (univ : Finset (Fin s)).card + 1 := Nat.add_le_add_right card_image_le 1
          _ = t := by simp [hs_add]
      rowCover := fun x => by
        rcases x with ⟨r, c⟩ | y
        · exact ⟨(r, y0), mem_insert_of_mem (mem_image.mpr ⟨c, mem_univ c, rfl⟩)⟩
        · exact ⟨(r0, y), mem_insert_self _ _⟩
      colCover := fun x => by
        rcases x with ⟨r, c⟩ | y
        · exact ⟨(c, y0), mem_insert_of_mem (mem_image.mpr ⟨r, mem_univ r, rfl⟩)⟩
        · exact ⟨(r0, y), mem_insert_self _ _⟩
      cross := fun p q =>
        ⟨Sum.inl (p.1, q.1),
          mem_insert_of_mem (mem_image.mpr ⟨q.1, mem_univ q.1, rfl⟩),
          mem_insert_of_mem (mem_image.mpr ⟨p.1, mem_univ p.1, rfl⟩)⟩ }
  obtain ⟨x, hx⟩ := hT t htT X I J hK hD A
  rcases x with ⟨r, c⟩ | y
  · have hrc_row : count A.rows (Sum.inl (r, c)) ≤ 2 ^ t := by
      have hsub : univ.filter (fun p : I => Sum.inl (r, c) ∈ A.rows p) ⊆
          univ.image (fun y : Y => (r, y)) := by
        intro p hp
        simp [A, rows] at hp
        exact mem_image.mpr ⟨p.2, mem_univ p.2, Prod.ext hp.symm rfl⟩
      calc count A.rows (Sum.inl (r, c))
          ≤ (univ.image (fun y : Y => (r, y))).card := card_le_card hsub
        _ ≤ (univ : Finset Y).card := card_image_le
        _ = 2 ^ t := by simp [hcardY]
    have hrc_col : count A.cols (Sum.inl (r, c)) ≤ 2 ^ t := by
      have hsub : univ.filter (fun q : J => Sum.inl (r, c) ∈ A.cols q) ⊆
          univ.image (fun y : Y => (c, y)) := by
        intro q hq
        simp [A, cols] at hq
        exact mem_image.mpr ⟨q.2, mem_univ q.2, Prod.ext hq.symm rfl⟩
      calc count A.cols (Sum.inl (r, c))
          ≤ (univ.image (fun y : Y => (c, y))).card := card_le_card hsub
        _ ≤ (univ : Finset Y).card := card_image_le
        _ = 2 ^ t := by simp [hcardY]
    have ht_le_2s : t ≤ 2 * s := by omega
    rcases hx with h1 | h2
    · rw [hcardI] at h1
      have hle : t * count A.rows (Sum.inl (r, c)) ≤ 2 * (s * 2 ^ t) :=
        calc t * count A.rows (Sum.inl (r, c))
            ≤ t * 2 ^ t := Nat.mul_le_mul_left t hrc_row
          _ ≤ (2 * s) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) ht_le_2s
          _ = 2 * (s * 2 ^ t) := by ring
      omega
    · rw [hcardJ] at h2
      have hle : t * count A.cols (Sum.inl (r, c)) ≤ 2 * (s * 2 ^ t) :=
        calc t * count A.cols (Sum.inl (r, c))
            ≤ t * 2 ^ t := Nat.mul_le_mul_left t hrc_col
          _ ≤ (2 * s) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) ht_le_2s
          _ = 2 * (s * 2 ^ t) := by ring
      omega
  · have hy_row : count A.rows (Sum.inr y) ≤ s := by
      have hsub : univ.filter (fun p : I => Sum.inr y ∈ A.rows p) ⊆
          univ.image (fun r : Fin s => (r, y)) := by
        intro p hp
        simp [A, rows] at hp
        exact mem_image.mpr ⟨p.1, mem_univ p.1, Prod.ext rfl hp⟩
      calc count A.rows (Sum.inr y)
          ≤ (univ.image (fun r : Fin s => (r, y))).card := card_le_card hsub
        _ ≤ (univ : Finset (Fin s)).card := card_image_le
        _ = s := by simp
    have hy_col : count A.cols (Sum.inr y) ≤ s := by
      have hsub : univ.filter (fun q : J => Sum.inr y ∈ A.cols q) ⊆
          univ.image (fun c : Fin s => (c, y)) := by
        intro q hq
        simp [A, cols] at hq
        exact mem_image.mpr ⟨q.1, mem_univ q.1, Prod.ext rfl hq⟩
      calc count A.cols (Sum.inr y)
          ≤ (univ.image (fun c : Fin s => (c, y))).card := card_le_card hsub
        _ ≤ (univ : Finset (Fin s)).card := card_image_le
        _ = s := by simp
    have ht_le_pow : t ≤ 2 * 2 ^ t := by
      have h2t := two_mul_le_two_pow t (by omega)
      omega
    rcases hx with h1 | h2
    · rw [hcardI] at h1
      have hle : t * count A.rows (Sum.inr y) ≤ 2 * (s * 2 ^ t) :=
        calc t * count A.rows (Sum.inr y)
            ≤ t * s := Nat.mul_le_mul_left t hy_row
          _ ≤ (2 * 2 ^ t) * s := Nat.mul_le_mul_right s ht_le_pow
          _ = 2 * (s * 2 ^ t) := by ring
      omega
    · rw [hcardJ] at h2
      have hle : t * count A.cols (Sum.inr y) ≤ 2 * (s * 2 ^ t) :=
        calc t * count A.cols (Sum.inr y)
            ≤ t * s := Nat.mul_le_mul_left t hy_col
          _ ≤ (2 * 2 ^ t) * s := Nat.mul_le_mul_right s ht_le_pow
          _ = 2 * (s * 2 ^ t) := by ring
      omega
