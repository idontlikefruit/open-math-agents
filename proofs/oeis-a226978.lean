import OMAStatements.S_oeis_a226978

namespace A226978Proof

open OMA.S_oeis_a226978

private def rot (n : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (q.2.1, n - q.1 - q.2.2, q.2.2)

private def refl (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (q.2.1, q.1, q.2.2)

private def hrefl (n : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (q.1, n - q.2.1 - q.2.2, q.2.2)

private def vrefl (n : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (n - q.1 - q.2.2, q.2.1, q.2.2)

private def rot2 (n : ℕ) (q : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (n - q.1 - q.2.2, n - q.2.1 - q.2.2, q.2.2)

private def IsValid (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  D ⊆ pieces n ∧ IsSymDissection n D

private lemma mem_pieces_iff {n : ℕ} {q : ℕ × ℕ × ℕ} :
    q ∈ pieces n ↔ 1 ≤ q.2.2 ∧ q.1 + q.2.2 ≤ n ∧ q.2.1 + q.2.2 ≤ n := by
  simp only [pieces, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
  omega

private lemma mk_mem_pieces {n x y s : ℕ} (h1 : 1 ≤ s) (h2 : x + s ≤ n) (h3 : y + s ≤ n) :
    (x, y, s) ∈ pieces n :=
  mem_pieces_iff.mpr ⟨h1, h2, h3⟩

private lemma mk3_eq {a b c d e f : ℕ} (h1 : a = d) (h2 : b = e) (h3 : c = f) :
    (a, b, c) = (d, e, f) := by
  rw [h1, h2, h3]

private lemma card_filter_eq_one_iff {α : Type*} [DecidableEq α] {s : Finset α} {p : α → Prop}
    [DecidablePred p] :
    (s.filter p).card = 1 ↔ ∃ q ∈ s, p q ∧ ∀ r ∈ s, p r → r = q := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨q, hq⟩
    have hmem : q ∈ s.filter p := hq.symm ▸ Finset.mem_singleton_self q
    rw [Finset.mem_filter] at hmem
    refine ⟨q, hmem.1, hmem.2, fun r hr hpr => ?_⟩
    have : r ∈ s.filter p := Finset.mem_filter.mpr ⟨hr, hpr⟩
    rw [hq, Finset.mem_singleton] at this
    exact this
  · rintro ⟨q, hq, hpq, huniq⟩
    refine ⟨q, Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hr, hpr⟩ => huniq r hr hpr, fun h => h ▸ ⟨hq, hpq⟩⟩

private lemma card_filter_eq_zero_iff {α : Type*} {s : Finset α} {p : α → Prop}
    [DecidablePred p] :
    (s.filter p).card = 0 ↔ ∀ q ∈ s, ¬ p q := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

private lemma exists_cover {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {i j : ℕ} (hi : i < n) (hj : j < n) : ∃ q ∈ D, Covers q i j := by
  have h1 := hD.2.1 i hi j hj
  rw [card_filter_eq_one_iff] at h1
  rcases h1 with ⟨q, hq, hcov, _⟩
  exact ⟨q, hq, hcov⟩

private lemma unique_cover {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {i j : ℕ} (hi : i < n) (hj : j < n) {q₁ q₂ : ℕ × ℕ × ℕ}
    (hq₁ : q₁ ∈ D) (hq₂ : q₂ ∈ D) (hc₁ : Covers q₁ i j) (hc₂ : Covers q₂ i j) :
    q₁ = q₂ := by
  have h1 := hD.2.1 i hi j hj
  rw [card_filter_eq_one_iff] at h1
  rcases h1 with ⟨q, _, _, huniq⟩
  exact (huniq q₁ hq₁ hc₁).trans (huniq q₂ hq₂ hc₂).symm

open Classical in
private noncomputable def pieceAt (D : Finset (ℕ × ℕ × ℕ)) (i j : ℕ) : ℕ × ℕ × ℕ :=
  if h : ∃ q ∈ D, Covers q i j then Classical.choose h else (0, 0, 0)

private lemma pieceAt_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {i j : ℕ} (hi : i < n) (hj : j < n) : pieceAt D i j ∈ D := by
  have h := exists_cover hD hi hj
  simp only [pieceAt, dif_pos h]
  exact (Classical.choose_spec h).1

private lemma pieceAt_covers {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {i j : ℕ} (hi : i < n) (hj : j < n) : Covers (pieceAt D i j) i j := by
  have h := exists_cover hD hi hj
  simp only [pieceAt, dif_pos h]
  exact (Classical.choose_spec h).2

private lemma pieceAt_eq {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {i j : ℕ} (hi : i < n) (hj : j < n) {q : ℕ × ℕ × ℕ}
    (hq : q ∈ D) (hc : Covers q i j) : pieceAt D i j = q :=
  unique_cover hD hi hj (pieceAt_mem hD hi hj) hq (pieceAt_covers hD hi hj) hc

private lemma rot_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ D) : rot n q ∈ D :=
  (hD.2.2 q hq).1

private lemma refl_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ D) : refl q ∈ D :=
  (hD.2.2 q hq).2

private lemma hrefl_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ D) : hrefl n q ∈ D := by
  have h := rot_mem hD (refl_mem hD hq)
  simpa [rot, refl, hrefl] using h

private lemma vrefl_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ D) : vrefl n q ∈ D := by
  have h := refl_mem hD (rot_mem hD hq)
  simpa [rot, refl, vrefl] using h

private lemma rot2_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hD : IsValid n D)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ D) : rot2 n q ∈ D := by
  have h := rot_mem hD (rot_mem hD hq)
  simpa [rot, rot2] using h

private lemma rot4 {n : ℕ} {q : ℕ × ℕ × ℕ} (hq : q ∈ pieces n) :
    rot n (rot n (rot n (rot n q))) = q := by
  rcases q with ⟨x, y, s⟩
  rw [mem_pieces_iff] at hq
  dsimp only at hq
  dsimp only [rot]
  exact mk3_eq (by omega) (by omega) (by omega)

private lemma refl2 (q : ℕ × ℕ × ℕ) : refl (refl q) = q := by
  rcases q with ⟨x, y, s⟩
  rfl

private def IsD4Inv (n : ℕ) (A : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∀ q ∈ A, rot n q ∈ A ∧ refl q ∈ A

private def ExactCovers (n : ℕ) (A : Finset (ℕ × ℕ × ℕ)) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ i < n, ∀ j < n,
    (R i j → (A.filter (fun q => Covers q i j)).card = 1) ∧
    (¬ R i j → (A.filter (fun q => Covers q i j)).card = 0)

private lemma disjoint_sdiff_of_exactCovers {n : ℕ} {D A B : Finset (ℕ × ℕ × ℕ)}
    {R : ℕ → ℕ → Prop} (hD : IsValid n D) (hAD : A ⊆ D) (hB : B ⊆ pieces n)
    (hRA : ExactCovers n A R) (hRB : ExactCovers n B R) :
    Disjoint (D \ A) B := by
  rw [Finset.disjoint_left]
  intro q hqDA hqB
  have hqp : q ∈ pieces n := hB hqB
  rw [mem_pieces_iff] at hqp
  have hi : q.1 < n := by omega
  have hj : q.2.1 < n := by omega
  have hcov : Covers q q.1 q.2.1 := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hR : R q.1 q.2.1 := by
    by_contra hnot
    have h0 := (hRB q.1 hi q.2.1 hj).2 hnot
    rw [card_filter_eq_zero_iff] at h0
    exact h0 q hqB hcov
  have hA1 := (hRA q.1 hi q.2.1 hj).1 hR
  rw [card_filter_eq_one_iff] at hA1
  rcases hA1 with ⟨a, haA, hca, _⟩
  rw [Finset.mem_sdiff] at hqDA
  have heq : q = a := unique_cover hD hi hj hqDA.1 (hAD haA) hcov hca
  exact hqDA.2 (heq ▸ haA)

private lemma isValid_replace {n : ℕ} {D A B : Finset (ℕ × ℕ × ℕ)}
    {R : ℕ → ℕ → Prop} (hD : IsValid n D) (hAD : A ⊆ D) (hB : B ⊆ pieces n)
    (hAinv : IsD4Inv n A) (hBinv : IsD4Inv n B)
    (hRA : ExactCovers n A R) (hRB : ExactCovers n B R) :
    IsValid n ((D \ A) ∪ B) := by
  have hdisjB : Disjoint (D \ A) B := disjoint_sdiff_of_exactCovers hD hAD hB hRA hRB
  have hdisjA : Disjoint (D \ A) A := Finset.sdiff_disjoint
  constructor
  · exact Finset.union_subset (Finset.sdiff_subset.trans hD.1) hB
  · constructor
    · intro i hi j hj
      have hcardD : (D.filter (fun q => Covers q i j)).card = 1 := hD.2.1 i hi j hj
      have hDeq : D = (D \ A) ∪ A := (Finset.sdiff_union_of_subset hAD).symm
      have hsplitD : (D.filter (fun q => Covers q i j)).card =
          ((D \ A).filter (fun q => Covers q i j)).card +
          (A.filter (fun q => Covers q i j)).card := by
        conv_lhs => rw [hDeq]
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjA)]
      have hsplitB : (((D \ A) ∪ B).filter (fun q => Covers q i j)).card =
          ((D \ A).filter (fun q => Covers q i j)).card +
          (B.filter (fun q => Covers q i j)).card := by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisjB)]
      have hAB : (A.filter (fun q => Covers q i j)).card =
          (B.filter (fun q => Covers q i j)).card := by
        by_cases hR : R i j
        · rw [(hRA i hi j hj).1 hR, (hRB i hi j hj).1 hR]
        · rw [(hRA i hi j hj).2 hR, (hRB i hi j hj).2 hR]
      omega
    · intro q hq
      rw [Finset.mem_union] at hq
      rcases hq with hqDA | hqB
      · rw [Finset.mem_sdiff] at hqDA
        have hqp : q ∈ pieces n := hD.1 hqDA.1
        constructor
        · apply Finset.mem_union_left
          rw [Finset.mem_sdiff]
          refine ⟨rot_mem hD hqDA.1, fun hrotA => hqDA.2 ?_⟩
          change rot n q ∈ A at hrotA
          have h2 := (hAinv _ hrotA).1
          have h3 := (hAinv _ h2).1
          have h4 := (hAinv _ h3).1
          rwa [rot4 hqp] at h4
        · apply Finset.mem_union_left
          rw [Finset.mem_sdiff]
          refine ⟨refl_mem hD hqDA.1, fun hreflA => hqDA.2 ?_⟩
          change refl q ∈ A at hreflA
          have h2 := (hAinv _ hreflA).2
          rwa [refl2] at h2
      · exact ⟨Finset.mem_union_right _ (hBinv q hqB).1,
               Finset.mem_union_right _ (hBinv q hqB).2⟩

private lemma replace_roundtrip {n : ℕ} {D A B : Finset (ℕ × ℕ × ℕ)}
    {R : ℕ → ℕ → Prop} (hD : IsValid n D) (hAD : A ⊆ D) (hB : B ⊆ pieces n)
    (hRA : ExactCovers n A R) (hRB : ExactCovers n B R) :
    (((D \ A) ∪ B) \ B) ∪ A = D := by
  have hdisjB : Disjoint (D \ A) B := disjoint_sdiff_of_exactCovers hD hAD hB hRA hRB
  rw [Finset.union_sdiff_cancel_right hdisjB, Finset.sdiff_union_of_subset hAD]

-- ============================================================
-- Part 1: Center replacement (proves 2 | a n via |S| = 2 * |C|)
-- ============================================================

private def centerRegion (n w i j : ℕ) : Prop :=
  w ≤ i ∧ i < n - w ∧ w ≤ j ∧ j < n - w

private def centerSingle (n w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(w, w, n - 2 * w)}

private def centerFour (n w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let m := n / 2
  let k := m - w
  {(w, w, k), (w, n - m, k), (n - m, w, k), (n - m, n - m, k)}

private def centerCross (n w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let m := n / 2
  ((Finset.Ico w (n - w)).image (fun i => (i, m, 1))) ∪
  ((Finset.Ico w (n - w)).image (fun j => (m, j, 1)))

private def centerSplit (n w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if n % 2 = 0 then centerFour n w else centerFour n w ∪ centerCross n w

private lemma centerSingle_subset {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    centerSingle n w ⊆ pieces n := by
  intro q hq
  simp only [centerSingle, Finset.mem_singleton] at hq
  subst hq
  exact mk_mem_pieces (by omega) (by omega) (by omega)

private lemma centerSingle_inv {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    IsD4Inv n (centerSingle n w) := by
  intro q hq
  simp only [centerSingle, Finset.mem_singleton] at hq
  subst hq
  simp only [centerSingle, Finset.mem_singleton, rot, refl]
  exact ⟨mk3_eq (by omega) (by omega) (by omega), trivial⟩

private lemma centerSingle_exact {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    ExactCovers n (centerSingle n w) (centerRegion n w) := by
  intro i hi j hj
  constructor
  · intro hR
    rw [card_filter_eq_one_iff]
    refine ⟨(w, w, n - 2 * w), Finset.mem_singleton_self _, ?_, ?_⟩
    · dsimp only [Covers, centerRegion] at *; exact ⟨by omega, by omega, by omega, by omega⟩
    · intro r hr _
      simpa [centerSingle] using hr
  · intro hnot
    rw [card_filter_eq_zero_iff]
    intro q hq hcov
    simp only [centerSingle, Finset.mem_singleton] at hq
    subst hq
    dsimp only [Covers, centerRegion] at *
    omega

private lemma centerFour_subset {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    centerFour n w ⊆ pieces n := by
  intro q hq
  simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> (exact mk_mem_pieces (by omega) (by omega) (by omega))

private lemma centerCross_subset {n w : ℕ} (hw : 2 * w + 2 ≤ n) (hodd : n % 2 = 1) :
    centerCross n w ⊆ pieces n := by
  intro q hq
  simp only [centerCross, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hq
  rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> (exact mk_mem_pieces (by omega) (by omega) (by omega))

private lemma centerSplit_subset {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    centerSplit n w ⊆ pieces n := by
  unfold centerSplit
  split_ifs with hev
  · exact centerFour_subset hw
  · exact Finset.union_subset (centerFour_subset hw) (centerCross_subset hw (by omega))

private lemma centerFour_inv {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    IsD4Inv n (centerFour n w) := by
  intro q hq
  simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [rot, refl]
  · exact ⟨Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))), Or.inl (mk3_eq (by omega) (by omega) (by omega))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega)))), Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))))⟩
  · exact ⟨Or.inl (mk3_eq (by omega) (by omega) (by omega)), Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))), Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega))))⟩

private lemma centerCross_inv {n w : ℕ} (hw : 2 * w + 2 ≤ n) (hodd : n % 2 = 1) :
    IsD4Inv n (centerCross n w) := by
  intro q hq
  simp only [centerCross, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hq ⊢
  rcases hq with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · constructor
    · right; exact ⟨n - i - 1, ⟨by omega, by omega⟩, rfl⟩
    · right; exact ⟨i, hi, rfl⟩
  · constructor
    · left; refine ⟨j, hj, ?_⟩; dsimp only [rot]; exact mk3_eq (by omega) (by omega) (by omega)
    · left; refine ⟨j, hj, rfl⟩

private lemma centerSplit_inv {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    IsD4Inv n (centerSplit n w) := by
  unfold centerSplit
  split_ifs with hev
  · exact centerFour_inv hw
  · intro q hq
    rw [Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact ⟨Finset.mem_union_left _ (centerFour_inv hw q hq).1,
             Finset.mem_union_left _ (centerFour_inv hw q hq).2⟩
    · exact ⟨Finset.mem_union_right _ (centerCross_inv hw (by omega) q hq).1,
             Finset.mem_union_right _ (centerCross_inv hw (by omega) q hq).2⟩

private lemma centerSplit_exact {n w : ℕ} (hw : 2 * w + 2 ≤ n) :
    ExactCovers n (centerSplit n w) (centerRegion n w) := by
  intro i hi j hj
  set m := n / 2
  set k := m - w
  have huniq_four : ∀ r ∈ centerFour n w, Covers r i j →
      (i < m ∧ j < m ∧ r = (w, w, k)) ∨
      (i < m ∧ n - m ≤ j ∧ r = (w, n - m, k)) ∨
      (n - m ≤ i ∧ j < m ∧ r = (n - m, w, k)) ∨
      (n - m ≤ i ∧ n - m ≤ j ∧ r = (n - m, n - m, k)) := by
    intro r hr hcov
    simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [Covers] at hcov
    · exact Or.inl ⟨by omega, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
  constructor
  · intro hR
    unfold centerRegion at hR
    rw [card_filter_eq_one_iff]
    unfold centerSplit
    split_ifs with hev
    · by_cases hi' : i < m <;> by_cases hj' : j < m
      · refine ⟨(w, w, k), by simp [centerFour, m, k], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc; rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
      · refine ⟨(w, n - m, k), by simp [centerFour, m, k], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc; rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
      · refine ⟨(n - m, w, k), by simp [centerFour, m, k], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc; rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
      · refine ⟨(n - m, n - m, k), by simp [centerFour, m, k], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc; rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
    · have huniq_cross : ∀ r ∈ centerCross n w, Covers r i j →
          (j = m ∧ r = (i, m, 1)) ∨ (i = m ∧ r = (m, j, 1)) := by
        intro r hr hcov
        simp only [centerCross, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hr
        rcases hr with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;> dsimp only [Covers] at hcov
        · left; refine ⟨by omega, ?_⟩; exact mk3_eq (by omega) (by omega) (by omega)
        · right; refine ⟨by omega, ?_⟩; exact mk3_eq (by omega) (by omega) (by omega)
      by_cases hi_eq : i = m
      · refine ⟨(m, j, 1), Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hR.2.2.1, hR.2.2.2⟩, rfl⟩)),
          by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc
        rw [Finset.mem_union] at hr
        rcases hr with hr | hr
        · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
        · rcases huniq_cross r hr hc with ⟨_, h⟩ | ⟨_, h⟩ <;> (subst h; exact mk3_eq (by omega) (by omega) (by omega))
      · by_cases hj_eq : j = m
        · refine ⟨(i, m, 1), Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hR.1, hR.2.1⟩, rfl⟩)),
            by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
          intro r hr hc
          rw [Finset.mem_union] at hr
          rcases hr with hr | hr
          · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
          · rcases huniq_cross r hr hc with ⟨_, h⟩ | ⟨_, h⟩ <;> (subst h; exact mk3_eq (by omega) (by omega) (by omega))
        · by_cases hi' : i < m <;> by_cases hj' : j < m
          · refine ⟨(w, w, k), Finset.mem_union_left _ (by simp [centerFour, m, k]),
              by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
            intro r hr hc
            rw [Finset.mem_union] at hr
            rcases hr with hr | hr
            · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
            · rcases huniq_cross r hr hc with h | h <;> omega
          · refine ⟨(w, n - m, k), Finset.mem_union_left _ (by simp [centerFour, m, k]),
              by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
            intro r hr hc
            rw [Finset.mem_union] at hr
            rcases hr with hr | hr
            · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
            · rcases huniq_cross r hr hc with h | h <;> omega
          · refine ⟨(n - m, w, k), Finset.mem_union_left _ (by simp [centerFour, m, k]),
              by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
            intro r hr hc
            rw [Finset.mem_union] at hr
            rcases hr with hr | hr
            · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
            · rcases huniq_cross r hr hc with h | h <;> omega
          · refine ⟨(n - m, n - m, k), Finset.mem_union_left _ (by simp [centerFour, m, k]),
              by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
            intro r hr hc
            rw [Finset.mem_union] at hr
            rcases hr with hr | hr
            · rcases huniq_four r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
            · rcases huniq_cross r hr hc with h | h <;> omega
  · intro hnot
    rw [card_filter_eq_zero_iff]
    intro q hq hcov
    dsimp only [centerRegion] at hnot
    unfold centerSplit at hq
    split_ifs at hq with hev
    · simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [Covers] at hcov; omega)
    · rw [Finset.mem_union] at hq
      rcases hq with hq | hq
      · simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> (dsimp only [Covers] at hcov; omega)
      · simp only [centerCross, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hq
        rcases hq with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;> (dsimp only [Covers] at hcov; omega)

private def HasCenter (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  ∃ w, 2 * w + 2 ≤ n ∧ (w, w, n - 2 * w) ∈ D

private noncomputable def splitCenter (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  let w := (pieceAt D (n / 2 - 1) (n / 2 - 1)).1
  (D \ centerSingle n w) ∪ centerSplit n w

private noncomputable def mergeCenter (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  let w := (pieceAt D (n / 2 - 1) (n / 2 - 1)).1
  (D \ centerSplit n w) ∪ centerSingle n w

private lemma pieceAt_center_of_hasCenter {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hC : HasCenter n D) :
    ∃ w, 2 * w + 2 ≤ n ∧ pieceAt D (n / 2 - 1) (n / 2 - 1) = (w, w, n - 2 * w) ∧
      centerSingle n w ⊆ D := by
  rcases hC with ⟨w, hw, hmem⟩
  have hm : n / 2 - 1 < n := by omega
  have hcov : Covers (w, w, n - 2 * w) (n / 2 - 1) (n / 2 - 1) := by
    dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hpeq := pieceAt_eq hD hm hm hmem hcov
  refine ⟨w, hw, hpeq, ?_⟩
  intro q hq
  simp only [centerSingle, Finset.mem_singleton] at hq
  exact hq ▸ hmem

private lemma not_hasCenter_of_splitCenter {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hC : HasCenter n D) :
    IsValid n (splitCenter n D) ∧ ¬ HasCenter n (splitCenter n D) ∧
    mergeCenter n (splitCenter n D) = D := by
  rcases pieceAt_center_of_hasCenter hn hD hC with ⟨w, hw, hpeq, hsub⟩
  have hw_eq : (pieceAt D (n / 2 - 1) (n / 2 - 1)).1 = w := by rw [hpeq]
  have hD' : splitCenter n D = (D \ centerSingle n w) ∪ centerSplit n w := by
    simp only [splitCenter, hw_eq]
  have hval' : IsValid n (splitCenter n D) := by
    rw [hD']
    exact isValid_replace hD hsub (centerSplit_subset hw)
      (centerSingle_inv hw) (centerSplit_inv hw)
      (centerSingle_exact hw) (centerSplit_exact hw)
  have hm : n / 2 - 1 < n := by omega
  have hq'_mem : (w, w, n / 2 - w) ∈ splitCenter n D := by
    rw [hD']
    apply Finset.mem_union_right
    unfold centerSplit
    split_ifs
    · simp [centerFour]
    · exact Finset.mem_union_left _ (by simp [centerFour])
  have hq'_cov : Covers (w, w, n / 2 - w) (n / 2 - 1) (n / 2 - 1) := by
    dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hp' : pieceAt (splitCenter n D) (n / 2 - 1) (n / 2 - 1) = (w, w, n / 2 - w) :=
    pieceAt_eq hval' hm hm hq'_mem hq'_cov
  have hnotC : ¬ HasCenter n (splitCenter n D) := by
    rintro ⟨w', hw', hmem'⟩
    have hcov' : Covers (w', w', n - 2 * w') (n / 2 - 1) (n / 2 - 1) := by
      dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
    have heq := unique_cover hval' hm hm hq'_mem hmem' hq'_cov hcov'
    simp only [Prod.mk.injEq] at heq
    omega
  have hrt : mergeCenter n (splitCenter n D) = D := by
    dsimp only [mergeCenter]
    rw [hp', hD']
    exact replace_roundtrip hD hsub (centerSplit_subset hw)
      (centerSingle_exact hw) (centerSplit_exact hw)
  exact ⟨hval', hnotC, hrt⟩

private lemma centerSplit_subset_of_not_hasCenter {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hnotC : ¬ HasCenter n D) :
    ∃ w, 2 * w + 2 ≤ n ∧ pieceAt D (n / 2 - 1) (n / 2 - 1) = (w, w, n / 2 - w) ∧
      centerSplit n w ⊆ D := by
  set m := n / 2
  have hm1 : m - 1 < n := by omega
  set q := pieceAt D (m - 1) (m - 1)
  have hqD : q ∈ D := pieceAt_mem hD hm1 hm1
  have hqp : q ∈ pieces n := hD.1 hqD
  rw [mem_pieces_iff] at hqp
  have hqc : Covers q (m - 1) (m - 1) := pieceAt_covers hD hm1 hm1
  unfold Covers at hqc
  have hxy : q.1 = q.2.1 := by
    have href : refl q ∈ D := refl_mem hD hqD
    have hrc : Covers (refl q) (m - 1) (m - 1) := by dsimp only [Covers, refl]; exact ⟨by omega, by omega, by omega, by omega⟩
    have heq := unique_cover hD hm1 hm1 hqD href hqc hrc
    exact congrArg Prod.fst heq
  have hsum : q.1 + q.2.2 = m := by
    by_contra hne
    have hgt : m < q.1 + q.2.2 := by omega
    by_cases hev : n % 2 = 0
    · have hrot : rot n q ∈ D := rot_mem hD hqD
      have hrc : Covers (rot n q) (m - 1) (m - 1) := by dsimp only [Covers, rot]; exact ⟨by omega, by omega, by omega, by omega⟩
      have heq := unique_cover hD hm1 hm1 hqD hrot hqc hrc
      have heq2 : q.2.1 = n - q.1 - q.2.2 := congrArg (fun p => p.2.1) heq
      apply hnotC
      refine ⟨q.1, by omega, ?_⟩
      convert hqD using 1
      rcases q with ⟨x, y, s⟩
      dsimp only at *
      exact mk3_eq (by omega) (by omega) (by omega)
    · have hm : m < n := by omega
      have hqcm : Covers q m m := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
      have hrot : rot n q ∈ D := rot_mem hD hqD
      have hrcm : Covers (rot n q) m m := by dsimp only [Covers, rot]; exact ⟨by omega, by omega, by omega, by omega⟩
      have heq := unique_cover hD hm hm hqD hrot hqcm hrcm
      have heq2 : q.2.1 = n - q.1 - q.2.2 := congrArg (fun p => p.2.1) heq
      apply hnotC
      refine ⟨q.1, by omega, ?_⟩
      convert hqD using 1
      rcases q with ⟨x, y, s⟩
      dsimp only at *
      exact mk3_eq (by omega) (by omega) (by omega)
  set w := q.1
  have hw : 2 * w + 2 ≤ n := by omega
  have hqeq : q = (w, w, m - w) := by
    rcases q with ⟨x, y, s⟩
    dsimp only at *
    exact mk3_eq (by omega) (by omega) (by omega)
  have h4 : centerFour n w ⊆ D := by
    have hww : (w, w, m - w) ∈ D := hqeq ▸ hqD
    have h1 : (w, n - m, m - w) ∈ D := by
      have h := hrefl_mem hD hww
      simpa [hrefl, show n - w - (m - w) = n - m by omega] using h
    have h2 : (n - m, w, m - w) ∈ D := by
      have h := vrefl_mem hD hww
      simpa [vrefl, show n - w - (m - w) = n - m by omega] using h
    have h3 : (n - m, n - m, m - w) ∈ D := by
      have h := rot2_mem hD hww
      simpa [rot2, show n - w - (m - w) = n - m by omega] using h
    intro r hr
    simp only [centerFour, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hww
    · exact h1
    · exact h2
    · exact h3
  refine ⟨w, hw, hqeq, ?_⟩
  unfold centerSplit
  split_ifs with hev
  · exact h4
  · apply Finset.union_subset h4
    have hodd : n % 2 = 1 := by omega
    have hm : m < n := by omega
    have hcenter1 : (m, m, 1) ∈ D := by
      set q0 := pieceAt D m m
      have hq0D : q0 ∈ D := pieceAt_mem hD hm hm
      have hq0p : q0 ∈ pieces n := hD.1 hq0D
      rw [mem_pieces_iff] at hq0p
      have hq0c : Covers q0 m m := pieceAt_covers hD hm hm
      unfold Covers at hq0c
      have h0xy : q0.1 = q0.2.1 := by
        have hr := refl_mem hD hq0D
        have hrc : Covers (refl q0) m m := by dsimp only [Covers, refl]; exact ⟨by omega, by omega, by omega, by omega⟩
        have heq := unique_cover hD hm hm hq0D hr hq0c hrc
        exact congrArg Prod.fst heq
      have h0rot : q0.1 = n - q0.1 - q0.2.2 := by
        have hr := rot_mem hD hq0D
        have hrc : Covers (rot n q0) m m := by dsimp only [Covers, rot]; exact ⟨by omega, by omega, by omega, by omega⟩
        have heq := unique_cover hD hm hm hq0D hr hq0c hrc
        have heq2 : q0.2.1 = n - q0.1 - q0.2.2 := congrArg (fun p => p.2.1) heq
        omega
      have h0w : q0.1 = m := by
        by_contra hne
        apply hnotC
        refine ⟨q0.1, by omega, ?_⟩
        convert hq0D using 1
        rcases q0 with ⟨x, y, s⟩
        dsimp only at *
        exact mk3_eq (by omega) (by omega) (by omega)
      convert hq0D using 1
      rcases q0 with ⟨x, y, s⟩
      dsimp only at *
      exact mk3_eq (by omega) (by omega) (by omega)
    have harm_left : ∀ i, w ≤ i → i < m → (i, m, 1) ∈ D := by
      intro i hwi him
      have hi : i < n := by omega
      set r := pieceAt D i m
      have hrD : r ∈ D := pieceAt_mem hD hi hm
      have hrp : r ∈ pieces n := hD.1 hrD
      rw [mem_pieces_iff] at hrp
      have hrc : Covers r i m := pieceAt_covers hD hi hm
      unfold Covers at hrc
      have hrhref : r.2.1 = n - r.2.1 - r.2.2 := by
        have hhr := hrefl_mem hD hrD
        have hhrc : Covers (hrefl n r) i m := by dsimp only [Covers, hrefl]; exact ⟨by omega, by omega, by omega, by omega⟩
        have heq := unique_cover hD hi hm hrD hhr hrc hhrc
        exact congrArg (fun p => p.2.1) heq
      have hrs1 : r.2.2 = 1 := by
        by_contra hne
        have hrc' : Covers r i (m - 1) := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
        have hwwD : (w, w, m - w) ∈ D := hqeq ▸ hqD
        have hwwc : Covers (w, w, m - w) i (m - 1) := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
        have heq := unique_cover hD hi hm1 hrD hwwD hrc' hwwc
        rw [heq] at hrc; dsimp only at hrc
        omega
      convert hrD using 1
      rcases r with ⟨x, y, s⟩
      dsimp only at *
      exact mk3_eq (by omega) (by omega) (by omega)
    have harm_all : ∀ i, w ≤ i → i < n - w → (i, m, 1) ∈ D := by
      intro i hwi hinw
      by_cases him : i < m
      · exact harm_left i hwi him
      · by_cases hieq : i = m
        · subst hieq; exact hcenter1
        · have h := vrefl_mem hD (harm_left (n - 1 - i) (by omega) (by omega))
          simpa [vrefl, show n - (n - 1 - i) - 1 = i by omega] using h
    intro r hr
    simp only [centerCross, Finset.mem_union, Finset.mem_image, Finset.mem_Ico] at hr
    rcases hr with ⟨i, ⟨hwi, hinw⟩, rfl⟩ | ⟨j, ⟨hwj, hjnw⟩, rfl⟩
    · exact harm_all i hwi hinw
    · have h := refl_mem hD (harm_all j hwj hjnw)
      simpa [refl] using h

private lemma hasCenter_of_mergeCenter {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hnotC : ¬ HasCenter n D) :
    IsValid n (mergeCenter n D) ∧ HasCenter n (mergeCenter n D) ∧
    splitCenter n (mergeCenter n D) = D := by
  rcases centerSplit_subset_of_not_hasCenter hn hD hnotC with ⟨w, hw, hpeq, hsub⟩
  have hw_eq : (pieceAt D (n / 2 - 1) (n / 2 - 1)).1 = w := by rw [hpeq]
  have hD' : mergeCenter n D = (D \ centerSplit n w) ∪ centerSingle n w := by
    simp only [mergeCenter, hw_eq]
  have hval' : IsValid n (mergeCenter n D) := by
    rw [hD']
    exact isValid_replace hD hsub (centerSingle_subset hw)
      (centerSplit_inv hw) (centerSingle_inv hw)
      (centerSplit_exact hw) (centerSingle_exact hw)
  have hmem' : (w, w, n - 2 * w) ∈ mergeCenter n D := by
    rw [hD']
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hC' : HasCenter n (mergeCenter n D) := ⟨w, hw, hmem'⟩
  have hm : n / 2 - 1 < n := by omega
  have hcov' : Covers (w, w, n - 2 * w) (n / 2 - 1) (n / 2 - 1) := by
    dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
  have hp' : pieceAt (mergeCenter n D) (n / 2 - 1) (n / 2 - 1) = (w, w, n - 2 * w) :=
    pieceAt_eq hval' hm hm hmem' hcov'
  have hrt : splitCenter n (mergeCenter n D) = D := by
    dsimp only [splitCenter]
    rw [hp', hD']
    exact replace_roundtrip hD hsub (centerSingle_subset hw)
      (centerSplit_exact hw) (centerSingle_exact hw)
  exact ⟨hval', hC', hrt⟩

-- ============================================================
-- Part 2: Corner replacement on C_n (proves 2 | |C_n|)
-- ============================================================

private def cornerFull (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, n)}

private def outerBorder (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range n).image (fun i => (0, i, 1)) ∪
  (Finset.range n).image (fun i => (n - 1, i, 1)) ∪
  (Finset.range n).image (fun i => (i, 0, 1)) ∪
  (Finset.range n).image (fun i => (i, n - 1, 1))

private def borderSplit (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  insert (1, 1, n - 2) (outerBorder n)

private def cornerRegion (n s i j : ℕ) : Prop :=
  (i < s ∨ n - s ≤ i) ∧ (j < s ∨ n - s ≤ j)

private def fourCorners (n s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, s), (0, n - s, s), (n - s, 0, s), (n - s, n - s, s)}

private def fourInner (n s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, s - 1), (1, n - s, s - 1), (n - s, 1, s - 1), (n - s, n - s, s - 1)}

private def fourRims (n s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range s).image (fun j => (0, j, 1)) ∪
  (Finset.range s).image (fun j => (0, n - 1 - j, 1)) ∪
  (Finset.range s).image (fun j => (n - 1, j, 1)) ∪
  (Finset.range s).image (fun j => (n - 1, n - 1 - j, 1)) ∪
  (Finset.range s).image (fun i => (i, 0, 1)) ∪
  (Finset.range s).image (fun i => (i, n - 1, 1)) ∪
  (Finset.range s).image (fun i => (n - 1 - i, 0, 1)) ∪
  (Finset.range s).image (fun i => (n - 1 - i, n - 1, 1))

private def fourCornersSplit (n s : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  fourInner n s ∪ fourRims n s

private lemma isValid_cornerFull {n : ℕ} (hn : 4 ≤ n) : IsValid n (cornerFull n) := by
  constructor
  · intro q hq
    simp only [cornerFull, Finset.mem_singleton] at hq
    subst hq; exact mk_mem_pieces (by omega) (by omega) (by omega)
  · constructor
    · intro i hi j hj
      rw [card_filter_eq_one_iff]
      refine ⟨(0, 0, n), Finset.mem_singleton_self _, by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr _; simpa [cornerFull] using hr
    · intro q hq
      simp only [cornerFull, Finset.mem_singleton] at hq ⊢
      subst hq; dsimp only
      exact ⟨mk3_eq (by omega) (by omega) (by omega), mk3_eq (by omega) (by omega) (by omega)⟩

private lemma isValid_borderSplit {n : ℕ} (hn : 4 ≤ n) : IsValid n (borderSplit n) := by
  constructor
  · intro q hq
    simp only [borderSplit, outerBorder, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_range] at hq
    rcases hq with rfl | (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;>
      (exact mk_mem_pieces (by omega) (by omega) (by omega))
  · constructor
    · intro i hi j hj
      rw [card_filter_eq_one_iff]
      have huniq_ob : ∀ r ∈ outerBorder n, Covers r i j →
          (i = 0 ∨ i = n - 1 ∨ j = 0 ∨ j = n - 1) ∧ r = (i, j, 1) := by
        intro r hr hcov
        simp only [outerBorder, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hr
        rcases hr with (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;>
          (dsimp only [Covers] at hcov; refine ⟨by omega, ?_⟩; exact mk3_eq (by omega) (by omega) (by omega))
      by_cases hmid : 1 ≤ i ∧ i < n - 1 ∧ 1 ≤ j ∧ j < n - 1
      · refine ⟨(1, 1, n - 2), Finset.mem_insert_self _ _, by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hcov
        rw [borderSplit, Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · rfl
        · have := (huniq_ob r hr hcov).1; omega
      · have hbor : i = 0 ∨ i = n - 1 ∨ j = 0 ∨ j = n - 1 := by omega
        have hmem : (i, j, 1) ∈ borderSplit n := by
          apply Finset.mem_insert_of_mem
          simp only [outerBorder, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          rcases hbor with rfl | rfl | rfl | rfl
          · left; left; left; exact ⟨j, hj, rfl⟩
          · left; left; right; exact ⟨j, hj, rfl⟩
          · left; right; exact ⟨i, hi, rfl⟩
          · right; exact ⟨i, hi, rfl⟩
        refine ⟨(i, j, 1), hmem, by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hcov
        rw [borderSplit, Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · dsimp only [Covers] at hcov; omega
        · exact (huniq_ob r hr hcov).2
    · intro q hq
      simp only [borderSplit, outerBorder, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_range] at hq ⊢
      rcases hq with rfl | (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) <;> dsimp only
      · constructor <;> (left; exact mk3_eq (by omega) (by omega) (by omega))
      · constructor
        · right; right; exact ⟨i, hi, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · right; left; right; exact ⟨i, hi, rfl⟩
      · constructor
        · right; left; right; exact ⟨i, hi, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · right; right; exact ⟨i, hi, rfl⟩
      · constructor
        · right; left; left; left; exact ⟨n - 1 - i, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · right; left; left; left; exact ⟨i, hi, rfl⟩
      · constructor
        · right; left; left; right; exact ⟨n - 1 - i, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · right; left; left; right; exact ⟨i, hi, rfl⟩

private lemma fourCorners_subset {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    fourCorners n s ⊆ pieces n := by
  intro q hq
  simp only [fourCorners, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> (exact mk_mem_pieces (by omega) (by omega) (by omega))

private lemma fourCorners_inv {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    IsD4Inv n (fourCorners n s) := by
  intro q hq
  simp only [fourCorners, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [rot, refl]
  · exact ⟨Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))), Or.inl (mk3_eq (by omega) (by omega) (by omega))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega)))), Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))))⟩
  · exact ⟨Or.inl (mk3_eq (by omega) (by omega) (by omega)), Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))⟩
  · exact ⟨Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))), Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega))))⟩

private lemma fourCorners_exact {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    ExactCovers n (fourCorners n s) (cornerRegion n s) := by
  intro i hi j hj
  have huniq : ∀ r ∈ fourCorners n s, Covers r i j →
      (i < s ∧ j < s ∧ r = (0, 0, s)) ∨
      (i < s ∧ n - s ≤ j ∧ r = (0, n - s, s)) ∨
      (n - s ≤ i ∧ j < s ∧ r = (n - s, 0, s)) ∨
      (n - s ≤ i ∧ n - s ≤ j ∧ r = (n - s, n - s, s)) := by
    intro r hr hcov
    simp only [fourCorners, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [Covers] at hcov
    · exact Or.inl ⟨by omega, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
  constructor
  · intro hR
    unfold cornerRegion at hR
    rw [card_filter_eq_one_iff]
    rcases hR with ⟨hi' | hi', hj' | hj'⟩
    · refine ⟨(0, 0, s), by simp [fourCorners], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr hc; rcases huniq r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
    · refine ⟨(0, n - s, s), by simp [fourCorners], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr hc; rcases huniq r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
    · refine ⟨(n - s, 0, s), by simp [fourCorners], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr hc; rcases huniq r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
    · refine ⟨(n - s, n - s, s), by simp [fourCorners], by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr hc; rcases huniq r hr hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first | rfl | omega
  · intro hnot
    rw [card_filter_eq_zero_iff]
    intro q hq hcov
    unfold cornerRegion at hnot
    rcases huniq q hq hcov with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

private lemma fourCornersSplit_subset {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    fourCornersSplit n s ⊆ pieces n := by
  intro q hq
  simp only [fourCornersSplit, fourInner, fourRims, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at hq
  rcases hq with (rfl | rfl | rfl | rfl) |
    (((((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
      ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;>
    (exact mk_mem_pieces (by omega) (by omega) (by omega))

private lemma fourCornersSplit_inv {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    IsD4Inv n (fourCornersSplit n s) := by
  intro q hq
  rw [fourCornersSplit, Finset.mem_union] at hq
  rcases hq with hq | hq
  · simp only [fourInner, Finset.mem_insert, Finset.mem_singleton] at hq
    constructor <;> apply Finset.mem_union_left <;>
      simp only [fourInner, Finset.mem_insert, Finset.mem_singleton]
    · rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [rot]
      · exact Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))
      · exact Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega))))
      · exact Or.inl (mk3_eq (by omega) (by omega) (by omega))
      · exact Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))))
    · rcases hq with rfl | rfl | rfl | rfl <;> dsimp only [refl]
      · exact Or.inl (mk3_eq (by omega) (by omega) (by omega))
      · exact Or.inr (Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega))))
      · exact Or.inr (Or.inl (mk3_eq (by omega) (by omega) (by omega)))
      · exact Or.inr (Or.inr (Or.inr (mk3_eq (by omega) (by omega) (by omega))))
  · simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
    constructor <;> apply Finset.mem_union_right <;>
      simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    · rcases hq with (((((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
        ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;> dsimp only [rot]
      · left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; left; left; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
    · rcases hq with (((((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
        ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;> dsimp only [refl]
      · left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; left; left; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩
      · left; left; left; left; right; exact ⟨a, ha, mk3_eq (by omega) (by omega) (by omega)⟩

private lemma fourCornersSplit_exact {n s : ℕ} (hs : 2 ≤ s) (hsn : 2 * s < n) :
    ExactCovers n (fourCornersSplit n s) (cornerRegion n s) := by
  intro i hi j hj
  have huniq_in : ∀ r ∈ fourInner n s, Covers r i j →
      (1 ≤ i ∧ i < s ∧ 1 ≤ j ∧ j < s ∧ r = (1, 1, s - 1)) ∨
      (1 ≤ i ∧ i < s ∧ n - s ≤ j ∧ j < n - 1 ∧ r = (1, n - s, s - 1)) ∨
      (n - s ≤ i ∧ i < n - 1 ∧ 1 ≤ j ∧ j < s ∧ r = (n - s, 1, s - 1)) ∨
      (n - s ≤ i ∧ i < n - 1 ∧ n - s ≤ j ∧ j < n - 1 ∧ r = (n - s, n - s, s - 1)) := by
    intro r hr hcov
    simp only [fourInner, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [Covers] at hcov
    · exact Or.inl ⟨by omega, by omega, by omega, by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, rfl⟩))
  have huniq_rim : ∀ r ∈ fourRims n s, Covers r i j →
      cornerRegion n s i j ∧ (i = 0 ∨ i = n - 1 ∨ j = 0 ∨ j = n - 1) ∧ r = (i, j, 1) := by
    intro r hr hcov
    simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hr
    rcases hr with (((((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
        ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;>
      (dsimp only [Covers] at hcov; refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩; exact mk3_eq (by omega) (by omega) (by omega))
  constructor
  · intro hR
    rw [card_filter_eq_one_iff]
    by_cases hbor : i = 0 ∨ i = n - 1 ∨ j = 0 ∨ j = n - 1
    · have hmem : (i, j, 1) ∈ fourCornersSplit n s := by
        apply Finset.mem_union_right
        simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        unfold cornerRegion at hR
        rcases hbor with rfl | rfl | rfl | rfl
        · rcases hR.2 with hj' | hj'
          · left; left; left; left; left; left; left; exact ⟨j, hj', rfl⟩
          · left; left; left; left; left; left; right; exact ⟨n - 1 - j, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · rcases hR.2 with hj' | hj'
          · left; left; left; left; left; right; exact ⟨j, hj', rfl⟩
          · left; left; left; left; right; exact ⟨n - 1 - j, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · rcases hR.1 with hi' | hi'
          · left; left; left; right; exact ⟨i, hi', rfl⟩
          · left; right; exact ⟨n - 1 - i, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
        · rcases hR.1 with hi' | hi'
          · left; left; right; exact ⟨i, hi', rfl⟩
          · right; exact ⟨n - 1 - i, by omega, by exact mk3_eq (by omega) (by omega) (by omega)⟩
      refine ⟨(i, j, 1), hmem, by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
      intro r hr hc
      rw [fourCornersSplit, Finset.mem_union] at hr
      rcases hr with hr | hr
      · rcases huniq_in r hr hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> omega
      · exact (huniq_rim r hr hc).2.2
    · unfold cornerRegion at hR
      rcases hR with ⟨hi' | hi', hj' | hj'⟩
      · refine ⟨(1, 1, s - 1), Finset.mem_union_left _ (by simp [fourInner]),
          by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc
        rw [fourCornersSplit, Finset.mem_union] at hr
        rcases hr with hr | hr
        · rcases huniq_in r hr hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> first | rfl | omega
        · have := (huniq_rim r hr hc).2.1; omega
      · refine ⟨(1, n - s, s - 1), Finset.mem_union_left _ (by simp [fourInner]),
          by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc
        rw [fourCornersSplit, Finset.mem_union] at hr
        rcases hr with hr | hr
        · rcases huniq_in r hr hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> first | rfl | omega
        · have := (huniq_rim r hr hc).2.1; omega
      · refine ⟨(n - s, 1, s - 1), Finset.mem_union_left _ (by simp [fourInner]),
          by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc
        rw [fourCornersSplit, Finset.mem_union] at hr
        rcases hr with hr | hr
        · rcases huniq_in r hr hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> first | rfl | omega
        · have := (huniq_rim r hr hc).2.1; omega
      · refine ⟨(n - s, n - s, s - 1), Finset.mem_union_left _ (by simp [fourInner]),
          by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
        intro r hr hc
        rw [fourCornersSplit, Finset.mem_union] at hr
        rcases hr with hr | hr
        · rcases huniq_in r hr hc with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> first | rfl | omega
        · have := (huniq_rim r hr hc).2.1; omega
  · intro hnot
    rw [card_filter_eq_zero_iff]
    intro q hq hcov
    rw [fourCornersSplit, Finset.mem_union] at hq
    rcases hq with hq | hq
    · unfold cornerRegion at hnot
      rcases huniq_in q hq hcov with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> omega
    · exact hnot (huniq_rim q hq hcov).1

private def HasBigCorner (D : Finset (ℕ × ℕ × ℕ)) : Prop :=
  2 ≤ (pieceAt D 0 0).2.2

private noncomputable def splitCorner (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  let s := (pieceAt D 0 0).2.2
  if s = n then borderSplit n else (D \ fourCorners n s) ∪ fourCornersSplit n s

private noncomputable def mergeCorner (n : ℕ) (D : Finset (ℕ × ℕ × ℕ)) : Finset (ℕ × ℕ × ℕ) :=
  let t := (pieceAt D 1 1).2.2
  if t = n - 2 then cornerFull n else (D \ fourCornersSplit n (t + 1)) ∪ fourCorners n (t + 1)

private lemma eq_cornerFull_of_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hn : 4 ≤ n)
    (hD : IsValid n D) (hmem : (0, 0, n) ∈ D) : D = cornerFull n := by
  ext q
  simp only [cornerFull, Finset.mem_singleton]
  constructor
  · intro hq
    have hqp : q ∈ pieces n := hD.1 hq
    rw [mem_pieces_iff] at hqp
    exact unique_cover hD (by omega : q.1 < n) (by omega : q.2.1 < n) hq hmem
      (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
  · rintro rfl; exact hmem

private lemma eq_borderSplit_of_mem {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} (hn : 4 ≤ n)
    (hD : IsValid n D) (hmem : (1, 1, n - 2) ∈ D) : D = borderSplit n := by
  have hsmall : ∀ q ∈ D, q ≠ (1, 1, n - 2) →
      q.2.2 = 1 ∧ (q.1 = 0 ∨ q.1 = n - 1 ∨ q.2.1 = 0 ∨ q.2.1 = n - 1) := by
    intro q hq hne
    have hqp : q ∈ pieces n := hD.1 hq
    rw [mem_pieces_iff] at hqp
    have hs1 : q.2.2 = 1 := by
      by_contra hns
      set i := max q.1 1
      set j := max q.2.1 1
      have heq := unique_cover hD (by omega : i < n) (by omega : j < n) hq hmem
        (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      exact hne heq
    refine ⟨hs1, ?_⟩
    by_contra hnot
    have heq := unique_cover hD (by omega : q.1 < n) (by omega : q.2.1 < n) hq hmem
      (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    exact hne heq
  ext q
  constructor
  · intro hq
    by_cases hqeq : q = (1, 1, n - 2)
    · subst hqeq; exact Finset.mem_insert_self _ _
    · have hqp : q ∈ pieces n := hD.1 hq
      rw [mem_pieces_iff] at hqp
      obtain ⟨hs1, hbor⟩ := hsmall q hq hqeq
      apply Finset.mem_insert_of_mem
      simp only [outerBorder, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      rcases q with ⟨x, y, s⟩
      simp only at hs1 hbor hqp
      subst hs1
      rcases hbor with rfl | rfl | rfl | rfl
      · left; left; left; exact ⟨y, by omega, rfl⟩
      · left; left; right; exact ⟨y, by omega, rfl⟩
      · left; right; exact ⟨x, by omega, rfl⟩
      · right; exact ⟨x, by omega, rfl⟩
  · intro hq
    rw [borderSplit, Finset.mem_insert] at hq
    rcases hq with rfl | hq
    · exact hmem
    · have hq' : q ∈ borderSplit n := Finset.mem_insert_of_mem hq
      have hqp : q ∈ pieces n := (isValid_borderSplit hn).1 hq'
      rw [mem_pieces_iff] at hqp
      have hq1 : q.2.2 = 1 ∧ (q.1 = 0 ∨ q.1 = n - 1 ∨ q.2.1 = 0 ∨ q.2.1 = n - 1) := by
        simp only [outerBorder, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hq
        rcases hq with (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) <;>
          (dsimp only; exact ⟨rfl, by omega⟩)
      set r := pieceAt D q.1 q.2.1
      have hrD : r ∈ D := pieceAt_mem hD (by omega) (by omega)
      have hrc : Covers r q.1 q.2.1 := pieceAt_covers hD (by omega) (by omega)
      have hrne : r ≠ (1, 1, n - 2) := by
        intro heq; rw [heq] at hrc; dsimp only [Covers] at hrc; omega
      have hrs1 := (hsmall r hrD hrne).1
      have hreq : r = q := by
        unfold Covers at hrc
        rcases r with ⟨rx, ry, rs⟩
        rcases q with ⟨qx, qy, qs⟩
        simp only at hrs1 hq1 hrc ⊢
        exact mk3_eq (by omega) (by omega) (by omega)
      exact hreq ▸ hrD

private lemma splitCorner_props {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hC : HasCenter n D) (hBig : HasBigCorner D) :
    IsValid n (splitCorner n D) ∧ HasCenter n (splitCorner n D) ∧
    ¬ HasBigCorner (splitCorner n D) ∧ mergeCorner n (splitCorner n D) = D := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  set q0 := pieceAt D 0 0
  have hq0D : q0 ∈ D := pieceAt_mem hD h0 h0
  have hq0p : q0 ∈ pieces n := hD.1 hq0D
  rw [mem_pieces_iff] at hq0p
  have hq0c : Covers q0 0 0 := pieceAt_covers hD h0 h0
  unfold Covers at hq0c
  set s := q0.2.2
  have hs2 : 2 ≤ s := hBig
  have hq0eq : q0 = (0, 0, s) :=
    Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)
  by_cases hsn : s = n
  · have hDeq : D = cornerFull n := eq_cornerFull_of_mem hn hD (by rw [← hsn, ← hq0eq]; exact hq0D)
    have hsp : splitCorner n D = borderSplit n := by simp [splitCorner, s, q0, hsn]
    have hval' : IsValid n (splitCorner n D) := hsp ▸ isValid_borderSplit hn
    have hC' : HasCenter n (splitCorner n D) := by
      rw [hsp]; exact ⟨1, by omega, Finset.mem_insert_self _ _⟩
    have hp0' : pieceAt (splitCorner n D) 0 0 = (0, 0, 1) := by
      rw [hsp]
      refine pieceAt_eq (isValid_borderSplit hn) h0 h0 ?_ (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      apply Finset.mem_insert_of_mem
      simp only [outerBorder, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      left; left; left; exact ⟨0, h0, rfl⟩
    have hnotBig' : ¬ HasBigCorner (splitCorner n D) := by
      simp [HasBigCorner, hp0']
    have hp1' : pieceAt (splitCorner n D) 1 1 = (1, 1, n - 2) := by
      rw [hsp]
      exact pieceAt_eq (isValid_borderSplit hn) h1 h1 (Finset.mem_insert_self _ _)
        (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    have hrt : mergeCorner n (splitCorner n D) = D := by
      dsimp only [mergeCorner]; rw [hp1']; simp [hDeq]
    exact ⟨hval', hC', hnotBig', hrt⟩
  · rcases hC with ⟨w, hw, hwD⟩
    have hw2 : 2 ≤ w := by
      by_contra hlt
      have hcases : w = 0 ∨ w = 1 := by omega
      rcases hcases with rfl | rfl
      · have heq := unique_cover hD h0 h0 hq0D hwD (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
        rw [hq0eq] at heq; simp only [Prod.mk.injEq] at heq; omega
      · have heq := unique_cover hD h1 h1 hq0D hwD (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
        rw [hq0eq] at heq; simp only [Prod.mk.injEq] at heq; omega
    have hsw : s ≤ w := by
      by_contra hgt
      have hwn : w < n := by omega
      have heq := unique_cover hD hwn hwn hq0D hwD (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [hq0eq] at heq; simp only [Prod.mk.injEq] at heq; omega
    have h2sn : 2 * s < n := by omega
    have h4sub : fourCorners n s ⊆ D := by
      have h00 : (0, 0, s) ∈ D := hq0eq ▸ hq0D
      have h01 : (0, n - s, s) ∈ D := by
        have h := hrefl_mem hD h00
        simpa [hrefl] using h
      have h10 : (n - s, 0, s) ∈ D := by
        have h := vrefl_mem hD h00
        simpa [vrefl] using h
      have h11 : (n - s, n - s, s) ∈ D := by
        have h := rot2_mem hD h00
        simpa [rot2] using h
      intro r hr
      simp only [fourCorners, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h00
      · exact h01
      · exact h10
      · exact h11
    have hsp : splitCorner n D = (D \ fourCorners n s) ∪ fourCornersSplit n s := by
      simp [splitCorner, s, q0, hsn]
    have hval' : IsValid n (splitCorner n D) := by
      rw [hsp]
      exact isValid_replace hD h4sub (fourCornersSplit_subset hs2 h2sn)
        (fourCorners_inv hs2 h2sn) (fourCornersSplit_inv hs2 h2sn)
        (fourCorners_exact hs2 h2sn) (fourCornersSplit_exact hs2 h2sn)
    have hC' : HasCenter n (splitCorner n D) := by
      refine ⟨w, hw, ?_⟩
      rw [hsp]
      apply Finset.mem_union_left
      rw [Finset.mem_sdiff]
      refine ⟨hwD, fun hmem => ?_⟩
      simp only [fourCorners, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      omega
    have hp0' : pieceAt (splitCorner n D) 0 0 = (0, 0, 1) := by
      refine pieceAt_eq hval' h0 h0 ?_ (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [hsp]
      apply Finset.mem_union_right
      apply Finset.mem_union_right
      simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      left; left; left; left; left; left; left; exact ⟨0, by omega, rfl⟩
    have hnotBig' : ¬ HasBigCorner (splitCorner n D) := by
      simp [HasBigCorner, hp0']
    have hp1' : pieceAt (splitCorner n D) 1 1 = (1, 1, s - 1) := by
      refine pieceAt_eq hval' h1 h1 ?_ (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [hsp]
      apply Finset.mem_union_right
      exact Finset.mem_union_left _ (by simp [fourInner])
    have hne : s - 1 ≠ n - 2 := by omega
    have hrt : mergeCorner n (splitCorner n D) = D := by
      dsimp only [mergeCorner]
      rw [hp1']
      simp only [hne, ↓reduceIte, show s - 1 + 1 = s by omega, hsp]
      exact replace_roundtrip hD h4sub (fourCornersSplit_subset hs2 h2sn)
        (fourCorners_exact hs2 h2sn) (fourCornersSplit_exact hs2 h2sn)
    exact ⟨hval', hC', hnotBig', hrt⟩

private lemma mergeCorner_props {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hn : 4 ≤ n) (hD : IsValid n D) (hC : HasCenter n D) (hnotBig : ¬ HasBigCorner D) :
    IsValid n (mergeCorner n D) ∧ HasCenter n (mergeCorner n D) ∧
    HasBigCorner (mergeCorner n D) ∧ splitCorner n (mergeCorner n D) = D := by
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  set q0 := pieceAt D 0 0
  have hq0D : q0 ∈ D := pieceAt_mem hD h0 h0
  have hq0p : q0 ∈ pieces n := hD.1 hq0D
  rw [mem_pieces_iff] at hq0p
  have hq0c : Covers q0 0 0 := pieceAt_covers hD h0 h0
  unfold Covers at hq0c
  have hq0eq : q0 = (0, 0, 1) := by
    unfold HasBigCorner at hnotBig
    change ¬ 2 ≤ q0.2.2 at hnotBig
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  have h001 : (0, 0, 1) ∈ D := hq0eq ▸ hq0D
  rcases hC with ⟨w, hw, hwD⟩
  have hw_pos : 1 ≤ w := by
    by_contra h0w
    have hw0 : w = 0 := by omega
    subst hw0
    have heq := unique_cover hD h0 h0 h001 hwD (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩) (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    simp only [Prod.mk.injEq] at heq
    omega
  by_cases hw1 : w = 1
  · subst hw1
    have hDeq : D = borderSplit n := eq_borderSplit_of_mem hn hD hwD
    have hp1 : pieceAt D 1 1 = (1, 1, n - 2) :=
      pieceAt_eq hD h1 h1 hwD (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    have hmg : mergeCorner n D = cornerFull n := by simp [mergeCorner, hp1]
    have hval' : IsValid n (mergeCorner n D) := hmg ▸ isValid_cornerFull hn
    have hC' : HasCenter n (mergeCorner n D) := by
      rw [hmg]; exact ⟨0, by omega, Finset.mem_singleton_self _⟩
    have hp0' : pieceAt (mergeCorner n D) 0 0 = (0, 0, n) := by
      rw [hmg]
      exact pieceAt_eq (isValid_cornerFull hn) h0 h0 (Finset.mem_singleton_self _)
        (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    have hBig' : HasBigCorner (mergeCorner n D) := by
      unfold HasBigCorner; rw [hp0']; dsimp only; omega
    have hrt : splitCorner n (mergeCorner n D) = D := by
      dsimp only [splitCorner]; rw [hp0']; simp [hDeq]
    exact ⟨hval', hC', hBig', hrt⟩
  · have hw2 : 2 ≤ w := by omega
    set q1 := pieceAt D 1 1
    have hq1D : q1 ∈ D := pieceAt_mem hD h1 h1
    have hq1p : q1 ∈ pieces n := hD.1 hq1D
    rw [mem_pieces_iff] at hq1p
    have hq1c : Covers q1 1 1 := pieceAt_covers hD h1 h1
    unfold Covers at hq1c
    have h1xy : q1.1 = q1.2.1 := by
      have hr := refl_mem hD hq1D
      have hrc : Covers (refl q1) 1 1 := by dsimp only [Covers, refl]; exact ⟨by omega, by omega, by omega, by omega⟩
      have heq := unique_cover hD h1 h1 hq1D hr hq1c hrc
      exact congrArg Prod.fst heq
    have h1x : q1.1 = 1 := by
      by_contra hne
      have hx0 : q1.1 = 0 := by omega
      have h0c : Covers q1 0 0 := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
      have heq := unique_cover hD h0 h0 hq1D h001 h0c (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [heq] at hq1c; dsimp only at hq1c
      omega
    set t := q1.2.2
    have ht1 : 1 ≤ t := hq1p.1
    have hq1eq : q1 = (1, 1, t) :=
      Prod.ext h1x (Prod.ext (h1xy.symm.trans h1x) rfl)
    have htw : t + 1 ≤ w := by
      by_contra hgt
      have hwn : w < n := by omega
      have hq1w : Covers q1 w w := by rw [hq1eq]; dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
      have heq := unique_cover hD hwn hwn hq1D hwD hq1w (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [hq1eq] at heq; simp only [Prod.mk.injEq] at heq; omega
    set s := t + 1
    have hs2 : 2 ≤ s := by omega
    have h2sn : 2 * s < n := by omega
    have hsplit_sub : fourCornersSplit n s ⊆ D := by
      have h11 : (1, 1, t) ∈ D := hq1eq ▸ hq1D
      have h_in : fourInner n s ⊆ D := by
        have ha : (1, n - s, t) ∈ D := by
          have h := hrefl_mem hD h11
          simpa [hrefl, show n - 1 - t = n - s by omega] using h
        have hb : (n - s, 1, t) ∈ D := by
          have h := vrefl_mem hD h11
          simpa [vrefl, show n - 1 - t = n - s by omega] using h
        have hc : (n - s, n - s, t) ∈ D := by
          have h := rot2_mem hD h11
          simpa [rot2, show n - 1 - t = n - s by omega] using h
        intro r hr
        simp only [fourInner, Finset.mem_insert, Finset.mem_singleton, show s - 1 = t by omega] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h11
        · exact ha
        · exact hb
        · exact hc
      have htop_left : ∀ j, j < s → (0, j, 1) ∈ D := by
        intro j hjs
        by_cases hj0 : j = 0
        · subst hj0; exact h001
        · have hj : j < n := by omega
          set r := pieceAt D 0 j
          have hrD : r ∈ D := pieceAt_mem hD h0 hj
          have hrp : r ∈ pieces n := hD.1 hrD
          rw [mem_pieces_iff] at hrp
          have hrc : Covers r 0 j := pieceAt_covers hD h0 hj
          unfold Covers at hrc
          have hrs1 : r.2.2 = 1 := by
            by_contra hne
            have hrc1 : Covers r 1 j := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
            have h11c : Covers (1, 1, t) 1 j := by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩
            have heq := unique_cover hD h1 hj hrD h11 hrc1 h11c
            rw [heq] at hrc; dsimp only at hrc
            omega
          convert hrD using 1
          rcases r with ⟨rx, ry, rs⟩
          dsimp only at *
          exact mk3_eq (by omega) (by omega) (by omega)
      have h_rims : fourRims n s ⊆ D := by
        intro r hr
        simp only [fourRims, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hr
        rcases hr with (((((((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) |
            ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
        · exact htop_left a ha
        · have h := hrefl_mem hD (htop_left a ha)
          simpa [hrefl, show n - a - 1 = n - 1 - a by omega] using h
        · have h := vrefl_mem hD (htop_left a ha)
          simpa [vrefl] using h
        · have h := rot2_mem hD (htop_left a ha)
          simpa [rot2, show n - a - 1 = n - 1 - a by omega] using h
        · have h := refl_mem hD (htop_left a ha)
          simpa [refl] using h
        · have h := refl_mem hD (vrefl_mem hD (htop_left a ha))
          simpa [refl, vrefl] using h
        · have h := refl_mem hD (hrefl_mem hD (htop_left a ha))
          simpa [refl, hrefl, show n - a - 1 = n - 1 - a by omega] using h
        · have h := refl_mem hD (rot2_mem hD (htop_left a ha))
          simpa [refl, rot2, show n - a - 1 = n - 1 - a by omega] using h
      exact Finset.union_subset h_in h_rims
    have hne : t ≠ n - 2 := by omega
    have hmg : mergeCorner n D = (D \ fourCornersSplit n s) ∪ fourCorners n s := by
      simp [mergeCorner, t, q1, s, hne]
    have hval' : IsValid n (mergeCorner n D) := by
      rw [hmg]
      exact isValid_replace hD hsplit_sub (fourCorners_subset hs2 h2sn)
        (fourCornersSplit_inv hs2 h2sn) (fourCorners_inv hs2 h2sn)
        (fourCornersSplit_exact hs2 h2sn) (fourCorners_exact hs2 h2sn)
    have hC' : HasCenter n (mergeCorner n D) := by
      refine ⟨w, hw, ?_⟩
      rw [hmg]
      apply Finset.mem_union_left
      rw [Finset.mem_sdiff]
      refine ⟨hwD, fun hmem => ?_⟩
      have hwn : w < n := by omega
      have hnotR : ¬ cornerRegion n s w w := by unfold cornerRegion; omega
      have h0 := (fourCornersSplit_exact hs2 h2sn w hwn w hwn).2 hnotR
      rw [card_filter_eq_zero_iff] at h0
      exact h0 _ hmem (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
    have hp0' : pieceAt (mergeCorner n D) 0 0 = (0, 0, s) := by
      refine pieceAt_eq hval' h0 h0 ?_ (by dsimp only [Covers]; exact ⟨by omega, by omega, by omega, by omega⟩)
      rw [hmg]
      exact Finset.mem_union_right _ (by simp [fourCorners])
    have hBig' : HasBigCorner (mergeCorner n D) := by
      unfold HasBigCorner; rw [hp0']; dsimp only; omega
    have hsn : s ≠ n := by omega
    have hrt : splitCorner n (mergeCorner n D) = D := by
      dsimp only [splitCorner]
      rw [hp0']
      simp only [hsn, ↓reduceIte, hmg]
      exact replace_roundtrip hD hsplit_sub (fourCorners_subset hs2 h2sn)
        (fourCornersSplit_exact hs2 h2sn) (fourCorners_exact hs2 h2sn)
    exact ⟨hval', hC', hBig', hrt⟩

-- ============================================================
-- Putting both bijections together: 4 | a n for n > 3
-- ============================================================

private lemma two_mul_card_of_bij {α : Type*} [DecidableEq α] {S : Finset α} (P : α → Prop)
    [DecidablePred P]
    (f g : α → α)
    (hf : ∀ x ∈ S, P x → f x ∈ S ∧ ¬ P (f x) ∧ g (f x) = x)
    (hg : ∀ y ∈ S, ¬ P y → g y ∈ S ∧ P (g y) ∧ f (g y) = y) :
    S.card = 2 * (S.filter P).card := by
  have hpart : S.card = (S.filter P).card + (S.filter (fun x => ¬ P x)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
  have hbij : (S.filter P).card = (S.filter (fun x => ¬ P x)).card := by
    refine Finset.card_bij' (fun x _ => f x) (fun y _ => g y) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨(hf x hx.1 hx.2).1, (hf x hx.1 hx.2).2.1⟩
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨(hg y hy.1 hy.2).1, (hg y hy.1 hy.2).2.1⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (hf x hx.1 hx.2).2.2
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact (hg y hy.1 hy.2).2.2
  omega

open Classical in
private lemma main_proof : ∀ n : ℕ, 3 < n → 4 ∣ a n := by
  intro n hn3
  have hn : 4 ≤ n := by omega
  set S := (pieces n).powerset.filter (fun D => IsSymDissection n D)
  have hmemS : ∀ D, D ∈ S ↔ IsValid n D := by
    intro D
    simp only [S, Finset.mem_filter, Finset.mem_powerset, IsValid]
  have h1 : S.card = 2 * (S.filter (HasCenter n)).card := by
    refine two_mul_card_of_bij (HasCenter n) (splitCenter n) (mergeCenter n) ?_ ?_
    · intro D hD hC
      rw [hmemS] at hD
      obtain ⟨hval, hnotC, hrt⟩ := not_hasCenter_of_splitCenter hn hD hC
      exact ⟨(hmemS _).mpr hval, hnotC, hrt⟩
    · intro D hD hnotC
      rw [hmemS] at hD
      obtain ⟨hval, hC, hrt⟩ := hasCenter_of_mergeCenter hn hD hnotC
      exact ⟨(hmemS _).mpr hval, hC, hrt⟩
  set C := S.filter (HasCenter n)
  have hmemC : ∀ D, D ∈ C ↔ IsValid n D ∧ HasCenter n D := by
    intro D
    simp only [C, Finset.mem_filter, hmemS]
  have h2 : C.card = 2 * (C.filter HasBigCorner).card := by
    refine two_mul_card_of_bij HasBigCorner (splitCorner n) (mergeCorner n) ?_ ?_
    · intro D hD hBig
      rw [hmemC] at hD
      obtain ⟨hval, hC', hnotBig, hrt⟩ := splitCorner_props hn hD.1 hD.2 hBig
      exact ⟨(hmemC _).mpr ⟨hval, hC'⟩, hnotBig, hrt⟩
    · intro D hD hnotBig
      rw [hmemC] at hD
      obtain ⟨hval, hC', hBig, hrt⟩ := mergeCorner_props hn hD.1 hD.2 hnotBig
      exact ⟨(hmemC _).mpr ⟨hval, hC'⟩, hBig, hrt⟩
  show 4 ∣ S.card
  rw [h1, h2]
  exact ⟨(C.filter HasBigCorner).card, by ring⟩

end A226978Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a226978.main :=
  A226978Proof.main_proof
