import OMAStatements.S_mo_315477
import Mathlib

/-!
Let c = (0,0) be a corner, with neighbours a = (0,1) and b = (1,0). For s a k-subset of the other
cells, the sets insert c (insert a s) and insert c (insert b s) are (k+2)-subsets in which c has
exactly one neighbour, so they are not all-even. These two families are disjoint and each has
C(N-3, k) members, so they can be removed from the C(N, k+2) subsets of size k+2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  let c : OMA.S_mo_315477.Grid m n := (0, 0)
  let a : OMA.S_mo_315477.Grid m n := (0, 1)
  let b : OMA.S_mo_315477.Grid m n := (1, 0)
  have hca : c ≠ a := by
    intro h
    have h' := congrArg (fun p : OMA.S_mo_315477.Grid m n => p.2.val) h
    simp [c, a] at h'
  have hcb : c ≠ b := by
    intro h
    have h' := congrArg (fun p : OMA.S_mo_315477.Grid m n => p.1.val) h
    simp [c, b] at h'
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (fun p : OMA.S_mo_315477.Grid m n => p.1.val) h
    simp [a, b] at h'
  have hAdj : ∀ y, OMA.S_mo_315477.Adjacent c y ↔ y = a ∨ y = b := by
    rintro ⟨y1, y2⟩
    simp only [OMA.S_mo_315477.Adjacent, c, a, b, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero,
      Fin.val_one]
    constructor <;> intro h <;> omega
  let U : Finset (OMA.S_mo_315477.Grid m n) := Finset.univ \ {c, a, b}
  have h3 : ({c, a, b} : Finset (OMA.S_mo_315477.Grid m n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  have hU : U.card = (m + 2) * (n + 2) - 3 := by
    show (Finset.univ \ {c, a, b}).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), h3, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hnot : ∀ s ∈ U.powersetCard k, c ∉ s ∧ a ∉ s ∧ b ∉ s := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact (Finset.mem_sdiff.1 (hs.1 h)).2 (by simp)
    · exact (Finset.mem_sdiff.1 (hs.1 h)).2 (by simp)
    · exact (Finset.mem_sdiff.1 (hs.1 h)).2 (by simp)
  have hA : ∀ s ∈ U.powersetCard k, a ∉ s := fun s hs => (hnot s hs).2.1
  have hB : ∀ s ∈ U.powersetCard k, b ∉ s := fun s hs => (hnot s hs).2.2
  have hcardG : ∀ x : OMA.S_mo_315477.Grid m n, c ≠ x → (∀ s ∈ U.powersetCard k, x ∉ s) →
      ((U.powersetCard k).image (fun s => insert c (insert x s))).card = U.card.choose k := by
    intro x hx hxs
    rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
    intro s1 hs1 s2 hs2 heq
    have heq' : insert c (insert x s1) = insert c (insert x s2) := heq
    have e1 : ((insert c (insert x s1)).erase c).erase x = s1 := by
      rw [Finset.erase_insert (by simp [hx, (hnot s1 hs1).1]), Finset.erase_insert (hxs s1 hs1)]
    have e2 : ((insert c (insert x s2)).erase c).erase x = s2 := by
      rw [Finset.erase_insert (by simp [hx, (hnot s2 hs2).1]), Finset.erase_insert (hxs s2 hs2)]
    rw [← e1, ← e2, heq']
  have hmemP : ∀ x : OMA.S_mo_315477.Grid m n, c ≠ x → (∀ s ∈ U.powersetCard k, x ∉ s) →
      ∀ s ∈ U.powersetCard k, insert c (insert x s) ∈ Finset.univ.powersetCard (k + 2) := by
    intro x hx hxs s hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [hx, (hnot s hs).1]),
      Finset.card_insert_of_notMem (hxs s hs), (Finset.mem_powersetCard.1 hs).2]
  let B1 := (U.powersetCard k).image (fun s => insert c (insert a s))
  let B2 := (U.powersetCard k).image (fun s => insert c (insert b s))
  have hc1 : B1.card = U.card.choose k := hcardG a hca hA
  have hc2 : B2.card = U.card.choose k := hcardG b hcb hB
  have hsub : B1 ∪ B2 ⊆ Finset.univ.powersetCard (k + 2) := by
    intro t ht
    simp only [B1, B2, Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hmemP a hca hA s hs
    · exact hmemP b hcb hB s hs
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [B1, B2, Finset.mem_image] at h1 h2
    obtain ⟨s, hs, rfl⟩ := h1
    obtain ⟨s', _, heq⟩ := h2
    have hb : b ∈ insert c (insert a s) := by
      rw [← heq]
      simp
    simp [hcb.symm, hab.symm, (hnot s hs).2.2] at hb
  have hbad : ∀ t ∈ B1 ∪ B2, t ∉ OMA.S_mo_315477.evenSubsets m n (k + 2) := by
    intro t ht hev
    simp only [OMA.S_mo_315477.evenSubsets, Finset.mem_filter] at hev
    have key : ∃ x, (x = a ∨ x = b) ∧ ∃ s ∈ U.powersetCard k, t = insert c (insert x s) := by
      simp only [B1, B2, Finset.mem_union, Finset.mem_image] at ht
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨a, Or.inl rfl, s, hs, rfl⟩
      · exact ⟨b, Or.inr rfl, s, hs, rfl⟩
    obtain ⟨x, hx, s, hs, rfl⟩ := key
    have h1 := hev.2 c (Finset.mem_insert_self _ _)
    rw [Finset.card_eq_one.2 ⟨x, Finset.ext fun y => ?_⟩] at h1
    · exact Nat.not_even_one h1
    · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      rw [hAdj y]
      obtain ⟨_, ha, hb⟩ := hnot s hs
      constructor
      · rintro ⟨hy, hy'⟩
        rcases hy with rfl | rfl | hy
        · exfalso
          rcases hy' with h | h
          · exact hca h
          · exact hcb h
        · rfl
        · exfalso
          rcases hy' with rfl | rfl
          · exact ha hy
          · exact hb hy
      · rintro rfl
        exact ⟨Or.inr (Or.inl rfl), hx⟩
  have hsubE : OMA.S_mo_315477.evenSubsets m n (k + 2) ⊆
      (Finset.univ.powersetCard (k + 2)) \ (B1 ∪ B2) := by
    intro t ht
    rw [Finset.mem_sdiff]
    refine ⟨?_, fun h => hbad t h ht⟩
    simp only [OMA.S_mo_315477.evenSubsets, Finset.mem_filter] at ht
    exact ht.1
  calc (OMA.S_mo_315477.evenSubsets m n (k + 2)).card
      ≤ ((Finset.univ.powersetCard (k + 2)) \ (B1 ∪ B2)).card := Finset.card_le_card hsubE
    _ = (Finset.univ.powersetCard (k + 2)).card - (B1 ∪ B2).card :=
        Finset.card_sdiff_of_subset hsub
    _ = _ := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hc1, hc2, hU, two_mul]
