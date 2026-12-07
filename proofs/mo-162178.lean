import OMAStatements.S_mo_162178
import Mathlib

/-! Part 1: `B ↦ hull B` with inverse `K ↦ S ∩ K`; a lattice polytope `K = hull V` inside
`hull S` has `V ⊆ S`, so `hull (S ∩ K) = K`. Part 2: for `B ≠ S` pick `x ∈ S \ B` for which
`S ∩ hull (insert x B)` is smallest. Another point `z` of `S` in that hull would give a smaller
hull `hull (insert z B)` not containing `x`, because `x ∈ hull (insert z B)` and
`z ∈ hull (insert x B)` force `x = z` or `x ∈ hull B`. -/

open scoped Classical

namespace OMA.X162178

open Set OMA.S_mo_162178

theorem swap_eq {d : ℕ} {B : Set (Space d)} (hB : B.Nonempty) {x z : Space d}
    (hx : x ∈ convexHull ℝ (insert z B)) (hz : z ∈ convexHull ℝ (insert x B))
    (hxB : x ∉ convexHull ℝ B) : x = z := by
  rw [convexHull_insert hB, mem_convexJoin] at hx hz
  obtain ⟨a, ha, b, hb, hxs⟩ := hx
  obtain ⟨a', ha', b', hb', hzs⟩ := hz
  rw [mem_singleton_iff] at ha ha'
  rw [ha] at hxs
  rw [ha'] at hzs
  obtain ⟨p, q, hp, hq, hpq, hx1⟩ := hxs
  obtain ⟨p', q', hp', hq', hpq', hz1⟩ := hzs
  by_cases hc : p * p' = 1
  · have h1 : p = 1 := by nlinarith
    have h2 : q = 0 := by linarith
    rw [← hx1, h1, h2]; simp
  · exfalso
    apply hxB
    have hc' : 0 < 1 - p * p' := by
      have : p * p' ≤ 1 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (fun h => hc (by linarith))
    have key : (1 - p * p') • x = (p * q') • b' + q • b := by
      have e : x = (p * p') • x + (p * q') • b' + q • b := by
        conv_lhs => rw [← hx1, ← hz1]
        rw [smul_add, smul_smul, smul_smul]
      calc (1 - p * p') • x = x - (p * p') • x := by rw [sub_smul, one_smul]
        _ = ((p * p') • x + (p * q') • b' + q • b) - (p * p') • x := by rw [← e]
        _ = (p * q') • b' + q • b := by abel
    have hx' : x = ((1 - p * p')⁻¹ * (p * q')) • b' + ((1 - p * p')⁻¹ * q) • b := by
      rw [mul_smul (1 - p * p')⁻¹ (p * q'), mul_smul (1 - p * p')⁻¹ q, ← smul_add, ← key, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]
    rw [hx']
    apply convex_convexHull ℝ B hb' hb
    · positivity
    · exact mul_nonneg (inv_nonneg.mpr hc'.le) hq
    · rw [← mul_add]
      have : p * q' + q = 1 - p * p' := by
        have : q' = 1 - p' := by linarith
        have : q = 1 - p := by linarith
        subst_vars; ring
      rw [this, inv_mul_cancel₀ hc'.ne']

end OMA.X162178

open OMA.X162178 OMA.S_mo_162178 Set in
theorem OMA.solution : type_of% @OMA.S_mo_162178.main := by
  intro d S hS
  have hSint : ∀ x ∈ S, integral x := fun x hx => ((hS x).mp hx).1
  have hSmem : ∀ x, integral x → x ∈ hull S → x ∈ S := fun x h1 h2 => (hS x).mpr ⟨h1, h2⟩
  -- the key identity for part 1
  have hkey : ∀ K : Set (Space d), contained S K →
      hull (S.filter (fun x => x ∈ K)) = K := by
    intro K ⟨hKS, _, V, hV, hKV⟩
    subst hKV
    unfold hull at *
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      intro x hx
      rw [Finset.coe_filter] at hx
      exact hx.2
    · apply convexHull_mono
      intro v hv
      rw [Finset.coe_filter]
      exact ⟨hSmem v (hV v hv) (hKS (subset_convexHull ℝ _ hv)), subset_convexHull ℝ _ hv⟩
  refine ⟨⟨⟨fun B => ⟨hull B.val, ?_⟩, fun K => ⟨S.filter (fun x => x ∈ K.val), ?_⟩, ?_, ?_⟩,
    fun B => rfl⟩, ?_⟩
  · refine ⟨convexHull_mono (Finset.coe_subset.mpr B.2.1), ?_, B.val,
      fun v hv => hSint v (B.2.1 hv), rfl⟩
    rw [hull, affineSpan_convexHull]
    exact B.2.2.2
  · refine ⟨Finset.filter_subset _ _, fun x hx hxh => ?_, ?_⟩
    · rw [hkey K.val K.2] at hxh
      exact Finset.mem_filter.mpr ⟨hx, hxh⟩
    · have h1 := congrArg (affineSpan ℝ) (hkey K.val K.2)
      rw [hull, affineSpan_convexHull] at h1
      rw [spanPts, h1]
      exact K.2.2.1
  · intro B
    apply Subtype.ext
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxh⟩; exact B.2.2.1 x hx hxh
    · intro hx; exact ⟨B.2.1 hx, subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)⟩
  · intro K
    exact Subtype.ext (hkey K.val K.2)
  · -- part 2
    have hstep : ∀ B : {B // fullClosed S B}, B.val ≠ S →
        ∃ x ∈ S \ B.val, fullClosed S (insert x B.val) := by
      intro ⟨B, hBS, hBc, hBsp⟩ hne
      simp only at hne ⊢
      have hBne : (B : Set (Space d)).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        have : spanPts S = ⊥ := by rw [← hBsp, spanPts, h0, AffineSubspace.span_empty]
        rw [spanPts, affineSpan_eq_bot, Finset.coe_eq_empty] at this
        apply hne
        rw [this]
        exact Finset.coe_eq_empty.mp h0
      have hT : (S \ B).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro h; exact hne (Finset.Subset.antisymm hBS h)
      obtain ⟨x, hxT, hxmin⟩ := Finset.exists_min_image (S \ B)
        (fun x => (S.filter (fun y => y ∈ hull (insert x B))).card) hT
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hxT).1
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hxT).2
      have hxhB : x ∉ convexHull ℝ (B : Set (Space d)) := fun h => hxB (hBc x hxS h)
      have hcl : ∀ z ∈ S, z ∈ hull (insert x B) → z ∈ insert x B := by
        intro z hzS hzh
        by_contra hzn
        rw [Finset.mem_insert, not_or] at hzn
        have hzT : z ∈ S \ B := Finset.mem_sdiff.mpr ⟨hzS, hzn.2⟩
        have hsub : hull (insert z B) ⊆ hull (insert x B) := by
          apply convexHull_min _ (convex_convexHull ℝ _)
          rw [Finset.coe_insert]
          apply Set.insert_subset hzh
          rw [hull, Finset.coe_insert]
          exact (Set.subset_insert _ _).trans (subset_convexHull ℝ _)
        have hxz : x ∉ hull (insert z B) := by
          intro h
          rw [hull, Finset.coe_insert] at h hzh
          exact hzn.1 (swap_eq hBne h hzh hxhB).symm
        have hlt : (S.filter (fun y => y ∈ hull (insert z B))).card <
            (S.filter (fun y => y ∈ hull (insert x B))).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, Finset.mem_filter.mpr ⟨hxS, ?_⟩, fun h => hxz (Finset.mem_filter.mp h).2⟩
            rw [hull, Finset.coe_insert]
            exact subset_convexHull ℝ _ (Set.mem_insert _ _)
          · intro y hy
            rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hsub hy.2⟩
        exact absurd (hxmin z hzT) (not_le.mpr hlt)
      refine ⟨x, hxT, Finset.insert_subset hxS hBS, hcl, ?_⟩
      apply le_antisymm
      · exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.insert_subset hxS hBS))
      · rw [← hBsp]
        exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert _ _))
    let parent : {B // fullClosed S B} → {B // fullClosed S B} := fun B =>
      if h : B.val = S then B else
        ⟨insert (Classical.choose (hstep B h)) B.val,
          (Classical.choose_spec (hstep B h)).2⟩
    have hpar1 : ∀ B, B.val = S → (parent B).val = S := by
      intro B hB
      simp only [parent, dif_pos hB]
      exact hB
    have hpar2 : ∀ B, B.val ≠ S → ∃ x ∈ S \ B.val, (parent B).val = insert x B.val := by
      intro B hB
      refine ⟨Classical.choose (hstep B hB), (Classical.choose_spec (hstep B hB)).1, ?_⟩
      simp only [parent, dif_neg hB]
    refine ⟨parent, hpar1, hpar2, ?_⟩
    have hit : ∀ k : ℕ, ∀ B : {B // fullClosed S B}, S.card - B.val.card = k →
        (parent^[k] B).val = S := by
      intro k
      induction k with
      | zero =>
        intro B hB
        simp only [Function.iterate_zero, id]
        exact Finset.eq_of_subset_of_card_le B.2.1 (by omega)
      | succ k ih =>
        intro B hB
        rw [Function.iterate_succ_apply]
        have hne : B.val ≠ S := by
          intro h; rw [h] at hB; omega
        obtain ⟨x, hx, hpx⟩ := hpar2 B hne
        apply ih
        rw [hpx, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2]
        omega
    exact fun B => hit _ B rfl
