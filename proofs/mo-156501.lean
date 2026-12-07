import OMAStatements.S_mo_156501

/-!
# Metric properties and non-naturality of the Bunke–Shearer graph distance (MO 156501)

Proves `OMA.S_mo_156501.main`:
1. `graphDistance` takes values in `[0, 1]`, is symmetric, and vanishes iff `G ≃g H`.
2. The triangle inequality follows from intersecting two maximal common induced subgraphs
   in the intermediate vertex set `Fin n`, giving `L(G, H) + L(H, J) ≤ n + L(G, J)`,
   which yields `graphDistance G J ≤ graphDistance G H + graphDistance H J` in both regimes
   `n ≤ max m k` and `max m k < n`.
3. `graphDistance` is invariant under graph isomorphisms.
4. For `n ≥ 2`, choosing `G = H = ⊥` with `a = id` and `b = (· + 1)` on `Fin n` rules out
   any natural isomorphism selector `HasNaturalIsoChoice n`.
-/

namespace OMA.P_mo_156501

private lemma hasCommon_zero {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    OMA.S_mo_156501.HasCommonInducedGraph G H 0 :=
  ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

private lemma hasCommon_symm {m n r : ℕ}
    {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (h : OMA.S_mo_156501.HasCommonInducedGraph G H r) :
    OMA.S_mo_156501.HasCommonInducedGraph H G r := by
  rcases h with ⟨g, hh, hadj⟩
  exact ⟨hh, g, fun i j => (hadj i j).symm⟩

private lemma largestCommonOrder_le {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    OMA.S_mo_156501.largestCommonOrder G H ≤ min m n := by
  unfold OMA.S_mo_156501.largestCommonOrder
  classical
  refine Finset.sup_le fun r hr => ?_
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hr).1

private lemma le_largestCommonOrder {m n r : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n))
    (hr : r ≤ min m n) (h : OMA.S_mo_156501.HasCommonInducedGraph G H r) :
    r ≤ OMA.S_mo_156501.largestCommonOrder G H := by
  unfold OMA.S_mo_156501.largestCommonOrder
  classical
  have hmem : r ∈ (Finset.Iic (min m n)).filter (OMA.S_mo_156501.HasCommonInducedGraph G H) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr, h⟩
  exact Finset.le_sup (f := id) hmem

private lemma largestCommonOrder_has {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    OMA.S_mo_156501.HasCommonInducedGraph G H (OMA.S_mo_156501.largestCommonOrder G H) := by
  unfold OMA.S_mo_156501.largestCommonOrder
  classical
  let s := (Finset.Iic (min m n)).filter (OMA.S_mo_156501.HasCommonInducedGraph G H)
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _),
    hasCommon_zero G H⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := s.exists_mem_eq_sup' hne id
  have hr_has := (Finset.mem_filter.mp hr_mem).2
  change OMA.S_mo_156501.HasCommonInducedGraph G H (s.sup id)
  have hsup : s.sup id = s.sup' hne id := (Finset.sup'_eq_sup hne id).symm
  rw [hsup, hr_eq]
  exact hr_has

private lemma largestCommonOrder_symm {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    OMA.S_mo_156501.largestCommonOrder G H = OMA.S_mo_156501.largestCommonOrder H G := by
  unfold OMA.S_mo_156501.largestCommonOrder
  classical
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Iic, min_comm]
  exact and_congr_right fun _ => ⟨hasCommon_symm, hasCommon_symm⟩

private lemma hasCommon_congr {m m' n n' r : ℕ}
    {G : SimpleGraph (Fin m)} {G' : SimpleGraph (Fin m')}
    {H : SimpleGraph (Fin n)} {H' : SimpleGraph (Fin n')}
    (eG : G ≃g G') (eH : H ≃g H') :
    OMA.S_mo_156501.HasCommonInducedGraph G H r ↔
      OMA.S_mo_156501.HasCommonInducedGraph G' H' r := by
  constructor
  · rintro ⟨g, h, hadj⟩
    refine ⟨g.trans eG.toEquiv.toEmbedding, h.trans eH.toEquiv.toEmbedding, fun i j => ?_⟩
    simpa [eG.map_rel_iff, eH.map_rel_iff] using hadj i j
  · rintro ⟨g, h, hadj⟩
    refine ⟨g.trans eG.symm.toEquiv.toEmbedding, h.trans eH.symm.toEquiv.toEmbedding, fun i j => ?_⟩
    simpa [eG.symm.map_rel_iff, eH.symm.map_rel_iff] using hadj i j

private lemma graphDistance_eq {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    OMA.S_mo_156501.graphDistance G H =
      if max m n = 0 then 0 else
        1 - (OMA.S_mo_156501.largestCommonOrder G H : ℝ) / ((max m n : ℕ) : ℝ) := by
  unfold OMA.S_mo_156501.graphDistance
  simp only [Nat.cast_max]

private lemma graphDistance_nonneg {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    0 ≤ OMA.S_mo_156501.graphDistance G H := by
  rw [graphDistance_eq]
  split_ifs with hm
  · exact le_rfl
  · have hpos : (0 : ℝ) < ((max m n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hle : (OMA.S_mo_156501.largestCommonOrder G H : ℝ) ≤ ((max m n : ℕ) : ℝ) := by
      exact_mod_cast (largestCommonOrder_le G H).trans min_le_max
    rw [sub_nonneg, div_le_one hpos]
    exact hle

private lemma overlap_bound {m n k : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) (J : SimpleGraph (Fin k)) :
    OMA.S_mo_156501.largestCommonOrder G H + OMA.S_mo_156501.largestCommonOrder H J ≤
      n + OMA.S_mo_156501.largestCommonOrder G J := by
  obtain ⟨g₁, h₁, hadj₁⟩ := largestCommonOrder_has G H
  obtain ⟨h₂, j₂, hadj₂⟩ := largestCommonOrder_has H J
  let r₁ := OMA.S_mo_156501.largestCommonOrder G H
  let r₂ := OMA.S_mo_156501.largestCommonOrder H J
  let S₁ : Finset (Fin n) := Finset.univ.image h₁
  let S₂ : Finset (Fin n) := Finset.univ.image h₂
  let S : Finset (Fin n) := S₁ ∩ S₂
  let r := S.card
  have hS₁ : S₁.card = r₁ := by
    rw [Finset.card_image_of_injective _ h₁.injective, Finset.card_fin]
  have hS₂ : S₂.card = r₂ := by
    rw [Finset.card_image_of_injective _ h₂.injective, Finset.card_fin]
  have hr_le_min : r ≤ min m k := by
    have hr1 : r ≤ r₁ := by
      calc r ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
        _ = r₁ := hS₁
    have hr2 : r ≤ r₂ := by
      calc r ≤ S₂.card := Finset.card_le_card Finset.inter_subset_right
        _ = r₂ := hS₂
    exact le_min (hr1.trans ((largestCommonOrder_le G H).trans (min_le_left _ _)))
      (hr2.trans ((largestCommonOrder_le H J).trans (min_le_right _ _)))
  have hhas : OMA.S_mo_156501.HasCommonInducedGraph G J r := by
    let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hmem₁ : ∀ i : Fin r, (eS i : Fin n) ∈ S₁ :=
      fun i => (Finset.mem_inter.mp (eS i).2).1
    have hmem₂ : ∀ i : Fin r, (eS i : Fin n) ∈ S₂ :=
      fun i => (Finset.mem_inter.mp (eS i).2).2
    let f₁ : Fin r → Fin r₁ := fun i => Classical.choose (Finset.mem_image.mp (hmem₁ i))
    let f₂ : Fin r → Fin r₂ := fun i => Classical.choose (Finset.mem_image.mp (hmem₂ i))
    have hf₁ : ∀ i, h₁ (f₁ i) = (eS i : Fin n) :=
      fun i => (Classical.choose_spec (Finset.mem_image.mp (hmem₁ i))).2
    have hf₂ : ∀ i, h₂ (f₂ i) = (eS i : Fin n) :=
      fun i => (Classical.choose_spec (Finset.mem_image.mp (hmem₂ i))).2
    have hf₁_inj : Function.Injective f₁ := by
      intro a b hab
      apply eS.injective
      apply Subtype.ext
      rw [← hf₁ a, ← hf₁ b, hab]
    have hf₂_inj : Function.Injective f₂ := by
      intro a b hab
      apply eS.injective
      apply Subtype.ext
      rw [← hf₂ a, ← hf₂ b, hab]
    refine ⟨⟨g₁ ∘ f₁, g₁.injective.comp hf₁_inj⟩, ⟨j₂ ∘ f₂, j₂.injective.comp hf₂_inj⟩, ?_⟩
    intro a b
    calc G.Adj (g₁ (f₁ a)) (g₁ (f₁ b))
        ↔ H.Adj (h₁ (f₁ a)) (h₁ (f₁ b)) := hadj₁ (f₁ a) (f₁ b)
      _ ↔ H.Adj (h₂ (f₂ a)) (h₂ (f₂ b)) := by rw [hf₁ a, hf₁ b, hf₂ a, hf₂ b]
      _ ↔ J.Adj (j₂ (f₂ a)) (j₂ (f₂ b)) := hadj₂ (f₂ a) (f₂ b)
  have hr_le_GJ : r ≤ OMA.S_mo_156501.largestCommonOrder G J :=
    le_largestCommonOrder G J hr_le_min hhas
  have hunion : (S₁ ∪ S₂).card ≤ n := by
    calc (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  have hr_eq : r = (S₁ ∩ S₂).card := rfl
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  rw [hS₁, hS₂, ← hr_eq] at hcard
  dsimp [r₁, r₂] at hcard hr_le_GJ
  omega

end OMA.P_mo_156501

theorem OMA.solution : type_of% @OMA.S_mo_156501.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n G H
    refine ⟨OMA.P_mo_156501.graphDistance_nonneg G H, ?_, ?_, ?_⟩
    · rw [OMA.P_mo_156501.graphDistance_eq]
      split_ifs with hm
      · norm_num
      · have hpos : (0 : ℝ) ≤ (OMA.S_mo_156501.largestCommonOrder G H : ℝ) / ((max m n : ℕ) : ℝ) := by
          positivity
        linarith
    · simp only [OMA.S_mo_156501.graphDistance, max_comm,
        OMA.P_mo_156501.largestCommonOrder_symm G H]
    · constructor
      · intro h0
        rw [OMA.P_mo_156501.graphDistance_eq] at h0
        split_ifs at h0 with hm
        · have hm0 : m = 0 := Nat.eq_zero_of_le_zero ((le_max_left m n).trans_eq hm)
          have hn0 : n = 0 := Nat.eq_zero_of_le_zero ((le_max_right m n).trans_eq hm)
          subst hm0; subst hn0
          exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} => Fin.elim0 a⟩⟩
        · have hmax_pos : (0 : ℝ) < ((max m n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          have hdiv : (OMA.S_mo_156501.largestCommonOrder G H : ℝ) / ((max m n : ℕ) : ℝ) = 1 := by
            linarith
          have hL : OMA.S_mo_156501.largestCommonOrder G H = max m n := by
            exact_mod_cast (div_eq_one_iff_eq hmax_pos.ne').mp hdiv
          have hmn : m = n := by
            have hle := OMA.P_mo_156501.largestCommonOrder_le G H
            rw [hL] at hle
            omega
          subst hmn
          obtain ⟨g₀, h₀, hadj₀⟩ := OMA.P_mo_156501.largestCommonOrder_has G H
          let e_ord : Fin m ≃ Fin (OMA.S_mo_156501.largestCommonOrder G H) :=
            Equiv.cast (congrArg Fin (hL.trans (max_self m)).symm)
          let g : Fin m ↪ Fin m := e_ord.toEmbedding.trans g₀
          let h : Fin m ↪ Fin m := e_ord.toEmbedding.trans h₀
          have hadj : ∀ i j : Fin m, G.Adj (g i) (g j) ↔ H.Adj (h i) (h j) :=
            fun i j => hadj₀ (e_ord i) (e_ord j)
          have hg_bij : Function.Bijective g :=
            (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
          have hh_bij : Function.Bijective h :=
            (Fintype.bijective_iff_injective_and_card h).mpr ⟨h.injective, rfl⟩
          let eg := Equiv.ofBijective g hg_bij
          let eh := Equiv.ofBijective h hh_bij
          refine ⟨⟨eg.symm.trans eh, ?_⟩⟩
          intro a b
          have ha : g (eg.symm a) = a := eg.apply_symm_apply a
          have hb : g (eg.symm b) = b := eg.apply_symm_apply b
          calc H.Adj (eh (eg.symm a)) (eh (eg.symm b))
              ↔ H.Adj (h (eg.symm a)) (h (eg.symm b)) := Iff.rfl
            _ ↔ G.Adj (g (eg.symm a)) (g (eg.symm b)) := (hadj (eg.symm a) (eg.symm b)).symm
            _ ↔ G.Adj a b := by rw [ha, hb]
      · rintro ⟨e⟩
        have hmn : m = n := by
          simpa using Fintype.card_congr e.toEquiv
        subst hmn
        rw [OMA.P_mo_156501.graphDistance_eq]
        split_ifs with hm
        · rfl
        · have hhas : OMA.S_mo_156501.HasCommonInducedGraph G H m :=
            ⟨Function.Embedding.refl (Fin m), e.toEquiv.toEmbedding, fun i j => e.map_rel_iff.symm⟩
          have hge : m ≤ OMA.S_mo_156501.largestCommonOrder G H :=
            OMA.P_mo_156501.le_largestCommonOrder G H (by simp) hhas
          have hle : OMA.S_mo_156501.largestCommonOrder G H ≤ m := by
            simpa using OMA.P_mo_156501.largestCommonOrder_le G H
          have hL : OMA.S_mo_156501.largestCommonOrder G H = m := le_antisymm hle hge
          have hm_pos : (0 : ℝ) < (m : ℝ) := by
            rw [max_self] at hm
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          rw [max_self, hL, div_self hm_pos.ne', sub_self]
  · intro m n k G H J
    by_cases hmk : max m k = 0
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero ((le_max_left m k).trans_eq hmk)
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero ((le_max_right m k).trans_eq hmk)
      subst hm0; subst hk0
      have h0 : OMA.S_mo_156501.graphDistance G J = 0 := by
        simp [OMA.S_mo_156501.graphDistance]
      rw [h0]
      exact add_nonneg (OMA.P_mo_156501.graphDistance_nonneg G H)
        (OMA.P_mo_156501.graphDistance_nonneg H J)
    · by_cases hmn0 : max m n = 0
      · have hm0 : m = 0 := Nat.eq_zero_of_le_zero ((le_max_left m n).trans_eq hmn0)
        have hn0 : n = 0 := Nat.eq_zero_of_le_zero ((le_max_right m n).trans_eq hmn0)
        subst hm0; subst hn0
        have hL_GJ : OMA.S_mo_156501.largestCommonOrder G J = 0 := by
          have := OMA.P_mo_156501.largestCommonOrder_le G J
          omega
        have hL_HJ : OMA.S_mo_156501.largestCommonOrder H J = 0 := by
          have := OMA.P_mo_156501.largestCommonOrder_le H J
          omega
        rw [OMA.P_mo_156501.graphDistance_eq G J, OMA.P_mo_156501.graphDistance_eq G H,
          OMA.P_mo_156501.graphDistance_eq H J, if_neg hmk, if_pos hmn0, if_neg hmk,
          hL_GJ, hL_HJ]
        norm_num
      · by_cases hnk0 : max n k = 0
        · have hn0 : n = 0 := Nat.eq_zero_of_le_zero ((le_max_left n k).trans_eq hnk0)
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero ((le_max_right n k).trans_eq hnk0)
          subst hn0; subst hk0
          have hL_GJ : OMA.S_mo_156501.largestCommonOrder G J = 0 := by
            have := OMA.P_mo_156501.largestCommonOrder_le G J
            omega
          have hL_GH : OMA.S_mo_156501.largestCommonOrder G H = 0 := by
            have := OMA.P_mo_156501.largestCommonOrder_le G H
            omega
          rw [OMA.P_mo_156501.graphDistance_eq G J, OMA.P_mo_156501.graphDistance_eq G H,
            OMA.P_mo_156501.graphDistance_eq H J, if_neg hmk, if_neg hmk, if_pos hnk0,
            hL_GJ, hL_GH]
          norm_num
        · have hover := OMA.P_mo_156501.overlap_bound G H J
          have hL1 := OMA.P_mo_156501.largestCommonOrder_le G H
          have hL2 := OMA.P_mo_156501.largestCommonOrder_le H J
          have hL3 := OMA.P_mo_156501.largestCommonOrder_le G J
          have hmk_pos : (0 : ℝ) < ((max m k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmk)
          by_cases hn : n ≤ max m k
          · have hmn : max m n ≤ max m k := max_le (le_max_left _ _) hn
            have hnk : max n k ≤ max m k := max_le hn (le_max_right _ _)
            rw [OMA.P_mo_156501.graphDistance_eq G J, OMA.P_mo_156501.graphDistance_eq G H,
              OMA.P_mo_156501.graphDistance_eq H J, if_neg hmk, if_neg hmn0, if_neg hnk0]
            have h1 : (((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) / ((max m k : ℕ) : ℝ) ≤
                (((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) / ((max m n : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_left
              · exact sub_nonneg.mpr (by exact_mod_cast (hL1.trans min_le_max))
              · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn0)
              · exact_mod_cast hmn
            have h2 : (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J) / ((max m k : ℕ) : ℝ) ≤
                (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J) / ((max n k : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_left
              · exact sub_nonneg.mpr (by exact_mod_cast (hL2.trans min_le_max))
              · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnk0)
              · exact_mod_cast hnk
            have hc : (((max m k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G J) ≤
                (((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) +
                  (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J) := by
              have hnat : max m k + OMA.S_mo_156501.largestCommonOrder G H +
                  OMA.S_mo_156501.largestCommonOrder H J ≤
                  max m n + max n k + OMA.S_mo_156501.largestCommonOrder G J := by omega
              have hreal : ((max m k : ℕ) : ℝ) + OMA.S_mo_156501.largestCommonOrder G H +
                  OMA.S_mo_156501.largestCommonOrder H J ≤
                  ((max m n : ℕ) : ℝ) + ((max n k : ℕ) : ℝ) + OMA.S_mo_156501.largestCommonOrder G J := by
                exact_mod_cast hnat
              linarith
            have hdiv_c : 1 - (OMA.S_mo_156501.largestCommonOrder G J : ℝ) / ((max m k : ℕ) : ℝ) =
                (((max m k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G J) / ((max m k : ℕ) : ℝ) := by
              field_simp [hmk_pos.ne']
            have hdiv_a : 1 - (OMA.S_mo_156501.largestCommonOrder G H : ℝ) / ((max m n : ℕ) : ℝ) =
                (((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) / ((max m n : ℕ) : ℝ) := by
              have hpos : ((max m n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hmn0
              field_simp [hpos]
            have hdiv_b : 1 - (OMA.S_mo_156501.largestCommonOrder H J : ℝ) / ((max n k : ℕ) : ℝ) =
                (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J) / ((max n k : ℕ) : ℝ) := by
              have hpos : ((max n k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hnk0
              field_simp [hpos]
            rw [hdiv_c, hdiv_a, hdiv_b]
            calc (((max m k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G J) / ((max m k : ℕ) : ℝ)
                ≤ ((((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) +
                    (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J)) / ((max m k : ℕ) : ℝ) := by
                  exact div_le_div_of_nonneg_right hc hmk_pos.le
              _ = (((max m n : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder G H) / ((max m k : ℕ) : ℝ) +
                  (((max n k : ℕ) : ℝ) - OMA.S_mo_156501.largestCommonOrder H J) / ((max m k : ℕ) : ℝ) := by
                  rw [add_div]
              _ ≤ _ := add_le_add h1 h2
          · push Not at hn
            have hmn : max m n = n := max_eq_right (le_trans (le_max_left _ _) hn.le)
            have hnk : max n k = n := max_eq_left (le_trans (le_max_right _ _) hn.le)
            have hn0 : n ≠ 0 := by omega
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
            rw [OMA.P_mo_156501.graphDistance_eq G J, OMA.P_mo_156501.graphDistance_eq G H,
              OMA.P_mo_156501.graphDistance_eq H J]
            simp only [if_neg hmk, hmn, hnk, if_neg hn0]
            have h1 : (OMA.S_mo_156501.largestCommonOrder G H + OMA.S_mo_156501.largestCommonOrder H J : ℝ) ≤
                (n + OMA.S_mo_156501.largestCommonOrder G J : ℝ) := by exact_mod_cast hover
            have h2 : (OMA.S_mo_156501.largestCommonOrder G J : ℝ) / (n : ℝ) ≤
                (OMA.S_mo_156501.largestCommonOrder G J : ℝ) / ((max m k : ℕ) : ℝ) := by
              apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmk_pos
              exact_mod_cast hn.le
            have h3 : ((OMA.S_mo_156501.largestCommonOrder G H : ℝ) +
                  (OMA.S_mo_156501.largestCommonOrder H J : ℝ)) / (n : ℝ) ≤
                1 + (OMA.S_mo_156501.largestCommonOrder G J : ℝ) / (n : ℝ) := by
              calc ((OMA.S_mo_156501.largestCommonOrder G H : ℝ) +
                    (OMA.S_mo_156501.largestCommonOrder H J : ℝ)) / (n : ℝ)
                  ≤ ((n : ℝ) + OMA.S_mo_156501.largestCommonOrder G J) / (n : ℝ) := by
                    exact div_le_div_of_nonneg_right h1 hn_pos.le
                _ = 1 + (OMA.S_mo_156501.largestCommonOrder G J : ℝ) / (n : ℝ) := by
                    rw [add_div, div_self hn_pos.ne']
            rw [add_div] at h3
            linarith
  · intro m m' n n' G G' H H' eG eH
    have hmm' : m = m' := by simpa using Fintype.card_congr eG.toEquiv
    have hnn' : n = n' := by simpa using Fintype.card_congr eH.toEquiv
    have hL : OMA.S_mo_156501.largestCommonOrder G H =
        OMA.S_mo_156501.largestCommonOrder G' H' := by
      unfold OMA.S_mo_156501.largestCommonOrder
      classical
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Iic, hmm', hnn']
      exact and_congr_right fun _ => OMA.P_mo_156501.hasCommon_congr eG eH
    simp only [OMA.S_mo_156501.graphDistance, hmm', hnn', hL]
  · intro n hn hnat
    rcases hnat with ⟨choose, hchoose⟩
    let G : SimpleGraph (Fin n) := ⊥
    have : NeZero n := ⟨by omega⟩
    let one : Fin n := ⟨1, hn⟩
    let b : G ≃g G :=
      { toEquiv := Equiv.addRight one
        map_rel_iff' := by simp [G] }
    have h0 := hchoose G G ⟨RelIso.refl _⟩ (RelIso.refl _) b 0
    have hfix : choose G G ⟨RelIso.refl _⟩ 0 = choose G G ⟨RelIso.refl _⟩ 0 + one := by
      simpa [b] using h0
    have h1 : one = 0 := by
      have hsub := congrArg (fun x => x - choose G G ⟨RelIso.refl _⟩ 0) hfix
      simpa using hsub.symm
    have hval := congrArg Fin.val h1
    exact one_ne_zero hval
