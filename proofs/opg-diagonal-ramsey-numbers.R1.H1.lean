import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers OMA.R_opg_diagonal_ramsey_numbers_R1

private lemma has_clique_ramsey :
    ∀ n : ℕ, ∀ s t : ℕ, s + t = n →
      ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        (∃ S : Finset V, S.card = s ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) ∨
        (∃ T : Finset V, T.card = t ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ G.Adj x y) := by
  intro n
  induction n with
  | zero =>
    intro s t hst
    have hs : s = 0 := by omega
    subst hs
    refine ⟨0, fun V _ _ G _ _ => Or.inl ⟨∅, by simp⟩⟩
  | succ n ih =>
    intro s t hst
    cases s with
    | zero =>
      refine ⟨0, fun V _ _ G _ _ => Or.inl ⟨∅, by simp⟩⟩
    | succ s =>
      cases t with
      | zero =>
        refine ⟨0, fun V _ _ G _ _ => Or.inr ⟨∅, by simp⟩⟩
      | succ t =>
        obtain ⟨N₁, hN₁⟩ := ih s (t + 1) (by omega)
        obtain ⟨N₂, hN₂⟩ := ih (s + 1) t (by omega)
        refine ⟨N₁ + N₂ + 1, fun V _ _ G _ hcard => ?_⟩
        have hpos : 0 < Fintype.card V := by omega
        obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp hpos
        let U : Finset V := Finset.univ.erase v
        let A : Finset V := U.filter (fun u => G.Adj v u)
        let B : Finset V := U.filter (fun u => ¬ G.Adj v u)
        have hUcard : U.card = Fintype.card V - 1 := by
          simp [U, Finset.card_erase_of_mem (Finset.mem_univ v)]
        have hAB : A.card + B.card = U.card := by
          simpa [A, B] using Finset.card_filter_add_card_filter_not (s := U) (p := fun u => G.Adj v u)
        by_cases hA : N₁ ≤ A.card
        · let GA : SimpleGraph A := G.induce (A : Set V)
          have hcardA : N₁ ≤ Fintype.card A := by simpa using hA
          rcases hN₁ A GA hcardA with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
          · left
            let S' : Finset V := S.image Subtype.val
            have hv_not : v ∉ S' := by
              intro hv
              rw [Finset.mem_image] at hv
              obtain ⟨x, _, hx⟩ := hv
              have hxA : x.val ∈ A := x.property
              rw [hx] at hxA
              have hvU : v ∈ U := (Finset.mem_filter.mp hxA).1
              exact (Finset.mem_erase.mp hvU).1 rfl
            refine ⟨insert v S', ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv_not,
                Finset.card_image_of_injective _ Subtype.val_injective, hScard]
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact (hxy rfl).elim
              · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
                exact (Finset.mem_filter.mp b.property).2
              · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
                exact G.adj_symm (Finset.mem_filter.mp a.property).2
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
                exact hS a ha b hb (fun h => hxy (congrArg Subtype.val h))
          · right
            refine ⟨T.image Subtype.val, ?_, ?_⟩
            · rw [Finset.card_image_of_injective _ Subtype.val_injective, hTcard]
            · intro x hx y hy hxy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
              exact hT a ha b hb (fun h => hxy (congrArg Subtype.val h))
        · have hB : N₂ ≤ B.card := by omega
          let GB : SimpleGraph B := G.induce (B : Set V)
          have hcardB : N₂ ≤ Fintype.card B := by simpa using hB
          rcases hN₂ B GB hcardB with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
          · left
            refine ⟨S.image Subtype.val, ?_, ?_⟩
            · rw [Finset.card_image_of_injective _ Subtype.val_injective, hScard]
            · intro x hx y hy hxy
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
              exact hS a ha b hb (fun h => hxy (congrArg Subtype.val h))
          · right
            let T' : Finset V := T.image Subtype.val
            have hv_not : v ∉ T' := by
              intro hv
              rw [Finset.mem_image] at hv
              obtain ⟨x, _, hx⟩ := hv
              have hxB : x.val ∈ B := x.property
              rw [hx] at hxB
              have hvU : v ∈ U := (Finset.mem_filter.mp hxB).1
              exact (Finset.mem_erase.mp hvU).1 rfl
            refine ⟨insert v T', ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv_not,
                Finset.card_image_of_injective _ Subtype.val_injective, hTcard]
            · intro x hx y hy hxy
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact (hxy rfl).elim
              · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
                exact (Finset.mem_filter.mp b.property).2
              · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
                exact fun hadj => (Finset.mem_filter.mp a.property).2 (G.adj_symm hadj)
              · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
                obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
                exact hT a ha b hb (fun h => hxy (congrArg Subtype.val h))

private lemma isContained_top_of_clique {V : Type} {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hcard : S.card = k) (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) :
    (⊤ : SimpleGraph (Fin k)).IsContained G := by
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨⟨⟨fun i => (e i).val, ?_⟩, ?_⟩⟩
  · intro a b hab
    have hne : a ≠ b := hab
    have hval_ne : (e a).val ≠ (e b).val := fun h => hne (e.injective (Subtype.ext h))
    exact hcl (e a).val (e a).property (e b).val (e b).property hval_ne
  · intro a b h
    exact e.injective (Subtype.ext h)

private lemma diagonalRamsey_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diagonalRamsey k := by
  classical
  let P : Set ℕ := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}
  have hne : P.Nonempty := by
    obtain ⟨N, hN⟩ := has_clique_ramsey (k + k) k k rfl
    refine ⟨N, fun C => ?_⟩
    rcases hN (Fin N) C (by simp) with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
    · left
      exact isContained_top_of_clique hScard hS
    · right
      refine isContained_top_of_clique (G := Cᶜ) hTcard (fun x hx y hy hxy => ?_)
      exact ⟨hxy, hT x hx y hy hxy⟩
  have hmem : sInf P ∈ P := Nat.sInf_mem hne
  change 0 < sInf P
  by_contra h0
  have hsInf0 : sInf P = 0 := by omega
  rw [hsInf0] at hmem
  rcases hmem (⊥ : SimpleGraph (Fin 0)) with h | h
  · obtain ⟨f⟩ := h
    exact Fin.elim0 (f.toHom ⟨0, by omega⟩)
  · obtain ⟨f⟩ := h
    exact Fin.elim0 (f.toHom ⟨0, by omega⟩)

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro hcauchy
  let a : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
  have ha_cauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := hcauchy m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN j k hj hk) hm
  obtain ⟨M, hM⟩ := cauchySeq_tendsto_of_complete ha_cauchy
  refine ⟨Real.exp M, ?_⟩
  have hexp : Tendsto (fun k : ℕ => Real.exp (a k)) atTop (𝓝 (Real.exp M)) :=
    (Real.continuous_exp.tendsto M).comp hM
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hpos : (0 : ℝ) < (diagonalRamsey k : ℝ) := Nat.cast_pos.mpr (diagonalRamsey_pos hk)
  rw [Real.rpow_def_of_pos hpos]
  simp [a, div_eq_mul_inv]
