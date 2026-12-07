import FormalConjectures.Paper.DegreeSequencesTriangleFree

/-!
# Extending a triangle-free graph by one bridge

The bipartite degree gadget is from the previous proof on upstream main.
Use Mathlib's graph sum and edge to attach it, and bound its minimum degree
directly from the degree formulas.
The first solution is credited to @DarkWingMcQuack.
-/

namespace OMA

open SimpleGraph Finset

def blockAdj {n : ℕ} (left right : Fin 4 × Fin n) : Prop :=
  (left.1 = right.1 ∧ left.2.rev ≤ right.2) ∨
  (left.1 = 2 ∧ right.1 ≠ 2) ∨
  (left.1 = 3 ∧ right.1 ≠ 3) ∨
  (left.1 < 2 ∧ right.1 = 3)

def blockGraph (n : ℕ) : SimpleGraph ((Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)) where
  Adj
    | .inl u, .inr v => blockAdj u v
    | .inr v, .inl u => blockAdj u v
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) h <;> exact h⟩
  loopless := ⟨by rintro (a | a) <;> exact id⟩

def leftBase (b : Fin 4) : ℕ :=
  if b < 2 then 1 else 3

def rightBase (b : Fin 4) : ℕ :=
  if b < 2 then 2 else if b = 2 then 1 else 3

lemma degree_as_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    G.degree i = ∑ j : V, if G.Adj i j then 1 else 0 := by
  simpa using G.degree_eq_sum_if_adj (R := ℕ) i

lemma blockGraph_degree_left {n : ℕ} [DecidableRel (blockGraph n).Adj]
    (b : Fin 4) (i : Fin n) :
    (blockGraph n).degree (.inl (b, i)) = leftBase b * n + (i : ℕ) + 1 := by
  rw [degree_as_sum (blockGraph n), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases b <;>
    simp [Fin.sum_univ_four, blockGraph, blockAdj, leftBase, filter_le_eq_Ici, Fin.card_Ici,
      Fin.val_rev] <;> omega

lemma blockGraph_degree_right {n : ℕ} [DecidableRel (blockGraph n).Adj]
    (b : Fin 4) (i : Fin n) :
    (blockGraph n).degree (.inr (b, i)) = rightBase b * n + (i : ℕ) + 1 := by
  have h (j : Fin n) : j.rev ≤ i ↔ i.rev ≤ j := Fin.rev_le_iff
  rw [degree_as_sum (blockGraph n), Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases b <;>
    simp [Fin.sum_univ_four, blockGraph, blockAdj, rightBase, h, filter_le_eq_Ici, Fin.card_Ici,
      Fin.val_rev] <;> omega

lemma sum_degree_interval (n base d : ℕ) :
    (∑ i : Fin n, if base + (i : ℕ) + 1 = d then 1 else 0) =
      if base < d ∧ d ≤ base + n then 1 else 0 := by
  rw [Fintype.sum_ite_eq_ite_exists _ (by
    intro i j hi hj
    exact Fin.ext (by omega))]
  have range : (∃ i : Fin n, base + (i : ℕ) + 1 = d) ↔ base < d ∧ d ≤ base + n := by
    constructor
    · rintro ⟨i, hi⟩
      have := i.isLt
      omega
    · intro h
      exact ⟨⟨d - base - 1, by omega⟩, by dsimp; omega⟩
  simp only [range]

lemma blockGraph_count {n : ℕ} [DecidableRel (blockGraph n).Adj] (d : ℕ) :
    countDegreeK (blockGraph n) d =
      (if n < d ∧ d ≤ n + n then 3 else 0) +
      (if 2 * n < d ∧ d ≤ 2 * n + n then 2 else 0) +
      (if 3 * n < d ∧ d ≤ 3 * n + n then 3 else 0) := by
  unfold countDegreeK
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [blockGraph_degree_left, blockGraph_degree_right, sum_degree_interval,
    Fin.sum_univ_four, leftBase, rightBase]
  norm_num
  split_ifs <;> omega

lemma multiplicity_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : countDegreeK G d = 3) (hBound : ∀ e, countDegreeK G e ≤ 3) :
    degreeSequenceMultiplicity G = 3 := by
  let ds := degreeSequence G
  have hCount (e : ℕ) : ds.count e = countDegreeK G e := by
    simp [ds, degreeSequence, ← Multiset.coe_count, Multiset.count_map,
      countDegreeK, ← Finset.filter_val, Finset.card_val, eq_comm]
  have hdMem : d ∈ ds := List.count_pos_iff.mp (by rw [hCount, hd]; decide)
  have hMax : (ds.map (fun e ↦ ds.count e)).max? = some 3 := by
    refine List.max?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨d, hdMem, (hCount d).trans hd⟩, ?_⟩
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simpa [hCount] using hBound a
  change ((ds.map (fun e ↦ ds.count e)).max?).getD 0 = 3
  simp [hMax]


lemma cliqueFree_three_iff {V : Type*} (G : SimpleGraph V) :
    G.CliqueFree 3 ↔ ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj c a → False := by
  classical
  constructor
  · intro h a b c hab hbc hca
    exact h {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hca.symm,hbc⟩)
  · intro h s hs
    obtain ⟨a,b,c,hab,hac,hbc,-⟩ := is3Clique_iff.mp hs
    exact h a b c hab hbc hac.symm

abbrev bridgeGraph {A B : Type*} (G : SimpleGraph A) (J : SimpleGraph B) (v : A) (w : B) :=
  G.sum J ⊔ edge (.inl v) (.inr w)

lemma bridgeGraph_cliqueFree {A B : Type*} {G : SimpleGraph A} {J : SimpleGraph B}
    (hg : G.CliqueFree 3) (hj : J.CliqueFree 3) (v : A) (w : B) :
    (bridgeGraph G J v w).CliqueFree 3 := by
  rw [cliqueFree_three_iff] at hg hj ⊢
  rintro (a|a) (b|b) (c|c) hab hbc hca <;>
    simp [bridgeGraph, SimpleGraph.sum, edge_adj] at hab hbc hca
  all_goals first | exact hg _ _ _ hab hbc hca | exact hj _ _ _ hab hbc hca |
    grind [G.irrefl, J.irrefl]

lemma blockGraph_cliqueFree (n : ℕ) : (blockGraph n).CliqueFree 3 := by
  rw [cliqueFree_three_iff]
  rintro (a|a) (b|b) (c|c) <;> simp [blockGraph]

lemma bridgeGraph_degree_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (G : SimpleGraph A) (J : SimpleGraph B) (v : A) (w : B)
    [DecidableRel G.Adj] [DecidableRel (bridgeGraph G J v w).Adj] (a : A) :
    (bridgeGraph G J v w).degree (.inl a) = G.degree a + if a = v then 1 else 0 := by
  rw [degree_as_sum (bridgeGraph G J v w), Fintype.sum_sum_type, degree_as_sum G]
  by_cases h : a = v <;> simp [bridgeGraph, SimpleGraph.sum, edge_adj, h]


end OMA

open OMA SimpleGraph Finset

theorem OMA.solution : type_of% @SimpleGraph.lemma4 := by
  intro A _ _ G _ _ hG a
  classical
  let n := 2 * Fintype.card A
  let : Nonempty A := ⟨a⟩
  have hn : 0 < n := Nat.mul_pos (by decide) Fintype.card_pos
  let A' := ULift (Fin (Fintype.card A))
  let label : A ≃ A' := (Fintype.equivFin A).trans Equiv.ulift.symm
  let G' := G.comap label.symm
  let relabel : G' ≃g G := Iso.comap label.symm G
  let hDecG' : DecidableRel G'.Adj := Classical.decRel _
  let B := (Fin 4 × Fin n) ⊕ (Fin 4 × Fin n)
  let J : SimpleGraph B := blockGraph n
  let w : B := .inl (0, ⟨0, hn⟩)
  let H : SimpleGraph (A' ⊕ B) := bridgeGraph G' J (label a) w
  let hDecJ : DecidableRel J.Adj := Classical.decRel _
  let hDecH : DecidableRel H.Adj := Classical.decRel _
  let i : G ↪g H := {
    toEmbedding := label.toEmbedding.trans Function.Embedding.inl
    map_rel_iff' := by simp [H, bridgeGraph, G', edge_adj] }
  have degree_in_H (b : A) : H.degree (i b) = G.degree b + if b = a then 1 else 0 := by
    have h := (relabel.degree_eq (label b)).symm
    change G'.degree (label b) = G.degree (label.symm (label b)) at h
    change H.degree (.inl (label b)) = _
    rw [bridgeGraph_degree_left, h, label.symm_apply_apply]
    simp

  refine ⟨A' ⊕ B, inferInstance, H, hDecH, i, bridgeGraph_cliqueFree (CliqueFree.comap relabel.isContained hG)
    (blockGraph_cliqueFree n) (label a) w, ?_, ?_, ?_⟩
  · simp [degree_in_H]
  · intro b hb
    simp [degree_in_H, hb]
  · let K := H.induce (Set.compl (Set.range i))
    have outside : Set.compl (Set.range i) = Set.range (Sum.inr : B → A' ⊕ B) := by
      change (Set.range (Sum.inl ∘ label))ᶜ = _
      rw [label.surjective.range_comp, Set.compl_range_inl]
    let e : B ≃ ↥(Set.compl (Set.range i)) := (Equiv.ofInjective (Sum.inr : B → A' ⊕ B) Sum.inr_injective).trans
      (Equiv.setCongr outside.symm)
    let iso : J ≃g K :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          change H.Adj (.inr x) (.inr y) ↔ J.Adj x y
          simp [H, bridgeGraph, edge_adj] }
    have degrees (b : B) : K.degree (e b) = J.degree b := iso.degree_eq b
    have hCount (d : ℕ) : countDegreeK J d = countDegreeK K d := by
      simp only [countDegreeK, Finset.card_filter]
      apply Fintype.sum_equiv e
      intro a
      rw [degrees]
    change degreeSequenceMultiplicity K = 3 ∧ n ≤ K.minDegree
    constructor
    · refine multiplicity_eq_three K (d := n + 1) ?_ (fun d => ?_)
      all_goals
        rw [← hCount, blockGraph_count]
        split_ifs <;> omega
    · let : Nonempty ↥(Set.compl (Set.range i)) := ⟨e w⟩
      apply K.le_minDegree_of_forall_le_degree
      intro u
      obtain ⟨b, rfl⟩ := e.surjective u
      rw [degrees]
      rcases b with ⟨j, k⟩ | ⟨j, k⟩
      · rw [@blockGraph_degree_left n hDecJ j k]
        fin_cases j <;> simp [leftBase] <;> omega
      · rw [@blockGraph_degree_right n hDecJ j k]
        fin_cases j <;> simp [rightBase] <;> omega
