import OMAReductions.R_oeis_a262526_R1

/-!
# Proof of `OMA.R_oeis_a262526_R1.H1`

We prove that for every `a ∈ aData` with `a ≤ 4` and every `k` with `a < k ≤ 12`,
`r a < r k`. We equate `r n` with the length of an explicit nodup list `palTriples n`
of ordered palindrome triples summing to `n`, then verify the finite table by `decide`.
-/

namespace OMA.Proof_oeis_a262526_R1_H1

open OMA.S_oeis_a262526 OMA.R_oeis_a262526_R1

private def palTriples (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (n + 1)).flatMap fun u =>
    (List.range (n + 1)).flatMap fun v =>
      if u ≤ v ∧ u + v ≤ n ∧ v ≤ n - u - v ∧ IsPal u ∧ IsPal v ∧ IsPal (n - u - v) then
        [(u, v, n - u - v)]
      else []

private lemma nodup_flatMap_of {α β : Type*} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a b, a ≠ b → ∀ x ∈ f a, x ∉ f b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, ih hl.2, fun x hx y hy hxy => ?_⟩
    subst hxy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hxb⟩
    exact hdisj a b (fun h => hl.1 (h ▸ hb)) x hx hxb

private lemma palTriples_nodup (n : ℕ) : (palTriples n).Nodup := by
  apply nodup_flatMap_of List.nodup_range
  · intro u
    apply nodup_flatMap_of List.nodup_range
    · intro v
      split_ifs <;> simp
    · intro v₁ v₂ hne x hx₁ hx₂
      split_ifs at hx₁ <;> simp at hx₁
      split_ifs at hx₂ <;> simp at hx₂
      rw [hx₁] at hx₂
      exact hne (congrArg (fun t => t.2.1) hx₂)
  · intro u₁ u₂ hne x hx₁ hx₂
    rw [List.mem_flatMap] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, _, hv₁⟩
    rcases hx₂ with ⟨v₂, _, hv₂⟩
    split_ifs at hv₁ <;> simp at hv₁
    split_ifs at hv₂ <;> simp at hv₂
    rw [hv₁] at hv₂
    exact hne (congrArg Prod.fst hv₂)

private lemma mem_palTriples (n u v w : ℕ) :
    (u, v, w) ∈ palTriples n ↔
      u < n + 1 ∧ v < n + 1 ∧ w < n + 1 ∧
      u ≤ v ∧ v ≤ w ∧ u + v + w = n ∧ IsPal u ∧ IsPal v ∧ IsPal w := by
  simp only [palTriples, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u', hu', v', hv', hmem⟩
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      rcases hcond with ⟨huv, huvn, hvw, hpu, hpv, hpw⟩
      refine ⟨hu', hv', by omega, huv, hvw, by omega, hpu, hpv, hpw⟩
    · simp at hmem
  · rintro ⟨hu, hv, _, huv, hvw, hsum, hpu, hpv, hpw⟩
    refine ⟨u, hu, v, hv, ?_⟩
    have hw_eq : w = n - u - v := by omega
    subst hw_eq
    rw [if_pos ⟨huv, by omega, hvw, hpu, hpv, hpw⟩]
    simp

private lemma r_eq_length (n : ℕ) : r n = (palTriples n).length := by
  dsimp [r]
  rw [← List.toFinset_card_of_nodup (palTriples_nodup n)]
  congr 1
  ext ⟨u, v, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_toFinset,
    mem_palTriples]
  tauto

private lemma check_small :
    ∀ a ∈ ([1, 2, 3, 4] : List ℕ), ∀ k ∈ List.range 13, a < k →
      (palTriples a).length < (palTriples k).length := by
  decide

private theorem h1_proof : H1 := by
  intro a ha ha4 k hak hk12
  rw [r_eq_length a, r_eq_length k]
  have ha_mem : a ∈ ([1, 2, 3, 4] : List ℕ) :=
    (by decide : ∀ x ∈ aData, x ≤ 4 → x ∈ ([1, 2, 3, 4] : List ℕ)) a ha ha4
  exact check_small a ha_mem k (List.mem_range.mpr (by omega)) hak

end OMA.Proof_oeis_a262526_R1_H1

theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 :=
  OMA.Proof_oeis_a262526_R1_H1.h1_proof
