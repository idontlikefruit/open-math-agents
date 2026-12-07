import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1
import Mathlib

-- Step wp-hilbert-arnold-problem.R1.H1.R1.H3: repeated Rolle

/-!
If g is m times continuously differentiable on the open interval (l, u) and its m-th derivative has no
zero there, then g has at most m zeros in (l, u).

rolle_step: between the two largest of n + 2 zeros of g lies a zero of deriv g (Rolle); by induction
n + 1 zeros of g give n zeros of deriv g, each below some zero of g, which keeps them distinct.
zeros_card: induction on m for finite sets of zeros; the derivative of g is m times continuously
differentiable on the open interval and iteratedDeriv (m + 1) g = iteratedDeriv m (deriv g).
The step itself: a set with extended cardinality above m has a finite subset with m + 1 elements.
-/

open Set

namespace RepeatedRolle

/-- One round of Rolle: `n + 1` zeros of `g` in `(l, u)` give `n` zeros of `deriv g` there,
each below some zero of `g`. -/
theorem rolle_step (g : ℝ → ℝ) (l u : ℝ) (hg : ContinuousOn g (Ioo l u)) :
    ∀ (n : ℕ) (S : Finset ℝ), S.card = n + 1 → (∀ x ∈ S, x ∈ Ioo l u ∧ g x = 0) →
      ∃ T : Finset ℝ, T.card = n ∧ (∀ x ∈ T, x ∈ Ioo l u ∧ deriv g x = 0) ∧
        ∀ x ∈ T, ∃ s ∈ S, x < s := by
  intro n
  induction n with
  | zero =>
    intro S _ _
    exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    intro S hS hz
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hb : S.max' hne ∈ S := Finset.max'_mem S hne
    have hS' : (S.erase (S.max' hne)).card = n + 1 := by
      rw [Finset.card_erase_of_mem hb]; omega
    have hne' : (S.erase (S.max' hne)).Nonempty := Finset.card_pos.mp (by omega)
    have hb' : (S.erase (S.max' hne)).max' hne' ∈ S.erase (S.max' hne) := Finset.max'_mem _ hne'
    obtain ⟨T, hT, hTz, hTlt⟩ := ih (S.erase (S.max' hne)) hS'
      (fun x hx => hz x (Finset.mem_of_mem_erase hx))
    have hb'S : (S.erase (S.max' hne)).max' hne' ∈ S := Finset.mem_of_mem_erase hb'
    have hlt : (S.erase (S.max' hne)).max' hne' < S.max' hne :=
      lt_of_le_of_ne (Finset.le_max' S _ hb'S) (Finset.ne_of_mem_erase hb')
    have h1 := hz _ hb
    have h2 := hz _ hb'S
    have hsub : Icc ((S.erase (S.max' hne)).max' hne') (S.max' hne) ⊆ Ioo l u :=
      fun x hx => ⟨lt_of_lt_of_le h2.1.1 hx.1, lt_of_le_of_lt hx.2 h1.1.2⟩
    obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt (hg.mono hsub) (by rw [h1.2, h2.2])
    have hcT : c ∉ T := by
      intro hcT
      obtain ⟨s, hs, hcs⟩ := hTlt c hcT
      have := Finset.le_max' _ s hs
      linarith [hc.1]
    refine ⟨insert c T, by rw [Finset.card_insert_of_notMem hcT, hT], ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hsub ⟨hc.1.le, hc.2.le⟩, hdc⟩
      · exact hTz x hx
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨_, hb, hc.2⟩
      · obtain ⟨s, hs, hxs⟩ := hTlt x hx
        exact ⟨s, Finset.mem_of_mem_erase hs, hxs⟩

/-- Finite form: a finite set of zeros has at most `m` elements. -/
theorem zeros_card (m : ℕ) : ∀ (l u : ℝ) (g : ℝ → ℝ), ContDiffOn ℝ m g (Ioo l u) →
    (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) →
    ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Ioo l u ∧ g x = 0) → S.card ≤ m := by
  induction m with
  | zero =>
    intro l u g _ hd S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact absurd (hS x hx).2 (by simpa using hd x (hS x hx).1)
  | succ m ih =>
    intro l u g hg hd S hS
    by_contra hcon
    obtain ⟨S0, hS0, hcard⟩ := Finset.exists_subset_card_eq (show m + 1 + 1 ≤ S.card by omega)
    obtain ⟨T, hT, hTz, _⟩ := rolle_step g l u hg.continuousOn (m + 1) S0 hcard
      (fun x hx => hS x (hS0 hx))
    have hg' : ContDiffOn ℝ m (deriv g) (Ioo l u) :=
      hg.deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_rfl)
    have hd' : ∀ t ∈ Ioo l u, iteratedDeriv m (deriv g) t ≠ 0 := by
      intro t ht
      have := hd t ht
      rwa [iteratedDeriv_succ'] at this
    have := ih l u (deriv g) hg' hd' T hTz
    omega

end RepeatedRolle

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H3 := by
  intro m l u g hg hd
  by_contra hcon
  have hlt : ((m + 1 : ℕ) : ℕ∞) ≤ {t ∈ Ioo l u | g t = 0}.encard := by
    have := not_le.mp hcon
    exact_mod_cast Order.add_one_le_of_lt this
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq hlt
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hcard : hfin.toFinset.card = m + 1 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [htc] at this
    exact_mod_cast this.symm
  have := RepeatedRolle.zeros_card m l u g hg hd hfin.toFinset (fun x hx => hts (hfin.mem_toFinset.mp hx))
  omega
