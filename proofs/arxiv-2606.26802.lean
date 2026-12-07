import OMAStatements.S_arxiv_2606_26802
import Mathlib

namespace OMA.P_arxiv_2606_26802

open OMA.S_arxiv_2606_26802

/-- First occurrence of a label. -/
noncomputable def firstOcc {r d : ℕ} (u : Fin (r + d) → Fin r) (hu : Function.Surjective u)
    (a : Fin r) : Fin (r + d) :=
  (Finset.univ.filter (fun i => u i = a)).min'
    ⟨(hu a).choose, by simp [(hu a).choose_spec]⟩

lemma firstOcc_spec {r d : ℕ} (u : Fin (r + d) → Fin r) (hu : Function.Surjective u)
    (a : Fin r) : u (firstOcc u hu a) = a := by
  have h := Finset.min'_mem (Finset.univ.filter (fun i => u i = a))
    ⟨(hu a).choose, by simp [(hu a).choose_spec]⟩
  unfold firstOcc
  simpa using h

lemma firstOcc_le {r d : ℕ} (u : Fin (r + d) → Fin r) (hu : Function.Surjective u)
    (a : Fin r) (i : Fin (r + d)) (hi : u i = a) : firstOcc u hu a ≤ i :=
  Finset.min'_le _ _ (by simp [hi])

lemma firstOcc_inj {r d : ℕ} (u : Fin (r + d) → Fin r) (hu : Function.Surjective u) :
    Function.Injective (firstOcc u hu) := by
  intro a b h
  rw [← firstOcc_spec u hu a, ← firstOcc_spec u hu b, h]

lemma planar_sort {r d : ℕ} (u : Fin (r + d) → Fin r) (hu : Function.Surjective u)
    (σ : Equiv.Perm (Fin r)) (hp : Planar (σ ∘ u)) :
    σ.symm = Tuple.sort (firstOcc u hu) := by
  obtain ⟨first, hmono, h1, h2⟩ := hp
  have key : ∀ b, first b = firstOcc u hu (σ.symm b) := by
    intro b
    have hb : u (first b) = σ.symm b := by
      rw [Equiv.eq_symm_apply]; exact h1 b
    apply le_antisymm
    · apply h2
      simp [firstOcc_spec]
    · exact firstOcc_le u hu _ _ hb
  have hsm : StrictMono (firstOcc u hu ∘ σ.symm) := by
    intro i j hij
    have := hmono hij
    simpa [key] using this
  rw [Tuple.eq_sort_iff]
  refine ⟨hsm.monotone, fun i j hij heq => ?_⟩
  exact absurd heq (ne_of_lt (hsm hij))

theorem solution_main : type_of% @OMA.S_arxiv_2606_26802.main := by
  intro r d u hu hnd
  set m := firstOcc u hu with hm
  refine ⟨(Tuple.sort m).symm, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨m ∘ Tuple.sort m, ?_, ?_, ?_⟩
    · exact (Tuple.monotone_sort m).strictMono_of_injective
        ((firstOcc_inj u hu).comp (Tuple.sort m).injective)
    · intro b
      simp [hm, firstOcc_spec]
    · intro b i hi
      have : u i = Tuple.sort m b := by
        rw [Function.comp_apply, Equiv.symm_apply_eq] at hi
        exact hi
      exact firstOcc_le u hu _ _ this
  · intro i j hij h
    exact hnd i j hij ((Tuple.sort m).symm.injective h)
  · intro σ ⟨hp, _⟩
    have h1 := planar_sort u hu σ hp
    have h2 : σ.symm.symm = (Tuple.sort m).symm := by rw [h1]
    simpa using h2

end OMA.P_arxiv_2606_26802

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26802.main :=
  OMA.P_arxiv_2606_26802.solution_main
