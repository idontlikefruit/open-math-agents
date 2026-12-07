import OMAStatements.S_mo_343379
import Mathlib

/-!
# Proof of MO 343379

We prove `OMA.S_mo_343379.main`: for any `n : ℕ` and any self-map `f : Fin n → Fin n`,
every fiber `{x : Fin n | f x = y}` has cardinality at most `1` if and only if `f` is bijective.
If every fiber has cardinality at most `1`, then `f` is injective (since two distinct elements
with equal image would form a two-element subset of that fiber), hence bijective on the finite
type `Fin n`; conversely, bijectivity implies injectivity, so each fiber has at most one element.
-/

namespace OMA.P_mo_343379

private lemma main_aux : ∀ (n : ℕ) (f : Fin n → Fin n),
    (∀ y, ((Finset.univ : Finset (Fin n)).filter (fun x => f x = y)).card ≤ 1) ↔
      Function.Bijective f := by
  intro n f
  constructor
  · intro hcard
    have hinj : Function.Injective f := by
      intro x₁ x₂ heq
      by_contra hne
      have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆
          (Finset.univ : Finset (Fin n)).filter (fun x => f x = f x₁) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ z, ?_⟩
        rcases hz with rfl | rfl
        · rfl
        · exact heq.symm
      have h2 : 2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => f x = f x₁)).card := by
        calc
          2 = ({x₁, x₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ ((Finset.univ : Finset (Fin n)).filter (fun x => f x = f x₁)).card :=
                Finset.card_le_card hsub
      have h1 := hcard (f x₁)
      omega
    exact Finite.injective_iff_bijective.mp hinj
  · intro hbij y
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact hbij.1 (ha.2.trans hb.2.symm)

end OMA.P_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := OMA.P_mo_343379.main_aux
