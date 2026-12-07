import OMAStatements.S_mo_288933
import Mathlib

namespace OMA.Aux288933

open OMA.S_mo_288933

theorem mem_S (n : ℕ) (hn : 5 ≤ n) (i : ℕ) :
    Formula.all i (Formula.eq (Term.var i) (Term.var i)) ∈ S n := by
  show _ ∧ _
  constructor
  · simp [Formula.free, Term.free]
  · simp only [Formula.length, Term.length]
    omega

theorem not_counts (n : ℕ) (hn : 5 ≤ n) (d : ℕ) : ¬ Counts (S n) d := by
  rintro ⟨e⟩
  have hfin : Finite (S n) := Finite.of_equiv _ e.symm
  exact not_injective_infinite_finite
    (fun i : ℕ => (⟨Formula.all i (Formula.eq (Term.var i) (Term.var i)), mem_S n hn i⟩ : S n))
    (fun i j h => (Formula.all.inj (congrArg Subtype.val h)).1)

end OMA.Aux288933

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a, d, -, hd, -⟩
    exact OMA.Aux288933.not_counts n hn d hd
  · rintro ⟨x, a, b, d, -, -, hd, -⟩
    exact OMA.Aux288933.not_counts n hn d hd
