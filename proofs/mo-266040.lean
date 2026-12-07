import OMAStatements.S_mo_266040

/-!
# Proof for mo-266040: Alphabet growth of powers of a full shift

We prove `OMA.S_mo_266040.main` by showing `alphabetSize G A n = (Fintype.card A) ^ n`
for every group `G`, finite alphabet `A`, and `n : ℕ`:
1. Pointwise relabeling via an equivalence `(Fin n → A) ≃ Fin (Fintype.card A ^ n)`
   gives a continuous, injective, `G`-equivariant map, proving the upper bound.
2. Any `G`-equivariant map `(Fin n → G → A) → (G → Fin k)` sends constant
   configurations to constant configurations; injectivity then embeds `Fin n → A`
   into `Fin k`, proving `(Fintype.card A) ^ n ≤ k`.
-/

namespace OMA.P_mo_266040

open Filter
open scoped Topology
open OMA.S_mo_266040

private lemma admitsEmbedding_card_pow (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    admitsEmbedding G A n (Fintype.card A ^ n) := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace (Fin (Fintype.card A ^ n)) := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  let e : (Fin n → A) ≃ Fin (Fintype.card A ^ n) :=
    (Fintype.equivFin (Fin n → A)).trans (finCongr (by simp))
  refine ⟨fun x h => e (fun i => x i h), ?_, ?_, ?_⟩
  · refine continuous_pi fun h => ?_
    exact (continuous_of_discreteTopology (f := e)).comp
      (continuous_pi fun i => (continuous_apply h).comp (continuous_apply i))
  · intro x y hxy
    ext i h
    have heq := congrArg (fun φ => e.symm (φ h)) hxy
    simpa using congrFun heq i
  · intro g x h
    rfl

private lemma card_pow_le_of_admitsEmbedding {G A : Type*} [Group G] [Fintype A]
    {n k : ℕ} (h : admitsEmbedding G A n k) :
    Fintype.card A ^ n ≤ k := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace (Fin k) := ⊥
  obtain ⟨f, _, hinj, heq⟩ := h
  let φ : (Fin n → A) → Fin k := fun c => f (fun i _ => c i) 1
  have hconst : ∀ (c : Fin n → A) (h : G),
      f (fun i _ => c i) h = f (fun i _ => c i) 1 := by
    intro c h
    have hact := heq h⁻¹ (fun i _ => c i) 1
    simpa using hact.symm
  have hφ : Function.Injective φ := by
    intro c₁ c₂ h₁₂
    have hf : f (fun i _ => c₁ i) = f (fun i _ => c₂ i) := by
      funext h
      calc f (fun i _ => c₁ i) h
          = f (fun i _ => c₁ i) 1 := hconst c₁ h
        _ = f (fun i _ => c₂ i) 1 := h₁₂
        _ = f (fun i _ => c₂ i) h := (hconst c₂ h).symm
    have hfun := hinj hf
    ext i
    exact congrArg (fun x => x i (1 : G)) hfun
  simpa using Fintype.card_le_of_injective φ hφ

private lemma alphabetSize_eq (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    alphabetSize G A n = Fintype.card A ^ n := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (admitsEmbedding_card_pow G A n)
  · exact le_csInf ⟨Fintype.card A ^ n, admitsEmbedding_card_pow G A n⟩
      (fun k hk => card_pow_le_of_admitsEmbedding hk)

end OMA.P_mo_266040

open Filter
open scoped Topology
open OMA.S_mo_266040 OMA.P_mo_266040

/-- Full proof of `OMA.S_mo_266040.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  dsimp only
  rw [alphabetSize_eq, Nat.cast_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hA : Fintype.card A = 0
  · rw [hA, Nat.cast_zero, zero_pow (by omega), Real.zero_rpow (inv_ne_zero hn0)]
  · rw [← Real.rpow_natCast (Fintype.card A : ℝ) n,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hn0, Real.rpow_one]
