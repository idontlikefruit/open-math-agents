import OMAStatements.S_mo_322231
import Mathlib

/-!
# Representations by `x² + 25 y²` vs `x² + y²`

We prove all six parts of `OMA.S_mo_322231.main`: finiteness of `R25 n` and `R2 n`,
emptiness when `n ≡ ±2 (mod 5)` or `5 ∣ n` with `25 ∤ n`, the scaling bijection
`(u, y) ↦ (5 u, y)` when `25 ∣ n`, and the 2-to-1 partition of `R2 n` by divisibility
of a coordinate by `5` when `n ≡ ±1 (mod 5)`.
-/

namespace OMA.P_mo_322231

private lemma bound_of_sq_add_sq {a b : ℤ} {n : ℕ} (h : a ^ 2 + b ^ 2 = (n : ℤ)) :
    a ∈ Set.Icc (-(n : ℤ)) (n : ℤ) ∧ b ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
  have ha2 : a ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg b]
  have hb2 : b ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg a]
  constructor <;> constructor <;> nlinarith

private lemma finite_R2 (n : ℕ) : (OMA.S_mo_322231.R2 n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod (Set.finite_Icc (-(n : ℤ)) (n : ℤ))).subset ?_
  intro p hp
  exact bound_of_sq_add_sq hp

private lemma finite_R25 (n : ℕ) : (OMA.S_mo_322231.R25 n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod (Set.finite_Icc (-(n : ℤ)) (n : ℤ))).subset ?_
  intro p hp
  change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
  have hp' : p.1 ^ 2 + (5 * p.2) ^ 2 = (n : ℤ) := by linarith
  have hb := bound_of_sq_add_sq hp'
  constructor
  · exact hb.1
  · constructor <;> nlinarith [sq_nonneg p.1]

private lemma sq_mod5 (x : ℤ) :
    x ^ 2 % 5 = 0 ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
  have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := by
    rw [sq, sq, Int.mul_emod]
  have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;> rw [hsq, hr] <;> decide

private lemma sq_mod5_eq_zero_iff (x : ℤ) : x ^ 2 % 5 = 0 ↔ (5 : ℤ) ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero, sq, Int.mul_emod]
  have hr : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;> rw [hr] <;> decide

private lemma dvd_five_of_R2_mod5 {a b : ℤ} {n : ℕ}
    (h : a ^ 2 + b ^ 2 = (n : ℤ)) (hn : n % 5 = 1 ∨ n % 5 = 4) :
    ((5 : ℤ) ∣ a ∨ (5 : ℤ) ∣ b) ∧ ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b) := by
  have hmod : (a ^ 2 % 5 + b ^ 2 % 5) % 5 = (n : ℤ) % 5 := by
    rw [← Int.add_emod, h]
  have hnZ : (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 := by omega
  have ha := sq_mod5 a
  have hb := sq_mod5 b
  rw [← sq_mod5_eq_zero_iff a, ← sq_mod5_eq_zero_iff b]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rw [ha, hb] at hmod <;> omega

end OMA.P_mo_322231

/-- Proves all six parts of `OMA.S_mo_322231.main` using congruence modulo `5`
    and explicit bijections counted via `Set.ncard`. -/
theorem OMA.solution : type_of% @OMA.S_mo_322231.main := by
  intro n
  refine ⟨OMA.P_mo_322231.finite_R25 n, OMA.P_mo_322231.finite_R2 n, ?_, ?_, ?_, ?_⟩
  · intro hn
    let A : Set (ℤ × ℤ) := {p ∈ OMA.S_mo_322231.R2 n | (5 : ℤ) ∣ p.2}
    let B : Set (ℤ × ℤ) := {p ∈ OMA.S_mo_322231.R2 n | (5 : ℤ) ∣ p.1}
    have hA_fin : A.Finite := (OMA.P_mo_322231.finite_R2 n).subset fun _ hp => hp.1
    have hB_fin : B.Finite := (OMA.P_mo_322231.finite_R2 n).subset fun _ hp => hp.1
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      intro p hpA hpB
      exact (OMA.P_mo_322231.dvd_five_of_R2_mod5 hpA.1 hn).2 ⟨hpB.2, hpA.2⟩
    have hunion : A ∪ B = OMA.S_mo_322231.R2 n := by
      ext p
      constructor
      · rintro (hpA | hpB)
        · exact hpA.1
        · exact hpB.1
      · intro hp
        rcases (OMA.P_mo_322231.dvd_five_of_R2_mod5 hp hn).1 with h1 | h2
        · exact Or.inr ⟨hp, h1⟩
        · exact Or.inl ⟨hp, h2⟩
    have hncard_sum : (OMA.S_mo_322231.R2 n).ncard = A.ncard + B.ncard := by
      rw [← hunion]
      exact Set.ncard_union_eq hdisj hA_fin hB_fin
    have hA_eq : (OMA.S_mo_322231.R25 n).ncard = A.ncard := by
      refine Set.ncard_congr (fun p _ => (p.1, 5 * p.2)) ?_ ?_ ?_
      · intro p hp
        change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
        refine ⟨?_, ⟨p.2, rfl⟩⟩
        change p.1 ^ 2 + (5 * p.2) ^ 2 = (n : ℤ)
        linarith
      · intro p q _ _ hpq
        rcases Prod.mk.inj hpq with ⟨h1, h2⟩
        exact Prod.ext h1 (by omega)
      · rintro ⟨a, b⟩ ⟨hab, ⟨y, rfl⟩⟩
        refine ⟨(a, y), ?_, rfl⟩
        change a ^ 2 + 25 * y ^ 2 = (n : ℤ)
        change a ^ 2 + (5 * y) ^ 2 = (n : ℤ) at hab
        linarith
    have hB_eq : B.ncard = A.ncard := by
      refine Set.ncard_congr (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        refine ⟨?_, hp.2⟩
        change p.2 ^ 2 + p.1 ^ 2 = (n : ℤ)
        have h := hp.1
        change p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) at h
        linarith
      · intro p q _ _ hpq
        rcases Prod.mk.inj hpq with ⟨h1, h2⟩
        exact Prod.ext h2 h1
      · rintro ⟨a, b⟩ ⟨hab, hb⟩
        refine ⟨(b, a), ⟨?_, hb⟩, rfl⟩
        change b ^ 2 + a ^ 2 = (n : ℤ)
        change a ^ 2 + b ^ 2 = (n : ℤ) at hab
        linarith
    omega
  · intro hn
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    have hmod : p.1 ^ 2 % 5 = (n : ℤ) % 5 := by
      have h1 : (p.1 ^ 2 + 25 * p.2 ^ 2) % 5 = p.1 ^ 2 % 5 := by omega
      rw [← h1, hp]
    rcases OMA.P_mo_322231.sq_mod5 p.1 with h0 | h1 | h4 <;> omega
  · intro h5 hn25
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    change p.1 ^ 2 + 25 * p.2 ^ 2 = (n : ℤ) at hp
    obtain ⟨m, rfl⟩ := h5
    have hp1_sq : p.1 ^ 2 % 5 = 0 := by omega
    obtain ⟨u, hu⟩ := (OMA.P_mo_322231.sq_mod5_eq_zero_iff p.1).mp hp1_sq
    rw [hu] at hp
    have hm : 5 * (u ^ 2 + p.2 ^ 2) = (m : ℤ) := by push_cast at hp; linarith
    have hm5 : (5 : ℤ) ∣ (m : ℤ) := ⟨u ^ 2 + p.2 ^ 2, hm.symm⟩
    have hm5_nat : 5 ∣ m := Int.natCast_dvd_natCast.mp hm5
    obtain ⟨k, rfl⟩ := hm5_nat
    exact hn25 ⟨k, by ring⟩
  · intro h25
    obtain ⟨k, rfl⟩ := h25
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 25)]
    symm
    refine Set.ncard_congr (fun p _ => (5 * p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      change p.1 ^ 2 + p.2 ^ 2 = (k : ℤ) at hp
      change (5 * p.1) ^ 2 + 25 * p.2 ^ 2 = ((25 * k : ℕ) : ℤ)
      push_cast
      linarith
    · intro p q _ _ hpq
      rcases Prod.mk.inj hpq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    · rintro ⟨x, y⟩ hxy
      change x ^ 2 + 25 * y ^ 2 = ((25 * k : ℕ) : ℤ) at hxy
      have hx_sq : x ^ 2 % 5 = 0 := by
        push_cast at hxy
        omega
      obtain ⟨u, rfl⟩ := (OMA.P_mo_322231.sq_mod5_eq_zero_iff x).mp hx_sq
      refine ⟨(u, y), ?_, rfl⟩
      change u ^ 2 + y ^ 2 = (k : ℤ)
      push_cast at hxy
      linarith
