import OMAReductions.R_oeis_a367711_R1_H2_R2_H1_R1

-- Step oeis-a367711.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a367711.R1.H2.R2.H1.R1
-- Credit: @goldjoshua81-dev
-- H1 := ∀ n : ℕ, 1 ≤ n → n < 8 → n < a n
-- Proof: the first eight terms 2, 4, 6, 5, 10, 7, 14, 3 are computed exactly (each `next` is the least admissible m,
-- checked by decide; sopfr by the primeFactorsList simproc), so a 1..a 7 = 2, 4, 6, 5, 10, 7, 14.
namespace OMA.P367711
open OMA.S_oeis_a367711

theorem next_eq (l : List ℕ) (s v : ℕ) (hs : sopfr (l.headD 0) = s)
    (hv : 0 < v ∧ v ∉ l ∧ 1 < Nat.gcd v s)
    (hmin : ∀ m, m < v → ¬ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s)) : next l = v := by
  unfold next
  rw [hs]
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hmin m (by omega) hm

theorem t0 : terms 0 = [2] := rfl

theorem t1 : terms 1 = [4, 2] := by
  rw [show terms 1 = next (terms 0) :: terms 0 from rfl, t0,
    next_eq [2] 2 4 (by simp [sopfr]) (by decide) (by decide)]

theorem t2 : terms 2 = [6, 4, 2] := by
  rw [show terms 2 = next (terms 1) :: terms 1 from rfl, t1,
    next_eq [4, 2] 4 6 (by simp [sopfr]) (by decide) (by decide)]

theorem t3 : terms 3 = [5, 6, 4, 2] := by
  rw [show terms 3 = next (terms 2) :: terms 2 from rfl, t2,
    next_eq [6, 4, 2] 5 5 (by simp [sopfr]) (by decide) (by decide)]

theorem t4 : terms 4 = [10, 5, 6, 4, 2] := by
  rw [show terms 4 = next (terms 3) :: terms 3 from rfl, t3,
    next_eq [5, 6, 4, 2] 5 10 (by simp [sopfr]) (by decide) (by decide)]

theorem t5 : terms 5 = [7, 10, 5, 6, 4, 2] := by
  rw [show terms 5 = next (terms 4) :: terms 4 from rfl, t4,
    next_eq [10, 5, 6, 4, 2] 7 7 (by simp [sopfr]) (by decide) (by decide)]

theorem t6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 6 = next (terms 5) :: terms 5 from rfl, t5,
    next_eq [7, 10, 5, 6, 4, 2] 7 14 (by simp [sopfr]) (by decide) (by decide)]

theorem t7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] := by
  rw [show terms 7 = next (terms 6) :: terms 6 from rfl, t6,
    next_eq [14, 7, 10, 5, 6, 4, 2] 9 3 (by simp [sopfr]) (by decide) (by decide)]

end OMA.P367711

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2_H1_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t1]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t2]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t3]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t4]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t5]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t6]; decide
  · unfold OMA.S_oeis_a367711.a; rw [OMA.P367711.t7]; decide
