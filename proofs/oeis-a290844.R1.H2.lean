import OMAReductions.R_oeis_a290844_R1
open Finset
open scoped BigOperators

private def sums (k n : ℕ) : ℕ := ∑ x ∈ range n, x^k

private theorem rangeSplit (f : ℕ → ℕ) (n m : ℕ) :
    ∑ i ∈ range (n+m), f i = (∑ i ∈ range n, f i) + ∑ j ∈ range m, f (n+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [←Nat.add_assoc n m 1, sum_range_succ, ih, sum_range_succ, Nat.add_assoc]

private theorem paritySum (k : ℕ) (hk : k ≠ 0) (t : ℕ) :
    sums k (2*t) ≡ t [MOD 2] := by
  induction t with
  | zero => exact Nat.ModEq.refl _
  | succ t ih =>
    have he : 2*(t+1) = (2*t+1)+1 := by omega
    have h0 : 2*t ≡ 0 [MOD 2] := by simp [Nat.ModEq]
    have h1 : 2*t+1 ≡ 1 [MOD 2] := by simpa using h0.add_right 1
    have e0 := h0.pow k
    have e1 := h1.pow k
    simp only [zero_pow hk, one_pow] at e0 e1
    have hh := (ih.add e0).add e1
    simpa [he,sums,sum_range_succ] using hh

private theorem halfShift (k x t : ℕ) (hk : Even k) (ht : Even t) :
    (x+t)^k ≡ x^k [MOD 2*t] := by
  obtain ⟨j,rfl⟩ := hk
  obtain ⟨u,hu⟩ := ht
  have eq : (x+t)^2 = x^2 + (2*t)*(x+u) := by rw [hu]; ring
  have hs : x^2 ≡ (x+t)^2 [MOD 2*t] := by
    apply (Nat.modEq_iff_dvd' (by rw [eq]; omega)).mpr
    rw [eq, Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  simpa only [←two_mul, pow_mul] using (hs.pow j).symm

private theorem noEvenLength (k : ℕ) (hk : k ≠ 0) (hev : Even k) (m : ℕ) :
    0 < m → Even m → ¬ m ∣ sums k m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm he hd
    obtain ⟨t,ht⟩ := he
    have eq : m = 2*t := by omega
    rw [eq] at hm hd
    have htpos : 0 < t := by omega
    by_cases hte : Even t
    · have hA := ih t (by omega) htpos hte
      have hB : (∑ j ∈ range t, (t+j)^k) ≡ sums k t [MOD 2*t] := by
        apply Nat.ModEq.sum
        intro x _
        simpa only [Nat.add_comm t x] using halfShift k x t hev hte
      have hC : sums k (2*t) ≡ 2*sums k t [MOD 2*t] := by
        change (∑ x ∈ range (2*t), x^k) ≡ 2*sums k t [MOD 2*t]
        rw [two_mul t, rangeSplit (·^k) t t, two_mul (sums k t)]
        exact (Nat.ModEq.refl _).add (by simpa only [two_mul] using hB)
      have hz := Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
        (show 2*sums k t ≡ 2*0 [MOD 2*t] from by simpa using hC.symm.trans hd.modEq_zero_nat)
      exact hA (Nat.modEq_zero_iff_dvd.mp hz)
    · have hn : ¬2 ∣ t := fun h => hte (even_iff_two_dvd.mpr h)
      have hd2 : 2 ∣ sums k (2*t) := (dvd_mul_right 2 t).trans hd
      exact hn (Nat.modEq_zero_iff_dvd.mp ((paritySum k hk t).symm.trans hd2.modEq_zero_nat))

private theorem oddMoser (n k : ℕ) (_hn : 1 ≤ n) (hk : 2 ≤ k) (he : Even k) (ho : Odd n)
    (heq : ∑ i ∈ Icc 1 n, i ^ k = (n+1)^k) : False := by
  have hc : ∑ i ∈ Icc 1 n, i ^ k = sums k (n+1) := by
    rw [show Icc 1 n = Ico 1 (n+1) by rfl, sum_Ico_eq_sum_range]
    have hz := sum_range_succ' (fun i : ℕ => i^k) n
    simpa [sums, zero_pow (show k ≠ 0 by omega), Nat.add_comm] using hz.symm
  have hm : Even (n+1) := by
    obtain ⟨t,ht⟩ := ho
    exact ⟨t+1,by omega⟩
  have hd : n+1 ∣ (n+1)^k := dvd_pow_self _ (by omega)
  exact noEvenLength k (by omega) he (n+1) (by omega) hm (by rwa [←hc,heq])
theorem OMA.solution : OMA.R_oeis_a290844_R1.H2 := oddMoser
