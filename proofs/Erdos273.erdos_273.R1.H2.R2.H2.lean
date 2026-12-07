import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2
import Mathlib

/-!
Two finite quotient covers for the fourth-progression reduction of Erdős 273.
The prime palettes come from @DMasterGeneral's reduction (PR #182425).
The reduction cites the known nine-prime construction. Both explicit
residue tables are verified by Lean over their full periods.
-/

private def quotientMod (p : ℕ) : ℕ := (p - 1) / Nat.gcd 4 (p - 1)

private def offset (rows : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  (rows.lookup p).getD 0

private def palette (rows : List (ℕ × ℕ)) : Finset ℕ :=
  (rows.map Prod.fst).toFinset

/-- Check only one period. The boolean test yields a prime label, not just
a modulus, so labels giving the same quotient modulus remain distinct. -/
private def covers (rows : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  (rows.map Prod.fst).any fun p =>
    t % quotientMod p == offset rows p % quotientMod p

private theorem cover_of_period (rows : List (ℕ × ℕ)) (period : ℕ)
    (hpos : 0 < period)
    (hdiv : ∀ p ∈ palette rows, quotientMod p ∣ period)
    (hcover : ∀ t < period, covers rows t = true) :
    ∀ t : ℕ, ∃ p ∈ palette rows, t ≡ offset rows p [MOD quotientMod p] := by
  intro t
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp (hcover (t % period) (Nat.mod_lt _ hpos))
  have hp' : p ∈ palette rows := List.mem_toFinset.mpr hp
  refine ⟨p, hp', ?_⟩
  have heq' : (t % period) % quotientMod p = offset rows p % quotientMod p :=
    eq_of_beq heq
  rwa [Nat.mod_mod_of_dvd t (hdiv p hp')] at heq'

private theorem check_block (rows : List (ℕ × ℕ)) (base size : ℕ)
    (h : (List.range' base size).all (covers rows) = true) :
    ∀ t, base ≤ t → t < base + size → covers rows t = true := by
  intro t lo hi
  exact List.all_eq_true.mp h t (List.mem_range'_1.mpr ⟨lo, hi⟩)

private def smallRows : List (ℕ × ℕ) :=
  [(7, 0), (13, 2), (17, 3), (19, 7), (37, 1),
    (73, 4), (97, 1), (193, 13), (577, 85)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem smallFullPeriod : ∀ t < 144, covers smallRows t = true :=
  fun t ht => check_block smallRows 0 144 (by decide) t (Nat.zero_le _) ht

private def largeRows : List (ℕ × ℕ) :=
  [(7, 0), (11, 0), (17, 0), (19, 8), (29, 0),
    (31, 7), (37, 2), (41, 9), (43, 16), (61, 1),
    (71, 8), (73, 5), (109, 5), (113, 10), (127, 40),
    (181, 28), (211, 88), (241, 34), (271, 133), (281, 3),
    (337, 62), (379, 23), (421, 13), (433, 14), (541, 88),
    (631, 313), (757, 131), (1009, 158), (2161, 482), (2521, 176),
    (7561, 1184), (15121, 1271)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem largeFullPeriod : ∀ t < 3780, covers largeRows t = true := by
  intro t ht
  have h : t / 210 < 18 := by omega
  interval_cases htq : t / 210
  · exact check_block largeRows 0 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 210 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 420 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 630 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 840 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 1050 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 1260 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 1470 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 1680 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 1890 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 2100 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 2310 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 2520 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 2730 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 2940 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 3150 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 3360 210 (by decide) t (by omega) (by omega)
  · exact check_block largeRows 3570 210 (by decide) t (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem smallCover :
    (∀ p ∈ palette smallRows, p.Prime ∧ 7 ≤ p) ∧
      ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ p ∈ palette smallRows, t ≡ b p [MOD quotientMod p] :=
  ⟨by decide, offset smallRows, cover_of_period _ 144 (by decide) (by decide) smallFullPeriod⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem largeFacts :
    ∀ p ∈ palette largeRows, (p.Prime ∧ 7 ≤ p) ∧ quotientMod p ∣ 3780 := by
  intro p hp
  simp only [palette, largeRows, List.map_cons, List.map_nil,
    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by decide⟩

private theorem largeCover :
    (∀ p ∈ palette largeRows, p.Prime ∧ 7 ≤ p) ∧
      ∃ b : ℕ → ℕ, ∀ t : ℕ, ∃ p ∈ palette largeRows, t ≡ b p [MOD quotientMod p] :=
  ⟨fun p hp => (largeFacts p hp).1, offset largeRows,
    cover_of_period _ 3780 (by decide) (fun p hp => (largeFacts p hp).2) largeFullPeriod⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R2.H2 := by
  intro Q hQ
  rcases hQ with rfl | rfl
  · have h : palette smallRows = {7, 13, 17, 19, 37, 73, 97, 193, 577} := by decide
    simpa only [h, quotientMod] using smallCover
  · have h : palette largeRows =
        {7, 11, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 109, 113, 127, 181, 211, 241, 271, 281,
          337, 379, 421, 433, 541, 631, 757, 1009, 2161, 2521, 7561, 15121} := by decide
    simpa only [h, quotientMod] using largeCover
