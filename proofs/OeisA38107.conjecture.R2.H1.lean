import OMAReductions.R_OeisA38107_conjecture_R2

/-! A finite prime-count certificate and a dyadic tail bound for reciprocal prime counts. -/

namespace A38107Certificate
open OeisA38107
open scoped BigOperators
private def factorialWord : ℕ := 857817775342842654119082271681232625157781520279485619859655650377269452553147589377440291360451408450375885342336584306157196834693696475322289288497426025679637332563368786442675207626794560187968867971521143307702077526646451464709187326100832876325702818980773671781454170250523018608495319068138257481070252817559459476987034665712738139286205234756808218860701203611083152093501947437109101726968262861606263662435022840944191408424615936000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 2048 in
private theorem factorialWord_eq : factorialWord = Nat.factorial 256 := by decide +kernel

private def primeOK (n : ℕ) : Bool :=
  if n ≤ 256 then decide n.Prime else n.gcd factorialWord == 1

private theorem primeOK_spec {n : ℕ} (hn : n < 65536) : primeOK n = true ↔ n.Prime := by
  unfold primeOK
  split
  · simp
  · rename_i hbig
    rw [beq_iff_eq, factorialWord_eq]
    change n.Coprime (Nat.factorial 256) ↔ n.Prime
    rw [Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hp
      have hf := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have hbad : 257 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · intro h
      rw [h.minFac_eq]
      omega

private def tally (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => tally start len + if primeOK (start + len) then 1 else 0

private theorem tally_spec (start len : ℕ) (hb : start + len ≤ 65536) :
    (Nat.primesBelow (start + len)).card = (Nat.primesBelow start).card + tally start len := by
  induction len with
  | zero => simp [tally]
  | succ len ih =>
    rw [Nat.add_succ, Nat.primesBelow_succ, tally]
    by_cases h : (start + len).Prime
    · have hp := (primeOK_spec (by omega : start + len < 65536)).2 h
      simp [hp, h, Nat.notMem_primesBelow, ih (by omega : start + len ≤ 65536), Nat.add_assoc]
    · have hp : primeOK (start + len) = false := Bool.eq_false_iff.mpr (fun e =>
        h ((primeOK_spec (by omega : start + len < 65536)).1 e))
      simp [hp, h, ih (by omega : start + len ≤ 65536)]

private theorem step_count {i j c b : ℕ} (hj : i ^ 2 + b = j ^ 2)
    (hb : j ^ 2 ≤ 65536) (hc : tally (i ^ 2) b = c) : a j = a i + c := by
  unfold a
  rw [← hj, tally_spec _ _ (by omega), hc]

private theorem append_sum (i j : ℕ) (h : i ≤ j) :
    (∑ k ∈ Finset.Ico i (j + 1), (1 : ℝ) / a k) =
      (∑ k ∈ Finset.Ico i j, (1 : ℝ) / a k) + 1 / a j := by
  rw [← Finset.sum_Ico_consecutive _ h (by omega : j ≤ j + 1),
    Nat.Ico_succ_singleton, Finset.sum_singleton]

private theorem count1 : a 1 = 0 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count2 : a 2 = 2 := by
  have h : tally 1 3 = 2 := by decide +kernel
  have hc := step_count (i := 1) (j := 2) (by decide) (by decide) h
  rw [count1] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count3 : a 3 = 4 := by
  have h : tally 4 5 = 2 := by decide +kernel
  have hc := step_count (i := 2) (j := 3) (by decide) (by decide) h
  rw [count2] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count4 : a 4 = 6 := by
  have h : tally 9 7 = 2 := by decide +kernel
  have hc := step_count (i := 3) (j := 4) (by decide) (by decide) h
  rw [count3] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count5 : a 5 = 9 := by
  have h : tally 16 9 = 3 := by decide +kernel
  have hc := step_count (i := 4) (j := 5) (by decide) (by decide) h
  rw [count4] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count6 : a 6 = 11 := by
  have h : tally 25 11 = 2 := by decide +kernel
  have hc := step_count (i := 5) (j := 6) (by decide) (by decide) h
  rw [count5] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count7 : a 7 = 15 := by
  have h : tally 36 13 = 4 := by decide +kernel
  have hc := step_count (i := 6) (j := 7) (by decide) (by decide) h
  rw [count6] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count8 : a 8 = 18 := by
  have h : tally 49 15 = 3 := by decide +kernel
  have hc := step_count (i := 7) (j := 8) (by decide) (by decide) h
  rw [count7] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count9 : a 9 = 22 := by
  have h : tally 64 17 = 4 := by decide +kernel
  have hc := step_count (i := 8) (j := 9) (by decide) (by decide) h
  rw [count8] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count10 : a 10 = 25 := by
  have h : tally 81 19 = 3 := by decide +kernel
  have hc := step_count (i := 9) (j := 10) (by decide) (by decide) h
  rw [count9] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count11 : a 11 = 30 := by
  have h : tally 100 21 = 5 := by decide +kernel
  have hc := step_count (i := 10) (j := 11) (by decide) (by decide) h
  rw [count10] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count12 : a 12 = 34 := by
  have h : tally 121 23 = 4 := by decide +kernel
  have hc := step_count (i := 11) (j := 12) (by decide) (by decide) h
  rw [count11] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count13 : a 13 = 39 := by
  have h : tally 144 25 = 5 := by decide +kernel
  have hc := step_count (i := 12) (j := 13) (by decide) (by decide) h
  rw [count12] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count14 : a 14 = 44 := by
  have h : tally 169 27 = 5 := by decide +kernel
  have hc := step_count (i := 13) (j := 14) (by decide) (by decide) h
  rw [count13] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count15 : a 15 = 48 := by
  have h : tally 196 29 = 4 := by decide +kernel
  have hc := step_count (i := 14) (j := 15) (by decide) (by decide) h
  rw [count14] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count16 : a 16 = 54 := by
  have h : tally 225 31 = 6 := by decide +kernel
  have hc := step_count (i := 15) (j := 16) (by decide) (by decide) h
  rw [count15] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count17 : a 17 = 61 := by
  have h : tally 256 33 = 7 := by decide +kernel
  have hc := step_count (i := 16) (j := 17) (by decide) (by decide) h
  rw [count16] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count18 : a 18 = 66 := by
  have h : tally 289 35 = 5 := by decide +kernel
  have hc := step_count (i := 17) (j := 18) (by decide) (by decide) h
  rw [count17] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count19 : a 19 = 72 := by
  have h : tally 324 37 = 6 := by decide +kernel
  have hc := step_count (i := 18) (j := 19) (by decide) (by decide) h
  rw [count18] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count20 : a 20 = 78 := by
  have h : tally 361 39 = 6 := by decide +kernel
  have hc := step_count (i := 19) (j := 20) (by decide) (by decide) h
  rw [count19] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count21 : a 21 = 85 := by
  have h : tally 400 41 = 7 := by decide +kernel
  have hc := step_count (i := 20) (j := 21) (by decide) (by decide) h
  rw [count20] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count22 : a 22 = 92 := by
  have h : tally 441 43 = 7 := by decide +kernel
  have hc := step_count (i := 21) (j := 22) (by decide) (by decide) h
  rw [count21] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count23 : a 23 = 99 := by
  have h : tally 484 45 = 7 := by decide +kernel
  have hc := step_count (i := 22) (j := 23) (by decide) (by decide) h
  rw [count22] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count24 : a 24 = 105 := by
  have h : tally 529 47 = 6 := by decide +kernel
  have hc := step_count (i := 23) (j := 24) (by decide) (by decide) h
  rw [count23] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count25 : a 25 = 114 := by
  have h : tally 576 49 = 9 := by decide +kernel
  have hc := step_count (i := 24) (j := 25) (by decide) (by decide) h
  rw [count24] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count26 : a 26 = 122 := by
  have h : tally 625 51 = 8 := by decide +kernel
  have hc := step_count (i := 25) (j := 26) (by decide) (by decide) h
  rw [count25] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count27 : a 27 = 129 := by
  have h : tally 676 53 = 7 := by decide +kernel
  have hc := step_count (i := 26) (j := 27) (by decide) (by decide) h
  rw [count26] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count28 : a 28 = 137 := by
  have h : tally 729 55 = 8 := by decide +kernel
  have hc := step_count (i := 27) (j := 28) (by decide) (by decide) h
  rw [count27] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count29 : a 29 = 146 := by
  have h : tally 784 57 = 9 := by decide +kernel
  have hc := step_count (i := 28) (j := 29) (by decide) (by decide) h
  rw [count28] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count30 : a 30 = 154 := by
  have h : tally 841 59 = 8 := by decide +kernel
  have hc := step_count (i := 29) (j := 30) (by decide) (by decide) h
  rw [count29] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count31 : a 31 = 162 := by
  have h : tally 900 61 = 8 := by decide +kernel
  have hc := step_count (i := 30) (j := 31) (by decide) (by decide) h
  rw [count30] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count32 : a 32 = 172 := by
  have h : tally 961 63 = 10 := by decide +kernel
  have hc := step_count (i := 31) (j := 32) (by decide) (by decide) h
  rw [count31] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count33 : a 33 = 181 := by
  have h : tally 1024 65 = 9 := by decide +kernel
  have hc := step_count (i := 32) (j := 33) (by decide) (by decide) h
  rw [count32] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count34 : a 34 = 191 := by
  have h : tally 1089 67 = 10 := by decide +kernel
  have hc := step_count (i := 33) (j := 34) (by decide) (by decide) h
  rw [count33] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count35 : a 35 = 200 := by
  have h : tally 1156 69 = 9 := by decide +kernel
  have hc := step_count (i := 34) (j := 35) (by decide) (by decide) h
  rw [count34] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count36 : a 36 = 210 := by
  have h : tally 1225 71 = 10 := by decide +kernel
  have hc := step_count (i := 35) (j := 36) (by decide) (by decide) h
  rw [count35] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count37 : a 37 = 219 := by
  have h : tally 1296 73 = 9 := by decide +kernel
  have hc := step_count (i := 36) (j := 37) (by decide) (by decide) h
  rw [count36] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count38 : a 38 = 228 := by
  have h : tally 1369 75 = 9 := by decide +kernel
  have hc := step_count (i := 37) (j := 38) (by decide) (by decide) h
  rw [count37] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count39 : a 39 = 240 := by
  have h : tally 1444 77 = 12 := by decide +kernel
  have hc := step_count (i := 38) (j := 39) (by decide) (by decide) h
  rw [count38] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count40 : a 40 = 251 := by
  have h : tally 1521 79 = 11 := by decide +kernel
  have hc := step_count (i := 39) (j := 40) (by decide) (by decide) h
  rw [count39] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count41 : a 41 = 263 := by
  have h : tally 1600 81 = 12 := by decide +kernel
  have hc := step_count (i := 40) (j := 41) (by decide) (by decide) h
  rw [count40] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count42 : a 42 = 274 := by
  have h : tally 1681 83 = 11 := by decide +kernel
  have hc := step_count (i := 41) (j := 42) (by decide) (by decide) h
  rw [count41] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count43 : a 43 = 283 := by
  have h : tally 1764 85 = 9 := by decide +kernel
  have hc := step_count (i := 42) (j := 43) (by decide) (by decide) h
  rw [count42] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count44 : a 44 = 295 := by
  have h : tally 1849 87 = 12 := by decide +kernel
  have hc := step_count (i := 43) (j := 44) (by decide) (by decide) h
  rw [count43] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count45 : a 45 = 306 := by
  have h : tally 1936 89 = 11 := by decide +kernel
  have hc := step_count (i := 44) (j := 45) (by decide) (by decide) h
  rw [count44] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count46 : a 46 = 319 := by
  have h : tally 2025 91 = 13 := by decide +kernel
  have hc := step_count (i := 45) (j := 46) (by decide) (by decide) h
  rw [count45] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count47 : a 47 = 329 := by
  have h : tally 2116 93 = 10 := by decide +kernel
  have hc := step_count (i := 46) (j := 47) (by decide) (by decide) h
  rw [count46] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count48 : a 48 = 342 := by
  have h : tally 2209 95 = 13 := by decide +kernel
  have hc := step_count (i := 47) (j := 48) (by decide) (by decide) h
  rw [count47] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count49 : a 49 = 357 := by
  have h : tally 2304 97 = 15 := by decide +kernel
  have hc := step_count (i := 48) (j := 49) (by decide) (by decide) h
  rw [count48] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count50 : a 50 = 367 := by
  have h : tally 2401 99 = 10 := by decide +kernel
  have hc := step_count (i := 49) (j := 50) (by decide) (by decide) h
  rw [count49] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count51 : a 51 = 378 := by
  have h : tally 2500 101 = 11 := by decide +kernel
  have hc := step_count (i := 50) (j := 51) (by decide) (by decide) h
  rw [count50] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count52 : a 52 = 393 := by
  have h : tally 2601 103 = 15 := by decide +kernel
  have hc := step_count (i := 51) (j := 52) (by decide) (by decide) h
  rw [count51] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count53 : a 53 = 409 := by
  have h : tally 2704 105 = 16 := by decide +kernel
  have hc := step_count (i := 52) (j := 53) (by decide) (by decide) h
  rw [count52] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count54 : a 54 = 421 := by
  have h : tally 2809 107 = 12 := by decide +kernel
  have hc := step_count (i := 53) (j := 54) (by decide) (by decide) h
  rw [count53] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count55 : a 55 = 434 := by
  have h : tally 2916 109 = 13 := by decide +kernel
  have hc := step_count (i := 54) (j := 55) (by decide) (by decide) h
  rw [count54] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count56 : a 56 = 445 := by
  have h : tally 3025 111 = 11 := by decide +kernel
  have hc := step_count (i := 55) (j := 56) (by decide) (by decide) h
  rw [count55] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count57 : a 57 = 457 := by
  have h : tally 3136 113 = 12 := by decide +kernel
  have hc := step_count (i := 56) (j := 57) (by decide) (by decide) h
  rw [count56] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count58 : a 58 = 474 := by
  have h : tally 3249 115 = 17 := by decide +kernel
  have hc := step_count (i := 57) (j := 58) (by decide) (by decide) h
  rw [count57] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count59 : a 59 = 487 := by
  have h : tally 3364 117 = 13 := by decide +kernel
  have hc := step_count (i := 58) (j := 59) (by decide) (by decide) h
  rw [count58] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count60 : a 60 = 503 := by
  have h : tally 3481 119 = 16 := by decide +kernel
  have hc := step_count (i := 59) (j := 60) (by decide) (by decide) h
  rw [count59] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count61 : a 61 = 519 := by
  have h : tally 3600 121 = 16 := by decide +kernel
  have hc := step_count (i := 60) (j := 61) (by decide) (by decide) h
  rw [count60] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count62 : a 62 = 532 := by
  have h : tally 3721 123 = 13 := by decide +kernel
  have hc := step_count (i := 61) (j := 62) (by decide) (by decide) h
  rw [count61] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count63 : a 63 = 549 := by
  have h : tally 3844 125 = 17 := by decide +kernel
  have hc := step_count (i := 62) (j := 63) (by decide) (by decide) h
  rw [count62] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count64 : a 64 = 564 := by
  have h : tally 3969 127 = 15 := by decide +kernel
  have hc := step_count (i := 63) (j := 64) (by decide) (by decide) h
  rw [count63] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count65 : a 65 = 578 := by
  have h : tally 4096 129 = 14 := by decide +kernel
  have hc := step_count (i := 64) (j := 65) (by decide) (by decide) h
  rw [count64] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count66 : a 66 = 594 := by
  have h : tally 4225 131 = 16 := by decide +kernel
  have hc := step_count (i := 65) (j := 66) (by decide) (by decide) h
  rw [count65] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count67 : a 67 = 609 := by
  have h : tally 4356 133 = 15 := by decide +kernel
  have hc := step_count (i := 66) (j := 67) (by decide) (by decide) h
  rw [count66] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count68 : a 68 = 624 := by
  have h : tally 4489 135 = 15 := by decide +kernel
  have hc := step_count (i := 67) (j := 68) (by decide) (by decide) h
  rw [count67] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count69 : a 69 = 641 := by
  have h : tally 4624 137 = 17 := by decide +kernel
  have hc := step_count (i := 68) (j := 69) (by decide) (by decide) h
  rw [count68] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count70 : a 70 = 654 := by
  have h : tally 4761 139 = 13 := by decide +kernel
  have hc := step_count (i := 69) (j := 70) (by decide) (by decide) h
  rw [count69] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count71 : a 71 = 675 := by
  have h : tally 4900 141 = 21 := by decide +kernel
  have hc := step_count (i := 70) (j := 71) (by decide) (by decide) h
  rw [count70] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count72 : a 72 = 690 := by
  have h : tally 5041 143 = 15 := by decide +kernel
  have hc := step_count (i := 71) (j := 72) (by decide) (by decide) h
  rw [count71] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count73 : a 73 = 705 := by
  have h : tally 5184 145 = 15 := by decide +kernel
  have hc := step_count (i := 72) (j := 73) (by decide) (by decide) h
  rw [count72] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count74 : a 74 = 722 := by
  have h : tally 5329 147 = 17 := by decide +kernel
  have hc := step_count (i := 73) (j := 74) (by decide) (by decide) h
  rw [count73] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count75 : a 75 = 739 := by
  have h : tally 5476 149 = 17 := by decide +kernel
  have hc := step_count (i := 74) (j := 75) (by decide) (by decide) h
  rw [count74] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count76 : a 76 = 757 := by
  have h : tally 5625 151 = 18 := by decide +kernel
  have hc := step_count (i := 75) (j := 76) (by decide) (by decide) h
  rw [count75] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count77 : a 77 = 779 := by
  have h : tally 5776 153 = 22 := by decide +kernel
  have hc := step_count (i := 76) (j := 77) (by decide) (by decide) h
  rw [count76] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count78 : a 78 = 793 := by
  have h : tally 5929 155 = 14 := by decide +kernel
  have hc := step_count (i := 77) (j := 78) (by decide) (by decide) h
  rw [count77] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count79 : a 79 = 811 := by
  have h : tally 6084 157 = 18 := by decide +kernel
  have hc := step_count (i := 78) (j := 79) (by decide) (by decide) h
  rw [count78] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count80 : a 80 = 834 := by
  have h : tally 6241 159 = 23 := by decide +kernel
  have hc := step_count (i := 79) (j := 80) (by decide) (by decide) h
  rw [count79] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count81 : a 81 = 847 := by
  have h : tally 6400 161 = 13 := by decide +kernel
  have hc := step_count (i := 80) (j := 81) (by decide) (by decide) h
  rw [count80] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count82 : a 82 = 867 := by
  have h : tally 6561 163 = 20 := by decide +kernel
  have hc := step_count (i := 81) (j := 82) (by decide) (by decide) h
  rw [count81] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count83 : a 83 = 886 := by
  have h : tally 6724 165 = 19 := by decide +kernel
  have hc := step_count (i := 82) (j := 83) (by decide) (by decide) h
  rw [count82] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count84 : a 84 = 906 := by
  have h : tally 6889 167 = 20 := by decide +kernel
  have hc := step_count (i := 83) (j := 84) (by decide) (by decide) h
  rw [count83] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count85 : a 85 = 923 := by
  have h : tally 7056 169 = 17 := by decide +kernel
  have hc := step_count (i := 84) (j := 85) (by decide) (by decide) h
  rw [count84] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count86 : a 86 = 939 := by
  have h : tally 7225 171 = 16 := by decide +kernel
  have hc := step_count (i := 85) (j := 86) (by decide) (by decide) h
  rw [count85] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count87 : a 87 = 960 := by
  have h : tally 7396 173 = 21 := by decide +kernel
  have hc := step_count (i := 86) (j := 87) (by decide) (by decide) h
  rw [count86] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count88 : a 88 = 982 := by
  have h : tally 7569 175 = 22 := by decide +kernel
  have hc := step_count (i := 87) (j := 88) (by decide) (by decide) h
  rw [count87] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count89 : a 89 = 1000 := by
  have h : tally 7744 177 = 18 := by decide +kernel
  have hc := step_count (i := 88) (j := 89) (by decide) (by decide) h
  rw [count88] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count90 : a 90 = 1018 := by
  have h : tally 7921 179 = 18 := by decide +kernel
  have hc := step_count (i := 89) (j := 90) (by decide) (by decide) h
  rw [count89] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count91 : a 91 = 1038 := by
  have h : tally 8100 181 = 20 := by decide +kernel
  have hc := step_count (i := 90) (j := 91) (by decide) (by decide) h
  rw [count90] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count92 : a 92 = 1058 := by
  have h : tally 8281 183 = 20 := by decide +kernel
  have hc := step_count (i := 91) (j := 92) (by decide) (by decide) h
  rw [count91] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count93 : a 93 = 1077 := by
  have h : tally 8464 185 = 19 := by decide +kernel
  have hc := step_count (i := 92) (j := 93) (by decide) (by decide) h
  rw [count92] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count94 : a 94 = 1100 := by
  have h : tally 8649 187 = 23 := by decide +kernel
  have hc := step_count (i := 93) (j := 94) (by decide) (by decide) h
  rw [count93] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count95 : a 95 = 1121 := by
  have h : tally 8836 189 = 21 := by decide +kernel
  have hc := step_count (i := 94) (j := 95) (by decide) (by decide) h
  rw [count94] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count96 : a 96 = 1142 := by
  have h : tally 9025 191 = 21 := by decide +kernel
  have hc := step_count (i := 95) (j := 96) (by decide) (by decide) h
  rw [count95] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count97 : a 97 = 1163 := by
  have h : tally 9216 193 = 21 := by decide +kernel
  have hc := step_count (i := 96) (j := 97) (by decide) (by decide) h
  rw [count96] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count98 : a 98 = 1185 := by
  have h : tally 9409 195 = 22 := by decide +kernel
  have hc := step_count (i := 97) (j := 98) (by decide) (by decide) h
  rw [count97] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count99 : a 99 = 1208 := by
  have h : tally 9604 197 = 23 := by decide +kernel
  have hc := step_count (i := 98) (j := 99) (by decide) (by decide) h
  rw [count98] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count100 : a 100 = 1229 := by
  have h : tally 9801 199 = 21 := by decide +kernel
  have hc := step_count (i := 99) (j := 100) (by decide) (by decide) h
  rw [count99] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count101 : a 101 = 1252 := by
  have h : tally 10000 201 = 23 := by decide +kernel
  have hc := step_count (i := 100) (j := 101) (by decide) (by decide) h
  rw [count100] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count102 : a 102 = 1274 := by
  have h : tally 10201 203 = 22 := by decide +kernel
  have hc := step_count (i := 101) (j := 102) (by decide) (by decide) h
  rw [count101] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count103 : a 103 = 1294 := by
  have h : tally 10404 205 = 20 := by decide +kernel
  have hc := step_count (i := 102) (j := 103) (by decide) (by decide) h
  rw [count102] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count104 : a 104 = 1315 := by
  have h : tally 10609 207 = 21 := by decide +kernel
  have hc := step_count (i := 103) (j := 104) (by decide) (by decide) h
  rw [count103] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count105 : a 105 = 1336 := by
  have h : tally 10816 209 = 21 := by decide +kernel
  have hc := step_count (i := 104) (j := 105) (by decide) (by decide) h
  rw [count104] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count106 : a 106 = 1357 := by
  have h : tally 11025 211 = 21 := by decide +kernel
  have hc := step_count (i := 105) (j := 106) (by decide) (by decide) h
  rw [count105] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count107 : a 107 = 1381 := by
  have h : tally 11236 213 = 24 := by decide +kernel
  have hc := step_count (i := 106) (j := 107) (by decide) (by decide) h
  rw [count106] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count108 : a 108 = 1400 := by
  have h : tally 11449 215 = 19 := by decide +kernel
  have hc := step_count (i := 107) (j := 108) (by decide) (by decide) h
  rw [count107] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count109 : a 109 = 1423 := by
  have h : tally 11664 217 = 23 := by decide +kernel
  have hc := step_count (i := 108) (j := 109) (by decide) (by decide) h
  rw [count108] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count110 : a 110 = 1447 := by
  have h : tally 11881 219 = 24 := by decide +kernel
  have hc := step_count (i := 109) (j := 110) (by decide) (by decide) h
  rw [count109] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count111 : a 111 = 1471 := by
  have h : tally 12100 221 = 24 := by decide +kernel
  have hc := step_count (i := 110) (j := 111) (by decide) (by decide) h
  rw [count110] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count112 : a 112 = 1498 := by
  have h : tally 12321 223 = 27 := by decide +kernel
  have hc := step_count (i := 111) (j := 112) (by decide) (by decide) h
  rw [count111] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count113 : a 113 = 1523 := by
  have h : tally 12544 225 = 25 := by decide +kernel
  have hc := step_count (i := 112) (j := 113) (by decide) (by decide) h
  rw [count112] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count114 : a 114 = 1547 := by
  have h : tally 12769 227 = 24 := by decide +kernel
  have hc := step_count (i := 113) (j := 114) (by decide) (by decide) h
  rw [count113] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count115 : a 115 = 1572 := by
  have h : tally 12996 229 = 25 := by decide +kernel
  have hc := step_count (i := 114) (j := 115) (by decide) (by decide) h
  rw [count114] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count116 : a 116 = 1594 := by
  have h : tally 13225 231 = 22 := by decide +kernel
  have hc := step_count (i := 115) (j := 116) (by decide) (by decide) h
  rw [count115] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count117 : a 117 = 1617 := by
  have h : tally 13456 233 = 23 := by decide +kernel
  have hc := step_count (i := 116) (j := 117) (by decide) (by decide) h
  rw [count116] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count118 : a 118 = 1646 := by
  have h : tally 13689 235 = 29 := by decide +kernel
  have hc := step_count (i := 117) (j := 118) (by decide) (by decide) h
  rw [count117] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count119 : a 119 = 1667 := by
  have h : tally 13924 237 = 21 := by decide +kernel
  have hc := step_count (i := 118) (j := 119) (by decide) (by decide) h
  rw [count118] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count120 : a 120 = 1686 := by
  have h : tally 14161 239 = 19 := by decide +kernel
  have hc := step_count (i := 119) (j := 120) (by decide) (by decide) h
  rw [count119] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count121 : a 121 = 1715 := by
  have h : tally 14400 241 = 29 := by decide +kernel
  have hc := step_count (i := 120) (j := 121) (by decide) (by decide) h
  rw [count120] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count122 : a 122 = 1743 := by
  have h : tally 14641 243 = 28 := by decide +kernel
  have hc := step_count (i := 121) (j := 122) (by decide) (by decide) h
  rw [count121] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count123 : a 123 = 1766 := by
  have h : tally 14884 245 = 23 := by decide +kernel
  have hc := step_count (i := 122) (j := 123) (by decide) (by decide) h
  rw [count122] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count124 : a 124 = 1796 := by
  have h : tally 15129 247 = 30 := by decide +kernel
  have hc := step_count (i := 123) (j := 124) (by decide) (by decide) h
  rw [count123] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count125 : a 125 = 1821 := by
  have h : tally 15376 249 = 25 := by decide +kernel
  have hc := step_count (i := 124) (j := 125) (by decide) (by decide) h
  rw [count124] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count126 : a 126 = 1848 := by
  have h : tally 15625 251 = 27 := by decide +kernel
  have hc := step_count (i := 125) (j := 126) (by decide) (by decide) h
  rw [count125] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count127 : a 127 = 1877 := by
  have h : tally 15876 253 = 29 := by decide +kernel
  have hc := step_count (i := 126) (j := 127) (by decide) (by decide) h
  rw [count126] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count128 : a 128 = 1900 := by
  have h : tally 16129 255 = 23 := by decide +kernel
  have hc := step_count (i := 127) (j := 128) (by decide) (by decide) h
  rw [count127] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count129 : a 129 = 1924 := by
  have h : tally 16384 257 = 24 := by decide +kernel
  have hc := step_count (i := 128) (j := 129) (by decide) (by decide) h
  rw [count128] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count130 : a 130 = 1948 := by
  have h : tally 16641 259 = 24 := by decide +kernel
  have hc := step_count (i := 129) (j := 130) (by decide) (by decide) h
  rw [count129] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count131 : a 131 = 1976 := by
  have h : tally 16900 261 = 28 := by decide +kernel
  have hc := step_count (i := 130) (j := 131) (by decide) (by decide) h
  rw [count130] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count132 : a 132 = 2004 := by
  have h : tally 17161 263 = 28 := by decide +kernel
  have hc := step_count (i := 131) (j := 132) (by decide) (by decide) h
  rw [count131] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count133 : a 133 = 2032 := by
  have h : tally 17424 265 = 28 := by decide +kernel
  have hc := step_count (i := 132) (j := 133) (by decide) (by decide) h
  rw [count132] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count134 : a 134 = 2057 := by
  have h : tally 17689 267 = 25 := by decide +kernel
  have hc := step_count (i := 133) (j := 134) (by decide) (by decide) h
  rw [count133] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count135 : a 135 = 2088 := by
  have h : tally 17956 269 = 31 := by decide +kernel
  have hc := step_count (i := 134) (j := 135) (by decide) (by decide) h
  rw [count134] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count136 : a 136 = 2118 := by
  have h : tally 18225 271 = 30 := by decide +kernel
  have hc := step_count (i := 135) (j := 136) (by decide) (by decide) h
  rw [count135] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count137 : a 137 = 2141 := by
  have h : tally 18496 273 = 23 := by decide +kernel
  have hc := step_count (i := 136) (j := 137) (by decide) (by decide) h
  rw [count136] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count138 : a 138 = 2163 := by
  have h : tally 18769 275 = 22 := by decide +kernel
  have hc := step_count (i := 137) (j := 138) (by decide) (by decide) h
  rw [count137] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count139 : a 139 = 2190 := by
  have h : tally 19044 277 = 27 := by decide +kernel
  have hc := step_count (i := 138) (j := 139) (by decide) (by decide) h
  rw [count138] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count140 : a 140 = 2223 := by
  have h : tally 19321 279 = 33 := by decide +kernel
  have hc := step_count (i := 139) (j := 140) (by decide) (by decide) h
  rw [count139] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count141 : a 141 = 2248 := by
  have h : tally 19600 281 = 25 := by decide +kernel
  have hc := step_count (i := 140) (j := 141) (by decide) (by decide) h
  rw [count140] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count142 : a 142 = 2281 := by
  have h : tally 19881 283 = 33 := by decide +kernel
  have hc := step_count (i := 141) (j := 142) (by decide) (by decide) h
  rw [count141] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count143 : a 143 = 2310 := by
  have h : tally 20164 285 = 29 := by decide +kernel
  have hc := step_count (i := 142) (j := 143) (by decide) (by decide) h
  rw [count142] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count144 : a 144 = 2334 := by
  have h : tally 20449 287 = 24 := by decide +kernel
  have hc := step_count (i := 143) (j := 144) (by decide) (by decide) h
  rw [count143] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count145 : a 145 = 2366 := by
  have h : tally 20736 289 = 32 := by decide +kernel
  have hc := step_count (i := 144) (j := 145) (by decide) (by decide) h
  rw [count144] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count146 : a 146 = 2392 := by
  have h : tally 21025 291 = 26 := by decide +kernel
  have hc := step_count (i := 145) (j := 146) (by decide) (by decide) h
  rw [count145] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count147 : a 147 = 2426 := by
  have h : tally 21316 293 = 34 := by decide +kernel
  have hc := step_count (i := 146) (j := 147) (by decide) (by decide) h
  rw [count146] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count148 : a 148 = 2456 := by
  have h : tally 21609 295 = 30 := by decide +kernel
  have hc := step_count (i := 147) (j := 148) (by decide) (by decide) h
  rw [count147] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count149 : a 149 = 2489 := by
  have h : tally 21904 297 = 33 := by decide +kernel
  have hc := step_count (i := 148) (j := 149) (by decide) (by decide) h
  rw [count148] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count150 : a 150 = 2515 := by
  have h : tally 22201 299 = 26 := by decide +kernel
  have hc := step_count (i := 149) (j := 150) (by decide) (by decide) h
  rw [count149] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count151 : a 151 = 2547 := by
  have h : tally 22500 301 = 32 := by decide +kernel
  have hc := step_count (i := 150) (j := 151) (by decide) (by decide) h
  rw [count150] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count152 : a 152 = 2580 := by
  have h : tally 22801 303 = 33 := by decide +kernel
  have hc := step_count (i := 151) (j := 152) (by decide) (by decide) h
  rw [count151] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count153 : a 153 = 2607 := by
  have h : tally 23104 305 = 27 := by decide +kernel
  have hc := step_count (i := 152) (j := 153) (by decide) (by decide) h
  rw [count152] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count154 : a 154 = 2637 := by
  have h : tally 23409 307 = 30 := by decide +kernel
  have hc := step_count (i := 153) (j := 154) (by decide) (by decide) h
  rw [count153] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count155 : a 155 = 2672 := by
  have h : tally 23716 309 = 35 := by decide +kernel
  have hc := step_count (i := 154) (j := 155) (by decide) (by decide) h
  rw [count154] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count156 : a 156 = 2702 := by
  have h : tally 24025 311 = 30 := by decide +kernel
  have hc := step_count (i := 155) (j := 156) (by decide) (by decide) h
  rw [count155] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count157 : a 157 = 2729 := by
  have h : tally 24336 313 = 27 := by decide +kernel
  have hc := step_count (i := 156) (j := 157) (by decide) (by decide) h
  rw [count156] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count158 : a 158 = 2757 := by
  have h : tally 24649 315 = 28 := by decide +kernel
  have hc := step_count (i := 157) (j := 158) (by decide) (by decide) h
  rw [count157] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count159 : a 159 = 2788 := by
  have h : tally 24964 317 = 31 := by decide +kernel
  have hc := step_count (i := 158) (j := 159) (by decide) (by decide) h
  rw [count158] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count160 : a 160 = 2818 := by
  have h : tally 25281 319 = 30 := by decide +kernel
  have hc := step_count (i := 159) (j := 160) (by decide) (by decide) h
  rw [count159] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count161 : a 161 = 2851 := by
  have h : tally 25600 321 = 33 := by decide +kernel
  have hc := step_count (i := 160) (j := 161) (by decide) (by decide) h
  rw [count160] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count162 : a 162 = 2883 := by
  have h : tally 25921 323 = 32 := by decide +kernel
  have hc := step_count (i := 161) (j := 162) (by decide) (by decide) h
  rw [count161] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count163 : a 163 = 2915 := by
  have h : tally 26244 325 = 32 := by decide +kernel
  have hc := step_count (i := 162) (j := 163) (by decide) (by decide) h
  rw [count162] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count164 : a 164 = 2951 := by
  have h : tally 26569 327 = 36 := by decide +kernel
  have hc := step_count (i := 163) (j := 164) (by decide) (by decide) h
  rw [count163] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count165 : a 165 = 2980 := by
  have h : tally 26896 329 = 29 := by decide +kernel
  have hc := step_count (i := 164) (j := 165) (by decide) (by decide) h
  rw [count164] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count166 : a 166 = 3010 := by
  have h : tally 27225 331 = 30 := by decide +kernel
  have hc := step_count (i := 165) (j := 166) (by decide) (by decide) h
  rw [count165] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count167 : a 167 = 3043 := by
  have h : tally 27556 333 = 33 := by decide +kernel
  have hc := step_count (i := 166) (j := 167) (by decide) (by decide) h
  rw [count166] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count168 : a 168 = 3076 := by
  have h : tally 27889 335 = 33 := by decide +kernel
  have hc := step_count (i := 167) (j := 168) (by decide) (by decide) h
  rw [count167] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count169 : a 169 = 3107 := by
  have h : tally 28224 337 = 31 := by decide +kernel
  have hc := step_count (i := 168) (j := 169) (by decide) (by decide) h
  rw [count168] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count170 : a 170 = 3145 := by
  have h : tally 28561 339 = 38 := by decide +kernel
  have hc := step_count (i := 169) (j := 170) (by decide) (by decide) h
  rw [count169] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count171 : a 171 = 3178 := by
  have h : tally 28900 341 = 33 := by decide +kernel
  have hc := step_count (i := 170) (j := 171) (by decide) (by decide) h
  rw [count170] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count172 : a 172 = 3211 := by
  have h : tally 29241 343 = 33 := by decide +kernel
  have hc := step_count (i := 171) (j := 172) (by decide) (by decide) h
  rw [count171] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count173 : a 173 = 3241 := by
  have h : tally 29584 345 = 30 := by decide +kernel
  have hc := step_count (i := 172) (j := 173) (by decide) (by decide) h
  rw [count172] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count174 : a 174 = 3274 := by
  have h : tally 29929 347 = 33 := by decide +kernel
  have hc := step_count (i := 173) (j := 174) (by decide) (by decide) h
  rw [count173] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count175 : a 175 = 3302 := by
  have h : tally 30276 349 = 28 := by decide +kernel
  have hc := step_count (i := 174) (j := 175) (by decide) (by decide) h
  rw [count174] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count176 : a 176 = 3338 := by
  have h : tally 30625 351 = 36 := by decide +kernel
  have hc := step_count (i := 175) (j := 176) (by decide) (by decide) h
  rw [count175] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count177 : a 177 = 3377 := by
  have h : tally 30976 353 = 39 := by decide +kernel
  have hc := step_count (i := 176) (j := 177) (by decide) (by decide) h
  rw [count176] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count178 : a 178 = 3407 := by
  have h : tally 31329 355 = 30 := by decide +kernel
  have hc := step_count (i := 177) (j := 178) (by decide) (by decide) h
  rw [count177] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count179 : a 179 = 3436 := by
  have h : tally 31684 357 = 29 := by decide +kernel
  have hc := step_count (i := 178) (j := 179) (by decide) (by decide) h
  rw [count178] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count180 : a 180 = 3476 := by
  have h : tally 32041 359 = 40 := by decide +kernel
  have hc := step_count (i := 179) (j := 180) (by decide) (by decide) h
  rw [count179] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count181 : a 181 = 3512 := by
  have h : tally 32400 361 = 36 := by decide +kernel
  have hc := step_count (i := 180) (j := 181) (by decide) (by decide) h
  rw [count180] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count182 : a 182 = 3551 := by
  have h : tally 32761 363 = 39 := by decide +kernel
  have hc := step_count (i := 181) (j := 182) (by decide) (by decide) h
  rw [count181] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count183 : a 183 = 3585 := by
  have h : tally 33124 365 = 34 := by decide +kernel
  have hc := step_count (i := 182) (j := 183) (by decide) (by decide) h
  rw [count182] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count184 : a 184 = 3625 := by
  have h : tally 33489 367 = 40 := by decide +kernel
  have hc := step_count (i := 183) (j := 184) (by decide) (by decide) h
  rw [count183] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count185 : a 185 = 3656 := by
  have h : tally 33856 369 = 31 := by decide +kernel
  have hc := step_count (i := 184) (j := 185) (by decide) (by decide) h
  rw [count184] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count186 : a 186 = 3695 := by
  have h : tally 34225 371 = 39 := by decide +kernel
  have hc := step_count (i := 185) (j := 186) (by decide) (by decide) h
  rw [count185] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count187 : a 187 = 3731 := by
  have h : tally 34596 373 = 36 := by decide +kernel
  have hc := step_count (i := 186) (j := 187) (by decide) (by decide) h
  rw [count186] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count188 : a 188 = 3765 := by
  have h : tally 34969 375 = 34 := by decide +kernel
  have hc := step_count (i := 187) (j := 188) (by decide) (by decide) h
  rw [count187] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count189 : a 189 = 3795 := by
  have h : tally 35344 377 = 30 := by decide +kernel
  have hc := step_count (i := 188) (j := 189) (by decide) (by decide) h
  rw [count188] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count190 : a 190 = 3834 := by
  have h : tally 35721 379 = 39 := by decide +kernel
  have hc := step_count (i := 189) (j := 190) (by decide) (by decide) h
  rw [count189] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count191 : a 191 = 3868 := by
  have h : tally 36100 381 = 34 := by decide +kernel
  have hc := step_count (i := 190) (j := 191) (by decide) (by decide) h
  rw [count190] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count192 : a 192 = 3908 := by
  have h : tally 36481 383 = 40 := by decide +kernel
  have hc := step_count (i := 191) (j := 192) (by decide) (by decide) h
  rw [count191] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count193 : a 193 = 3945 := by
  have h : tally 36864 385 = 37 := by decide +kernel
  have hc := step_count (i := 192) (j := 193) (by decide) (by decide) h
  rw [count192] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count194 : a 194 = 3986 := by
  have h : tally 37249 387 = 41 := by decide +kernel
  have hc := step_count (i := 193) (j := 194) (by decide) (by decide) h
  rw [count193] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count195 : a 195 = 4018 := by
  have h : tally 37636 389 = 32 := by decide +kernel
  have hc := step_count (i := 194) (j := 195) (by decide) (by decide) h
  rw [count194] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count196 : a 196 = 4052 := by
  have h : tally 38025 391 = 34 := by decide +kernel
  have hc := step_count (i := 195) (j := 196) (by decide) (by decide) h
  rw [count195] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count197 : a 197 = 4089 := by
  have h : tally 38416 393 = 37 := by decide +kernel
  have hc := step_count (i := 196) (j := 197) (by decide) (by decide) h
  rw [count196] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count198 : a 198 = 4127 := by
  have h : tally 38809 395 = 38 := by decide +kernel
  have hc := step_count (i := 197) (j := 198) (by decide) (by decide) h
  rw [count197] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count199 : a 199 = 4164 := by
  have h : tally 39204 397 = 37 := by decide +kernel
  have hc := step_count (i := 198) (j := 199) (by decide) (by decide) h
  rw [count198] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count200 : a 200 = 4203 := by
  have h : tally 39601 399 = 39 := by decide +kernel
  have hc := step_count (i := 199) (j := 200) (by decide) (by decide) h
  rw [count199] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count201 : a 201 = 4236 := by
  have h : tally 40000 401 = 33 := by decide +kernel
  have hc := step_count (i := 200) (j := 201) (by decide) (by decide) h
  rw [count200] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count202 : a 202 = 4271 := by
  have h : tally 40401 403 = 35 := by decide +kernel
  have hc := step_count (i := 201) (j := 202) (by decide) (by decide) h
  rw [count201] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count203 : a 203 = 4313 := by
  have h : tally 40804 405 = 42 := by decide +kernel
  have hc := step_count (i := 202) (j := 203) (by decide) (by decide) h
  rw [count202] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count204 : a 204 = 4352 := by
  have h : tally 41209 407 = 39 := by decide +kernel
  have hc := step_count (i := 203) (j := 204) (by decide) (by decide) h
  rw [count203] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count205 : a 205 = 4396 := by
  have h : tally 41616 409 = 44 := by decide +kernel
  have hc := step_count (i := 204) (j := 205) (by decide) (by decide) h
  rw [count204] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count206 : a 206 = 4436 := by
  have h : tally 42025 411 = 40 := by decide +kernel
  have hc := step_count (i := 205) (j := 206) (by decide) (by decide) h
  rw [count205] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count207 : a 207 = 4480 := by
  have h : tally 42436 413 = 44 := by decide +kernel
  have hc := step_count (i := 206) (j := 207) (by decide) (by decide) h
  rw [count206] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count208 : a 208 = 4515 := by
  have h : tally 42849 415 = 35 := by decide +kernel
  have hc := step_count (i := 207) (j := 208) (by decide) (by decide) h
  rw [count207] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count209 : a 209 = 4551 := by
  have h : tally 43264 417 = 36 := by decide +kernel
  have hc := step_count (i := 208) (j := 209) (by decide) (by decide) h
  rw [count208] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count210 : a 210 = 4589 := by
  have h : tally 43681 419 = 38 := by decide +kernel
  have hc := step_count (i := 209) (j := 210) (by decide) (by decide) h
  rw [count209] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count211 : a 211 = 4627 := by
  have h : tally 44100 421 = 38 := by decide +kernel
  have hc := step_count (i := 210) (j := 211) (by decide) (by decide) h
  rw [count210] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count212 : a 212 = 4669 := by
  have h : tally 44521 423 = 42 := by decide +kernel
  have hc := step_count (i := 211) (j := 212) (by decide) (by decide) h
  rw [count211] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count213 : a 213 = 4707 := by
  have h : tally 44944 425 = 38 := by decide +kernel
  have hc := step_count (i := 212) (j := 213) (by decide) (by decide) h
  rw [count212] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count214 : a 214 = 4743 := by
  have h : tally 45369 427 = 36 := by decide +kernel
  have hc := step_count (i := 213) (j := 214) (by decide) (by decide) h
  rw [count213] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count215 : a 215 = 4781 := by
  have h : tally 45796 429 = 38 := by decide +kernel
  have hc := step_count (i := 214) (j := 215) (by decide) (by decide) h
  rw [count214] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count216 : a 216 = 4821 := by
  have h : tally 46225 431 = 40 := by decide +kernel
  have hc := step_count (i := 215) (j := 216) (by decide) (by decide) h
  rw [count215] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count217 : a 217 = 4857 := by
  have h : tally 46656 433 = 36 := by decide +kernel
  have hc := step_count (i := 216) (j := 217) (by decide) (by decide) h
  rw [count216] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count218 : a 218 = 4899 := by
  have h : tally 47089 435 = 42 := by decide +kernel
  have hc := step_count (i := 217) (j := 218) (by decide) (by decide) h
  rw [count217] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count219 : a 219 = 4942 := by
  have h : tally 47524 437 = 43 := by decide +kernel
  have hc := step_count (i := 218) (j := 219) (by decide) (by decide) h
  rw [count218] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count220 : a 220 = 4978 := by
  have h : tally 47961 439 = 36 := by decide +kernel
  have hc := step_count (i := 219) (j := 220) (by decide) (by decide) h
  rw [count219] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count221 : a 221 = 5022 := by
  have h : tally 48400 441 = 44 := by decide +kernel
  have hc := step_count (i := 220) (j := 221) (by decide) (by decide) h
  rw [count220] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count222 : a 222 = 5065 := by
  have h : tally 48841 443 = 43 := by decide +kernel
  have hc := step_count (i := 221) (j := 222) (by decide) (by decide) h
  rw [count221] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count223 : a 223 = 5106 := by
  have h : tally 49284 445 = 41 := by decide +kernel
  have hc := step_count (i := 222) (j := 223) (by decide) (by decide) h
  rw [count222] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count224 : a 224 = 5152 := by
  have h : tally 49729 447 = 46 := by decide +kernel
  have hc := step_count (i := 223) (j := 224) (by decide) (by decide) h
  rw [count223] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count225 : a 225 = 5191 := by
  have h : tally 50176 449 = 39 := by decide +kernel
  have hc := step_count (i := 224) (j := 225) (by decide) (by decide) h
  rw [count224] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count226 : a 226 = 5229 := by
  have h : tally 50625 451 = 38 := by decide +kernel
  have hc := step_count (i := 225) (j := 226) (by decide) (by decide) h
  rw [count225] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count227 : a 227 = 5274 := by
  have h : tally 51076 453 = 45 := by decide +kernel
  have hc := step_count (i := 226) (j := 227) (by decide) (by decide) h
  rw [count226] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count228 : a 228 = 5318 := by
  have h : tally 51529 455 = 44 := by decide +kernel
  have hc := step_count (i := 227) (j := 228) (by decide) (by decide) h
  rw [count227] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count229 : a 229 = 5356 := by
  have h : tally 51984 457 = 38 := by decide +kernel
  have hc := step_count (i := 228) (j := 229) (by decide) (by decide) h
  rw [count228] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count230 : a 230 = 5397 := by
  have h : tally 52441 459 = 41 := by decide +kernel
  have hc := step_count (i := 229) (j := 230) (by decide) (by decide) h
  rw [count229] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count231 : a 231 = 5442 := by
  have h : tally 52900 461 = 45 := by decide +kernel
  have hc := step_count (i := 230) (j := 231) (by decide) (by decide) h
  rw [count230] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count232 : a 232 = 5483 := by
  have h : tally 53361 463 = 41 := by decide +kernel
  have hc := step_count (i := 231) (j := 232) (by decide) (by decide) h
  rw [count231] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count233 : a 233 = 5522 := by
  have h : tally 53824 465 = 39 := by decide +kernel
  have hc := step_count (i := 232) (j := 233) (by decide) (by decide) h
  rw [count232] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count234 : a 234 = 5570 := by
  have h : tally 54289 467 = 48 := by decide +kernel
  have hc := step_count (i := 233) (j := 234) (by decide) (by decide) h
  rw [count233] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count235 : a 235 = 5611 := by
  have h : tally 54756 469 = 41 := by decide +kernel
  have hc := step_count (i := 234) (j := 235) (by decide) (by decide) h
  rw [count234] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count236 : a 236 = 5652 := by
  have h : tally 55225 471 = 41 := by decide +kernel
  have hc := step_count (i := 235) (j := 236) (by decide) (by decide) h
  rw [count235] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count237 : a 237 = 5698 := by
  have h : tally 55696 473 = 46 := by decide +kernel
  have hc := step_count (i := 236) (j := 237) (by decide) (by decide) h
  rw [count236] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count238 : a 238 = 5743 := by
  have h : tally 56169 475 = 45 := by decide +kernel
  have hc := step_count (i := 237) (j := 238) (by decide) (by decide) h
  rw [count237] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count239 : a 239 = 5792 := by
  have h : tally 56644 477 = 49 := by decide +kernel
  have hc := step_count (i := 238) (j := 239) (by decide) (by decide) h
  rw [count238] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count240 : a 240 = 5835 := by
  have h : tally 57121 479 = 43 := by decide +kernel
  have hc := step_count (i := 239) (j := 240) (by decide) (by decide) h
  rw [count239] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count241 : a 241 = 5882 := by
  have h : tally 57600 481 = 47 := by decide +kernel
  have hc := step_count (i := 240) (j := 241) (by decide) (by decide) h
  rw [count240] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count242 : a 242 = 5926 := by
  have h : tally 58081 483 = 44 := by decide +kernel
  have hc := step_count (i := 241) (j := 242) (by decide) (by decide) h
  rw [count241] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count243 : a 243 = 5968 := by
  have h : tally 58564 485 = 42 := by decide +kernel
  have hc := step_count (i := 242) (j := 243) (by decide) (by decide) h
  rw [count242] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count244 : a 244 = 6018 := by
  have h : tally 59049 487 = 50 := by decide +kernel
  have hc := step_count (i := 243) (j := 244) (by decide) (by decide) h
  rw [count243] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count245 : a 245 = 6059 := by
  have h : tally 59536 489 = 41 := by decide +kernel
  have hc := step_count (i := 244) (j := 245) (by decide) (by decide) h
  rw [count244] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count246 : a 246 = 6101 := by
  have h : tally 60025 491 = 42 := by decide +kernel
  have hc := step_count (i := 245) (j := 246) (by decide) (by decide) h
  rw [count245] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count247 : a 247 = 6147 := by
  have h : tally 60516 493 = 46 := by decide +kernel
  have hc := step_count (i := 246) (j := 247) (by decide) (by decide) h
  rw [count246] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count248 : a 248 = 6186 := by
  have h : tally 61009 495 = 39 := by decide +kernel
  have hc := step_count (i := 247) (j := 248) (by decide) (by decide) h
  rw [count247] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count249 : a 249 = 6232 := by
  have h : tally 61504 497 = 46 := by decide +kernel
  have hc := step_count (i := 248) (j := 249) (by decide) (by decide) h
  rw [count248] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count250 : a 250 = 6275 := by
  have h : tally 62001 499 = 43 := by decide +kernel
  have hc := step_count (i := 249) (j := 250) (by decide) (by decide) h
  rw [count249] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count251 : a 251 = 6320 := by
  have h : tally 62500 501 = 45 := by decide +kernel
  have hc := step_count (i := 250) (j := 251) (by decide) (by decide) h
  rw [count250] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count252 : a 252 = 6365 := by
  have h : tally 63001 503 = 45 := by decide +kernel
  have hc := step_count (i := 251) (j := 252) (by decide) (by decide) h
  rw [count251] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count253 : a 253 = 6414 := by
  have h : tally 63504 505 = 49 := by decide +kernel
  have hc := step_count (i := 252) (j := 253) (by decide) (by decide) h
  rw [count252] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count254 : a 254 = 6454 := by
  have h : tally 64009 507 = 40 := by decide +kernel
  have hc := step_count (i := 253) (j := 254) (by decide) (by decide) h
  rw [count253] at hc
  exact hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem count255 : a 255 = 6495 := by
  have h : tally 64516 509 = 41 := by decide +kernel
  have hc := step_count (i := 254) (j := 255) (by decide) (by decide) h
  rw [count254] at hc
  exact hc

private theorem up5_5 : (∑ k ∈ Finset.Ico 5 5, (1 : ℝ) / a k) ≤ (0 : ℝ) / 1000000000 := by norm_num
private theorem up5_6 : (∑ k ∈ Finset.Ico 5 6, (1 : ℝ) / a k) ≤ (111111112 : ℝ) / 1000000000 := by
  rw [append_sum 5 5 (by decide), count5]
  have hp := up5_5
  linarith [show (0 : ℝ) / 1000000000 + 1 / 9 ≤ (111111112 : ℝ) / 1000000000 by norm_num]

private theorem up5_7 : (∑ k ∈ Finset.Ico 5 7, (1 : ℝ) / a k) ≤ (202020203 : ℝ) / 1000000000 := by
  rw [append_sum 5 6 (by decide), count6]
  have hp := up5_6
  linarith [show (111111112 : ℝ) / 1000000000 + 1 / 11 ≤ (202020203 : ℝ) / 1000000000 by norm_num]

private theorem up5_8 : (∑ k ∈ Finset.Ico 5 8, (1 : ℝ) / a k) ≤ (268686870 : ℝ) / 1000000000 := by
  rw [append_sum 5 7 (by decide), count7]
  have hp := up5_7
  linarith [show (202020203 : ℝ) / 1000000000 + 1 / 15 ≤ (268686870 : ℝ) / 1000000000 by norm_num]

private theorem up5_9 : (∑ k ∈ Finset.Ico 5 9, (1 : ℝ) / a k) ≤ (324242426 : ℝ) / 1000000000 := by
  rw [append_sum 5 8 (by decide), count8]
  have hp := up5_8
  linarith [show (268686870 : ℝ) / 1000000000 + 1 / 18 ≤ (324242426 : ℝ) / 1000000000 by norm_num]

private theorem up5_10 : (∑ k ∈ Finset.Ico 5 10, (1 : ℝ) / a k) ≤ (369696972 : ℝ) / 1000000000 := by
  rw [append_sum 5 9 (by decide), count9]
  have hp := up5_9
  linarith [show (324242426 : ℝ) / 1000000000 + 1 / 22 ≤ (369696972 : ℝ) / 1000000000 by norm_num]

private theorem up5_11 : (∑ k ∈ Finset.Ico 5 11, (1 : ℝ) / a k) ≤ (409696972 : ℝ) / 1000000000 := by
  rw [append_sum 5 10 (by decide), count10]
  have hp := up5_10
  linarith [show (369696972 : ℝ) / 1000000000 + 1 / 25 ≤ (409696972 : ℝ) / 1000000000 by norm_num]

private theorem up5_12 : (∑ k ∈ Finset.Ico 5 12, (1 : ℝ) / a k) ≤ (443030306 : ℝ) / 1000000000 := by
  rw [append_sum 5 11 (by decide), count11]
  have hp := up5_11
  linarith [show (409696972 : ℝ) / 1000000000 + 1 / 30 ≤ (443030306 : ℝ) / 1000000000 by norm_num]

private theorem up5_13 : (∑ k ∈ Finset.Ico 5 13, (1 : ℝ) / a k) ≤ (472442071 : ℝ) / 1000000000 := by
  rw [append_sum 5 12 (by decide), count12]
  have hp := up5_12
  linarith [show (443030306 : ℝ) / 1000000000 + 1 / 34 ≤ (472442071 : ℝ) / 1000000000 by norm_num]

private theorem up5_14 : (∑ k ∈ Finset.Ico 5 14, (1 : ℝ) / a k) ≤ (498083097 : ℝ) / 1000000000 := by
  rw [append_sum 5 13 (by decide), count13]
  have hp := up5_13
  linarith [show (472442071 : ℝ) / 1000000000 + 1 / 39 ≤ (498083097 : ℝ) / 1000000000 by norm_num]

private theorem up5_15 : (∑ k ∈ Finset.Ico 5 15, (1 : ℝ) / a k) ≤ (520810370 : ℝ) / 1000000000 := by
  rw [append_sum 5 14 (by decide), count14]
  have hp := up5_14
  linarith [show (498083097 : ℝ) / 1000000000 + 1 / 44 ≤ (520810370 : ℝ) / 1000000000 by norm_num]

private theorem up5_16 : (∑ k ∈ Finset.Ico 5 16, (1 : ℝ) / a k) ≤ (541643704 : ℝ) / 1000000000 := by
  rw [append_sum 5 15 (by decide), count15]
  have hp := up5_15
  linarith [show (520810370 : ℝ) / 1000000000 + 1 / 48 ≤ (541643704 : ℝ) / 1000000000 by norm_num]

private theorem up5_17 : (∑ k ∈ Finset.Ico 5 17, (1 : ℝ) / a k) ≤ (560162223 : ℝ) / 1000000000 := by
  rw [append_sum 5 16 (by decide), count16]
  have hp := up5_16
  linarith [show (541643704 : ℝ) / 1000000000 + 1 / 54 ≤ (560162223 : ℝ) / 1000000000 by norm_num]

private theorem up5_18 : (∑ k ∈ Finset.Ico 5 18, (1 : ℝ) / a k) ≤ (576555666 : ℝ) / 1000000000 := by
  rw [append_sum 5 17 (by decide), count17]
  have hp := up5_17
  linarith [show (560162223 : ℝ) / 1000000000 + 1 / 61 ≤ (576555666 : ℝ) / 1000000000 by norm_num]

private theorem up5_19 : (∑ k ∈ Finset.Ico 5 19, (1 : ℝ) / a k) ≤ (591707182 : ℝ) / 1000000000 := by
  rw [append_sum 5 18 (by decide), count18]
  have hp := up5_18
  linarith [show (576555666 : ℝ) / 1000000000 + 1 / 66 ≤ (591707182 : ℝ) / 1000000000 by norm_num]

private theorem up5_20 : (∑ k ∈ Finset.Ico 5 20, (1 : ℝ) / a k) ≤ (605596071 : ℝ) / 1000000000 := by
  rw [append_sum 5 19 (by decide), count19]
  have hp := up5_19
  linarith [show (591707182 : ℝ) / 1000000000 + 1 / 72 ≤ (605596071 : ℝ) / 1000000000 by norm_num]

private theorem up5_21 : (∑ k ∈ Finset.Ico 5 21, (1 : ℝ) / a k) ≤ (618416584 : ℝ) / 1000000000 := by
  rw [append_sum 5 20 (by decide), count20]
  have hp := up5_20
  linarith [show (605596071 : ℝ) / 1000000000 + 1 / 78 ≤ (618416584 : ℝ) / 1000000000 by norm_num]

private theorem up5_22 : (∑ k ∈ Finset.Ico 5 22, (1 : ℝ) / a k) ≤ (630181290 : ℝ) / 1000000000 := by
  rw [append_sum 5 21 (by decide), count21]
  have hp := up5_21
  linarith [show (618416584 : ℝ) / 1000000000 + 1 / 85 ≤ (630181290 : ℝ) / 1000000000 by norm_num]

private theorem up5_23 : (∑ k ∈ Finset.Ico 5 23, (1 : ℝ) / a k) ≤ (641050856 : ℝ) / 1000000000 := by
  rw [append_sum 5 22 (by decide), count22]
  have hp := up5_22
  linarith [show (630181290 : ℝ) / 1000000000 + 1 / 92 ≤ (641050856 : ℝ) / 1000000000 by norm_num]

private theorem up5_24 : (∑ k ∈ Finset.Ico 5 24, (1 : ℝ) / a k) ≤ (651151867 : ℝ) / 1000000000 := by
  rw [append_sum 5 23 (by decide), count23]
  have hp := up5_23
  linarith [show (641050856 : ℝ) / 1000000000 + 1 / 99 ≤ (651151867 : ℝ) / 1000000000 by norm_num]

private theorem up5_25 : (∑ k ∈ Finset.Ico 5 25, (1 : ℝ) / a k) ≤ (660675677 : ℝ) / 1000000000 := by
  rw [append_sum 5 24 (by decide), count24]
  have hp := up5_24
  linarith [show (651151867 : ℝ) / 1000000000 + 1 / 105 ≤ (660675677 : ℝ) / 1000000000 by norm_num]

private theorem up5_26 : (∑ k ∈ Finset.Ico 5 26, (1 : ℝ) / a k) ≤ (669447607 : ℝ) / 1000000000 := by
  rw [append_sum 5 25 (by decide), count25]
  have hp := up5_25
  linarith [show (660675677 : ℝ) / 1000000000 + 1 / 114 ≤ (669447607 : ℝ) / 1000000000 by norm_num]

private theorem up5_27 : (∑ k ∈ Finset.Ico 5 27, (1 : ℝ) / a k) ≤ (677644329 : ℝ) / 1000000000 := by
  rw [append_sum 5 26 (by decide), count26]
  have hp := up5_26
  linarith [show (669447607 : ℝ) / 1000000000 + 1 / 122 ≤ (677644329 : ℝ) / 1000000000 by norm_num]

private theorem up5_28 : (∑ k ∈ Finset.Ico 5 28, (1 : ℝ) / a k) ≤ (685396267 : ℝ) / 1000000000 := by
  rw [append_sum 5 27 (by decide), count27]
  have hp := up5_27
  linarith [show (677644329 : ℝ) / 1000000000 + 1 / 129 ≤ (685396267 : ℝ) / 1000000000 by norm_num]

private theorem up5_29 : (∑ k ∈ Finset.Ico 5 29, (1 : ℝ) / a k) ≤ (692695538 : ℝ) / 1000000000 := by
  rw [append_sum 5 28 (by decide), count28]
  have hp := up5_28
  linarith [show (685396267 : ℝ) / 1000000000 + 1 / 137 ≤ (692695538 : ℝ) / 1000000000 by norm_num]

private theorem up5_30 : (∑ k ∈ Finset.Ico 5 30, (1 : ℝ) / a k) ≤ (699544854 : ℝ) / 1000000000 := by
  rw [append_sum 5 29 (by decide), count29]
  have hp := up5_29
  linarith [show (692695538 : ℝ) / 1000000000 + 1 / 146 ≤ (699544854 : ℝ) / 1000000000 by norm_num]

private theorem up5_31 : (∑ k ∈ Finset.Ico 5 31, (1 : ℝ) / a k) ≤ (706038361 : ℝ) / 1000000000 := by
  rw [append_sum 5 30 (by decide), count30]
  have hp := up5_30
  linarith [show (699544854 : ℝ) / 1000000000 + 1 / 154 ≤ (706038361 : ℝ) / 1000000000 by norm_num]

private theorem up5_32 : (∑ k ∈ Finset.Ico 5 32, (1 : ℝ) / a k) ≤ (712211201 : ℝ) / 1000000000 := by
  rw [append_sum 5 31 (by decide), count31]
  have hp := up5_31
  linarith [show (706038361 : ℝ) / 1000000000 + 1 / 162 ≤ (712211201 : ℝ) / 1000000000 by norm_num]

private theorem up5_33 : (∑ k ∈ Finset.Ico 5 33, (1 : ℝ) / a k) ≤ (718025155 : ℝ) / 1000000000 := by
  rw [append_sum 5 32 (by decide), count32]
  have hp := up5_32
  linarith [show (712211201 : ℝ) / 1000000000 + 1 / 172 ≤ (718025155 : ℝ) / 1000000000 by norm_num]

private theorem up5_34 : (∑ k ∈ Finset.Ico 5 34, (1 : ℝ) / a k) ≤ (723550017 : ℝ) / 1000000000 := by
  rw [append_sum 5 33 (by decide), count33]
  have hp := up5_33
  linarith [show (718025155 : ℝ) / 1000000000 + 1 / 181 ≤ (723550017 : ℝ) / 1000000000 by norm_num]

private theorem up5_35 : (∑ k ∈ Finset.Ico 5 35, (1 : ℝ) / a k) ≤ (728785620 : ℝ) / 1000000000 := by
  rw [append_sum 5 34 (by decide), count34]
  have hp := up5_34
  linarith [show (723550017 : ℝ) / 1000000000 + 1 / 191 ≤ (728785620 : ℝ) / 1000000000 by norm_num]

private theorem up5_36 : (∑ k ∈ Finset.Ico 5 36, (1 : ℝ) / a k) ≤ (733785620 : ℝ) / 1000000000 := by
  rw [append_sum 5 35 (by decide), count35]
  have hp := up5_35
  linarith [show (728785620 : ℝ) / 1000000000 + 1 / 200 ≤ (733785620 : ℝ) / 1000000000 by norm_num]

private theorem up5_37 : (∑ k ∈ Finset.Ico 5 37, (1 : ℝ) / a k) ≤ (738547525 : ℝ) / 1000000000 := by
  rw [append_sum 5 36 (by decide), count36]
  have hp := up5_36
  linarith [show (733785620 : ℝ) / 1000000000 + 1 / 210 ≤ (738547525 : ℝ) / 1000000000 by norm_num]

private theorem up5_38 : (∑ k ∈ Finset.Ico 5 38, (1 : ℝ) / a k) ≤ (743113736 : ℝ) / 1000000000 := by
  rw [append_sum 5 37 (by decide), count37]
  have hp := up5_37
  linarith [show (738547525 : ℝ) / 1000000000 + 1 / 219 ≤ (743113736 : ℝ) / 1000000000 by norm_num]

private theorem up5_39 : (∑ k ∈ Finset.Ico 5 39, (1 : ℝ) / a k) ≤ (747499701 : ℝ) / 1000000000 := by
  rw [append_sum 5 38 (by decide), count38]
  have hp := up5_38
  linarith [show (743113736 : ℝ) / 1000000000 + 1 / 228 ≤ (747499701 : ℝ) / 1000000000 by norm_num]

private theorem up5_40 : (∑ k ∈ Finset.Ico 5 40, (1 : ℝ) / a k) ≤ (751666368 : ℝ) / 1000000000 := by
  rw [append_sum 5 39 (by decide), count39]
  have hp := up5_39
  linarith [show (747499701 : ℝ) / 1000000000 + 1 / 240 ≤ (751666368 : ℝ) / 1000000000 by norm_num]

private theorem up5_41 : (∑ k ∈ Finset.Ico 5 41, (1 : ℝ) / a k) ≤ (755650432 : ℝ) / 1000000000 := by
  rw [append_sum 5 40 (by decide), count40]
  have hp := up5_40
  linarith [show (751666368 : ℝ) / 1000000000 + 1 / 251 ≤ (755650432 : ℝ) / 1000000000 by norm_num]

private theorem up5_42 : (∑ k ∈ Finset.Ico 5 42, (1 : ℝ) / a k) ≤ (759452714 : ℝ) / 1000000000 := by
  rw [append_sum 5 41 (by decide), count41]
  have hp := up5_41
  linarith [show (755650432 : ℝ) / 1000000000 + 1 / 263 ≤ (759452714 : ℝ) / 1000000000 by norm_num]

private theorem up5_43 : (∑ k ∈ Finset.Ico 5 43, (1 : ℝ) / a k) ≤ (763102350 : ℝ) / 1000000000 := by
  rw [append_sum 5 42 (by decide), count42]
  have hp := up5_42
  linarith [show (759452714 : ℝ) / 1000000000 + 1 / 274 ≤ (763102350 : ℝ) / 1000000000 by norm_num]

private theorem up5_44 : (∑ k ∈ Finset.Ico 5 44, (1 : ℝ) / a k) ≤ (766635919 : ℝ) / 1000000000 := by
  rw [append_sum 5 43 (by decide), count43]
  have hp := up5_43
  linarith [show (763102350 : ℝ) / 1000000000 + 1 / 283 ≤ (766635919 : ℝ) / 1000000000 by norm_num]

private theorem up5_45 : (∑ k ∈ Finset.Ico 5 45, (1 : ℝ) / a k) ≤ (770025750 : ℝ) / 1000000000 := by
  rw [append_sum 5 44 (by decide), count44]
  have hp := up5_44
  linarith [show (766635919 : ℝ) / 1000000000 + 1 / 295 ≤ (770025750 : ℝ) / 1000000000 by norm_num]

private theorem up5_46 : (∑ k ∈ Finset.Ico 5 46, (1 : ℝ) / a k) ≤ (773293724 : ℝ) / 1000000000 := by
  rw [append_sum 5 45 (by decide), count45]
  have hp := up5_45
  linarith [show (770025750 : ℝ) / 1000000000 + 1 / 306 ≤ (773293724 : ℝ) / 1000000000 by norm_num]

private theorem up5_47 : (∑ k ∈ Finset.Ico 5 47, (1 : ℝ) / a k) ≤ (776428521 : ℝ) / 1000000000 := by
  rw [append_sum 5 46 (by decide), count46]
  have hp := up5_46
  linarith [show (773293724 : ℝ) / 1000000000 + 1 / 319 ≤ (776428521 : ℝ) / 1000000000 by norm_num]

private theorem up5_48 : (∑ k ∈ Finset.Ico 5 48, (1 : ℝ) / a k) ≤ (779468035 : ℝ) / 1000000000 := by
  rw [append_sum 5 47 (by decide), count47]
  have hp := up5_47
  linarith [show (776428521 : ℝ) / 1000000000 + 1 / 329 ≤ (779468035 : ℝ) / 1000000000 by norm_num]

private theorem up5_49 : (∑ k ∈ Finset.Ico 5 49, (1 : ℝ) / a k) ≤ (782392012 : ℝ) / 1000000000 := by
  rw [append_sum 5 48 (by decide), count48]
  have hp := up5_48
  linarith [show (779468035 : ℝ) / 1000000000 + 1 / 342 ≤ (782392012 : ℝ) / 1000000000 by norm_num]

private theorem up5_50 : (∑ k ∈ Finset.Ico 5 50, (1 : ℝ) / a k) ≤ (785193133 : ℝ) / 1000000000 := by
  rw [append_sum 5 49 (by decide), count49]
  have hp := up5_49
  linarith [show (782392012 : ℝ) / 1000000000 + 1 / 357 ≤ (785193133 : ℝ) / 1000000000 by norm_num]

private theorem up5_51 : (∑ k ∈ Finset.Ico 5 51, (1 : ℝ) / a k) ≤ (787917929 : ℝ) / 1000000000 := by
  rw [append_sum 5 50 (by decide), count50]
  have hp := up5_50
  linarith [show (785193133 : ℝ) / 1000000000 + 1 / 367 ≤ (787917929 : ℝ) / 1000000000 by norm_num]

private theorem up5_52 : (∑ k ∈ Finset.Ico 5 52, (1 : ℝ) / a k) ≤ (790563432 : ℝ) / 1000000000 := by
  rw [append_sum 5 51 (by decide), count51]
  have hp := up5_51
  linarith [show (787917929 : ℝ) / 1000000000 + 1 / 378 ≤ (790563432 : ℝ) / 1000000000 by norm_num]

private theorem up5_53 : (∑ k ∈ Finset.Ico 5 53, (1 : ℝ) / a k) ≤ (793107962 : ℝ) / 1000000000 := by
  rw [append_sum 5 52 (by decide), count52]
  have hp := up5_52
  linarith [show (790563432 : ℝ) / 1000000000 + 1 / 393 ≤ (793107962 : ℝ) / 1000000000 by norm_num]

private theorem up5_54 : (∑ k ∈ Finset.Ico 5 54, (1 : ℝ) / a k) ≤ (795552950 : ℝ) / 1000000000 := by
  rw [append_sum 5 53 (by decide), count53]
  have hp := up5_53
  linarith [show (793107962 : ℝ) / 1000000000 + 1 / 409 ≤ (795552950 : ℝ) / 1000000000 by norm_num]

private theorem up5_55 : (∑ k ∈ Finset.Ico 5 55, (1 : ℝ) / a k) ≤ (797928247 : ℝ) / 1000000000 := by
  rw [append_sum 5 54 (by decide), count54]
  have hp := up5_54
  linarith [show (795552950 : ℝ) / 1000000000 + 1 / 421 ≤ (797928247 : ℝ) / 1000000000 by norm_num]

private theorem up5_56 : (∑ k ∈ Finset.Ico 5 56, (1 : ℝ) / a k) ≤ (800232395 : ℝ) / 1000000000 := by
  rw [append_sum 5 55 (by decide), count55]
  have hp := up5_55
  linarith [show (797928247 : ℝ) / 1000000000 + 1 / 434 ≤ (800232395 : ℝ) / 1000000000 by norm_num]

private theorem up5_57 : (∑ k ∈ Finset.Ico 5 57, (1 : ℝ) / a k) ≤ (802479587 : ℝ) / 1000000000 := by
  rw [append_sum 5 56 (by decide), count56]
  have hp := up5_56
  linarith [show (800232395 : ℝ) / 1000000000 + 1 / 445 ≤ (802479587 : ℝ) / 1000000000 by norm_num]

private theorem up5_58 : (∑ k ∈ Finset.Ico 5 58, (1 : ℝ) / a k) ≤ (804667771 : ℝ) / 1000000000 := by
  rw [append_sum 5 57 (by decide), count57]
  have hp := up5_57
  linarith [show (802479587 : ℝ) / 1000000000 + 1 / 457 ≤ (804667771 : ℝ) / 1000000000 by norm_num]

private theorem up5_59 : (∑ k ∈ Finset.Ico 5 59, (1 : ℝ) / a k) ≤ (806777476 : ℝ) / 1000000000 := by
  rw [append_sum 5 58 (by decide), count58]
  have hp := up5_58
  linarith [show (804667771 : ℝ) / 1000000000 + 1 / 474 ≤ (806777476 : ℝ) / 1000000000 by norm_num]

private theorem up5_60 : (∑ k ∈ Finset.Ico 5 60, (1 : ℝ) / a k) ≤ (808830865 : ℝ) / 1000000000 := by
  rw [append_sum 5 59 (by decide), count59]
  have hp := up5_59
  linarith [show (806777476 : ℝ) / 1000000000 + 1 / 487 ≤ (808830865 : ℝ) / 1000000000 by norm_num]

private theorem up5_61 : (∑ k ∈ Finset.Ico 5 61, (1 : ℝ) / a k) ≤ (810818937 : ℝ) / 1000000000 := by
  rw [append_sum 5 60 (by decide), count60]
  have hp := up5_60
  linarith [show (808830865 : ℝ) / 1000000000 + 1 / 503 ≤ (810818937 : ℝ) / 1000000000 by norm_num]

private theorem up5_62 : (∑ k ∈ Finset.Ico 5 62, (1 : ℝ) / a k) ≤ (812745720 : ℝ) / 1000000000 := by
  rw [append_sum 5 61 (by decide), count61]
  have hp := up5_61
  linarith [show (810818937 : ℝ) / 1000000000 + 1 / 519 ≤ (812745720 : ℝ) / 1000000000 by norm_num]

private theorem up5_63 : (∑ k ∈ Finset.Ico 5 63, (1 : ℝ) / a k) ≤ (814625420 : ℝ) / 1000000000 := by
  rw [append_sum 5 62 (by decide), count62]
  have hp := up5_62
  linarith [show (812745720 : ℝ) / 1000000000 + 1 / 532 ≤ (814625420 : ℝ) / 1000000000 by norm_num]

private theorem up5_64 : (∑ k ∈ Finset.Ico 5 64, (1 : ℝ) / a k) ≤ (816446914 : ℝ) / 1000000000 := by
  rw [append_sum 5 63 (by decide), count63]
  have hp := up5_63
  linarith [show (814625420 : ℝ) / 1000000000 + 1 / 549 ≤ (816446914 : ℝ) / 1000000000 by norm_num]

private theorem up5_65 : (∑ k ∈ Finset.Ico 5 65, (1 : ℝ) / a k) ≤ (818219964 : ℝ) / 1000000000 := by
  rw [append_sum 5 64 (by decide), count64]
  have hp := up5_64
  linarith [show (816446914 : ℝ) / 1000000000 + 1 / 564 ≤ (818219964 : ℝ) / 1000000000 by norm_num]

private theorem up5_66 : (∑ k ∈ Finset.Ico 5 66, (1 : ℝ) / a k) ≤ (819950068 : ℝ) / 1000000000 := by
  rw [append_sum 5 65 (by decide), count65]
  have hp := up5_65
  linarith [show (818219964 : ℝ) / 1000000000 + 1 / 578 ≤ (819950068 : ℝ) / 1000000000 by norm_num]

private theorem up5_67 : (∑ k ∈ Finset.Ico 5 67, (1 : ℝ) / a k) ≤ (821633570 : ℝ) / 1000000000 := by
  rw [append_sum 5 66 (by decide), count66]
  have hp := up5_66
  linarith [show (819950068 : ℝ) / 1000000000 + 1 / 594 ≤ (821633570 : ℝ) / 1000000000 by norm_num]

private theorem up5_68 : (∑ k ∈ Finset.Ico 5 68, (1 : ℝ) / a k) ≤ (823275607 : ℝ) / 1000000000 := by
  rw [append_sum 5 67 (by decide), count67]
  have hp := up5_67
  linarith [show (821633570 : ℝ) / 1000000000 + 1 / 609 ≤ (823275607 : ℝ) / 1000000000 by norm_num]

private theorem up5_69 : (∑ k ∈ Finset.Ico 5 69, (1 : ℝ) / a k) ≤ (824878172 : ℝ) / 1000000000 := by
  rw [append_sum 5 68 (by decide), count68]
  have hp := up5_68
  linarith [show (823275607 : ℝ) / 1000000000 + 1 / 624 ≤ (824878172 : ℝ) / 1000000000 by norm_num]

private theorem up5_70 : (∑ k ∈ Finset.Ico 5 70, (1 : ℝ) / a k) ≤ (826438235 : ℝ) / 1000000000 := by
  rw [append_sum 5 69 (by decide), count69]
  have hp := up5_69
  linarith [show (824878172 : ℝ) / 1000000000 + 1 / 641 ≤ (826438235 : ℝ) / 1000000000 by norm_num]

private theorem up5_71 : (∑ k ∈ Finset.Ico 5 71, (1 : ℝ) / a k) ≤ (827967287 : ℝ) / 1000000000 := by
  rw [append_sum 5 70 (by decide), count70]
  have hp := up5_70
  linarith [show (826438235 : ℝ) / 1000000000 + 1 / 654 ≤ (827967287 : ℝ) / 1000000000 by norm_num]

private theorem up5_72 : (∑ k ∈ Finset.Ico 5 72, (1 : ℝ) / a k) ≤ (829448769 : ℝ) / 1000000000 := by
  rw [append_sum 5 71 (by decide), count71]
  have hp := up5_71
  linarith [show (827967287 : ℝ) / 1000000000 + 1 / 675 ≤ (829448769 : ℝ) / 1000000000 by norm_num]

private theorem up5_73 : (∑ k ∈ Finset.Ico 5 73, (1 : ℝ) / a k) ≤ (830898045 : ℝ) / 1000000000 := by
  rw [append_sum 5 72 (by decide), count72]
  have hp := up5_72
  linarith [show (829448769 : ℝ) / 1000000000 + 1 / 690 ≤ (830898045 : ℝ) / 1000000000 by norm_num]

private theorem up5_74 : (∑ k ∈ Finset.Ico 5 74, (1 : ℝ) / a k) ≤ (832316485 : ℝ) / 1000000000 := by
  rw [append_sum 5 73 (by decide), count73]
  have hp := up5_73
  linarith [show (830898045 : ℝ) / 1000000000 + 1 / 705 ≤ (832316485 : ℝ) / 1000000000 by norm_num]

private theorem up5_75 : (∑ k ∈ Finset.Ico 5 75, (1 : ℝ) / a k) ≤ (833701527 : ℝ) / 1000000000 := by
  rw [append_sum 5 74 (by decide), count74]
  have hp := up5_74
  linarith [show (832316485 : ℝ) / 1000000000 + 1 / 722 ≤ (833701527 : ℝ) / 1000000000 by norm_num]

private theorem up5_76 : (∑ k ∈ Finset.Ico 5 76, (1 : ℝ) / a k) ≤ (835054707 : ℝ) / 1000000000 := by
  rw [append_sum 5 75 (by decide), count75]
  have hp := up5_75
  linarith [show (833701527 : ℝ) / 1000000000 + 1 / 739 ≤ (835054707 : ℝ) / 1000000000 by norm_num]

private theorem up5_77 : (∑ k ∈ Finset.Ico 5 77, (1 : ℝ) / a k) ≤ (836375711 : ℝ) / 1000000000 := by
  rw [append_sum 5 76 (by decide), count76]
  have hp := up5_76
  linarith [show (835054707 : ℝ) / 1000000000 + 1 / 757 ≤ (836375711 : ℝ) / 1000000000 by norm_num]

private theorem up5_78 : (∑ k ∈ Finset.Ico 5 78, (1 : ℝ) / a k) ≤ (837659409 : ℝ) / 1000000000 := by
  rw [append_sum 5 77 (by decide), count77]
  have hp := up5_77
  linarith [show (836375711 : ℝ) / 1000000000 + 1 / 779 ≤ (837659409 : ℝ) / 1000000000 by norm_num]

private theorem up5_79 : (∑ k ∈ Finset.Ico 5 79, (1 : ℝ) / a k) ≤ (838920444 : ℝ) / 1000000000 := by
  rw [append_sum 5 78 (by decide), count78]
  have hp := up5_78
  linarith [show (837659409 : ℝ) / 1000000000 + 1 / 793 ≤ (838920444 : ℝ) / 1000000000 by norm_num]

private theorem up5_80 : (∑ k ∈ Finset.Ico 5 80, (1 : ℝ) / a k) ≤ (840153490 : ℝ) / 1000000000 := by
  rw [append_sum 5 79 (by decide), count79]
  have hp := up5_79
  linarith [show (838920444 : ℝ) / 1000000000 + 1 / 811 ≤ (840153490 : ℝ) / 1000000000 by norm_num]

private theorem up5_81 : (∑ k ∈ Finset.Ico 5 81, (1 : ℝ) / a k) ≤ (841352531 : ℝ) / 1000000000 := by
  rw [append_sum 5 80 (by decide), count80]
  have hp := up5_80
  linarith [show (840153490 : ℝ) / 1000000000 + 1 / 834 ≤ (841352531 : ℝ) / 1000000000 by norm_num]

private theorem up5_82 : (∑ k ∈ Finset.Ico 5 82, (1 : ℝ) / a k) ≤ (842533169 : ℝ) / 1000000000 := by
  rw [append_sum 5 81 (by decide), count81]
  have hp := up5_81
  linarith [show (841352531 : ℝ) / 1000000000 + 1 / 847 ≤ (842533169 : ℝ) / 1000000000 by norm_num]

private theorem up5_83 : (∑ k ∈ Finset.Ico 5 83, (1 : ℝ) / a k) ≤ (843686572 : ℝ) / 1000000000 := by
  rw [append_sum 5 82 (by decide), count82]
  have hp := up5_82
  linarith [show (842533169 : ℝ) / 1000000000 + 1 / 867 ≤ (843686572 : ℝ) / 1000000000 by norm_num]

private theorem up5_84 : (∑ k ∈ Finset.Ico 5 84, (1 : ℝ) / a k) ≤ (844815241 : ℝ) / 1000000000 := by
  rw [append_sum 5 83 (by decide), count83]
  have hp := up5_83
  linarith [show (843686572 : ℝ) / 1000000000 + 1 / 886 ≤ (844815241 : ℝ) / 1000000000 by norm_num]

private theorem up5_85 : (∑ k ∈ Finset.Ico 5 85, (1 : ℝ) / a k) ≤ (845918994 : ℝ) / 1000000000 := by
  rw [append_sum 5 84 (by decide), count84]
  have hp := up5_84
  linarith [show (844815241 : ℝ) / 1000000000 + 1 / 906 ≤ (845918994 : ℝ) / 1000000000 by norm_num]

private theorem up5_86 : (∑ k ∈ Finset.Ico 5 86, (1 : ℝ) / a k) ≤ (847002418 : ℝ) / 1000000000 := by
  rw [append_sum 5 85 (by decide), count85]
  have hp := up5_85
  linarith [show (845918994 : ℝ) / 1000000000 + 1 / 923 ≤ (847002418 : ℝ) / 1000000000 by norm_num]

private theorem up5_87 : (∑ k ∈ Finset.Ico 5 87, (1 : ℝ) / a k) ≤ (848067381 : ℝ) / 1000000000 := by
  rw [append_sum 5 86 (by decide), count86]
  have hp := up5_86
  linarith [show (847002418 : ℝ) / 1000000000 + 1 / 939 ≤ (848067381 : ℝ) / 1000000000 by norm_num]

private theorem up5_88 : (∑ k ∈ Finset.Ico 5 88, (1 : ℝ) / a k) ≤ (849109048 : ℝ) / 1000000000 := by
  rw [append_sum 5 87 (by decide), count87]
  have hp := up5_87
  linarith [show (848067381 : ℝ) / 1000000000 + 1 / 960 ≤ (849109048 : ℝ) / 1000000000 by norm_num]

private theorem up5_89 : (∑ k ∈ Finset.Ico 5 89, (1 : ℝ) / a k) ≤ (850127378 : ℝ) / 1000000000 := by
  rw [append_sum 5 88 (by decide), count88]
  have hp := up5_88
  linarith [show (849109048 : ℝ) / 1000000000 + 1 / 982 ≤ (850127378 : ℝ) / 1000000000 by norm_num]

private theorem up5_90 : (∑ k ∈ Finset.Ico 5 90, (1 : ℝ) / a k) ≤ (851127378 : ℝ) / 1000000000 := by
  rw [append_sum 5 89 (by decide), count89]
  have hp := up5_89
  linarith [show (850127378 : ℝ) / 1000000000 + 1 / 1000 ≤ (851127378 : ℝ) / 1000000000 by norm_num]

private theorem up5_91 : (∑ k ∈ Finset.Ico 5 91, (1 : ℝ) / a k) ≤ (852109697 : ℝ) / 1000000000 := by
  rw [append_sum 5 90 (by decide), count90]
  have hp := up5_90
  linarith [show (851127378 : ℝ) / 1000000000 + 1 / 1018 ≤ (852109697 : ℝ) / 1000000000 by norm_num]

private theorem up5_92 : (∑ k ∈ Finset.Ico 5 92, (1 : ℝ) / a k) ≤ (853073089 : ℝ) / 1000000000 := by
  rw [append_sum 5 91 (by decide), count91]
  have hp := up5_91
  linarith [show (852109697 : ℝ) / 1000000000 + 1 / 1038 ≤ (853073089 : ℝ) / 1000000000 by norm_num]

private theorem up5_93 : (∑ k ∈ Finset.Ico 5 93, (1 : ℝ) / a k) ≤ (854018269 : ℝ) / 1000000000 := by
  rw [append_sum 5 92 (by decide), count92]
  have hp := up5_92
  linarith [show (853073089 : ℝ) / 1000000000 + 1 / 1058 ≤ (854018269 : ℝ) / 1000000000 by norm_num]

private theorem up5_94 : (∑ k ∈ Finset.Ico 5 94, (1 : ℝ) / a k) ≤ (854946775 : ℝ) / 1000000000 := by
  rw [append_sum 5 93 (by decide), count93]
  have hp := up5_93
  linarith [show (854018269 : ℝ) / 1000000000 + 1 / 1077 ≤ (854946775 : ℝ) / 1000000000 by norm_num]

private theorem up5_95 : (∑ k ∈ Finset.Ico 5 95, (1 : ℝ) / a k) ≤ (855855866 : ℝ) / 1000000000 := by
  rw [append_sum 5 94 (by decide), count94]
  have hp := up5_94
  linarith [show (854946775 : ℝ) / 1000000000 + 1 / 1100 ≤ (855855866 : ℝ) / 1000000000 by norm_num]

private theorem up5_96 : (∑ k ∈ Finset.Ico 5 96, (1 : ℝ) / a k) ≤ (856747927 : ℝ) / 1000000000 := by
  rw [append_sum 5 95 (by decide), count95]
  have hp := up5_95
  linarith [show (855855866 : ℝ) / 1000000000 + 1 / 1121 ≤ (856747927 : ℝ) / 1000000000 by norm_num]

private theorem up5_97 : (∑ k ∈ Finset.Ico 5 97, (1 : ℝ) / a k) ≤ (857623584 : ℝ) / 1000000000 := by
  rw [append_sum 5 96 (by decide), count96]
  have hp := up5_96
  linarith [show (856747927 : ℝ) / 1000000000 + 1 / 1142 ≤ (857623584 : ℝ) / 1000000000 by norm_num]

private theorem up5_98 : (∑ k ∈ Finset.Ico 5 98, (1 : ℝ) / a k) ≤ (858483430 : ℝ) / 1000000000 := by
  rw [append_sum 5 97 (by decide), count97]
  have hp := up5_97
  linarith [show (857623584 : ℝ) / 1000000000 + 1 / 1163 ≤ (858483430 : ℝ) / 1000000000 by norm_num]

private theorem up5_99 : (∑ k ∈ Finset.Ico 5 99, (1 : ℝ) / a k) ≤ (859327312 : ℝ) / 1000000000 := by
  rw [append_sum 5 98 (by decide), count98]
  have hp := up5_98
  linarith [show (858483430 : ℝ) / 1000000000 + 1 / 1185 ≤ (859327312 : ℝ) / 1000000000 by norm_num]

private theorem up5_100 : (∑ k ∈ Finset.Ico 5 100, (1 : ℝ) / a k) ≤ (860155127 : ℝ) / 1000000000 := by
  rw [append_sum 5 99 (by decide), count99]
  have hp := up5_99
  linarith [show (859327312 : ℝ) / 1000000000 + 1 / 1208 ≤ (860155127 : ℝ) / 1000000000 by norm_num]

private theorem up5_101 : (∑ k ∈ Finset.Ico 5 101, (1 : ℝ) / a k) ≤ (860968797 : ℝ) / 1000000000 := by
  rw [append_sum 5 100 (by decide), count100]
  have hp := up5_100
  linarith [show (860155127 : ℝ) / 1000000000 + 1 / 1229 ≤ (860968797 : ℝ) / 1000000000 by norm_num]

private theorem up5_102 : (∑ k ∈ Finset.Ico 5 102, (1 : ℝ) / a k) ≤ (861767520 : ℝ) / 1000000000 := by
  rw [append_sum 5 101 (by decide), count101]
  have hp := up5_101
  linarith [show (860968797 : ℝ) / 1000000000 + 1 / 1252 ≤ (861767520 : ℝ) / 1000000000 by norm_num]

private theorem up5_103 : (∑ k ∈ Finset.Ico 5 103, (1 : ℝ) / a k) ≤ (862552450 : ℝ) / 1000000000 := by
  rw [append_sum 5 102 (by decide), count102]
  have hp := up5_102
  linarith [show (861767520 : ℝ) / 1000000000 + 1 / 1274 ≤ (862552450 : ℝ) / 1000000000 by norm_num]

private theorem up5_104 : (∑ k ∈ Finset.Ico 5 104, (1 : ℝ) / a k) ≤ (863325248 : ℝ) / 1000000000 := by
  rw [append_sum 5 103 (by decide), count103]
  have hp := up5_103
  linarith [show (862552450 : ℝ) / 1000000000 + 1 / 1294 ≤ (863325248 : ℝ) / 1000000000 by norm_num]

private theorem up5_105 : (∑ k ∈ Finset.Ico 5 105, (1 : ℝ) / a k) ≤ (864085705 : ℝ) / 1000000000 := by
  rw [append_sum 5 104 (by decide), count104]
  have hp := up5_104
  linarith [show (863325248 : ℝ) / 1000000000 + 1 / 1315 ≤ (864085705 : ℝ) / 1000000000 by norm_num]

private theorem up5_106 : (∑ k ∈ Finset.Ico 5 106, (1 : ℝ) / a k) ≤ (864834208 : ℝ) / 1000000000 := by
  rw [append_sum 5 105 (by decide), count105]
  have hp := up5_105
  linarith [show (864085705 : ℝ) / 1000000000 + 1 / 1336 ≤ (864834208 : ℝ) / 1000000000 by norm_num]

private theorem up5_107 : (∑ k ∈ Finset.Ico 5 107, (1 : ℝ) / a k) ≤ (865571128 : ℝ) / 1000000000 := by
  rw [append_sum 5 106 (by decide), count106]
  have hp := up5_106
  linarith [show (864834208 : ℝ) / 1000000000 + 1 / 1357 ≤ (865571128 : ℝ) / 1000000000 by norm_num]

private theorem up5_108 : (∑ k ∈ Finset.Ico 5 108, (1 : ℝ) / a k) ≤ (866295241 : ℝ) / 1000000000 := by
  rw [append_sum 5 107 (by decide), count107]
  have hp := up5_107
  linarith [show (865571128 : ℝ) / 1000000000 + 1 / 1381 ≤ (866295241 : ℝ) / 1000000000 by norm_num]

private theorem up5_109 : (∑ k ∈ Finset.Ico 5 109, (1 : ℝ) / a k) ≤ (867009527 : ℝ) / 1000000000 := by
  rw [append_sum 5 108 (by decide), count108]
  have hp := up5_108
  linarith [show (866295241 : ℝ) / 1000000000 + 1 / 1400 ≤ (867009527 : ℝ) / 1000000000 by norm_num]

private theorem up5_110 : (∑ k ∈ Finset.Ico 5 110, (1 : ℝ) / a k) ≤ (867712268 : ℝ) / 1000000000 := by
  rw [append_sum 5 109 (by decide), count109]
  have hp := up5_109
  linarith [show (867009527 : ℝ) / 1000000000 + 1 / 1423 ≤ (867712268 : ℝ) / 1000000000 by norm_num]

private theorem up5_111 : (∑ k ∈ Finset.Ico 5 111, (1 : ℝ) / a k) ≤ (868403354 : ℝ) / 1000000000 := by
  rw [append_sum 5 110 (by decide), count110]
  have hp := up5_110
  linarith [show (867712268 : ℝ) / 1000000000 + 1 / 1447 ≤ (868403354 : ℝ) / 1000000000 by norm_num]

private theorem up5_112 : (∑ k ∈ Finset.Ico 5 112, (1 : ℝ) / a k) ≤ (869083164 : ℝ) / 1000000000 := by
  rw [append_sum 5 111 (by decide), count111]
  have hp := up5_111
  linarith [show (868403354 : ℝ) / 1000000000 + 1 / 1471 ≤ (869083164 : ℝ) / 1000000000 by norm_num]

private theorem up5_113 : (∑ k ∈ Finset.Ico 5 113, (1 : ℝ) / a k) ≤ (869750721 : ℝ) / 1000000000 := by
  rw [append_sum 5 112 (by decide), count112]
  have hp := up5_112
  linarith [show (869083164 : ℝ) / 1000000000 + 1 / 1498 ≤ (869750721 : ℝ) / 1000000000 by norm_num]

private theorem up5_114 : (∑ k ∈ Finset.Ico 5 114, (1 : ℝ) / a k) ≤ (870407320 : ℝ) / 1000000000 := by
  rw [append_sum 5 113 (by decide), count113]
  have hp := up5_113
  linarith [show (869750721 : ℝ) / 1000000000 + 1 / 1523 ≤ (870407320 : ℝ) / 1000000000 by norm_num]

private theorem up5_115 : (∑ k ∈ Finset.Ico 5 115, (1 : ℝ) / a k) ≤ (871053733 : ℝ) / 1000000000 := by
  rw [append_sum 5 114 (by decide), count114]
  have hp := up5_114
  linarith [show (870407320 : ℝ) / 1000000000 + 1 / 1547 ≤ (871053733 : ℝ) / 1000000000 by norm_num]

private theorem up5_116 : (∑ k ∈ Finset.Ico 5 116, (1 : ℝ) / a k) ≤ (871689866 : ℝ) / 1000000000 := by
  rw [append_sum 5 115 (by decide), count115]
  have hp := up5_115
  linarith [show (871053733 : ℝ) / 1000000000 + 1 / 1572 ≤ (871689866 : ℝ) / 1000000000 by norm_num]

private theorem up5_117 : (∑ k ∈ Finset.Ico 5 117, (1 : ℝ) / a k) ≤ (872317219 : ℝ) / 1000000000 := by
  rw [append_sum 5 116 (by decide), count116]
  have hp := up5_116
  linarith [show (871689866 : ℝ) / 1000000000 + 1 / 1594 ≤ (872317219 : ℝ) / 1000000000 by norm_num]

private theorem up5_118 : (∑ k ∈ Finset.Ico 5 118, (1 : ℝ) / a k) ≤ (872935649 : ℝ) / 1000000000 := by
  rw [append_sum 5 117 (by decide), count117]
  have hp := up5_117
  linarith [show (872317219 : ℝ) / 1000000000 + 1 / 1617 ≤ (872935649 : ℝ) / 1000000000 by norm_num]

private theorem up5_119 : (∑ k ∈ Finset.Ico 5 119, (1 : ℝ) / a k) ≤ (873543183 : ℝ) / 1000000000 := by
  rw [append_sum 5 118 (by decide), count118]
  have hp := up5_118
  linarith [show (872935649 : ℝ) / 1000000000 + 1 / 1646 ≤ (873543183 : ℝ) / 1000000000 by norm_num]

private theorem up5_120 : (∑ k ∈ Finset.Ico 5 120, (1 : ℝ) / a k) ≤ (874143064 : ℝ) / 1000000000 := by
  rw [append_sum 5 119 (by decide), count119]
  have hp := up5_119
  linarith [show (873543183 : ℝ) / 1000000000 + 1 / 1667 ≤ (874143064 : ℝ) / 1000000000 by norm_num]

private theorem up5_121 : (∑ k ∈ Finset.Ico 5 121, (1 : ℝ) / a k) ≤ (874736184 : ℝ) / 1000000000 := by
  rw [append_sum 5 120 (by decide), count120]
  have hp := up5_120
  linarith [show (874143064 : ℝ) / 1000000000 + 1 / 1686 ≤ (874736184 : ℝ) / 1000000000 by norm_num]

private theorem up5_122 : (∑ k ∈ Finset.Ico 5 122, (1 : ℝ) / a k) ≤ (875319275 : ℝ) / 1000000000 := by
  rw [append_sum 5 121 (by decide), count121]
  have hp := up5_121
  linarith [show (874736184 : ℝ) / 1000000000 + 1 / 1715 ≤ (875319275 : ℝ) / 1000000000 by norm_num]

private theorem up5_123 : (∑ k ∈ Finset.Ico 5 123, (1 : ℝ) / a k) ≤ (875892999 : ℝ) / 1000000000 := by
  rw [append_sum 5 122 (by decide), count122]
  have hp := up5_122
  linarith [show (875319275 : ℝ) / 1000000000 + 1 / 1743 ≤ (875892999 : ℝ) / 1000000000 by norm_num]

private theorem up5_124 : (∑ k ∈ Finset.Ico 5 124, (1 : ℝ) / a k) ≤ (876459251 : ℝ) / 1000000000 := by
  rw [append_sum 5 123 (by decide), count123]
  have hp := up5_123
  linarith [show (875892999 : ℝ) / 1000000000 + 1 / 1766 ≤ (876459251 : ℝ) / 1000000000 by norm_num]

private theorem up5_125 : (∑ k ∈ Finset.Ico 5 125, (1 : ℝ) / a k) ≤ (877016044 : ℝ) / 1000000000 := by
  rw [append_sum 5 124 (by decide), count124]
  have hp := up5_124
  linarith [show (876459251 : ℝ) / 1000000000 + 1 / 1796 ≤ (877016044 : ℝ) / 1000000000 by norm_num]

private theorem up5_126 : (∑ k ∈ Finset.Ico 5 126, (1 : ℝ) / a k) ≤ (877565193 : ℝ) / 1000000000 := by
  rw [append_sum 5 125 (by decide), count125]
  have hp := up5_125
  linarith [show (877016044 : ℝ) / 1000000000 + 1 / 1821 ≤ (877565193 : ℝ) / 1000000000 by norm_num]

private theorem up5_127 : (∑ k ∈ Finset.Ico 5 127, (1 : ℝ) / a k) ≤ (878106319 : ℝ) / 1000000000 := by
  rw [append_sum 5 126 (by decide), count126]
  have hp := up5_126
  linarith [show (877565193 : ℝ) / 1000000000 + 1 / 1848 ≤ (878106319 : ℝ) / 1000000000 by norm_num]

private theorem up5_128 : (∑ k ∈ Finset.Ico 5 128, (1 : ℝ) / a k) ≤ (878639085 : ℝ) / 1000000000 := by
  rw [append_sum 5 127 (by decide), count127]
  have hp := up5_127
  linarith [show (878106319 : ℝ) / 1000000000 + 1 / 1877 ≤ (878639085 : ℝ) / 1000000000 by norm_num]

private theorem up5_129 : (∑ k ∈ Finset.Ico 5 129, (1 : ℝ) / a k) ≤ (879165401 : ℝ) / 1000000000 := by
  rw [append_sum 5 128 (by decide), count128]
  have hp := up5_128
  linarith [show (878639085 : ℝ) / 1000000000 + 1 / 1900 ≤ (879165401 : ℝ) / 1000000000 by norm_num]

private theorem up5_130 : (∑ k ∈ Finset.Ico 5 130, (1 : ℝ) / a k) ≤ (879685152 : ℝ) / 1000000000 := by
  rw [append_sum 5 129 (by decide), count129]
  have hp := up5_129
  linarith [show (879165401 : ℝ) / 1000000000 + 1 / 1924 ≤ (879685152 : ℝ) / 1000000000 by norm_num]

private theorem up5_131 : (∑ k ∈ Finset.Ico 5 131, (1 : ℝ) / a k) ≤ (880198500 : ℝ) / 1000000000 := by
  rw [append_sum 5 130 (by decide), count130]
  have hp := up5_130
  linarith [show (879685152 : ℝ) / 1000000000 + 1 / 1948 ≤ (880198500 : ℝ) / 1000000000 by norm_num]

private theorem up5_132 : (∑ k ∈ Finset.Ico 5 132, (1 : ℝ) / a k) ≤ (880704573 : ℝ) / 1000000000 := by
  rw [append_sum 5 131 (by decide), count131]
  have hp := up5_131
  linarith [show (880198500 : ℝ) / 1000000000 + 1 / 1976 ≤ (880704573 : ℝ) / 1000000000 by norm_num]

private theorem up5_133 : (∑ k ∈ Finset.Ico 5 133, (1 : ℝ) / a k) ≤ (881203575 : ℝ) / 1000000000 := by
  rw [append_sum 5 132 (by decide), count132]
  have hp := up5_132
  linarith [show (880704573 : ℝ) / 1000000000 + 1 / 2004 ≤ (881203575 : ℝ) / 1000000000 by norm_num]

private theorem up5_134 : (∑ k ∈ Finset.Ico 5 134, (1 : ℝ) / a k) ≤ (881695701 : ℝ) / 1000000000 := by
  rw [append_sum 5 133 (by decide), count133]
  have hp := up5_133
  linarith [show (881203575 : ℝ) / 1000000000 + 1 / 2032 ≤ (881695701 : ℝ) / 1000000000 by norm_num]

private theorem up5_135 : (∑ k ∈ Finset.Ico 5 135, (1 : ℝ) / a k) ≤ (882181846 : ℝ) / 1000000000 := by
  rw [append_sum 5 134 (by decide), count134]
  have hp := up5_134
  linarith [show (881695701 : ℝ) / 1000000000 + 1 / 2057 ≤ (882181846 : ℝ) / 1000000000 by norm_num]

private theorem up5_136 : (∑ k ∈ Finset.Ico 5 136, (1 : ℝ) / a k) ≤ (882660774 : ℝ) / 1000000000 := by
  rw [append_sum 5 135 (by decide), count135]
  have hp := up5_135
  linarith [show (882181846 : ℝ) / 1000000000 + 1 / 2088 ≤ (882660774 : ℝ) / 1000000000 by norm_num]

private theorem up5_137 : (∑ k ∈ Finset.Ico 5 137, (1 : ℝ) / a k) ≤ (883132918 : ℝ) / 1000000000 := by
  rw [append_sum 5 136 (by decide), count136]
  have hp := up5_136
  linarith [show (882660774 : ℝ) / 1000000000 + 1 / 2118 ≤ (883132918 : ℝ) / 1000000000 by norm_num]

private theorem up5_138 : (∑ k ∈ Finset.Ico 5 138, (1 : ℝ) / a k) ≤ (883599990 : ℝ) / 1000000000 := by
  rw [append_sum 5 137 (by decide), count137]
  have hp := up5_137
  linarith [show (883132918 : ℝ) / 1000000000 + 1 / 2141 ≤ (883599990 : ℝ) / 1000000000 by norm_num]

private theorem up5_139 : (∑ k ∈ Finset.Ico 5 139, (1 : ℝ) / a k) ≤ (884062311 : ℝ) / 1000000000 := by
  rw [append_sum 5 138 (by decide), count138]
  have hp := up5_138
  linarith [show (883599990 : ℝ) / 1000000000 + 1 / 2163 ≤ (884062311 : ℝ) / 1000000000 by norm_num]

private theorem up5_140 : (∑ k ∈ Finset.Ico 5 140, (1 : ℝ) / a k) ≤ (884518933 : ℝ) / 1000000000 := by
  rw [append_sum 5 139 (by decide), count139]
  have hp := up5_139
  linarith [show (884062311 : ℝ) / 1000000000 + 1 / 2190 ≤ (884518933 : ℝ) / 1000000000 by norm_num]

private theorem up5_141 : (∑ k ∈ Finset.Ico 5 141, (1 : ℝ) / a k) ≤ (884968776 : ℝ) / 1000000000 := by
  rw [append_sum 5 140 (by decide), count140]
  have hp := up5_140
  linarith [show (884518933 : ℝ) / 1000000000 + 1 / 2223 ≤ (884968776 : ℝ) / 1000000000 by norm_num]

private theorem up5_142 : (∑ k ∈ Finset.Ico 5 142, (1 : ℝ) / a k) ≤ (885413616 : ℝ) / 1000000000 := by
  rw [append_sum 5 141 (by decide), count141]
  have hp := up5_141
  linarith [show (884968776 : ℝ) / 1000000000 + 1 / 2248 ≤ (885413616 : ℝ) / 1000000000 by norm_num]

private theorem up5_143 : (∑ k ∈ Finset.Ico 5 143, (1 : ℝ) / a k) ≤ (885852021 : ℝ) / 1000000000 := by
  rw [append_sum 5 142 (by decide), count142]
  have hp := up5_142
  linarith [show (885413616 : ℝ) / 1000000000 + 1 / 2281 ≤ (885852021 : ℝ) / 1000000000 by norm_num]

private theorem up5_144 : (∑ k ∈ Finset.Ico 5 144, (1 : ℝ) / a k) ≤ (886284922 : ℝ) / 1000000000 := by
  rw [append_sum 5 143 (by decide), count143]
  have hp := up5_143
  linarith [show (885852021 : ℝ) / 1000000000 + 1 / 2310 ≤ (886284922 : ℝ) / 1000000000 by norm_num]

private theorem up5_145 : (∑ k ∈ Finset.Ico 5 145, (1 : ℝ) / a k) ≤ (886713372 : ℝ) / 1000000000 := by
  rw [append_sum 5 144 (by decide), count144]
  have hp := up5_144
  linarith [show (886284922 : ℝ) / 1000000000 + 1 / 2334 ≤ (886713372 : ℝ) / 1000000000 by norm_num]

private theorem up5_146 : (∑ k ∈ Finset.Ico 5 146, (1 : ℝ) / a k) ≤ (887136027 : ℝ) / 1000000000 := by
  rw [append_sum 5 145 (by decide), count145]
  have hp := up5_145
  linarith [show (886713372 : ℝ) / 1000000000 + 1 / 2366 ≤ (887136027 : ℝ) / 1000000000 by norm_num]

private theorem up5_147 : (∑ k ∈ Finset.Ico 5 147, (1 : ℝ) / a k) ≤ (887554088 : ℝ) / 1000000000 := by
  rw [append_sum 5 146 (by decide), count146]
  have hp := up5_146
  linarith [show (887136027 : ℝ) / 1000000000 + 1 / 2392 ≤ (887554088 : ℝ) / 1000000000 by norm_num]

private theorem up5_148 : (∑ k ∈ Finset.Ico 5 148, (1 : ℝ) / a k) ≤ (887966290 : ℝ) / 1000000000 := by
  rw [append_sum 5 147 (by decide), count147]
  have hp := up5_147
  linarith [show (887554088 : ℝ) / 1000000000 + 1 / 2426 ≤ (887966290 : ℝ) / 1000000000 by norm_num]

private theorem up5_149 : (∑ k ∈ Finset.Ico 5 149, (1 : ℝ) / a k) ≤ (888373457 : ℝ) / 1000000000 := by
  rw [append_sum 5 148 (by decide), count148]
  have hp := up5_148
  linarith [show (887966290 : ℝ) / 1000000000 + 1 / 2456 ≤ (888373457 : ℝ) / 1000000000 by norm_num]

private theorem up5_150 : (∑ k ∈ Finset.Ico 5 150, (1 : ℝ) / a k) ≤ (888775225 : ℝ) / 1000000000 := by
  rw [append_sum 5 149 (by decide), count149]
  have hp := up5_149
  linarith [show (888373457 : ℝ) / 1000000000 + 1 / 2489 ≤ (888775225 : ℝ) / 1000000000 by norm_num]

private theorem up5_151 : (∑ k ∈ Finset.Ico 5 151, (1 : ℝ) / a k) ≤ (889172840 : ℝ) / 1000000000 := by
  rw [append_sum 5 150 (by decide), count150]
  have hp := up5_150
  linarith [show (888775225 : ℝ) / 1000000000 + 1 / 2515 ≤ (889172840 : ℝ) / 1000000000 by norm_num]

private theorem up5_152 : (∑ k ∈ Finset.Ico 5 152, (1 : ℝ) / a k) ≤ (889565459 : ℝ) / 1000000000 := by
  rw [append_sum 5 151 (by decide), count151]
  have hp := up5_151
  linarith [show (889172840 : ℝ) / 1000000000 + 1 / 2547 ≤ (889565459 : ℝ) / 1000000000 by norm_num]

private theorem up5_153 : (∑ k ∈ Finset.Ico 5 153, (1 : ℝ) / a k) ≤ (889953056 : ℝ) / 1000000000 := by
  rw [append_sum 5 152 (by decide), count152]
  have hp := up5_152
  linarith [show (889565459 : ℝ) / 1000000000 + 1 / 2580 ≤ (889953056 : ℝ) / 1000000000 by norm_num]

private theorem up5_154 : (∑ k ∈ Finset.Ico 5 154, (1 : ℝ) / a k) ≤ (890336639 : ℝ) / 1000000000 := by
  rw [append_sum 5 153 (by decide), count153]
  have hp := up5_153
  linarith [show (889953056 : ℝ) / 1000000000 + 1 / 2607 ≤ (890336639 : ℝ) / 1000000000 by norm_num]

private theorem up5_155 : (∑ k ∈ Finset.Ico 5 155, (1 : ℝ) / a k) ≤ (890715858 : ℝ) / 1000000000 := by
  rw [append_sum 5 154 (by decide), count154]
  have hp := up5_154
  linarith [show (890336639 : ℝ) / 1000000000 + 1 / 2637 ≤ (890715858 : ℝ) / 1000000000 by norm_num]

private theorem up5_156 : (∑ k ∈ Finset.Ico 5 156, (1 : ℝ) / a k) ≤ (891090110 : ℝ) / 1000000000 := by
  rw [append_sum 5 155 (by decide), count155]
  have hp := up5_155
  linarith [show (890715858 : ℝ) / 1000000000 + 1 / 2672 ≤ (891090110 : ℝ) / 1000000000 by norm_num]

private theorem up5_157 : (∑ k ∈ Finset.Ico 5 157, (1 : ℝ) / a k) ≤ (891460207 : ℝ) / 1000000000 := by
  rw [append_sum 5 156 (by decide), count156]
  have hp := up5_156
  linarith [show (891090110 : ℝ) / 1000000000 + 1 / 2702 ≤ (891460207 : ℝ) / 1000000000 by norm_num]

private theorem up5_158 : (∑ k ∈ Finset.Ico 5 158, (1 : ℝ) / a k) ≤ (891826642 : ℝ) / 1000000000 := by
  rw [append_sum 5 157 (by decide), count157]
  have hp := up5_157
  linarith [show (891460207 : ℝ) / 1000000000 + 1 / 2729 ≤ (891826642 : ℝ) / 1000000000 by norm_num]

private theorem up5_159 : (∑ k ∈ Finset.Ico 5 159, (1 : ℝ) / a k) ≤ (892189356 : ℝ) / 1000000000 := by
  rw [append_sum 5 158 (by decide), count158]
  have hp := up5_158
  linarith [show (891826642 : ℝ) / 1000000000 + 1 / 2757 ≤ (892189356 : ℝ) / 1000000000 by norm_num]

private theorem up5_160 : (∑ k ∈ Finset.Ico 5 160, (1 : ℝ) / a k) ≤ (892548037 : ℝ) / 1000000000 := by
  rw [append_sum 5 159 (by decide), count159]
  have hp := up5_159
  linarith [show (892189356 : ℝ) / 1000000000 + 1 / 2788 ≤ (892548037 : ℝ) / 1000000000 by norm_num]

private theorem up5_161 : (∑ k ∈ Finset.Ico 5 161, (1 : ℝ) / a k) ≤ (892902899 : ℝ) / 1000000000 := by
  rw [append_sum 5 160 (by decide), count160]
  have hp := up5_160
  linarith [show (892548037 : ℝ) / 1000000000 + 1 / 2818 ≤ (892902899 : ℝ) / 1000000000 by norm_num]

private theorem up5_162 : (∑ k ∈ Finset.Ico 5 162, (1 : ℝ) / a k) ≤ (893253654 : ℝ) / 1000000000 := by
  rw [append_sum 5 161 (by decide), count161]
  have hp := up5_161
  linarith [show (892902899 : ℝ) / 1000000000 + 1 / 2851 ≤ (893253654 : ℝ) / 1000000000 by norm_num]

private theorem up5_163 : (∑ k ∈ Finset.Ico 5 163, (1 : ℝ) / a k) ≤ (893600515 : ℝ) / 1000000000 := by
  rw [append_sum 5 162 (by decide), count162]
  have hp := up5_162
  linarith [show (893253654 : ℝ) / 1000000000 + 1 / 2883 ≤ (893600515 : ℝ) / 1000000000 by norm_num]

private theorem up5_164 : (∑ k ∈ Finset.Ico 5 164, (1 : ℝ) / a k) ≤ (893943569 : ℝ) / 1000000000 := by
  rw [append_sum 5 163 (by decide), count163]
  have hp := up5_163
  linarith [show (893600515 : ℝ) / 1000000000 + 1 / 2915 ≤ (893943569 : ℝ) / 1000000000 by norm_num]

private theorem up5_165 : (∑ k ∈ Finset.Ico 5 165, (1 : ℝ) / a k) ≤ (894282438 : ℝ) / 1000000000 := by
  rw [append_sum 5 164 (by decide), count164]
  have hp := up5_164
  linarith [show (893943569 : ℝ) / 1000000000 + 1 / 2951 ≤ (894282438 : ℝ) / 1000000000 by norm_num]

private theorem up5_166 : (∑ k ∈ Finset.Ico 5 166, (1 : ℝ) / a k) ≤ (894618009 : ℝ) / 1000000000 := by
  rw [append_sum 5 165 (by decide), count165]
  have hp := up5_165
  linarith [show (894282438 : ℝ) / 1000000000 + 1 / 2980 ≤ (894618009 : ℝ) / 1000000000 by norm_num]

private theorem up5_167 : (∑ k ∈ Finset.Ico 5 167, (1 : ℝ) / a k) ≤ (894950235 : ℝ) / 1000000000 := by
  rw [append_sum 5 166 (by decide), count166]
  have hp := up5_166
  linarith [show (894618009 : ℝ) / 1000000000 + 1 / 3010 ≤ (894950235 : ℝ) / 1000000000 by norm_num]

private theorem up5_168 : (∑ k ∈ Finset.Ico 5 168, (1 : ℝ) / a k) ≤ (895278859 : ℝ) / 1000000000 := by
  rw [append_sum 5 167 (by decide), count167]
  have hp := up5_167
  linarith [show (894950235 : ℝ) / 1000000000 + 1 / 3043 ≤ (895278859 : ℝ) / 1000000000 by norm_num]

private theorem up5_169 : (∑ k ∈ Finset.Ico 5 169, (1 : ℝ) / a k) ≤ (895603957 : ℝ) / 1000000000 := by
  rw [append_sum 5 168 (by decide), count168]
  have hp := up5_168
  linarith [show (895278859 : ℝ) / 1000000000 + 1 / 3076 ≤ (895603957 : ℝ) / 1000000000 by norm_num]

private theorem up5_170 : (∑ k ∈ Finset.Ico 5 170, (1 : ℝ) / a k) ≤ (895925811 : ℝ) / 1000000000 := by
  rw [append_sum 5 169 (by decide), count169]
  have hp := up5_169
  linarith [show (895603957 : ℝ) / 1000000000 + 1 / 3107 ≤ (895925811 : ℝ) / 1000000000 by norm_num]

private theorem up5_171 : (∑ k ∈ Finset.Ico 5 171, (1 : ℝ) / a k) ≤ (896243777 : ℝ) / 1000000000 := by
  rw [append_sum 5 170 (by decide), count170]
  have hp := up5_170
  linarith [show (895925811 : ℝ) / 1000000000 + 1 / 3145 ≤ (896243777 : ℝ) / 1000000000 by norm_num]

private theorem up5_172 : (∑ k ∈ Finset.Ico 5 172, (1 : ℝ) / a k) ≤ (896558441 : ℝ) / 1000000000 := by
  rw [append_sum 5 171 (by decide), count171]
  have hp := up5_171
  linarith [show (896243777 : ℝ) / 1000000000 + 1 / 3178 ≤ (896558441 : ℝ) / 1000000000 by norm_num]

private theorem up5_173 : (∑ k ∈ Finset.Ico 5 173, (1 : ℝ) / a k) ≤ (896869871 : ℝ) / 1000000000 := by
  rw [append_sum 5 172 (by decide), count172]
  have hp := up5_172
  linarith [show (896558441 : ℝ) / 1000000000 + 1 / 3211 ≤ (896869871 : ℝ) / 1000000000 by norm_num]

private theorem up5_174 : (∑ k ∈ Finset.Ico 5 174, (1 : ℝ) / a k) ≤ (897178418 : ℝ) / 1000000000 := by
  rw [append_sum 5 173 (by decide), count173]
  have hp := up5_173
  linarith [show (896869871 : ℝ) / 1000000000 + 1 / 3241 ≤ (897178418 : ℝ) / 1000000000 by norm_num]

private theorem up5_175 : (∑ k ∈ Finset.Ico 5 175, (1 : ℝ) / a k) ≤ (897483855 : ℝ) / 1000000000 := by
  rw [append_sum 5 174 (by decide), count174]
  have hp := up5_174
  linarith [show (897178418 : ℝ) / 1000000000 + 1 / 3274 ≤ (897483855 : ℝ) / 1000000000 by norm_num]

private theorem up5_176 : (∑ k ∈ Finset.Ico 5 176, (1 : ℝ) / a k) ≤ (897786702 : ℝ) / 1000000000 := by
  rw [append_sum 5 175 (by decide), count175]
  have hp := up5_175
  linarith [show (897483855 : ℝ) / 1000000000 + 1 / 3302 ≤ (897786702 : ℝ) / 1000000000 by norm_num]

private theorem up5_177 : (∑ k ∈ Finset.Ico 5 177, (1 : ℝ) / a k) ≤ (898086283 : ℝ) / 1000000000 := by
  rw [append_sum 5 176 (by decide), count176]
  have hp := up5_176
  linarith [show (897786702 : ℝ) / 1000000000 + 1 / 3338 ≤ (898086283 : ℝ) / 1000000000 by norm_num]

private theorem up5_178 : (∑ k ∈ Finset.Ico 5 178, (1 : ℝ) / a k) ≤ (898382404 : ℝ) / 1000000000 := by
  rw [append_sum 5 177 (by decide), count177]
  have hp := up5_177
  linarith [show (898086283 : ℝ) / 1000000000 + 1 / 3377 ≤ (898382404 : ℝ) / 1000000000 by norm_num]

private theorem up5_179 : (∑ k ∈ Finset.Ico 5 179, (1 : ℝ) / a k) ≤ (898675918 : ℝ) / 1000000000 := by
  rw [append_sum 5 178 (by decide), count178]
  have hp := up5_178
  linarith [show (898382404 : ℝ) / 1000000000 + 1 / 3407 ≤ (898675918 : ℝ) / 1000000000 by norm_num]

private theorem up5_180 : (∑ k ∈ Finset.Ico 5 180, (1 : ℝ) / a k) ≤ (898966955 : ℝ) / 1000000000 := by
  rw [append_sum 5 179 (by decide), count179]
  have hp := up5_179
  linarith [show (898675918 : ℝ) / 1000000000 + 1 / 3436 ≤ (898966955 : ℝ) / 1000000000 by norm_num]

private theorem up5_181 : (∑ k ∈ Finset.Ico 5 181, (1 : ℝ) / a k) ≤ (899254642 : ℝ) / 1000000000 := by
  rw [append_sum 5 180 (by decide), count180]
  have hp := up5_180
  linarith [show (898966955 : ℝ) / 1000000000 + 1 / 3476 ≤ (899254642 : ℝ) / 1000000000 by norm_num]

private theorem up5_182 : (∑ k ∈ Finset.Ico 5 182, (1 : ℝ) / a k) ≤ (899539381 : ℝ) / 1000000000 := by
  rw [append_sum 5 181 (by decide), count181]
  have hp := up5_181
  linarith [show (899254642 : ℝ) / 1000000000 + 1 / 3512 ≤ (899539381 : ℝ) / 1000000000 by norm_num]

private theorem up5_183 : (∑ k ∈ Finset.Ico 5 183, (1 : ℝ) / a k) ≤ (899820992 : ℝ) / 1000000000 := by
  rw [append_sum 5 182 (by decide), count182]
  have hp := up5_182
  linarith [show (899539381 : ℝ) / 1000000000 + 1 / 3551 ≤ (899820992 : ℝ) / 1000000000 by norm_num]

private theorem up5_184 : (∑ k ∈ Finset.Ico 5 184, (1 : ℝ) / a k) ≤ (900099933 : ℝ) / 1000000000 := by
  rw [append_sum 5 183 (by decide), count183]
  have hp := up5_183
  linarith [show (899820992 : ℝ) / 1000000000 + 1 / 3585 ≤ (900099933 : ℝ) / 1000000000 by norm_num]

private theorem up5_185 : (∑ k ∈ Finset.Ico 5 185, (1 : ℝ) / a k) ≤ (900375796 : ℝ) / 1000000000 := by
  rw [append_sum 5 184 (by decide), count184]
  have hp := up5_184
  linarith [show (900099933 : ℝ) / 1000000000 + 1 / 3625 ≤ (900375796 : ℝ) / 1000000000 by norm_num]

private theorem up5_186 : (∑ k ∈ Finset.Ico 5 186, (1 : ℝ) / a k) ≤ (900649319 : ℝ) / 1000000000 := by
  rw [append_sum 5 185 (by decide), count185]
  have hp := up5_185
  linarith [show (900375796 : ℝ) / 1000000000 + 1 / 3656 ≤ (900649319 : ℝ) / 1000000000 by norm_num]

private theorem up5_187 : (∑ k ∈ Finset.Ico 5 187, (1 : ℝ) / a k) ≤ (900919955 : ℝ) / 1000000000 := by
  rw [append_sum 5 186 (by decide), count186]
  have hp := up5_186
  linarith [show (900649319 : ℝ) / 1000000000 + 1 / 3695 ≤ (900919955 : ℝ) / 1000000000 by norm_num]

private theorem up5_188 : (∑ k ∈ Finset.Ico 5 188, (1 : ℝ) / a k) ≤ (901187980 : ℝ) / 1000000000 := by
  rw [append_sum 5 187 (by decide), count187]
  have hp := up5_187
  linarith [show (900919955 : ℝ) / 1000000000 + 1 / 3731 ≤ (901187980 : ℝ) / 1000000000 by norm_num]

private theorem up5_189 : (∑ k ∈ Finset.Ico 5 189, (1 : ℝ) / a k) ≤ (901453585 : ℝ) / 1000000000 := by
  rw [append_sum 5 188 (by decide), count188]
  have hp := up5_188
  linarith [show (901187980 : ℝ) / 1000000000 + 1 / 3765 ≤ (901453585 : ℝ) / 1000000000 by norm_num]

private theorem up5_190 : (∑ k ∈ Finset.Ico 5 190, (1 : ℝ) / a k) ≤ (901717090 : ℝ) / 1000000000 := by
  rw [append_sum 5 189 (by decide), count189]
  have hp := up5_189
  linarith [show (901453585 : ℝ) / 1000000000 + 1 / 3795 ≤ (901717090 : ℝ) / 1000000000 by norm_num]

private theorem up5_191 : (∑ k ∈ Finset.Ico 5 191, (1 : ℝ) / a k) ≤ (901977915 : ℝ) / 1000000000 := by
  rw [append_sum 5 190 (by decide), count190]
  have hp := up5_190
  linarith [show (901717090 : ℝ) / 1000000000 + 1 / 3834 ≤ (901977915 : ℝ) / 1000000000 by norm_num]

private theorem up5_192 : (∑ k ∈ Finset.Ico 5 192, (1 : ℝ) / a k) ≤ (902236447 : ℝ) / 1000000000 := by
  rw [append_sum 5 191 (by decide), count191]
  have hp := up5_191
  linarith [show (901977915 : ℝ) / 1000000000 + 1 / 3868 ≤ (902236447 : ℝ) / 1000000000 by norm_num]

private theorem up5_193 : (∑ k ∈ Finset.Ico 5 193, (1 : ℝ) / a k) ≤ (902492333 : ℝ) / 1000000000 := by
  rw [append_sum 5 192 (by decide), count192]
  have hp := up5_192
  linarith [show (902236447 : ℝ) / 1000000000 + 1 / 3908 ≤ (902492333 : ℝ) / 1000000000 by norm_num]

private theorem up5_194 : (∑ k ∈ Finset.Ico 5 194, (1 : ℝ) / a k) ≤ (902745819 : ℝ) / 1000000000 := by
  rw [append_sum 5 193 (by decide), count193]
  have hp := up5_193
  linarith [show (902492333 : ℝ) / 1000000000 + 1 / 3945 ≤ (902745819 : ℝ) / 1000000000 by norm_num]

private theorem up5_195 : (∑ k ∈ Finset.Ico 5 195, (1 : ℝ) / a k) ≤ (902996698 : ℝ) / 1000000000 := by
  rw [append_sum 5 194 (by decide), count194]
  have hp := up5_194
  linarith [show (902745819 : ℝ) / 1000000000 + 1 / 3986 ≤ (902996698 : ℝ) / 1000000000 by norm_num]

private theorem up5_196 : (∑ k ∈ Finset.Ico 5 196, (1 : ℝ) / a k) ≤ (903245579 : ℝ) / 1000000000 := by
  rw [append_sum 5 195 (by decide), count195]
  have hp := up5_195
  linarith [show (902996698 : ℝ) / 1000000000 + 1 / 4018 ≤ (903245579 : ℝ) / 1000000000 by norm_num]

private theorem up5_197 : (∑ k ∈ Finset.Ico 5 197, (1 : ℝ) / a k) ≤ (903492371 : ℝ) / 1000000000 := by
  rw [append_sum 5 196 (by decide), count196]
  have hp := up5_196
  linarith [show (903245579 : ℝ) / 1000000000 + 1 / 4052 ≤ (903492371 : ℝ) / 1000000000 by norm_num]

private theorem up5_198 : (∑ k ∈ Finset.Ico 5 198, (1 : ℝ) / a k) ≤ (903736930 : ℝ) / 1000000000 := by
  rw [append_sum 5 197 (by decide), count197]
  have hp := up5_197
  linarith [show (903492371 : ℝ) / 1000000000 + 1 / 4089 ≤ (903736930 : ℝ) / 1000000000 by norm_num]

private theorem up5_199 : (∑ k ∈ Finset.Ico 5 199, (1 : ℝ) / a k) ≤ (903979237 : ℝ) / 1000000000 := by
  rw [append_sum 5 198 (by decide), count198]
  have hp := up5_198
  linarith [show (903736930 : ℝ) / 1000000000 + 1 / 4127 ≤ (903979237 : ℝ) / 1000000000 by norm_num]

private theorem up5_200 : (∑ k ∈ Finset.Ico 5 200, (1 : ℝ) / a k) ≤ (904219391 : ℝ) / 1000000000 := by
  rw [append_sum 5 199 (by decide), count199]
  have hp := up5_199
  linarith [show (903979237 : ℝ) / 1000000000 + 1 / 4164 ≤ (904219391 : ℝ) / 1000000000 by norm_num]

private theorem up5_201 : (∑ k ∈ Finset.Ico 5 201, (1 : ℝ) / a k) ≤ (904457317 : ℝ) / 1000000000 := by
  rw [append_sum 5 200 (by decide), count200]
  have hp := up5_200
  linarith [show (904219391 : ℝ) / 1000000000 + 1 / 4203 ≤ (904457317 : ℝ) / 1000000000 by norm_num]

private theorem up5_202 : (∑ k ∈ Finset.Ico 5 202, (1 : ℝ) / a k) ≤ (904693389 : ℝ) / 1000000000 := by
  rw [append_sum 5 201 (by decide), count201]
  have hp := up5_201
  linarith [show (904457317 : ℝ) / 1000000000 + 1 / 4236 ≤ (904693389 : ℝ) / 1000000000 by norm_num]

private theorem up5_203 : (∑ k ∈ Finset.Ico 5 203, (1 : ℝ) / a k) ≤ (904927527 : ℝ) / 1000000000 := by
  rw [append_sum 5 202 (by decide), count202]
  have hp := up5_202
  linarith [show (904693389 : ℝ) / 1000000000 + 1 / 4271 ≤ (904927527 : ℝ) / 1000000000 by norm_num]

private theorem up5_204 : (∑ k ∈ Finset.Ico 5 204, (1 : ℝ) / a k) ≤ (905159385 : ℝ) / 1000000000 := by
  rw [append_sum 5 203 (by decide), count203]
  have hp := up5_203
  linarith [show (904927527 : ℝ) / 1000000000 + 1 / 4313 ≤ (905159385 : ℝ) / 1000000000 by norm_num]

private theorem up5_205 : (∑ k ∈ Finset.Ico 5 205, (1 : ℝ) / a k) ≤ (905389165 : ℝ) / 1000000000 := by
  rw [append_sum 5 204 (by decide), count204]
  have hp := up5_204
  linarith [show (905159385 : ℝ) / 1000000000 + 1 / 4352 ≤ (905389165 : ℝ) / 1000000000 by norm_num]

private theorem up5_206 : (∑ k ∈ Finset.Ico 5 206, (1 : ℝ) / a k) ≤ (905616645 : ℝ) / 1000000000 := by
  rw [append_sum 5 205 (by decide), count205]
  have hp := up5_205
  linarith [show (905389165 : ℝ) / 1000000000 + 1 / 4396 ≤ (905616645 : ℝ) / 1000000000 by norm_num]

private theorem up5_207 : (∑ k ∈ Finset.Ico 5 207, (1 : ℝ) / a k) ≤ (905842074 : ℝ) / 1000000000 := by
  rw [append_sum 5 206 (by decide), count206]
  have hp := up5_206
  linarith [show (905616645 : ℝ) / 1000000000 + 1 / 4436 ≤ (905842074 : ℝ) / 1000000000 by norm_num]

private theorem up5_208 : (∑ k ∈ Finset.Ico 5 208, (1 : ℝ) / a k) ≤ (906065289 : ℝ) / 1000000000 := by
  rw [append_sum 5 207 (by decide), count207]
  have hp := up5_207
  linarith [show (905842074 : ℝ) / 1000000000 + 1 / 4480 ≤ (906065289 : ℝ) / 1000000000 by norm_num]

private theorem up5_209 : (∑ k ∈ Finset.Ico 5 209, (1 : ℝ) / a k) ≤ (906286773 : ℝ) / 1000000000 := by
  rw [append_sum 5 208 (by decide), count208]
  have hp := up5_208
  linarith [show (906065289 : ℝ) / 1000000000 + 1 / 4515 ≤ (906286773 : ℝ) / 1000000000 by norm_num]

private theorem up5_210 : (∑ k ∈ Finset.Ico 5 210, (1 : ℝ) / a k) ≤ (906506505 : ℝ) / 1000000000 := by
  rw [append_sum 5 209 (by decide), count209]
  have hp := up5_209
  linarith [show (906286773 : ℝ) / 1000000000 + 1 / 4551 ≤ (906506505 : ℝ) / 1000000000 by norm_num]

private theorem up5_211 : (∑ k ∈ Finset.Ico 5 211, (1 : ℝ) / a k) ≤ (906724418 : ℝ) / 1000000000 := by
  rw [append_sum 5 210 (by decide), count210]
  have hp := up5_210
  linarith [show (906506505 : ℝ) / 1000000000 + 1 / 4589 ≤ (906724418 : ℝ) / 1000000000 by norm_num]

private theorem up5_212 : (∑ k ∈ Finset.Ico 5 212, (1 : ℝ) / a k) ≤ (906940541 : ℝ) / 1000000000 := by
  rw [append_sum 5 211 (by decide), count211]
  have hp := up5_211
  linarith [show (906724418 : ℝ) / 1000000000 + 1 / 4627 ≤ (906940541 : ℝ) / 1000000000 by norm_num]

private theorem up5_213 : (∑ k ∈ Finset.Ico 5 213, (1 : ℝ) / a k) ≤ (907154720 : ℝ) / 1000000000 := by
  rw [append_sum 5 212 (by decide), count212]
  have hp := up5_212
  linarith [show (906940541 : ℝ) / 1000000000 + 1 / 4669 ≤ (907154720 : ℝ) / 1000000000 by norm_num]

private theorem up5_214 : (∑ k ∈ Finset.Ico 5 214, (1 : ℝ) / a k) ≤ (907367170 : ℝ) / 1000000000 := by
  rw [append_sum 5 213 (by decide), count213]
  have hp := up5_213
  linarith [show (907154720 : ℝ) / 1000000000 + 1 / 4707 ≤ (907367170 : ℝ) / 1000000000 by norm_num]

private theorem up5_215 : (∑ k ∈ Finset.Ico 5 215, (1 : ℝ) / a k) ≤ (907578008 : ℝ) / 1000000000 := by
  rw [append_sum 5 214 (by decide), count214]
  have hp := up5_214
  linarith [show (907367170 : ℝ) / 1000000000 + 1 / 4743 ≤ (907578008 : ℝ) / 1000000000 by norm_num]

private theorem up5_216 : (∑ k ∈ Finset.Ico 5 216, (1 : ℝ) / a k) ≤ (907787170 : ℝ) / 1000000000 := by
  rw [append_sum 5 215 (by decide), count215]
  have hp := up5_215
  linarith [show (907578008 : ℝ) / 1000000000 + 1 / 4781 ≤ (907787170 : ℝ) / 1000000000 by norm_num]

private theorem up5_217 : (∑ k ∈ Finset.Ico 5 217, (1 : ℝ) / a k) ≤ (907994596 : ℝ) / 1000000000 := by
  rw [append_sum 5 216 (by decide), count216]
  have hp := up5_216
  linarith [show (907787170 : ℝ) / 1000000000 + 1 / 4821 ≤ (907994596 : ℝ) / 1000000000 by norm_num]

private theorem up5_218 : (∑ k ∈ Finset.Ico 5 218, (1 : ℝ) / a k) ≤ (908200485 : ℝ) / 1000000000 := by
  rw [append_sum 5 217 (by decide), count217]
  have hp := up5_217
  linarith [show (907994596 : ℝ) / 1000000000 + 1 / 4857 ≤ (908200485 : ℝ) / 1000000000 by norm_num]

private theorem up5_219 : (∑ k ∈ Finset.Ico 5 219, (1 : ℝ) / a k) ≤ (908404609 : ℝ) / 1000000000 := by
  rw [append_sum 5 218 (by decide), count218]
  have hp := up5_218
  linarith [show (908200485 : ℝ) / 1000000000 + 1 / 4899 ≤ (908404609 : ℝ) / 1000000000 by norm_num]

private theorem up5_220 : (∑ k ∈ Finset.Ico 5 220, (1 : ℝ) / a k) ≤ (908606957 : ℝ) / 1000000000 := by
  rw [append_sum 5 219 (by decide), count219]
  have hp := up5_219
  linarith [show (908404609 : ℝ) / 1000000000 + 1 / 4942 ≤ (908606957 : ℝ) / 1000000000 by norm_num]

private theorem up5_221 : (∑ k ∈ Finset.Ico 5 221, (1 : ℝ) / a k) ≤ (908807841 : ℝ) / 1000000000 := by
  rw [append_sum 5 220 (by decide), count220]
  have hp := up5_220
  linarith [show (908606957 : ℝ) / 1000000000 + 1 / 4978 ≤ (908807841 : ℝ) / 1000000000 by norm_num]

private theorem up5_222 : (∑ k ∈ Finset.Ico 5 222, (1 : ℝ) / a k) ≤ (909006965 : ℝ) / 1000000000 := by
  rw [append_sum 5 221 (by decide), count221]
  have hp := up5_221
  linarith [show (908807841 : ℝ) / 1000000000 + 1 / 5022 ≤ (909006965 : ℝ) / 1000000000 by norm_num]

private theorem up5_223 : (∑ k ∈ Finset.Ico 5 223, (1 : ℝ) / a k) ≤ (909204399 : ℝ) / 1000000000 := by
  rw [append_sum 5 222 (by decide), count222]
  have hp := up5_222
  linarith [show (909006965 : ℝ) / 1000000000 + 1 / 5065 ≤ (909204399 : ℝ) / 1000000000 by norm_num]

private theorem up5_224 : (∑ k ∈ Finset.Ico 5 224, (1 : ℝ) / a k) ≤ (909400248 : ℝ) / 1000000000 := by
  rw [append_sum 5 223 (by decide), count223]
  have hp := up5_223
  linarith [show (909204399 : ℝ) / 1000000000 + 1 / 5106 ≤ (909400248 : ℝ) / 1000000000 by norm_num]

private theorem up5_225 : (∑ k ∈ Finset.Ico 5 225, (1 : ℝ) / a k) ≤ (909594348 : ℝ) / 1000000000 := by
  rw [append_sum 5 224 (by decide), count224]
  have hp := up5_224
  linarith [show (909400248 : ℝ) / 1000000000 + 1 / 5152 ≤ (909594348 : ℝ) / 1000000000 by norm_num]

private theorem up5_226 : (∑ k ∈ Finset.Ico 5 226, (1 : ℝ) / a k) ≤ (909786990 : ℝ) / 1000000000 := by
  rw [append_sum 5 225 (by decide), count225]
  have hp := up5_225
  linarith [show (909594348 : ℝ) / 1000000000 + 1 / 5191 ≤ (909786990 : ℝ) / 1000000000 by norm_num]

private theorem up5_227 : (∑ k ∈ Finset.Ico 5 227, (1 : ℝ) / a k) ≤ (909978232 : ℝ) / 1000000000 := by
  rw [append_sum 5 226 (by decide), count226]
  have hp := up5_226
  linarith [show (909786990 : ℝ) / 1000000000 + 1 / 5229 ≤ (909978232 : ℝ) / 1000000000 by norm_num]

private theorem up5_228 : (∑ k ∈ Finset.Ico 5 228, (1 : ℝ) / a k) ≤ (910167842 : ℝ) / 1000000000 := by
  rw [append_sum 5 227 (by decide), count227]
  have hp := up5_227
  linarith [show (909978232 : ℝ) / 1000000000 + 1 / 5274 ≤ (910167842 : ℝ) / 1000000000 by norm_num]

private theorem up5_229 : (∑ k ∈ Finset.Ico 5 229, (1 : ℝ) / a k) ≤ (910355883 : ℝ) / 1000000000 := by
  rw [append_sum 5 228 (by decide), count228]
  have hp := up5_228
  linarith [show (910167842 : ℝ) / 1000000000 + 1 / 5318 ≤ (910355883 : ℝ) / 1000000000 by norm_num]

private theorem up5_230 : (∑ k ∈ Finset.Ico 5 230, (1 : ℝ) / a k) ≤ (910542590 : ℝ) / 1000000000 := by
  rw [append_sum 5 229 (by decide), count229]
  have hp := up5_229
  linarith [show (910355883 : ℝ) / 1000000000 + 1 / 5356 ≤ (910542590 : ℝ) / 1000000000 by norm_num]

private theorem up5_231 : (∑ k ∈ Finset.Ico 5 231, (1 : ℝ) / a k) ≤ (910727879 : ℝ) / 1000000000 := by
  rw [append_sum 5 230 (by decide), count230]
  have hp := up5_230
  linarith [show (910542590 : ℝ) / 1000000000 + 1 / 5397 ≤ (910727879 : ℝ) / 1000000000 by norm_num]

private theorem up5_232 : (∑ k ∈ Finset.Ico 5 232, (1 : ℝ) / a k) ≤ (910911635 : ℝ) / 1000000000 := by
  rw [append_sum 5 231 (by decide), count231]
  have hp := up5_231
  linarith [show (910727879 : ℝ) / 1000000000 + 1 / 5442 ≤ (910911635 : ℝ) / 1000000000 by norm_num]

private theorem up5_233 : (∑ k ∈ Finset.Ico 5 233, (1 : ℝ) / a k) ≤ (911094017 : ℝ) / 1000000000 := by
  rw [append_sum 5 232 (by decide), count232]
  have hp := up5_232
  linarith [show (910911635 : ℝ) / 1000000000 + 1 / 5483 ≤ (911094017 : ℝ) / 1000000000 by norm_num]

private theorem up5_234 : (∑ k ∈ Finset.Ico 5 234, (1 : ℝ) / a k) ≤ (911275111 : ℝ) / 1000000000 := by
  rw [append_sum 5 233 (by decide), count233]
  have hp := up5_233
  linarith [show (911094017 : ℝ) / 1000000000 + 1 / 5522 ≤ (911275111 : ℝ) / 1000000000 by norm_num]

private theorem up5_235 : (∑ k ∈ Finset.Ico 5 235, (1 : ℝ) / a k) ≤ (911454645 : ℝ) / 1000000000 := by
  rw [append_sum 5 234 (by decide), count234]
  have hp := up5_234
  linarith [show (911275111 : ℝ) / 1000000000 + 1 / 5570 ≤ (911454645 : ℝ) / 1000000000 by norm_num]

private theorem up5_236 : (∑ k ∈ Finset.Ico 5 236, (1 : ℝ) / a k) ≤ (911632867 : ℝ) / 1000000000 := by
  rw [append_sum 5 235 (by decide), count235]
  have hp := up5_235
  linarith [show (911454645 : ℝ) / 1000000000 + 1 / 5611 ≤ (911632867 : ℝ) / 1000000000 by norm_num]

private theorem up5_237 : (∑ k ∈ Finset.Ico 5 237, (1 : ℝ) / a k) ≤ (911809796 : ℝ) / 1000000000 := by
  rw [append_sum 5 236 (by decide), count236]
  have hp := up5_236
  linarith [show (911632867 : ℝ) / 1000000000 + 1 / 5652 ≤ (911809796 : ℝ) / 1000000000 by norm_num]

private theorem up5_238 : (∑ k ∈ Finset.Ico 5 238, (1 : ℝ) / a k) ≤ (911985297 : ℝ) / 1000000000 := by
  rw [append_sum 5 237 (by decide), count237]
  have hp := up5_237
  linarith [show (911809796 : ℝ) / 1000000000 + 1 / 5698 ≤ (911985297 : ℝ) / 1000000000 by norm_num]

private theorem up5_239 : (∑ k ∈ Finset.Ico 5 239, (1 : ℝ) / a k) ≤ (912159423 : ℝ) / 1000000000 := by
  rw [append_sum 5 238 (by decide), count238]
  have hp := up5_238
  linarith [show (911985297 : ℝ) / 1000000000 + 1 / 5743 ≤ (912159423 : ℝ) / 1000000000 by norm_num]

private theorem up5_240 : (∑ k ∈ Finset.Ico 5 240, (1 : ℝ) / a k) ≤ (912332075 : ℝ) / 1000000000 := by
  rw [append_sum 5 239 (by decide), count239]
  have hp := up5_239
  linarith [show (912159423 : ℝ) / 1000000000 + 1 / 5792 ≤ (912332075 : ℝ) / 1000000000 by norm_num]

private theorem up5_241 : (∑ k ∈ Finset.Ico 5 241, (1 : ℝ) / a k) ≤ (912503455 : ℝ) / 1000000000 := by
  rw [append_sum 5 240 (by decide), count240]
  have hp := up5_240
  linarith [show (912332075 : ℝ) / 1000000000 + 1 / 5835 ≤ (912503455 : ℝ) / 1000000000 by norm_num]

private theorem up5_242 : (∑ k ∈ Finset.Ico 5 242, (1 : ℝ) / a k) ≤ (912673466 : ℝ) / 1000000000 := by
  rw [append_sum 5 241 (by decide), count241]
  have hp := up5_241
  linarith [show (912503455 : ℝ) / 1000000000 + 1 / 5882 ≤ (912673466 : ℝ) / 1000000000 by norm_num]

private theorem up5_243 : (∑ k ∈ Finset.Ico 5 243, (1 : ℝ) / a k) ≤ (912842214 : ℝ) / 1000000000 := by
  rw [append_sum 5 242 (by decide), count242]
  have hp := up5_242
  linarith [show (912673466 : ℝ) / 1000000000 + 1 / 5926 ≤ (912842214 : ℝ) / 1000000000 by norm_num]

private theorem up5_244 : (∑ k ∈ Finset.Ico 5 244, (1 : ℝ) / a k) ≤ (913009775 : ℝ) / 1000000000 := by
  rw [append_sum 5 243 (by decide), count243]
  have hp := up5_243
  linarith [show (912842214 : ℝ) / 1000000000 + 1 / 5968 ≤ (913009775 : ℝ) / 1000000000 by norm_num]

private theorem up5_245 : (∑ k ∈ Finset.Ico 5 245, (1 : ℝ) / a k) ≤ (913175944 : ℝ) / 1000000000 := by
  rw [append_sum 5 244 (by decide), count244]
  have hp := up5_244
  linarith [show (913009775 : ℝ) / 1000000000 + 1 / 6018 ≤ (913175944 : ℝ) / 1000000000 by norm_num]

private theorem up5_246 : (∑ k ∈ Finset.Ico 5 246, (1 : ℝ) / a k) ≤ (913340988 : ℝ) / 1000000000 := by
  rw [append_sum 5 245 (by decide), count245]
  have hp := up5_245
  linarith [show (913175944 : ℝ) / 1000000000 + 1 / 6059 ≤ (913340988 : ℝ) / 1000000000 by norm_num]

private theorem up5_247 : (∑ k ∈ Finset.Ico 5 247, (1 : ℝ) / a k) ≤ (913504896 : ℝ) / 1000000000 := by
  rw [append_sum 5 246 (by decide), count246]
  have hp := up5_246
  linarith [show (913340988 : ℝ) / 1000000000 + 1 / 6101 ≤ (913504896 : ℝ) / 1000000000 by norm_num]

private theorem up5_248 : (∑ k ∈ Finset.Ico 5 248, (1 : ℝ) / a k) ≤ (913667577 : ℝ) / 1000000000 := by
  rw [append_sum 5 247 (by decide), count247]
  have hp := up5_247
  linarith [show (913504896 : ℝ) / 1000000000 + 1 / 6147 ≤ (913667577 : ℝ) / 1000000000 by norm_num]

private theorem up5_249 : (∑ k ∈ Finset.Ico 5 249, (1 : ℝ) / a k) ≤ (913829233 : ℝ) / 1000000000 := by
  rw [append_sum 5 248 (by decide), count248]
  have hp := up5_248
  linarith [show (913667577 : ℝ) / 1000000000 + 1 / 6186 ≤ (913829233 : ℝ) / 1000000000 by norm_num]

private theorem up5_250 : (∑ k ∈ Finset.Ico 5 250, (1 : ℝ) / a k) ≤ (913989696 : ℝ) / 1000000000 := by
  rw [append_sum 5 249 (by decide), count249]
  have hp := up5_249
  linarith [show (913829233 : ℝ) / 1000000000 + 1 / 6232 ≤ (913989696 : ℝ) / 1000000000 by norm_num]

private theorem up5_251 : (∑ k ∈ Finset.Ico 5 251, (1 : ℝ) / a k) ≤ (914149059 : ℝ) / 1000000000 := by
  rw [append_sum 5 250 (by decide), count250]
  have hp := up5_250
  linarith [show (913989696 : ℝ) / 1000000000 + 1 / 6275 ≤ (914149059 : ℝ) / 1000000000 by norm_num]

private theorem up5_252 : (∑ k ∈ Finset.Ico 5 252, (1 : ℝ) / a k) ≤ (914307287 : ℝ) / 1000000000 := by
  rw [append_sum 5 251 (by decide), count251]
  have hp := up5_251
  linarith [show (914149059 : ℝ) / 1000000000 + 1 / 6320 ≤ (914307287 : ℝ) / 1000000000 by norm_num]

private theorem up5_253 : (∑ k ∈ Finset.Ico 5 253, (1 : ℝ) / a k) ≤ (914464397 : ℝ) / 1000000000 := by
  rw [append_sum 5 252 (by decide), count252]
  have hp := up5_252
  linarith [show (914307287 : ℝ) / 1000000000 + 1 / 6365 ≤ (914464397 : ℝ) / 1000000000 by norm_num]

private theorem up5_254 : (∑ k ∈ Finset.Ico 5 254, (1 : ℝ) / a k) ≤ (914620306 : ℝ) / 1000000000 := by
  rw [append_sum 5 253 (by decide), count253]
  have hp := up5_253
  linarith [show (914464397 : ℝ) / 1000000000 + 1 / 6414 ≤ (914620306 : ℝ) / 1000000000 by norm_num]

private theorem up5_255 : (∑ k ∈ Finset.Ico 5 255, (1 : ℝ) / a k) ≤ (914775249 : ℝ) / 1000000000 := by
  rw [append_sum 5 254 (by decide), count254]
  have hp := up5_254
  linarith [show (914620306 : ℝ) / 1000000000 + 1 / 6454 ≤ (914775249 : ℝ) / 1000000000 by norm_num]

private theorem up5_256 : (∑ k ∈ Finset.Ico 5 256, (1 : ℝ) / a k) ≤ (914929214 : ℝ) / 1000000000 := by
  rw [append_sum 5 255 (by decide), count255]
  have hp := up5_255
  linarith [show (914775249 : ℝ) / 1000000000 + 1 / 6495 ≤ (914929214 : ℝ) / 1000000000 by norm_num]

private theorem up3_3 : (∑ k ∈ Finset.Ico 3 3, (1 : ℝ) / a k) ≤ (0 : ℝ) / 1000000000 := by norm_num
private theorem up3_4 : (∑ k ∈ Finset.Ico 3 4, (1 : ℝ) / a k) ≤ (250000000 : ℝ) / 1000000000 := by
  rw [append_sum 3 3 (by decide), count3]
  have hp := up3_3
  linarith [show (0 : ℝ) / 1000000000 + 1 / 4 ≤ (250000000 : ℝ) / 1000000000 by norm_num]

private theorem up3_5 : (∑ k ∈ Finset.Ico 3 5, (1 : ℝ) / a k) ≤ (416666667 : ℝ) / 1000000000 := by
  rw [append_sum 3 4 (by decide), count4]
  have hp := up3_4
  linarith [show (250000000 : ℝ) / 1000000000 + 1 / 6 ≤ (416666667 : ℝ) / 1000000000 by norm_num]

private theorem up3_6 : (∑ k ∈ Finset.Ico 3 6, (1 : ℝ) / a k) ≤ (527777779 : ℝ) / 1000000000 := by
  rw [append_sum 3 5 (by decide), count5]
  have hp := up3_5
  linarith [show (416666667 : ℝ) / 1000000000 + 1 / 9 ≤ (527777779 : ℝ) / 1000000000 by norm_num]

private theorem up3_7 : (∑ k ∈ Finset.Ico 3 7, (1 : ℝ) / a k) ≤ (618686870 : ℝ) / 1000000000 := by
  rw [append_sum 3 6 (by decide), count6]
  have hp := up3_6
  linarith [show (527777779 : ℝ) / 1000000000 + 1 / 11 ≤ (618686870 : ℝ) / 1000000000 by norm_num]

private theorem up3_8 : (∑ k ∈ Finset.Ico 3 8, (1 : ℝ) / a k) ≤ (685353537 : ℝ) / 1000000000 := by
  rw [append_sum 3 7 (by decide), count7]
  have hp := up3_7
  linarith [show (618686870 : ℝ) / 1000000000 + 1 / 15 ≤ (685353537 : ℝ) / 1000000000 by norm_num]

private theorem up3_9 : (∑ k ∈ Finset.Ico 3 9, (1 : ℝ) / a k) ≤ (740909093 : ℝ) / 1000000000 := by
  rw [append_sum 3 8 (by decide), count8]
  have hp := up3_8
  linarith [show (685353537 : ℝ) / 1000000000 + 1 / 18 ≤ (740909093 : ℝ) / 1000000000 by norm_num]

private theorem up3_10 : (∑ k ∈ Finset.Ico 3 10, (1 : ℝ) / a k) ≤ (786363639 : ℝ) / 1000000000 := by
  rw [append_sum 3 9 (by decide), count9]
  have hp := up3_9
  linarith [show (740909093 : ℝ) / 1000000000 + 1 / 22 ≤ (786363639 : ℝ) / 1000000000 by norm_num]

private theorem up3_11 : (∑ k ∈ Finset.Ico 3 11, (1 : ℝ) / a k) ≤ (826363639 : ℝ) / 1000000000 := by
  rw [append_sum 3 10 (by decide), count10]
  have hp := up3_10
  linarith [show (786363639 : ℝ) / 1000000000 + 1 / 25 ≤ (826363639 : ℝ) / 1000000000 by norm_num]

private theorem up3_12 : (∑ k ∈ Finset.Ico 3 12, (1 : ℝ) / a k) ≤ (859696973 : ℝ) / 1000000000 := by
  rw [append_sum 3 11 (by decide), count11]
  have hp := up3_11
  linarith [show (826363639 : ℝ) / 1000000000 + 1 / 30 ≤ (859696973 : ℝ) / 1000000000 by norm_num]

private theorem up3_13 : (∑ k ∈ Finset.Ico 3 13, (1 : ℝ) / a k) ≤ (889108738 : ℝ) / 1000000000 := by
  rw [append_sum 3 12 (by decide), count12]
  have hp := up3_12
  linarith [show (859696973 : ℝ) / 1000000000 + 1 / 34 ≤ (889108738 : ℝ) / 1000000000 by norm_num]

private theorem up3_14 : (∑ k ∈ Finset.Ico 3 14, (1 : ℝ) / a k) ≤ (914749764 : ℝ) / 1000000000 := by
  rw [append_sum 3 13 (by decide), count13]
  have hp := up3_13
  linarith [show (889108738 : ℝ) / 1000000000 + 1 / 39 ≤ (914749764 : ℝ) / 1000000000 by norm_num]

private theorem up3_15 : (∑ k ∈ Finset.Ico 3 15, (1 : ℝ) / a k) ≤ (937477037 : ℝ) / 1000000000 := by
  rw [append_sum 3 14 (by decide), count14]
  have hp := up3_14
  linarith [show (914749764 : ℝ) / 1000000000 + 1 / 44 ≤ (937477037 : ℝ) / 1000000000 by norm_num]

private theorem up3_16 : (∑ k ∈ Finset.Ico 3 16, (1 : ℝ) / a k) ≤ (958310371 : ℝ) / 1000000000 := by
  rw [append_sum 3 15 (by decide), count15]
  have hp := up3_15
  linarith [show (937477037 : ℝ) / 1000000000 + 1 / 48 ≤ (958310371 : ℝ) / 1000000000 by norm_num]

private theorem up3_17 : (∑ k ∈ Finset.Ico 3 17, (1 : ℝ) / a k) ≤ (976828890 : ℝ) / 1000000000 := by
  rw [append_sum 3 16 (by decide), count16]
  have hp := up3_16
  linarith [show (958310371 : ℝ) / 1000000000 + 1 / 54 ≤ (976828890 : ℝ) / 1000000000 by norm_num]

private theorem up3_18 : (∑ k ∈ Finset.Ico 3 18, (1 : ℝ) / a k) ≤ (993222333 : ℝ) / 1000000000 := by
  rw [append_sum 3 17 (by decide), count17]
  have hp := up3_17
  linarith [show (976828890 : ℝ) / 1000000000 + 1 / 61 ≤ (993222333 : ℝ) / 1000000000 by norm_num]

private theorem down3_3 : (∑ k ∈ Finset.Ico 3 3, (1 : ℝ) / a k) ≥ (0 : ℝ) / 1000000000 := by norm_num
private theorem down3_4 : (∑ k ∈ Finset.Ico 3 4, (1 : ℝ) / a k) ≥ (250000000 : ℝ) / 1000000000 := by
  rw [append_sum 3 3 (by decide), count3]
  have hp := down3_3
  linarith [show (0 : ℝ) / 1000000000 + 1 / 4 ≥ (250000000 : ℝ) / 1000000000 by norm_num]

private theorem down3_5 : (∑ k ∈ Finset.Ico 3 5, (1 : ℝ) / a k) ≥ (416666666 : ℝ) / 1000000000 := by
  rw [append_sum 3 4 (by decide), count4]
  have hp := down3_4
  linarith [show (250000000 : ℝ) / 1000000000 + 1 / 6 ≥ (416666666 : ℝ) / 1000000000 by norm_num]

private theorem down3_6 : (∑ k ∈ Finset.Ico 3 6, (1 : ℝ) / a k) ≥ (527777777 : ℝ) / 1000000000 := by
  rw [append_sum 3 5 (by decide), count5]
  have hp := down3_5
  linarith [show (416666666 : ℝ) / 1000000000 + 1 / 9 ≥ (527777777 : ℝ) / 1000000000 by norm_num]

private theorem down3_7 : (∑ k ∈ Finset.Ico 3 7, (1 : ℝ) / a k) ≥ (618686867 : ℝ) / 1000000000 := by
  rw [append_sum 3 6 (by decide), count6]
  have hp := down3_6
  linarith [show (527777777 : ℝ) / 1000000000 + 1 / 11 ≥ (618686867 : ℝ) / 1000000000 by norm_num]

private theorem down3_8 : (∑ k ∈ Finset.Ico 3 8, (1 : ℝ) / a k) ≥ (685353533 : ℝ) / 1000000000 := by
  rw [append_sum 3 7 (by decide), count7]
  have hp := down3_7
  linarith [show (618686867 : ℝ) / 1000000000 + 1 / 15 ≥ (685353533 : ℝ) / 1000000000 by norm_num]

private theorem down3_9 : (∑ k ∈ Finset.Ico 3 9, (1 : ℝ) / a k) ≥ (740909088 : ℝ) / 1000000000 := by
  rw [append_sum 3 8 (by decide), count8]
  have hp := down3_8
  linarith [show (685353533 : ℝ) / 1000000000 + 1 / 18 ≥ (740909088 : ℝ) / 1000000000 by norm_num]

private theorem down3_10 : (∑ k ∈ Finset.Ico 3 10, (1 : ℝ) / a k) ≥ (786363633 : ℝ) / 1000000000 := by
  rw [append_sum 3 9 (by decide), count9]
  have hp := down3_9
  linarith [show (740909088 : ℝ) / 1000000000 + 1 / 22 ≥ (786363633 : ℝ) / 1000000000 by norm_num]

private theorem down3_11 : (∑ k ∈ Finset.Ico 3 11, (1 : ℝ) / a k) ≥ (826363633 : ℝ) / 1000000000 := by
  rw [append_sum 3 10 (by decide), count10]
  have hp := down3_10
  linarith [show (786363633 : ℝ) / 1000000000 + 1 / 25 ≥ (826363633 : ℝ) / 1000000000 by norm_num]

private theorem down3_12 : (∑ k ∈ Finset.Ico 3 12, (1 : ℝ) / a k) ≥ (859696966 : ℝ) / 1000000000 := by
  rw [append_sum 3 11 (by decide), count11]
  have hp := down3_11
  linarith [show (826363633 : ℝ) / 1000000000 + 1 / 30 ≥ (859696966 : ℝ) / 1000000000 by norm_num]

private theorem down3_13 : (∑ k ∈ Finset.Ico 3 13, (1 : ℝ) / a k) ≥ (889108730 : ℝ) / 1000000000 := by
  rw [append_sum 3 12 (by decide), count12]
  have hp := down3_12
  linarith [show (859696966 : ℝ) / 1000000000 + 1 / 34 ≥ (889108730 : ℝ) / 1000000000 by norm_num]

private theorem down3_14 : (∑ k ∈ Finset.Ico 3 14, (1 : ℝ) / a k) ≥ (914749755 : ℝ) / 1000000000 := by
  rw [append_sum 3 13 (by decide), count13]
  have hp := down3_13
  linarith [show (889108730 : ℝ) / 1000000000 + 1 / 39 ≥ (914749755 : ℝ) / 1000000000 by norm_num]

private theorem down3_15 : (∑ k ∈ Finset.Ico 3 15, (1 : ℝ) / a k) ≥ (937477027 : ℝ) / 1000000000 := by
  rw [append_sum 3 14 (by decide), count14]
  have hp := down3_14
  linarith [show (914749755 : ℝ) / 1000000000 + 1 / 44 ≥ (937477027 : ℝ) / 1000000000 by norm_num]

private theorem down3_16 : (∑ k ∈ Finset.Ico 3 16, (1 : ℝ) / a k) ≥ (958310360 : ℝ) / 1000000000 := by
  rw [append_sum 3 15 (by decide), count15]
  have hp := down3_15
  linarith [show (937477027 : ℝ) / 1000000000 + 1 / 48 ≥ (958310360 : ℝ) / 1000000000 by norm_num]

private theorem down3_17 : (∑ k ∈ Finset.Ico 3 17, (1 : ℝ) / a k) ≥ (976828878 : ℝ) / 1000000000 := by
  rw [append_sum 3 16 (by decide), count16]
  have hp := down3_16
  linarith [show (958310360 : ℝ) / 1000000000 + 1 / 54 ≥ (976828878 : ℝ) / 1000000000 by norm_num]

private theorem down3_18 : (∑ k ∈ Finset.Ico 3 18, (1 : ℝ) / a k) ≥ (993222320 : ℝ) / 1000000000 := by
  rw [append_sum 3 17 (by decide), count17]
  have hp := down3_17
  linarith [show (976828878 : ℝ) / 1000000000 + 1 / 61 ≥ (993222320 : ℝ) / 1000000000 by norm_num]

private theorem down3_19 : (∑ k ∈ Finset.Ico 3 19, (1 : ℝ) / a k) ≥ (1008373835 : ℝ) / 1000000000 := by
  rw [append_sum 3 18 (by decide), count18]
  have hp := down3_18
  linarith [show (993222320 : ℝ) / 1000000000 + 1 / 66 ≥ (1008373835 : ℝ) / 1000000000 by norm_num]

private theorem up4_4 : (∑ k ∈ Finset.Ico 4 4, (1 : ℝ) / a k) ≤ (0 : ℝ) / 1000000000 := by norm_num
private theorem up4_5 : (∑ k ∈ Finset.Ico 4 5, (1 : ℝ) / a k) ≤ (166666667 : ℝ) / 1000000000 := by
  rw [append_sum 4 4 (by decide), count4]
  have hp := up4_4
  linarith [show (0 : ℝ) / 1000000000 + 1 / 6 ≤ (166666667 : ℝ) / 1000000000 by norm_num]

private theorem up4_6 : (∑ k ∈ Finset.Ico 4 6, (1 : ℝ) / a k) ≤ (277777779 : ℝ) / 1000000000 := by
  rw [append_sum 4 5 (by decide), count5]
  have hp := up4_5
  linarith [show (166666667 : ℝ) / 1000000000 + 1 / 9 ≤ (277777779 : ℝ) / 1000000000 by norm_num]

private theorem up4_7 : (∑ k ∈ Finset.Ico 4 7, (1 : ℝ) / a k) ≤ (368686870 : ℝ) / 1000000000 := by
  rw [append_sum 4 6 (by decide), count6]
  have hp := up4_6
  linarith [show (277777779 : ℝ) / 1000000000 + 1 / 11 ≤ (368686870 : ℝ) / 1000000000 by norm_num]

private theorem up4_8 : (∑ k ∈ Finset.Ico 4 8, (1 : ℝ) / a k) ≤ (435353537 : ℝ) / 1000000000 := by
  rw [append_sum 4 7 (by decide), count7]
  have hp := up4_7
  linarith [show (368686870 : ℝ) / 1000000000 + 1 / 15 ≤ (435353537 : ℝ) / 1000000000 by norm_num]

private theorem up4_9 : (∑ k ∈ Finset.Ico 4 9, (1 : ℝ) / a k) ≤ (490909093 : ℝ) / 1000000000 := by
  rw [append_sum 4 8 (by decide), count8]
  have hp := up4_8
  linarith [show (435353537 : ℝ) / 1000000000 + 1 / 18 ≤ (490909093 : ℝ) / 1000000000 by norm_num]

private theorem up4_10 : (∑ k ∈ Finset.Ico 4 10, (1 : ℝ) / a k) ≤ (536363639 : ℝ) / 1000000000 := by
  rw [append_sum 4 9 (by decide), count9]
  have hp := up4_9
  linarith [show (490909093 : ℝ) / 1000000000 + 1 / 22 ≤ (536363639 : ℝ) / 1000000000 by norm_num]

private theorem up4_11 : (∑ k ∈ Finset.Ico 4 11, (1 : ℝ) / a k) ≤ (576363639 : ℝ) / 1000000000 := by
  rw [append_sum 4 10 (by decide), count10]
  have hp := up4_10
  linarith [show (536363639 : ℝ) / 1000000000 + 1 / 25 ≤ (576363639 : ℝ) / 1000000000 by norm_num]

private theorem up4_12 : (∑ k ∈ Finset.Ico 4 12, (1 : ℝ) / a k) ≤ (609696973 : ℝ) / 1000000000 := by
  rw [append_sum 4 11 (by decide), count11]
  have hp := up4_11
  linarith [show (576363639 : ℝ) / 1000000000 + 1 / 30 ≤ (609696973 : ℝ) / 1000000000 by norm_num]

private theorem up4_13 : (∑ k ∈ Finset.Ico 4 13, (1 : ℝ) / a k) ≤ (639108738 : ℝ) / 1000000000 := by
  rw [append_sum 4 12 (by decide), count12]
  have hp := up4_12
  linarith [show (609696973 : ℝ) / 1000000000 + 1 / 34 ≤ (639108738 : ℝ) / 1000000000 by norm_num]

private theorem up4_14 : (∑ k ∈ Finset.Ico 4 14, (1 : ℝ) / a k) ≤ (664749764 : ℝ) / 1000000000 := by
  rw [append_sum 4 13 (by decide), count13]
  have hp := up4_13
  linarith [show (639108738 : ℝ) / 1000000000 + 1 / 39 ≤ (664749764 : ℝ) / 1000000000 by norm_num]

private theorem up4_15 : (∑ k ∈ Finset.Ico 4 15, (1 : ℝ) / a k) ≤ (687477037 : ℝ) / 1000000000 := by
  rw [append_sum 4 14 (by decide), count14]
  have hp := up4_14
  linarith [show (664749764 : ℝ) / 1000000000 + 1 / 44 ≤ (687477037 : ℝ) / 1000000000 by norm_num]

private theorem up4_16 : (∑ k ∈ Finset.Ico 4 16, (1 : ℝ) / a k) ≤ (708310371 : ℝ) / 1000000000 := by
  rw [append_sum 4 15 (by decide), count15]
  have hp := up4_15
  linarith [show (687477037 : ℝ) / 1000000000 + 1 / 48 ≤ (708310371 : ℝ) / 1000000000 by norm_num]

private theorem up4_17 : (∑ k ∈ Finset.Ico 4 17, (1 : ℝ) / a k) ≤ (726828890 : ℝ) / 1000000000 := by
  rw [append_sum 4 16 (by decide), count16]
  have hp := up4_16
  linarith [show (708310371 : ℝ) / 1000000000 + 1 / 54 ≤ (726828890 : ℝ) / 1000000000 by norm_num]

private theorem up4_18 : (∑ k ∈ Finset.Ico 4 18, (1 : ℝ) / a k) ≤ (743222333 : ℝ) / 1000000000 := by
  rw [append_sum 4 17 (by decide), count17]
  have hp := up4_17
  linarith [show (726828890 : ℝ) / 1000000000 + 1 / 61 ≤ (743222333 : ℝ) / 1000000000 by norm_num]

private theorem up4_19 : (∑ k ∈ Finset.Ico 4 19, (1 : ℝ) / a k) ≤ (758373849 : ℝ) / 1000000000 := by
  rw [append_sum 4 18 (by decide), count18]
  have hp := up4_18
  linarith [show (743222333 : ℝ) / 1000000000 + 1 / 66 ≤ (758373849 : ℝ) / 1000000000 by norm_num]

private theorem up4_20 : (∑ k ∈ Finset.Ico 4 20, (1 : ℝ) / a k) ≤ (772262738 : ℝ) / 1000000000 := by
  rw [append_sum 4 19 (by decide), count19]
  have hp := up4_19
  linarith [show (758373849 : ℝ) / 1000000000 + 1 / 72 ≤ (772262738 : ℝ) / 1000000000 by norm_num]

private theorem up4_21 : (∑ k ∈ Finset.Ico 4 21, (1 : ℝ) / a k) ≤ (785083251 : ℝ) / 1000000000 := by
  rw [append_sum 4 20 (by decide), count20]
  have hp := up4_20
  linarith [show (772262738 : ℝ) / 1000000000 + 1 / 78 ≤ (785083251 : ℝ) / 1000000000 by norm_num]

private theorem up4_22 : (∑ k ∈ Finset.Ico 4 22, (1 : ℝ) / a k) ≤ (796847957 : ℝ) / 1000000000 := by
  rw [append_sum 4 21 (by decide), count21]
  have hp := up4_21
  linarith [show (785083251 : ℝ) / 1000000000 + 1 / 85 ≤ (796847957 : ℝ) / 1000000000 by norm_num]

private theorem up4_23 : (∑ k ∈ Finset.Ico 4 23, (1 : ℝ) / a k) ≤ (807717523 : ℝ) / 1000000000 := by
  rw [append_sum 4 22 (by decide), count22]
  have hp := up4_22
  linarith [show (796847957 : ℝ) / 1000000000 + 1 / 92 ≤ (807717523 : ℝ) / 1000000000 by norm_num]

private theorem up4_24 : (∑ k ∈ Finset.Ico 4 24, (1 : ℝ) / a k) ≤ (817818534 : ℝ) / 1000000000 := by
  rw [append_sum 4 23 (by decide), count23]
  have hp := up4_23
  linarith [show (807717523 : ℝ) / 1000000000 + 1 / 99 ≤ (817818534 : ℝ) / 1000000000 by norm_num]

private theorem up4_25 : (∑ k ∈ Finset.Ico 4 25, (1 : ℝ) / a k) ≤ (827342344 : ℝ) / 1000000000 := by
  rw [append_sum 4 24 (by decide), count24]
  have hp := up4_24
  linarith [show (817818534 : ℝ) / 1000000000 + 1 / 105 ≤ (827342344 : ℝ) / 1000000000 by norm_num]

private theorem up4_26 : (∑ k ∈ Finset.Ico 4 26, (1 : ℝ) / a k) ≤ (836114274 : ℝ) / 1000000000 := by
  rw [append_sum 4 25 (by decide), count25]
  have hp := up4_25
  linarith [show (827342344 : ℝ) / 1000000000 + 1 / 114 ≤ (836114274 : ℝ) / 1000000000 by norm_num]

private theorem up4_27 : (∑ k ∈ Finset.Ico 4 27, (1 : ℝ) / a k) ≤ (844310996 : ℝ) / 1000000000 := by
  rw [append_sum 4 26 (by decide), count26]
  have hp := up4_26
  linarith [show (836114274 : ℝ) / 1000000000 + 1 / 122 ≤ (844310996 : ℝ) / 1000000000 by norm_num]

private theorem up4_28 : (∑ k ∈ Finset.Ico 4 28, (1 : ℝ) / a k) ≤ (852062934 : ℝ) / 1000000000 := by
  rw [append_sum 4 27 (by decide), count27]
  have hp := up4_27
  linarith [show (844310996 : ℝ) / 1000000000 + 1 / 129 ≤ (852062934 : ℝ) / 1000000000 by norm_num]

private theorem up4_29 : (∑ k ∈ Finset.Ico 4 29, (1 : ℝ) / a k) ≤ (859362205 : ℝ) / 1000000000 := by
  rw [append_sum 4 28 (by decide), count28]
  have hp := up4_28
  linarith [show (852062934 : ℝ) / 1000000000 + 1 / 137 ≤ (859362205 : ℝ) / 1000000000 by norm_num]

private theorem up4_30 : (∑ k ∈ Finset.Ico 4 30, (1 : ℝ) / a k) ≤ (866211521 : ℝ) / 1000000000 := by
  rw [append_sum 4 29 (by decide), count29]
  have hp := up4_29
  linarith [show (859362205 : ℝ) / 1000000000 + 1 / 146 ≤ (866211521 : ℝ) / 1000000000 by norm_num]

private theorem up4_31 : (∑ k ∈ Finset.Ico 4 31, (1 : ℝ) / a k) ≤ (872705028 : ℝ) / 1000000000 := by
  rw [append_sum 4 30 (by decide), count30]
  have hp := up4_30
  linarith [show (866211521 : ℝ) / 1000000000 + 1 / 154 ≤ (872705028 : ℝ) / 1000000000 by norm_num]

private theorem up4_32 : (∑ k ∈ Finset.Ico 4 32, (1 : ℝ) / a k) ≤ (878877868 : ℝ) / 1000000000 := by
  rw [append_sum 4 31 (by decide), count31]
  have hp := up4_31
  linarith [show (872705028 : ℝ) / 1000000000 + 1 / 162 ≤ (878877868 : ℝ) / 1000000000 by norm_num]

private theorem up4_33 : (∑ k ∈ Finset.Ico 4 33, (1 : ℝ) / a k) ≤ (884691822 : ℝ) / 1000000000 := by
  rw [append_sum 4 32 (by decide), count32]
  have hp := up4_32
  linarith [show (878877868 : ℝ) / 1000000000 + 1 / 172 ≤ (884691822 : ℝ) / 1000000000 by norm_num]

private theorem up4_34 : (∑ k ∈ Finset.Ico 4 34, (1 : ℝ) / a k) ≤ (890216684 : ℝ) / 1000000000 := by
  rw [append_sum 4 33 (by decide), count33]
  have hp := up4_33
  linarith [show (884691822 : ℝ) / 1000000000 + 1 / 181 ≤ (890216684 : ℝ) / 1000000000 by norm_num]

private theorem up4_35 : (∑ k ∈ Finset.Ico 4 35, (1 : ℝ) / a k) ≤ (895452287 : ℝ) / 1000000000 := by
  rw [append_sum 4 34 (by decide), count34]
  have hp := up4_34
  linarith [show (890216684 : ℝ) / 1000000000 + 1 / 191 ≤ (895452287 : ℝ) / 1000000000 by norm_num]

private theorem up4_36 : (∑ k ∈ Finset.Ico 4 36, (1 : ℝ) / a k) ≤ (900452287 : ℝ) / 1000000000 := by
  rw [append_sum 4 35 (by decide), count35]
  have hp := up4_35
  linarith [show (895452287 : ℝ) / 1000000000 + 1 / 200 ≤ (900452287 : ℝ) / 1000000000 by norm_num]

private theorem up4_37 : (∑ k ∈ Finset.Ico 4 37, (1 : ℝ) / a k) ≤ (905214192 : ℝ) / 1000000000 := by
  rw [append_sum 4 36 (by decide), count36]
  have hp := up4_36
  linarith [show (900452287 : ℝ) / 1000000000 + 1 / 210 ≤ (905214192 : ℝ) / 1000000000 by norm_num]

private theorem up4_38 : (∑ k ∈ Finset.Ico 4 38, (1 : ℝ) / a k) ≤ (909780403 : ℝ) / 1000000000 := by
  rw [append_sum 4 37 (by decide), count37]
  have hp := up4_37
  linarith [show (905214192 : ℝ) / 1000000000 + 1 / 219 ≤ (909780403 : ℝ) / 1000000000 by norm_num]

private theorem up4_39 : (∑ k ∈ Finset.Ico 4 39, (1 : ℝ) / a k) ≤ (914166368 : ℝ) / 1000000000 := by
  rw [append_sum 4 38 (by decide), count38]
  have hp := up4_38
  linarith [show (909780403 : ℝ) / 1000000000 + 1 / 228 ≤ (914166368 : ℝ) / 1000000000 by norm_num]

private theorem up4_40 : (∑ k ∈ Finset.Ico 4 40, (1 : ℝ) / a k) ≤ (918333035 : ℝ) / 1000000000 := by
  rw [append_sum 4 39 (by decide), count39]
  have hp := up4_39
  linarith [show (914166368 : ℝ) / 1000000000 + 1 / 240 ≤ (918333035 : ℝ) / 1000000000 by norm_num]

private theorem up4_41 : (∑ k ∈ Finset.Ico 4 41, (1 : ℝ) / a k) ≤ (922317099 : ℝ) / 1000000000 := by
  rw [append_sum 4 40 (by decide), count40]
  have hp := up4_40
  linarith [show (918333035 : ℝ) / 1000000000 + 1 / 251 ≤ (922317099 : ℝ) / 1000000000 by norm_num]

private theorem up4_42 : (∑ k ∈ Finset.Ico 4 42, (1 : ℝ) / a k) ≤ (926119381 : ℝ) / 1000000000 := by
  rw [append_sum 4 41 (by decide), count41]
  have hp := up4_41
  linarith [show (922317099 : ℝ) / 1000000000 + 1 / 263 ≤ (926119381 : ℝ) / 1000000000 by norm_num]

private theorem up4_43 : (∑ k ∈ Finset.Ico 4 43, (1 : ℝ) / a k) ≤ (929769017 : ℝ) / 1000000000 := by
  rw [append_sum 4 42 (by decide), count42]
  have hp := up4_42
  linarith [show (926119381 : ℝ) / 1000000000 + 1 / 274 ≤ (929769017 : ℝ) / 1000000000 by norm_num]

private theorem up4_44 : (∑ k ∈ Finset.Ico 4 44, (1 : ℝ) / a k) ≤ (933302586 : ℝ) / 1000000000 := by
  rw [append_sum 4 43 (by decide), count43]
  have hp := up4_43
  linarith [show (929769017 : ℝ) / 1000000000 + 1 / 283 ≤ (933302586 : ℝ) / 1000000000 by norm_num]

private theorem up4_45 : (∑ k ∈ Finset.Ico 4 45, (1 : ℝ) / a k) ≤ (936692417 : ℝ) / 1000000000 := by
  rw [append_sum 4 44 (by decide), count44]
  have hp := up4_44
  linarith [show (933302586 : ℝ) / 1000000000 + 1 / 295 ≤ (936692417 : ℝ) / 1000000000 by norm_num]

private theorem up4_46 : (∑ k ∈ Finset.Ico 4 46, (1 : ℝ) / a k) ≤ (939960391 : ℝ) / 1000000000 := by
  rw [append_sum 4 45 (by decide), count45]
  have hp := up4_45
  linarith [show (936692417 : ℝ) / 1000000000 + 1 / 306 ≤ (939960391 : ℝ) / 1000000000 by norm_num]

private theorem up4_47 : (∑ k ∈ Finset.Ico 4 47, (1 : ℝ) / a k) ≤ (943095188 : ℝ) / 1000000000 := by
  rw [append_sum 4 46 (by decide), count46]
  have hp := up4_46
  linarith [show (939960391 : ℝ) / 1000000000 + 1 / 319 ≤ (943095188 : ℝ) / 1000000000 by norm_num]

private theorem up4_48 : (∑ k ∈ Finset.Ico 4 48, (1 : ℝ) / a k) ≤ (946134702 : ℝ) / 1000000000 := by
  rw [append_sum 4 47 (by decide), count47]
  have hp := up4_47
  linarith [show (943095188 : ℝ) / 1000000000 + 1 / 329 ≤ (946134702 : ℝ) / 1000000000 by norm_num]

private theorem up4_49 : (∑ k ∈ Finset.Ico 4 49, (1 : ℝ) / a k) ≤ (949058679 : ℝ) / 1000000000 := by
  rw [append_sum 4 48 (by decide), count48]
  have hp := up4_48
  linarith [show (946134702 : ℝ) / 1000000000 + 1 / 342 ≤ (949058679 : ℝ) / 1000000000 by norm_num]

private theorem up4_50 : (∑ k ∈ Finset.Ico 4 50, (1 : ℝ) / a k) ≤ (951859800 : ℝ) / 1000000000 := by
  rw [append_sum 4 49 (by decide), count49]
  have hp := up4_49
  linarith [show (949058679 : ℝ) / 1000000000 + 1 / 357 ≤ (951859800 : ℝ) / 1000000000 by norm_num]

private theorem up4_51 : (∑ k ∈ Finset.Ico 4 51, (1 : ℝ) / a k) ≤ (954584596 : ℝ) / 1000000000 := by
  rw [append_sum 4 50 (by decide), count50]
  have hp := up4_50
  linarith [show (951859800 : ℝ) / 1000000000 + 1 / 367 ≤ (954584596 : ℝ) / 1000000000 by norm_num]

private theorem up4_52 : (∑ k ∈ Finset.Ico 4 52, (1 : ℝ) / a k) ≤ (957230099 : ℝ) / 1000000000 := by
  rw [append_sum 4 51 (by decide), count51]
  have hp := up4_51
  linarith [show (954584596 : ℝ) / 1000000000 + 1 / 378 ≤ (957230099 : ℝ) / 1000000000 by norm_num]

private theorem up4_53 : (∑ k ∈ Finset.Ico 4 53, (1 : ℝ) / a k) ≤ (959774629 : ℝ) / 1000000000 := by
  rw [append_sum 4 52 (by decide), count52]
  have hp := up4_52
  linarith [show (957230099 : ℝ) / 1000000000 + 1 / 393 ≤ (959774629 : ℝ) / 1000000000 by norm_num]

private theorem up4_54 : (∑ k ∈ Finset.Ico 4 54, (1 : ℝ) / a k) ≤ (962219617 : ℝ) / 1000000000 := by
  rw [append_sum 4 53 (by decide), count53]
  have hp := up4_53
  linarith [show (959774629 : ℝ) / 1000000000 + 1 / 409 ≤ (962219617 : ℝ) / 1000000000 by norm_num]

private theorem up4_55 : (∑ k ∈ Finset.Ico 4 55, (1 : ℝ) / a k) ≤ (964594914 : ℝ) / 1000000000 := by
  rw [append_sum 4 54 (by decide), count54]
  have hp := up4_54
  linarith [show (962219617 : ℝ) / 1000000000 + 1 / 421 ≤ (964594914 : ℝ) / 1000000000 by norm_num]

private theorem up4_56 : (∑ k ∈ Finset.Ico 4 56, (1 : ℝ) / a k) ≤ (966899062 : ℝ) / 1000000000 := by
  rw [append_sum 4 55 (by decide), count55]
  have hp := up4_55
  linarith [show (964594914 : ℝ) / 1000000000 + 1 / 434 ≤ (966899062 : ℝ) / 1000000000 by norm_num]

private theorem up4_57 : (∑ k ∈ Finset.Ico 4 57, (1 : ℝ) / a k) ≤ (969146254 : ℝ) / 1000000000 := by
  rw [append_sum 4 56 (by decide), count56]
  have hp := up4_56
  linarith [show (966899062 : ℝ) / 1000000000 + 1 / 445 ≤ (969146254 : ℝ) / 1000000000 by norm_num]

private theorem up4_58 : (∑ k ∈ Finset.Ico 4 58, (1 : ℝ) / a k) ≤ (971334438 : ℝ) / 1000000000 := by
  rw [append_sum 4 57 (by decide), count57]
  have hp := up4_57
  linarith [show (969146254 : ℝ) / 1000000000 + 1 / 457 ≤ (971334438 : ℝ) / 1000000000 by norm_num]

private theorem up4_59 : (∑ k ∈ Finset.Ico 4 59, (1 : ℝ) / a k) ≤ (973444143 : ℝ) / 1000000000 := by
  rw [append_sum 4 58 (by decide), count58]
  have hp := up4_58
  linarith [show (971334438 : ℝ) / 1000000000 + 1 / 474 ≤ (973444143 : ℝ) / 1000000000 by norm_num]

private theorem up4_60 : (∑ k ∈ Finset.Ico 4 60, (1 : ℝ) / a k) ≤ (975497532 : ℝ) / 1000000000 := by
  rw [append_sum 4 59 (by decide), count59]
  have hp := up4_59
  linarith [show (973444143 : ℝ) / 1000000000 + 1 / 487 ≤ (975497532 : ℝ) / 1000000000 by norm_num]

private theorem up4_61 : (∑ k ∈ Finset.Ico 4 61, (1 : ℝ) / a k) ≤ (977485604 : ℝ) / 1000000000 := by
  rw [append_sum 4 60 (by decide), count60]
  have hp := up4_60
  linarith [show (975497532 : ℝ) / 1000000000 + 1 / 503 ≤ (977485604 : ℝ) / 1000000000 by norm_num]

private theorem up4_62 : (∑ k ∈ Finset.Ico 4 62, (1 : ℝ) / a k) ≤ (979412387 : ℝ) / 1000000000 := by
  rw [append_sum 4 61 (by decide), count61]
  have hp := up4_61
  linarith [show (977485604 : ℝ) / 1000000000 + 1 / 519 ≤ (979412387 : ℝ) / 1000000000 by norm_num]

private theorem up4_63 : (∑ k ∈ Finset.Ico 4 63, (1 : ℝ) / a k) ≤ (981292087 : ℝ) / 1000000000 := by
  rw [append_sum 4 62 (by decide), count62]
  have hp := up4_62
  linarith [show (979412387 : ℝ) / 1000000000 + 1 / 532 ≤ (981292087 : ℝ) / 1000000000 by norm_num]

private theorem up4_64 : (∑ k ∈ Finset.Ico 4 64, (1 : ℝ) / a k) ≤ (983113581 : ℝ) / 1000000000 := by
  rw [append_sum 4 63 (by decide), count63]
  have hp := up4_63
  linarith [show (981292087 : ℝ) / 1000000000 + 1 / 549 ≤ (983113581 : ℝ) / 1000000000 by norm_num]

private theorem up4_65 : (∑ k ∈ Finset.Ico 4 65, (1 : ℝ) / a k) ≤ (984886631 : ℝ) / 1000000000 := by
  rw [append_sum 4 64 (by decide), count64]
  have hp := up4_64
  linarith [show (983113581 : ℝ) / 1000000000 + 1 / 564 ≤ (984886631 : ℝ) / 1000000000 by norm_num]

private theorem up4_66 : (∑ k ∈ Finset.Ico 4 66, (1 : ℝ) / a k) ≤ (986616735 : ℝ) / 1000000000 := by
  rw [append_sum 4 65 (by decide), count65]
  have hp := up4_65
  linarith [show (984886631 : ℝ) / 1000000000 + 1 / 578 ≤ (986616735 : ℝ) / 1000000000 by norm_num]

private theorem up4_67 : (∑ k ∈ Finset.Ico 4 67, (1 : ℝ) / a k) ≤ (988300237 : ℝ) / 1000000000 := by
  rw [append_sum 4 66 (by decide), count66]
  have hp := up4_66
  linarith [show (986616735 : ℝ) / 1000000000 + 1 / 594 ≤ (988300237 : ℝ) / 1000000000 by norm_num]

private theorem up4_68 : (∑ k ∈ Finset.Ico 4 68, (1 : ℝ) / a k) ≤ (989942274 : ℝ) / 1000000000 := by
  rw [append_sum 4 67 (by decide), count67]
  have hp := up4_67
  linarith [show (988300237 : ℝ) / 1000000000 + 1 / 609 ≤ (989942274 : ℝ) / 1000000000 by norm_num]

private theorem up4_69 : (∑ k ∈ Finset.Ico 4 69, (1 : ℝ) / a k) ≤ (991544839 : ℝ) / 1000000000 := by
  rw [append_sum 4 68 (by decide), count68]
  have hp := up4_68
  linarith [show (989942274 : ℝ) / 1000000000 + 1 / 624 ≤ (991544839 : ℝ) / 1000000000 by norm_num]

private theorem up4_70 : (∑ k ∈ Finset.Ico 4 70, (1 : ℝ) / a k) ≤ (993104902 : ℝ) / 1000000000 := by
  rw [append_sum 4 69 (by decide), count69]
  have hp := up4_69
  linarith [show (991544839 : ℝ) / 1000000000 + 1 / 641 ≤ (993104902 : ℝ) / 1000000000 by norm_num]

private theorem up4_71 : (∑ k ∈ Finset.Ico 4 71, (1 : ℝ) / a k) ≤ (994633954 : ℝ) / 1000000000 := by
  rw [append_sum 4 70 (by decide), count70]
  have hp := up4_70
  linarith [show (993104902 : ℝ) / 1000000000 + 1 / 654 ≤ (994633954 : ℝ) / 1000000000 by norm_num]

private theorem up4_72 : (∑ k ∈ Finset.Ico 4 72, (1 : ℝ) / a k) ≤ (996115436 : ℝ) / 1000000000 := by
  rw [append_sum 4 71 (by decide), count71]
  have hp := up4_71
  linarith [show (994633954 : ℝ) / 1000000000 + 1 / 675 ≤ (996115436 : ℝ) / 1000000000 by norm_num]

private theorem up4_73 : (∑ k ∈ Finset.Ico 4 73, (1 : ℝ) / a k) ≤ (997564712 : ℝ) / 1000000000 := by
  rw [append_sum 4 72 (by decide), count72]
  have hp := up4_72
  linarith [show (996115436 : ℝ) / 1000000000 + 1 / 690 ≤ (997564712 : ℝ) / 1000000000 by norm_num]

private theorem up4_74 : (∑ k ∈ Finset.Ico 4 74, (1 : ℝ) / a k) ≤ (998983152 : ℝ) / 1000000000 := by
  rw [append_sum 4 73 (by decide), count73]
  have hp := up4_73
  linarith [show (997564712 : ℝ) / 1000000000 + 1 / 705 ≤ (998983152 : ℝ) / 1000000000 by norm_num]

private theorem down4_4 : (∑ k ∈ Finset.Ico 4 4, (1 : ℝ) / a k) ≥ (0 : ℝ) / 1000000000 := by norm_num
private theorem down4_5 : (∑ k ∈ Finset.Ico 4 5, (1 : ℝ) / a k) ≥ (166666666 : ℝ) / 1000000000 := by
  rw [append_sum 4 4 (by decide), count4]
  have hp := down4_4
  linarith [show (0 : ℝ) / 1000000000 + 1 / 6 ≥ (166666666 : ℝ) / 1000000000 by norm_num]

private theorem down4_6 : (∑ k ∈ Finset.Ico 4 6, (1 : ℝ) / a k) ≥ (277777777 : ℝ) / 1000000000 := by
  rw [append_sum 4 5 (by decide), count5]
  have hp := down4_5
  linarith [show (166666666 : ℝ) / 1000000000 + 1 / 9 ≥ (277777777 : ℝ) / 1000000000 by norm_num]

private theorem down4_7 : (∑ k ∈ Finset.Ico 4 7, (1 : ℝ) / a k) ≥ (368686867 : ℝ) / 1000000000 := by
  rw [append_sum 4 6 (by decide), count6]
  have hp := down4_6
  linarith [show (277777777 : ℝ) / 1000000000 + 1 / 11 ≥ (368686867 : ℝ) / 1000000000 by norm_num]

private theorem down4_8 : (∑ k ∈ Finset.Ico 4 8, (1 : ℝ) / a k) ≥ (435353533 : ℝ) / 1000000000 := by
  rw [append_sum 4 7 (by decide), count7]
  have hp := down4_7
  linarith [show (368686867 : ℝ) / 1000000000 + 1 / 15 ≥ (435353533 : ℝ) / 1000000000 by norm_num]

private theorem down4_9 : (∑ k ∈ Finset.Ico 4 9, (1 : ℝ) / a k) ≥ (490909088 : ℝ) / 1000000000 := by
  rw [append_sum 4 8 (by decide), count8]
  have hp := down4_8
  linarith [show (435353533 : ℝ) / 1000000000 + 1 / 18 ≥ (490909088 : ℝ) / 1000000000 by norm_num]

private theorem down4_10 : (∑ k ∈ Finset.Ico 4 10, (1 : ℝ) / a k) ≥ (536363633 : ℝ) / 1000000000 := by
  rw [append_sum 4 9 (by decide), count9]
  have hp := down4_9
  linarith [show (490909088 : ℝ) / 1000000000 + 1 / 22 ≥ (536363633 : ℝ) / 1000000000 by norm_num]

private theorem down4_11 : (∑ k ∈ Finset.Ico 4 11, (1 : ℝ) / a k) ≥ (576363633 : ℝ) / 1000000000 := by
  rw [append_sum 4 10 (by decide), count10]
  have hp := down4_10
  linarith [show (536363633 : ℝ) / 1000000000 + 1 / 25 ≥ (576363633 : ℝ) / 1000000000 by norm_num]

private theorem down4_12 : (∑ k ∈ Finset.Ico 4 12, (1 : ℝ) / a k) ≥ (609696966 : ℝ) / 1000000000 := by
  rw [append_sum 4 11 (by decide), count11]
  have hp := down4_11
  linarith [show (576363633 : ℝ) / 1000000000 + 1 / 30 ≥ (609696966 : ℝ) / 1000000000 by norm_num]

private theorem down4_13 : (∑ k ∈ Finset.Ico 4 13, (1 : ℝ) / a k) ≥ (639108730 : ℝ) / 1000000000 := by
  rw [append_sum 4 12 (by decide), count12]
  have hp := down4_12
  linarith [show (609696966 : ℝ) / 1000000000 + 1 / 34 ≥ (639108730 : ℝ) / 1000000000 by norm_num]

private theorem down4_14 : (∑ k ∈ Finset.Ico 4 14, (1 : ℝ) / a k) ≥ (664749755 : ℝ) / 1000000000 := by
  rw [append_sum 4 13 (by decide), count13]
  have hp := down4_13
  linarith [show (639108730 : ℝ) / 1000000000 + 1 / 39 ≥ (664749755 : ℝ) / 1000000000 by norm_num]

private theorem down4_15 : (∑ k ∈ Finset.Ico 4 15, (1 : ℝ) / a k) ≥ (687477027 : ℝ) / 1000000000 := by
  rw [append_sum 4 14 (by decide), count14]
  have hp := down4_14
  linarith [show (664749755 : ℝ) / 1000000000 + 1 / 44 ≥ (687477027 : ℝ) / 1000000000 by norm_num]

private theorem down4_16 : (∑ k ∈ Finset.Ico 4 16, (1 : ℝ) / a k) ≥ (708310360 : ℝ) / 1000000000 := by
  rw [append_sum 4 15 (by decide), count15]
  have hp := down4_15
  linarith [show (687477027 : ℝ) / 1000000000 + 1 / 48 ≥ (708310360 : ℝ) / 1000000000 by norm_num]

private theorem down4_17 : (∑ k ∈ Finset.Ico 4 17, (1 : ℝ) / a k) ≥ (726828878 : ℝ) / 1000000000 := by
  rw [append_sum 4 16 (by decide), count16]
  have hp := down4_16
  linarith [show (708310360 : ℝ) / 1000000000 + 1 / 54 ≥ (726828878 : ℝ) / 1000000000 by norm_num]

private theorem down4_18 : (∑ k ∈ Finset.Ico 4 18, (1 : ℝ) / a k) ≥ (743222320 : ℝ) / 1000000000 := by
  rw [append_sum 4 17 (by decide), count17]
  have hp := down4_17
  linarith [show (726828878 : ℝ) / 1000000000 + 1 / 61 ≥ (743222320 : ℝ) / 1000000000 by norm_num]

private theorem down4_19 : (∑ k ∈ Finset.Ico 4 19, (1 : ℝ) / a k) ≥ (758373835 : ℝ) / 1000000000 := by
  rw [append_sum 4 18 (by decide), count18]
  have hp := down4_18
  linarith [show (743222320 : ℝ) / 1000000000 + 1 / 66 ≥ (758373835 : ℝ) / 1000000000 by norm_num]

private theorem down4_20 : (∑ k ∈ Finset.Ico 4 20, (1 : ℝ) / a k) ≥ (772262723 : ℝ) / 1000000000 := by
  rw [append_sum 4 19 (by decide), count19]
  have hp := down4_19
  linarith [show (758373835 : ℝ) / 1000000000 + 1 / 72 ≥ (772262723 : ℝ) / 1000000000 by norm_num]

private theorem down4_21 : (∑ k ∈ Finset.Ico 4 21, (1 : ℝ) / a k) ≥ (785083235 : ℝ) / 1000000000 := by
  rw [append_sum 4 20 (by decide), count20]
  have hp := down4_20
  linarith [show (772262723 : ℝ) / 1000000000 + 1 / 78 ≥ (785083235 : ℝ) / 1000000000 by norm_num]

private theorem down4_22 : (∑ k ∈ Finset.Ico 4 22, (1 : ℝ) / a k) ≥ (796847940 : ℝ) / 1000000000 := by
  rw [append_sum 4 21 (by decide), count21]
  have hp := down4_21
  linarith [show (785083235 : ℝ) / 1000000000 + 1 / 85 ≥ (796847940 : ℝ) / 1000000000 by norm_num]

private theorem down4_23 : (∑ k ∈ Finset.Ico 4 23, (1 : ℝ) / a k) ≥ (807717505 : ℝ) / 1000000000 := by
  rw [append_sum 4 22 (by decide), count22]
  have hp := down4_22
  linarith [show (796847940 : ℝ) / 1000000000 + 1 / 92 ≥ (807717505 : ℝ) / 1000000000 by norm_num]

private theorem down4_24 : (∑ k ∈ Finset.Ico 4 24, (1 : ℝ) / a k) ≥ (817818515 : ℝ) / 1000000000 := by
  rw [append_sum 4 23 (by decide), count23]
  have hp := down4_23
  linarith [show (807717505 : ℝ) / 1000000000 + 1 / 99 ≥ (817818515 : ℝ) / 1000000000 by norm_num]

private theorem down4_25 : (∑ k ∈ Finset.Ico 4 25, (1 : ℝ) / a k) ≥ (827342324 : ℝ) / 1000000000 := by
  rw [append_sum 4 24 (by decide), count24]
  have hp := down4_24
  linarith [show (817818515 : ℝ) / 1000000000 + 1 / 105 ≥ (827342324 : ℝ) / 1000000000 by norm_num]

private theorem down4_26 : (∑ k ∈ Finset.Ico 4 26, (1 : ℝ) / a k) ≥ (836114253 : ℝ) / 1000000000 := by
  rw [append_sum 4 25 (by decide), count25]
  have hp := down4_25
  linarith [show (827342324 : ℝ) / 1000000000 + 1 / 114 ≥ (836114253 : ℝ) / 1000000000 by norm_num]

private theorem down4_27 : (∑ k ∈ Finset.Ico 4 27, (1 : ℝ) / a k) ≥ (844310974 : ℝ) / 1000000000 := by
  rw [append_sum 4 26 (by decide), count26]
  have hp := down4_26
  linarith [show (836114253 : ℝ) / 1000000000 + 1 / 122 ≥ (844310974 : ℝ) / 1000000000 by norm_num]

private theorem down4_28 : (∑ k ∈ Finset.Ico 4 28, (1 : ℝ) / a k) ≥ (852062911 : ℝ) / 1000000000 := by
  rw [append_sum 4 27 (by decide), count27]
  have hp := down4_27
  linarith [show (844310974 : ℝ) / 1000000000 + 1 / 129 ≥ (852062911 : ℝ) / 1000000000 by norm_num]

private theorem down4_29 : (∑ k ∈ Finset.Ico 4 29, (1 : ℝ) / a k) ≥ (859362181 : ℝ) / 1000000000 := by
  rw [append_sum 4 28 (by decide), count28]
  have hp := down4_28
  linarith [show (852062911 : ℝ) / 1000000000 + 1 / 137 ≥ (859362181 : ℝ) / 1000000000 by norm_num]

private theorem down4_30 : (∑ k ∈ Finset.Ico 4 30, (1 : ℝ) / a k) ≥ (866211496 : ℝ) / 1000000000 := by
  rw [append_sum 4 29 (by decide), count29]
  have hp := down4_29
  linarith [show (859362181 : ℝ) / 1000000000 + 1 / 146 ≥ (866211496 : ℝ) / 1000000000 by norm_num]

private theorem down4_31 : (∑ k ∈ Finset.Ico 4 31, (1 : ℝ) / a k) ≥ (872705002 : ℝ) / 1000000000 := by
  rw [append_sum 4 30 (by decide), count30]
  have hp := down4_30
  linarith [show (866211496 : ℝ) / 1000000000 + 1 / 154 ≥ (872705002 : ℝ) / 1000000000 by norm_num]

private theorem down4_32 : (∑ k ∈ Finset.Ico 4 32, (1 : ℝ) / a k) ≥ (878877841 : ℝ) / 1000000000 := by
  rw [append_sum 4 31 (by decide), count31]
  have hp := down4_31
  linarith [show (872705002 : ℝ) / 1000000000 + 1 / 162 ≥ (878877841 : ℝ) / 1000000000 by norm_num]

private theorem down4_33 : (∑ k ∈ Finset.Ico 4 33, (1 : ℝ) / a k) ≥ (884691794 : ℝ) / 1000000000 := by
  rw [append_sum 4 32 (by decide), count32]
  have hp := down4_32
  linarith [show (878877841 : ℝ) / 1000000000 + 1 / 172 ≥ (884691794 : ℝ) / 1000000000 by norm_num]

private theorem down4_34 : (∑ k ∈ Finset.Ico 4 34, (1 : ℝ) / a k) ≥ (890216655 : ℝ) / 1000000000 := by
  rw [append_sum 4 33 (by decide), count33]
  have hp := down4_33
  linarith [show (884691794 : ℝ) / 1000000000 + 1 / 181 ≥ (890216655 : ℝ) / 1000000000 by norm_num]

private theorem down4_35 : (∑ k ∈ Finset.Ico 4 35, (1 : ℝ) / a k) ≥ (895452257 : ℝ) / 1000000000 := by
  rw [append_sum 4 34 (by decide), count34]
  have hp := down4_34
  linarith [show (890216655 : ℝ) / 1000000000 + 1 / 191 ≥ (895452257 : ℝ) / 1000000000 by norm_num]

private theorem down4_36 : (∑ k ∈ Finset.Ico 4 36, (1 : ℝ) / a k) ≥ (900452257 : ℝ) / 1000000000 := by
  rw [append_sum 4 35 (by decide), count35]
  have hp := down4_35
  linarith [show (895452257 : ℝ) / 1000000000 + 1 / 200 ≥ (900452257 : ℝ) / 1000000000 by norm_num]

private theorem down4_37 : (∑ k ∈ Finset.Ico 4 37, (1 : ℝ) / a k) ≥ (905214161 : ℝ) / 1000000000 := by
  rw [append_sum 4 36 (by decide), count36]
  have hp := down4_36
  linarith [show (900452257 : ℝ) / 1000000000 + 1 / 210 ≥ (905214161 : ℝ) / 1000000000 by norm_num]

private theorem down4_38 : (∑ k ∈ Finset.Ico 4 38, (1 : ℝ) / a k) ≥ (909780371 : ℝ) / 1000000000 := by
  rw [append_sum 4 37 (by decide), count37]
  have hp := down4_37
  linarith [show (905214161 : ℝ) / 1000000000 + 1 / 219 ≥ (909780371 : ℝ) / 1000000000 by norm_num]

private theorem down4_39 : (∑ k ∈ Finset.Ico 4 39, (1 : ℝ) / a k) ≥ (914166335 : ℝ) / 1000000000 := by
  rw [append_sum 4 38 (by decide), count38]
  have hp := down4_38
  linarith [show (909780371 : ℝ) / 1000000000 + 1 / 228 ≥ (914166335 : ℝ) / 1000000000 by norm_num]

private theorem down4_40 : (∑ k ∈ Finset.Ico 4 40, (1 : ℝ) / a k) ≥ (918333001 : ℝ) / 1000000000 := by
  rw [append_sum 4 39 (by decide), count39]
  have hp := down4_39
  linarith [show (914166335 : ℝ) / 1000000000 + 1 / 240 ≥ (918333001 : ℝ) / 1000000000 by norm_num]

private theorem down4_41 : (∑ k ∈ Finset.Ico 4 41, (1 : ℝ) / a k) ≥ (922317064 : ℝ) / 1000000000 := by
  rw [append_sum 4 40 (by decide), count40]
  have hp := down4_40
  linarith [show (918333001 : ℝ) / 1000000000 + 1 / 251 ≥ (922317064 : ℝ) / 1000000000 by norm_num]

private theorem down4_42 : (∑ k ∈ Finset.Ico 4 42, (1 : ℝ) / a k) ≥ (926119345 : ℝ) / 1000000000 := by
  rw [append_sum 4 41 (by decide), count41]
  have hp := down4_41
  linarith [show (922317064 : ℝ) / 1000000000 + 1 / 263 ≥ (926119345 : ℝ) / 1000000000 by norm_num]

private theorem down4_43 : (∑ k ∈ Finset.Ico 4 43, (1 : ℝ) / a k) ≥ (929768980 : ℝ) / 1000000000 := by
  rw [append_sum 4 42 (by decide), count42]
  have hp := down4_42
  linarith [show (926119345 : ℝ) / 1000000000 + 1 / 274 ≥ (929768980 : ℝ) / 1000000000 by norm_num]

private theorem down4_44 : (∑ k ∈ Finset.Ico 4 44, (1 : ℝ) / a k) ≥ (933302548 : ℝ) / 1000000000 := by
  rw [append_sum 4 43 (by decide), count43]
  have hp := down4_43
  linarith [show (929768980 : ℝ) / 1000000000 + 1 / 283 ≥ (933302548 : ℝ) / 1000000000 by norm_num]

private theorem down4_45 : (∑ k ∈ Finset.Ico 4 45, (1 : ℝ) / a k) ≥ (936692378 : ℝ) / 1000000000 := by
  rw [append_sum 4 44 (by decide), count44]
  have hp := down4_44
  linarith [show (933302548 : ℝ) / 1000000000 + 1 / 295 ≥ (936692378 : ℝ) / 1000000000 by norm_num]

private theorem down4_46 : (∑ k ∈ Finset.Ico 4 46, (1 : ℝ) / a k) ≥ (939960351 : ℝ) / 1000000000 := by
  rw [append_sum 4 45 (by decide), count45]
  have hp := down4_45
  linarith [show (936692378 : ℝ) / 1000000000 + 1 / 306 ≥ (939960351 : ℝ) / 1000000000 by norm_num]

private theorem down4_47 : (∑ k ∈ Finset.Ico 4 47, (1 : ℝ) / a k) ≥ (943095147 : ℝ) / 1000000000 := by
  rw [append_sum 4 46 (by decide), count46]
  have hp := down4_46
  linarith [show (939960351 : ℝ) / 1000000000 + 1 / 319 ≥ (943095147 : ℝ) / 1000000000 by norm_num]

private theorem down4_48 : (∑ k ∈ Finset.Ico 4 48, (1 : ℝ) / a k) ≥ (946134660 : ℝ) / 1000000000 := by
  rw [append_sum 4 47 (by decide), count47]
  have hp := down4_47
  linarith [show (943095147 : ℝ) / 1000000000 + 1 / 329 ≥ (946134660 : ℝ) / 1000000000 by norm_num]

private theorem down4_49 : (∑ k ∈ Finset.Ico 4 49, (1 : ℝ) / a k) ≥ (949058636 : ℝ) / 1000000000 := by
  rw [append_sum 4 48 (by decide), count48]
  have hp := down4_48
  linarith [show (946134660 : ℝ) / 1000000000 + 1 / 342 ≥ (949058636 : ℝ) / 1000000000 by norm_num]

private theorem down4_50 : (∑ k ∈ Finset.Ico 4 50, (1 : ℝ) / a k) ≥ (951859756 : ℝ) / 1000000000 := by
  rw [append_sum 4 49 (by decide), count49]
  have hp := down4_49
  linarith [show (949058636 : ℝ) / 1000000000 + 1 / 357 ≥ (951859756 : ℝ) / 1000000000 by norm_num]

private theorem down4_51 : (∑ k ∈ Finset.Ico 4 51, (1 : ℝ) / a k) ≥ (954584551 : ℝ) / 1000000000 := by
  rw [append_sum 4 50 (by decide), count50]
  have hp := down4_50
  linarith [show (951859756 : ℝ) / 1000000000 + 1 / 367 ≥ (954584551 : ℝ) / 1000000000 by norm_num]

private theorem down4_52 : (∑ k ∈ Finset.Ico 4 52, (1 : ℝ) / a k) ≥ (957230053 : ℝ) / 1000000000 := by
  rw [append_sum 4 51 (by decide), count51]
  have hp := down4_51
  linarith [show (954584551 : ℝ) / 1000000000 + 1 / 378 ≥ (957230053 : ℝ) / 1000000000 by norm_num]

private theorem down4_53 : (∑ k ∈ Finset.Ico 4 53, (1 : ℝ) / a k) ≥ (959774582 : ℝ) / 1000000000 := by
  rw [append_sum 4 52 (by decide), count52]
  have hp := down4_52
  linarith [show (957230053 : ℝ) / 1000000000 + 1 / 393 ≥ (959774582 : ℝ) / 1000000000 by norm_num]

private theorem down4_54 : (∑ k ∈ Finset.Ico 4 54, (1 : ℝ) / a k) ≥ (962219569 : ℝ) / 1000000000 := by
  rw [append_sum 4 53 (by decide), count53]
  have hp := down4_53
  linarith [show (959774582 : ℝ) / 1000000000 + 1 / 409 ≥ (962219569 : ℝ) / 1000000000 by norm_num]

private theorem down4_55 : (∑ k ∈ Finset.Ico 4 55, (1 : ℝ) / a k) ≥ (964594865 : ℝ) / 1000000000 := by
  rw [append_sum 4 54 (by decide), count54]
  have hp := down4_54
  linarith [show (962219569 : ℝ) / 1000000000 + 1 / 421 ≥ (964594865 : ℝ) / 1000000000 by norm_num]

private theorem down4_56 : (∑ k ∈ Finset.Ico 4 56, (1 : ℝ) / a k) ≥ (966899012 : ℝ) / 1000000000 := by
  rw [append_sum 4 55 (by decide), count55]
  have hp := down4_55
  linarith [show (964594865 : ℝ) / 1000000000 + 1 / 434 ≥ (966899012 : ℝ) / 1000000000 by norm_num]

private theorem down4_57 : (∑ k ∈ Finset.Ico 4 57, (1 : ℝ) / a k) ≥ (969146203 : ℝ) / 1000000000 := by
  rw [append_sum 4 56 (by decide), count56]
  have hp := down4_56
  linarith [show (966899012 : ℝ) / 1000000000 + 1 / 445 ≥ (969146203 : ℝ) / 1000000000 by norm_num]

private theorem down4_58 : (∑ k ∈ Finset.Ico 4 58, (1 : ℝ) / a k) ≥ (971334386 : ℝ) / 1000000000 := by
  rw [append_sum 4 57 (by decide), count57]
  have hp := down4_57
  linarith [show (969146203 : ℝ) / 1000000000 + 1 / 457 ≥ (971334386 : ℝ) / 1000000000 by norm_num]

private theorem down4_59 : (∑ k ∈ Finset.Ico 4 59, (1 : ℝ) / a k) ≥ (973444090 : ℝ) / 1000000000 := by
  rw [append_sum 4 58 (by decide), count58]
  have hp := down4_58
  linarith [show (971334386 : ℝ) / 1000000000 + 1 / 474 ≥ (973444090 : ℝ) / 1000000000 by norm_num]

private theorem down4_60 : (∑ k ∈ Finset.Ico 4 60, (1 : ℝ) / a k) ≥ (975497478 : ℝ) / 1000000000 := by
  rw [append_sum 4 59 (by decide), count59]
  have hp := down4_59
  linarith [show (973444090 : ℝ) / 1000000000 + 1 / 487 ≥ (975497478 : ℝ) / 1000000000 by norm_num]

private theorem down4_61 : (∑ k ∈ Finset.Ico 4 61, (1 : ℝ) / a k) ≥ (977485549 : ℝ) / 1000000000 := by
  rw [append_sum 4 60 (by decide), count60]
  have hp := down4_60
  linarith [show (975497478 : ℝ) / 1000000000 + 1 / 503 ≥ (977485549 : ℝ) / 1000000000 by norm_num]

private theorem down4_62 : (∑ k ∈ Finset.Ico 4 62, (1 : ℝ) / a k) ≥ (979412331 : ℝ) / 1000000000 := by
  rw [append_sum 4 61 (by decide), count61]
  have hp := down4_61
  linarith [show (977485549 : ℝ) / 1000000000 + 1 / 519 ≥ (979412331 : ℝ) / 1000000000 by norm_num]

private theorem down4_63 : (∑ k ∈ Finset.Ico 4 63, (1 : ℝ) / a k) ≥ (981292030 : ℝ) / 1000000000 := by
  rw [append_sum 4 62 (by decide), count62]
  have hp := down4_62
  linarith [show (979412331 : ℝ) / 1000000000 + 1 / 532 ≥ (981292030 : ℝ) / 1000000000 by norm_num]

private theorem down4_64 : (∑ k ∈ Finset.Ico 4 64, (1 : ℝ) / a k) ≥ (983113523 : ℝ) / 1000000000 := by
  rw [append_sum 4 63 (by decide), count63]
  have hp := down4_63
  linarith [show (981292030 : ℝ) / 1000000000 + 1 / 549 ≥ (983113523 : ℝ) / 1000000000 by norm_num]

private theorem down4_65 : (∑ k ∈ Finset.Ico 4 65, (1 : ℝ) / a k) ≥ (984886572 : ℝ) / 1000000000 := by
  rw [append_sum 4 64 (by decide), count64]
  have hp := down4_64
  linarith [show (983113523 : ℝ) / 1000000000 + 1 / 564 ≥ (984886572 : ℝ) / 1000000000 by norm_num]

private theorem down4_66 : (∑ k ∈ Finset.Ico 4 66, (1 : ℝ) / a k) ≥ (986616675 : ℝ) / 1000000000 := by
  rw [append_sum 4 65 (by decide), count65]
  have hp := down4_65
  linarith [show (984886572 : ℝ) / 1000000000 + 1 / 578 ≥ (986616675 : ℝ) / 1000000000 by norm_num]

private theorem down4_67 : (∑ k ∈ Finset.Ico 4 67, (1 : ℝ) / a k) ≥ (988300176 : ℝ) / 1000000000 := by
  rw [append_sum 4 66 (by decide), count66]
  have hp := down4_66
  linarith [show (986616675 : ℝ) / 1000000000 + 1 / 594 ≥ (988300176 : ℝ) / 1000000000 by norm_num]

private theorem down4_68 : (∑ k ∈ Finset.Ico 4 68, (1 : ℝ) / a k) ≥ (989942212 : ℝ) / 1000000000 := by
  rw [append_sum 4 67 (by decide), count67]
  have hp := down4_67
  linarith [show (988300176 : ℝ) / 1000000000 + 1 / 609 ≥ (989942212 : ℝ) / 1000000000 by norm_num]

private theorem down4_69 : (∑ k ∈ Finset.Ico 4 69, (1 : ℝ) / a k) ≥ (991544776 : ℝ) / 1000000000 := by
  rw [append_sum 4 68 (by decide), count68]
  have hp := down4_68
  linarith [show (989942212 : ℝ) / 1000000000 + 1 / 624 ≥ (991544776 : ℝ) / 1000000000 by norm_num]

private theorem down4_70 : (∑ k ∈ Finset.Ico 4 70, (1 : ℝ) / a k) ≥ (993104838 : ℝ) / 1000000000 := by
  rw [append_sum 4 69 (by decide), count69]
  have hp := down4_69
  linarith [show (991544776 : ℝ) / 1000000000 + 1 / 641 ≥ (993104838 : ℝ) / 1000000000 by norm_num]

private theorem down4_71 : (∑ k ∈ Finset.Ico 4 71, (1 : ℝ) / a k) ≥ (994633889 : ℝ) / 1000000000 := by
  rw [append_sum 4 70 (by decide), count70]
  have hp := down4_70
  linarith [show (993104838 : ℝ) / 1000000000 + 1 / 654 ≥ (994633889 : ℝ) / 1000000000 by norm_num]

private theorem down4_72 : (∑ k ∈ Finset.Ico 4 72, (1 : ℝ) / a k) ≥ (996115370 : ℝ) / 1000000000 := by
  rw [append_sum 4 71 (by decide), count71]
  have hp := down4_71
  linarith [show (994633889 : ℝ) / 1000000000 + 1 / 675 ≥ (996115370 : ℝ) / 1000000000 by norm_num]

private theorem down4_73 : (∑ k ∈ Finset.Ico 4 73, (1 : ℝ) / a k) ≥ (997564645 : ℝ) / 1000000000 := by
  rw [append_sum 4 72 (by decide), count72]
  have hp := down4_72
  linarith [show (996115370 : ℝ) / 1000000000 + 1 / 690 ≥ (997564645 : ℝ) / 1000000000 by norm_num]

private theorem down4_74 : (∑ k ∈ Finset.Ico 4 74, (1 : ℝ) / a k) ≥ (998983084 : ℝ) / 1000000000 := by
  rw [append_sum 4 73 (by decide), count73]
  have hp := down4_73
  linarith [show (997564645 : ℝ) / 1000000000 + 1 / 705 ≥ (998983084 : ℝ) / 1000000000 by norm_num]

private theorem down4_75 : (∑ k ∈ Finset.Ico 4 75, (1 : ℝ) / a k) ≥ (1000368125 : ℝ) / 1000000000 := by
  rw [append_sum 4 74 (by decide), count74]
  have hp := down4_74
  linarith [show (998983084 : ℝ) / 1000000000 + 1 / 722 ≥ (1000368125 : ℝ) / 1000000000 by norm_num]

open scoped BigOperators

private theorem weight_growth (j : ℕ) (hj : 7 ≤ j) :
    16 * (2 * j + 3) ≤ (2 ^ j : ℕ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 7 + (k + 1) = (7 + k) + 1 by omega, pow_succ (n := 7 + k)]
    have hp : (0 : ℕ) < 2 ^ (7 + k) := by positivity
    nlinarith only [ih, hp]

private theorem reciprocal_bound (j i : ℕ) (hj : 7 ≤ j)
    (hl : 2 ^ j < i) (hu : i ≤ 2 ^ (j + 1)) :
    (1 : ℝ) / a i ≤ (16 / 15) * ((2 * j + 2 : ℝ) / ((i : ℝ) * (i - 1))) := by
  have h2 : 2 ≤ i := by
    have hb : (128 : ℕ) ≤ 2 ^ j := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
    omega
  let n : ℕ := i ^ 2 - 1
  have hn : 1 < n := by
    have hsq : 4 ≤ i^2 := Nat.pow_le_pow_left h2 2
    dsimp [n]; omega
  have hni : n + 1 = i ^ 2 := by dsimp [n]; omega
  have ha : a i = Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting, a, Nat.primesLE, hni]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hb : Real.log ((n : ℝ) + 1) ≤ (2 * j + 2 : ℝ) * Real.log 2 := by
    have hb' : n + 1 ≤ (2 ^ (j + 1) : ℕ) ^ 2 := by
      rw [hni]; gcongr
    have hr : (n : ℝ) + 1 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by exact_mod_cast hb'
    calc
      _ ≤ Real.log (((2 : ℝ) ^ (j + 1)) ^ 2) := Real.log_le_log (by positivity) hr
      _ = _ := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have hb0 : Real.log n ≤ (2 * j + 2 : ℝ) * Real.log 2 :=
    (Real.log_le_log (by positivity) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)).trans hb
  have hc := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge n)
  rw [← ha] at hc
  have hlin : (n : ℝ) ≤ (a i : ℝ) * (2 * j + 2) + (2 * j + 2) := by
    have hh : (n : ℝ) * Real.log 2 ≤
        ((a i : ℝ) * (2 * j + 2) + (2 * j + 2)) * Real.log 2 := by
      calc
        _ ≤ (a i : ℝ) * Real.log n + Real.log ((n : ℝ) + 1) := by linarith
        _ ≤ (a i : ℝ) * ((2 * j + 2) * Real.log 2) + (2 * j + 2) * Real.log 2 := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right hh hlog2
  have hsmall : (16 : ℝ) * (2 * j + 3) ≤ (i : ℝ) ^ 2 := by
    have h := (weight_growth j hj).trans (show (2 ^ j : ℕ) ^ 2 ≤ i ^ 2 by gcongr)
    exact_mod_cast h
  have hnir : (n : ℝ) + 1 = (i : ℝ) ^ 2 := by exact_mod_cast hni
  have hbound : (15 : ℝ) * (i : ℝ) ^ 2 ≤ 16 * ((a i : ℝ) * (2 * j + 2)) := by
    linarith
  have hap : (0 : ℝ) < a i := by
    by_contra! h
    have hz : (a i : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hz] at hbound
    nlinarith [show (1 : ℝ) ≤ i by exact_mod_cast (show 1 ≤ i by omega)]
  have hip : (1 : ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have hw : (0 : ℝ) ≤ (2 * (j : ℝ) + 2) := by positivity
  calc
    (1 : ℝ) / a i ≤ ((16 / 15) * (2 * j + 2 : ℝ)) / (i : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ hap (by positivity)).2
      linarith
    _ = (16 / 15) * ((2 * j + 2 : ℝ) / (i : ℝ) ^ 2) := by ring
    _ ≤ _ := by
      gcongr
      nlinarith

private noncomputable def balance (j i : ℕ) : ℝ :=
  (16 / 15) * ((2 * (j : ℝ) + 2) / ((i : ℝ) - 1) + 2 / ((2 : ℝ) ^ j - 1))

private theorem balance_nonneg (j i : ℕ) (hj : 7 ≤ j) (hi : 1 ≤ i) : 0 ≤ balance j i := by
  have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  unfold balance
  positivity

private theorem balance_step (j i : ℕ) (hi : 1 < i) :
    (16 / 15) * ((2 * j + 2 : ℝ) / ((i : ℝ) * (i - 1))) + balance j (i + 1) = balance j i := by
  have hi' : (1 : ℝ) < i := by exact_mod_cast hi
  have hne : (i : ℝ) ≠ 0 := by positivity
  have hsub : (i : ℝ) - 1 ≠ 0 := by positivity
  unfold balance
  push_cast
  rw [add_sub_cancel_right]
  field_simp [hne, hsub]
  ring

private theorem balance_cross (j : ℕ) (hj : 7 ≤ j) :
    balance (j + 1) (2 ^ (j + 1) + 1) ≤ balance j (2 ^ (j + 1) + 1) := by
  have h128 : (128 : ℕ) ≤ 2 ^ j := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hb : (128 : ℝ) ≤ 2 ^ j := by exact_mod_cast h128
  unfold balance
  push_cast
  rw [add_sub_cancel_right]
  simp only [pow_succ]
  have h1 : (0 : ℝ) < 2 ^ j - 1 := by linarith
  have h2 : (0 : ℝ) < 2 ^ j * 2 - 1 := by linarith
  have h3 : (0 : ℝ) < 2 ^ j * 2 := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh1 : (2 : ℝ) / (2 ^ j * 2) ≤ 1 / (2 ^ j - 1) := by
    apply (div_le_div_iff₀ h3 h1).2
    linarith
  have hh2 : (2 : ℝ) / (2 ^ j * 2 - 1) ≤ 1 / (2 ^ j - 1) := by
    apply (div_le_div_iff₀ h2 h1).2
    linarith
  have hA : (2 * ((j : ℝ) + 1) + 2) / (2 ^ j * 2) =
      (2 * (j : ℝ) + 2) / (2 ^ j * 2) + 2 / (2 ^ j * 2) := by ring
  rw [hA]
  linarith [add_div (1 : ℝ) 1 (2 ^ j - 1)]

private theorem dyadic_tail (len : ℕ) (j i : ℕ) (hj : 7 ≤ j)
    (hl : 2 ^ j < i) (hu : i ≤ 2 ^ (j + 1)) :
    (∑ k ∈ Finset.Ico i (i + len), (1 : ℝ) / a k) ≤ balance j i := by
  induction len generalizing j i with
  | zero =>
    simp only [add_zero, Finset.Ico_self, Finset.sum_empty]
    exact balance_nonneg j i hj (by omega)
  | succ len ih =>
    have he : i + (len + 1) = (i + 1) + len := by omega
    change (∑ k ∈ Finset.Ico i (i + (len + 1)), (1 : ℝ) / a k) ≤ _
    rw [he, ← Finset.sum_Ico_consecutive _ (by omega : i ≤ i + 1)
      (by omega : i + 1 ≤ i + 1 + len), Nat.Ico_succ_singleton, Finset.sum_singleton]
    have ht : (∑ k ∈ Finset.Ico (i + 1) (i + 1 + len), (1 : ℝ) / a k) ≤
        balance j (i + 1) := by
      by_cases hh : i < 2 ^ (j + 1)
      · exact ih j (i + 1) hj (by omega) (by omega)
      · have hi : i = 2 ^ (j + 1) := by omega
        subst i
        apply (ih (j + 1) _ (by omega) (by omega) ?_).trans (balance_cross j hj)
        rw [pow_succ (n := j + 1)]
        have hpos : (0 : ℕ) < 2 ^ (j + 1) := by positivity
        omega
    calc
      _ ≤ (16 / 15) * ((2 * j + 2 : ℝ) / ((i : ℝ) * (i - 1))) + balance j (i + 1) :=
        add_le_add (reciprocal_bound j i hj hl hu) ht
      _ = _ := balance_step j i (by
        have hp : (0 : ℕ) < 2 ^ j := by positivity
        omega)

private theorem icc_to_ico (j k : ℕ) : Finset.Icc j k = Finset.Ico j (k + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

private theorem sum_nonneg (s : Finset ℕ) : 0 ≤ ∑ i ∈ s, (1 : ℝ) / a i := by
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem global_bound (K : ℕ) : (∑ i ∈ Finset.Icc 5 K, (1 : ℝ) / a i) < 1 := by
  rw [icc_to_ico]
  by_cases hk : K + 1 ≤ 256
  · have hsub : Finset.Ico 5 (K + 1) ⊆ Finset.Ico 5 256 := by
      intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    have hb := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i _ _ => by positivity : ∀ i ∈ Finset.Ico 5 256, i ∉ Finset.Ico 5 (K + 1) →
        0 ≤ (1 : ℝ) / a i)
    linarith [up5_256]
  · rw [← Finset.sum_Ico_consecutive _ (by decide : 5 ≤ 256) (by omega : 256 ≤ K + 1)]
    have hb := dyadic_tail (K + 1 - 256) 7 256 (by decide) (by decide) (by decide)
    rw [show 256 + (K + 1 - 256) = K + 1 by omega] at hb
    have hc : balance 7 256 ≤ (84 : ℝ) / 1000 := by norm_num [balance]
    linarith [hb.trans hc, up5_256]

private theorem far_bound (K : ℕ) :
    (∑ i ∈ Finset.Icc 262144 K, (1 : ℝ) / a i) < 1 / 3000 := by
  rw [icc_to_ico]
  by_cases hk : K + 1 < 262144
  · rw [Finset.Ico_eq_empty_of_le (by omega : K + 1 ≤ 262144), Finset.sum_empty]
    norm_num
  · have hb := dyadic_tail (K + 1 - 262144) 17 262144 (by decide) (by decide) (by decide)
    rw [show 262144 + (K + 1 - 262144) = K + 1 by omega] at hb
    have hc : balance 17 262144 < (1 : ℝ) / 3000 := by norm_num [balance]
    exact hb.trans_lt hc

end A38107Certificate

open A38107Certificate in
open OeisA38107 in
theorem OMA.solution : OMA.R_OeisA38107_conjecture_R2.H1 := by
  refine ⟨fun K => ⟨global_bound K, far_bound K⟩, ?_, ?_, ?_, ?_⟩
  · rw [icc_to_ico]
    linarith [up3_18]
  · rw [icc_to_ico]
    linarith [down3_19]
  · rw [icc_to_ico]
    linarith [up4_74]
  · rw [icc_to_ico]
    linarith [down4_75]

