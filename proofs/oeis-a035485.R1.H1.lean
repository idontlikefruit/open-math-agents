import OMAReductions.R_oeis_a035485_R1
import Mathlib

namespace OMAFaddatA035485

open OMA.S_oeis_a035485

def sh (m i : ℕ) : ℕ := if i < 2 * m then (if i % 2 = 0 then m + i / 2 else i / 2) else i

def dk : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | m + 1, i => dk m (sh (m + 1) i)

theorem dk_eq : ∀ n i, dk n i = deck n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    rw [dk, ih]
    unfold sh
    rw [deck]
    split_ifs <;> rfl

end OMAFaddatA035485

set_option maxRecDepth 1000000 in
open OMAFaddatA035485 in
theorem OMA.solution : OMA.R_oeis_a035485_R1.H1 := by
  intro c h1 h53
  interval_cases c
  · exact ⟨0, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨1, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨2, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨8, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨5, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨4, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨78, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨37, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨6, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨11, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨28, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨12, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨349, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨13, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨383, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨10, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨18, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨16, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨29, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨17, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨33, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨210, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨14, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨133, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨32, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨60, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨19, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨106, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨57, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨20, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨48, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨26, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨21, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨35, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨97, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨217, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨25, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨22, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨13932, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨863, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨205, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨54, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨30452, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨306, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨2591, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨40, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨44, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨39, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨49, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨38, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨51, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨47, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
  · exact ⟨30, by rw [OMA.S_oeis_a035485.top, ← dk_eq]; decide +kernel⟩
