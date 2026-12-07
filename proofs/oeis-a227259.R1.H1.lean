import OMAReductions.R_oeis_a227259_R1
import Mathlib

open OMA.S_oeis_a227259

/-! Proof of oeis-a227259.R1.H1: for n ≥ 1, the number of threshold words of length n equals the
number of ternary words of length n with digit sum at most 4.

Plan. Reading a word from the right, whether a parent array exists depends only on a finite
signature: for each first row `r` and the two "columns still tied" flags, whether the rest can be
completed. `a227259_sig` computes it, `a227259_feas_iff` proves it right, and the signature of every
word is one of 16 tabulated values (`a227259_sig_run`, checked by `decide`). Counting words by
their automaton state gives a linear recurrence (`a227259_count_succ`). For n ≥ 3 every state that
can still be accepted has a polynomial count (`a227259_closed`); the ternary side is the same with a
6-state automaton for the capped digit sum (`a227259_closedT`). The two totals agree as polynomials,
and n = 1, 2 are checked directly. -/

/-! ### Lexicographic order and the parent arrays -/

theorem a227259_lex_cons (x y : ℕ) (xs ys : List ℕ) :
    lexLE (x :: xs) (y :: ys) ↔ (x ≤ y ∧ (x = y → lexLE xs ys)) := by
  show (x < y ∨ (x = y ∧ lexLE xs ys)) ↔ _
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨h.le, fun h' => absurd h' (Nat.ne_of_lt h)⟩
    · exact ⟨h1.le, fun _ => h2⟩
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h2 h⟩

theorem a227259_flag (a : Bool) (x y : ℕ) (xs ys : List ℕ) :
    (a = true → lexLE (x :: xs) (y :: ys)) ↔
      ((a = true → x ≤ y) ∧ ((a && decide (x = y)) = true → lexLE xs ys)) := by
  rw [a227259_lex_cons]
  cases a <;> simp

theorem a227259_column_cons (r : Row) (rs : List Row) (j : Fin 3) :
    column (r :: rs) j = (bits r j).val :: column rs j := rfl

def a227259_lexB : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (decide (x = y) && a227259_lexB xs ys)

theorem a227259_lexB_iff : ∀ xs ys : List ℕ, lexLE xs ys ↔ a227259_lexB xs ys = true
  | [], _ => by simp [lexLE, a227259_lexB]
  | _ :: _, [] => by simp [lexLE, a227259_lexB]
  | x :: xs, y :: ys => by simp [lexLE, a227259_lexB, a227259_lexB_iff xs ys]

theorem a227259_rowLex_iff (r s : Row) : rowLex r s ↔ r ≤ s := by
  rw [rowLex, a227259_lexB_iff]
  revert r s
  decide +kernel

def a227259_ok (r : Row) (a b : Bool) : Bool :=
  (!a || decide ((bits r 0).val ≤ (bits r 1).val)) && (!b || decide ((bits r 1).val ≤ (bits r 2).val))

def a227259_step (x : Symbol) (σ : Row → Bool → Bool → Bool) (r : Row) (a b : Bool) : Bool :=
  a227259_ok r a b && (List.finRange 8).any (fun s => decide (r ≤ s) && decide (label r s = x) &&
    σ s (a && decide ((bits r 0).val = (bits r 1).val)) (b && decide ((bits r 1).val = (bits r 2).val)))

def a227259_sig : List Symbol → Row → Bool → Bool → Bool
  | [] => a227259_ok
  | x :: w => a227259_step x (a227259_sig w)

/-- `w` is the threshold word of some rows starting with `r`, ordered, with the flagged column
comparisons holding. -/
def a227259_Feas (w : List Symbol) (r : Row) (a b : Bool) : Prop :=
  ∃ rs : List Row, rs.length = w.length ∧ rowsOrdered (r :: rs) ∧ thresholds (r :: rs) = w ∧
    (a = true → lexLE (column (r :: rs) 0) (column (r :: rs) 1)) ∧
    (b = true → lexLE (column (r :: rs) 1) (column (r :: rs) 2))

theorem a227259_ok_iff (r : Row) (a b : Bool) :
    a227259_ok r a b = true ↔ ((a = true → (bits r 0).val ≤ (bits r 1).val) ∧
      (b = true → (bits r 1).val ≤ (bits r 2).val)) := by
  cases a <;> cases b <;> simp [a227259_ok]

theorem a227259_step_iff (x : Symbol) (σ : Row → Bool → Bool → Bool) (r : Row) (a b : Bool) :
    a227259_step x σ r a b = true ↔ a227259_ok r a b = true ∧ ∃ s : Row, r ≤ s ∧ label r s = x ∧
      σ s (a && decide ((bits r 0).val = (bits r 1).val))
        (b && decide ((bits r 1).val = (bits r 2).val)) = true := by
  simp only [a227259_step, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, and_assoc]

theorem a227259_feas_nil (r : Row) (a b : Bool) :
    a227259_Feas [] r a b ↔ a227259_ok r a b = true := by
  rw [a227259_ok_iff]
  constructor
  · rintro ⟨rs, hlen, -, -, ha, hb⟩
    have h0 : rs = [] := List.eq_nil_of_length_eq_zero hlen
    subst h0
    rw [a227259_column_cons, a227259_column_cons, a227259_flag] at ha hb
    exact ⟨ha.1, hb.1⟩
  · rintro ⟨ha, hb⟩
    refine ⟨[], rfl, trivial, rfl, ?_, ?_⟩
    · rw [a227259_column_cons, a227259_column_cons, a227259_flag]
      exact ⟨ha, fun _ => trivial⟩
    · rw [a227259_column_cons, a227259_column_cons, a227259_flag]
      exact ⟨hb, fun _ => trivial⟩

theorem a227259_feas_cons (x : Symbol) (w : List Symbol) (r : Row) (a b : Bool) :
    a227259_Feas (x :: w) r a b ↔ a227259_ok r a b = true ∧ ∃ s : Row, r ≤ s ∧ label r s = x ∧
      a227259_Feas w s (a && decide ((bits r 0).val = (bits r 1).val))
        (b && decide ((bits r 1).val = (bits r 2).val)) := by
  rw [a227259_ok_iff]
  constructor
  · rintro ⟨rs, hlen, hord, hthr, ha, hb⟩
    cases rs with
    | nil => simp at hlen
    | cons s rs =>
      have hord' : rowLex r s ∧ rowsOrdered (s :: rs) := hord
      have hthr' : label r s :: thresholds (s :: rs) = x :: w := hthr
      obtain ⟨hl, ht⟩ := List.cons.inj hthr'
      rw [a227259_column_cons r (s :: rs) 0, a227259_column_cons r (s :: rs) 1, a227259_flag] at ha
      rw [a227259_column_cons r (s :: rs) 1, a227259_column_cons r (s :: rs) 2, a227259_flag] at hb
      refine ⟨⟨ha.1, hb.1⟩, s, (a227259_rowLex_iff r s).1 hord'.1, hl, rs, ?_, hord'.2, ht, ha.2, hb.2⟩
      simpa using hlen
  · rintro ⟨⟨ha, hb⟩, s, hrs, hl, rs, hlen, hord, hthr, ha', hb'⟩
    refine ⟨s :: rs, by simp [hlen], ⟨(a227259_rowLex_iff r s).2 hrs, hord⟩, ?_, ?_, ?_⟩
    · show label r s :: thresholds (s :: rs) = x :: w
      rw [hl, hthr]
    · rw [a227259_column_cons r (s :: rs) 0, a227259_column_cons r (s :: rs) 1, a227259_flag]
      exact ⟨ha, ha'⟩
    · rw [a227259_column_cons r (s :: rs) 1, a227259_column_cons r (s :: rs) 2, a227259_flag]
      exact ⟨hb, hb'⟩

theorem a227259_feas_iff : ∀ (w : List Symbol) (r : Row) (a b : Bool),
    a227259_Feas w r a b ↔ a227259_sig w r a b = true
  | [], r, a, b => by rw [a227259_feas_nil]; exact Iff.rfl
  | x :: w, r, a, b => by
    rw [a227259_feas_cons]
    show _ ↔ a227259_step x (a227259_sig w) r a b = true
    rw [a227259_step_iff]
    simp only [a227259_feas_iff w]

theorem a227259_image_iff (w : List Symbol) :
    actualImage w ↔ ∃ r : Row, a227259_sig w r true true = true := by
  constructor
  · rintro ⟨rs, hlen, hord, hcol, hthr⟩
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      exact ⟨r, (a227259_feas_iff w r true true).1
        ⟨rs, by simpa using hlen, hord, hthr, fun _ => hcol.1, fun _ => hcol.2⟩⟩
  · rintro ⟨r, h⟩
    obtain ⟨rs, hlen, hord, hthr, ha, hb⟩ := (a227259_feas_iff w r true true).2 h
    exact ⟨r :: rs, by simp [hlen], hord, ⟨ha rfl, hb rfl⟩, hthr⟩

/-! ### The 16 reachable signatures -/

def a227259_dec (m : ℕ) (r : Row) (a b : Bool) : Bool :=
  m.testBit (4 * r.val + 2 * a.toNat + b.toNat)

def a227259_tbl : Fin 16 → ℕ := ![4113823231, 4113626368, 87229696, 62960, 3405311, 3343871, 20480, 87098624, 61440, 3405303, 0, 1535, 22000, 5, 3364343, 15]

def a227259_Ttab : Fin 16 → Fin 4 → Fin 16 :=
  ![![1, 2, 3, 4], ![1, 2, 3, 5], ![6, 7, 8, 9], ![10, 10, 3, 11], ![10, 10, 3, 4], ![10, 10, 8, 4], ![10, 10, 12, 13], ![6, 7, 8, 14], ![10, 10, 3, 15], ![10, 10, 3, 4], ![10, 10, 10, 10], ![10, 10, 10, 11], ![10, 10, 12, 11], ![10, 10, 10, 13], ![10, 10, 3, 4], ![10, 10, 10, 15]]

def a227259_T (x : Symbol) (q : Fin 16) : Fin 16 := a227259_Ttab q x

def a227259_run : List Symbol → Fin 16
  | [] => 0
  | x :: w => a227259_T x (a227259_run w)

theorem a227259_tbl_base : ∀ (r : Row) (a b : Bool), a227259_ok r a b = a227259_dec (a227259_tbl 0) r a b := by
  decide +kernel

theorem a227259_tbl_step : ∀ (q : Fin 16) (x : Symbol) (r : Row) (a b : Bool),
    a227259_step x (a227259_dec (a227259_tbl q)) r a b = a227259_dec (a227259_tbl (a227259_T x q)) r a b := by
  decide +kernel

theorem a227259_sig_run : ∀ w : List Symbol, a227259_sig w = a227259_dec (a227259_tbl (a227259_run w))
  | [] => by funext r a b; exact a227259_tbl_base r a b
  | x :: w => by
    funext r a b
    show a227259_step x (a227259_sig w) r a b = _
    rw [a227259_sig_run w]
    exact a227259_tbl_step _ x r a b

def a227259_acc (q : Fin 16) : Bool :=
  (List.finRange 8).any fun r => a227259_dec (a227259_tbl q) r true true

theorem a227259_image_acc (w : List Symbol) : actualImage w ↔ a227259_acc (a227259_run w) = true := by
  rw [a227259_image_iff, a227259_sig_run]
  simp [a227259_acc, List.any_eq_true, List.mem_finRange]

theorem a227259_acc_tab : ∀ q : Fin 16, a227259_acc q = ![true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true] q := by
  decide +kernel

/-! ### Counting words by automaton state -/

def a227259_cnt {α Q : Type} [Fintype α] [DecidableEq Q] (run : List α → Q) (n : ℕ) (q : Q) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → α => run (List.ofFn w) = q)).card

theorem a227259_cnt_zero {α Q : Type} [Fintype α] [DecidableEq Q] (run : List α → Q) (q : Q) :
    a227259_cnt run 0 q = if run [] = q then 1 else 0 := by
  unfold a227259_cnt
  rw [Finset.card_filter, Fintype.sum_unique]
  simp

theorem a227259_card_bool {β Q : Type} [Fintype β] [Fintype Q] [DecidableEq Q] (f : β → Q) (P : Q → Bool) :
    (Finset.univ.filter (fun b => P (f b) = true)).card =
      ∑ q, if P q = true then (Finset.univ.filter (fun b => f b = q)).card else 0 := by
  simp only [Finset.card_filter]
  have h : ∀ b, (if P (f b) = true then 1 else 0) =
      ∑ q, if f b = q then (if P q = true then 1 else 0) else 0 := by
    intro b
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : P q = true <;> simp [hq]

theorem a227259_count_succ {α Q : Type} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    (T : α → Q → Q) (run : List α → Q) (hrun : ∀ x w, run (x :: w) = T x (run w)) (n : ℕ) (q : Q) :
    a227259_cnt run (n + 1) q =
      ∑ p, (Finset.univ.filter (fun x => T x p = q)).card * a227259_cnt run n p := by
  unfold a227259_cnt
  have e : (Finset.univ.filter (fun w : Fin (n + 1) → α => run (List.ofFn w) = q)).card =
      ∑ x : α, (Finset.univ.filter (fun w : Fin n → α => T x (run (List.ofFn w)) = q)).card := by
    simp only [Finset.card_filter]
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, hrun]
  have e2 : ∀ x : α, (Finset.univ.filter (fun w : Fin n → α => T x (run (List.ofFn w)) = q)).card =
      ∑ p, if T x p = q then (Finset.univ.filter (fun w : Fin n → α => run (List.ofFn w) = p)).card else 0 := by
    intro x
    have h := a227259_card_bool (fun w : Fin n → α => run (List.ofFn w)) (fun p => decide (T x p = q))
    simpa only [decide_eq_true_eq] using h
  rw [e, Finset.sum_congr rfl (fun x _ => e2 x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  generalize (Finset.univ.filter (fun w : Fin n → α => run (List.ofFn w) = p)).card = C
  rw [Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-! ### The threshold-word automaton: counts -/

def a227259_vstep (v : Fin 16 → ℕ) : Fin 16 → ℕ :=
  ![0, v 0 + v 1, v 0 + v 1, v 0 + v 1 + v 3 + v 4 + v 8 + v 9 + v 14, v 0 + v 4 + v 5 + v 9 + v 14, v 1, v 2 + v 7, v 2 + v 7, v 2 + v 5 + v 7, v 2, v 3 + v 3 + v 4 + v 4 + v 5 + v 5 + v 6 + v 6 + v 8 + v 8 + v 9 + v 9 + v 10 + v 10 + v 10 + v 10 + v 11 + v 11 + v 11 + v 12 + v 12 + v 13 + v 13 + v 13 + v 14 + v 14 + v 15 + v 15 + v 15, v 3 + v 11 + v 12, v 6 + v 12, v 6 + v 13, v 7, v 8 + v 15]

def a227259_vec : ℕ → Fin 16 → ℕ
  | 0 => fun q => if q = 0 then 1 else 0
  | n + 1 => a227259_vstep (a227259_vec n)

def a227259_Mtab : Fin 16 → Fin 16 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 4, 3, 2, 3, 2, 3], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]]

theorem a227259_M_eq : ∀ q p : Fin 16,
    (Finset.univ.filter (fun x => a227259_T x p = q)).card = a227259_Mtab q p := by
  decide +kernel

theorem a227259_vstep_eq (v : Fin 16 → ℕ) (q : Fin 16) :
    ∑ p, (Finset.univ.filter (fun x => a227259_T x p = q)).card * v p = a227259_vstep v q := by
  simp only [a227259_M_eq]
  fin_cases q <;> simp [Fin.sum_univ_succ, a227259_Mtab, a227259_vstep] <;> omega

theorem a227259_cnt_vec : ∀ n q, a227259_cnt a227259_run n q = a227259_vec n q
  | 0, q => by
    rw [a227259_cnt_zero]
    show (if (0 : Fin 16) = q then 1 else 0) = if q = 0 then 1 else 0
    by_cases h : q = 0 <;> simp [h, eq_comm]
  | n + 1, q => by
    rw [a227259_count_succ a227259_T a227259_run (fun _ _ => rfl) n q]
    simp only [a227259_cnt_vec n]
    exact a227259_vstep_eq _ q

theorem a227259_array (n : ℕ) :
    arrayCount n = ∑ q, if a227259_acc q = true then a227259_vec n q else 0 := by
  have h1 : arrayCount n = (Finset.univ.filter
      (fun w : Fin n → Symbol => a227259_acc (a227259_run (List.ofFn w)) = true)).card := by
    unfold arrayCount
    classical
    congr 1
    exact Finset.filter_congr (fun w _ => a227259_image_acc (List.ofFn w))
  rw [h1, a227259_card_bool (fun w : Fin n → Symbol => a227259_run (List.ofFn w)) a227259_acc]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← a227259_cnt_vec]
  rfl

/-! ### The ternary side: digit sum capped at 5 -/

def a227259_TT (x : Fin 3) (s : Fin 6) : Fin 6 := ⟨min 5 (x.val + s.val), by omega⟩

def a227259_runT : List (Fin 3) → Fin 6
  | [] => 0
  | x :: l => a227259_TT x (a227259_runT l)

theorem a227259_runT_val : ∀ l : List (Fin 3), (a227259_runT l).val = min 5 (l.map Fin.val).sum
  | [] => rfl
  | x :: l => by
    have ih := a227259_runT_val l
    show min 5 (x.val + (a227259_runT l).val) = _
    rw [ih, List.map_cons, List.sum_cons]
    omega

def a227259_PT (s : Fin 6) : Bool := decide (s.val ≤ 4)

def a227259_vstepT (v : Fin 6 → ℕ) : Fin 6 → ℕ :=
  ![v 0, v 0 + v 1, v 0 + v 1 + v 2, v 1 + v 2 + v 3, v 2 + v 3 + v 4, v 3 + v 4 + v 4 + v 5 + v 5 + v 5]

def a227259_vecT : ℕ → Fin 6 → ℕ
  | 0 => fun s => if s = 0 then 1 else 0
  | n + 1 => a227259_vstepT (a227259_vecT n)

def a227259_MtabT : Fin 6 → Fin 6 → ℕ :=
  ![![1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 1, 0, 0, 0], ![0, 1, 1, 1, 0, 0], ![0, 0, 1, 1, 1, 0], ![0, 0, 0, 1, 2, 3]]

theorem a227259_MT_eq : ∀ s p : Fin 6,
    (Finset.univ.filter (fun x => a227259_TT x p = s)).card = a227259_MtabT s p := by
  decide +kernel

theorem a227259_vstepT_eq (v : Fin 6 → ℕ) (s : Fin 6) :
    ∑ p, (Finset.univ.filter (fun x => a227259_TT x p = s)).card * v p = a227259_vstepT v s := by
  simp only [a227259_MT_eq]
  fin_cases s <;> simp [Fin.sum_univ_succ, a227259_MtabT, a227259_vstepT] <;> omega

theorem a227259_cntT_vec : ∀ n s, a227259_cnt a227259_runT n s = a227259_vecT n s
  | 0, s => by
    rw [a227259_cnt_zero]
    show (if (0 : Fin 6) = s then 1 else 0) = if s = 0 then 1 else 0
    by_cases h : s = 0 <;> simp [h, eq_comm]
  | n + 1, s => by
    rw [a227259_count_succ a227259_TT a227259_runT (fun _ _ => rfl) n s]
    simp only [a227259_cntT_vec n]
    exact a227259_vstepT_eq _ s

theorem a227259_ternary (n : ℕ) :
    ternaryCount n = ∑ s, if a227259_PT s = true then a227259_vecT n s else 0 := by
  have h1 : ternaryCount n = (Finset.univ.filter
      (fun w : Fin n → Fin 3 => a227259_PT (a227259_runT (List.ofFn w)) = true)).card := by
    unfold ternaryCount
    congr 1
    apply Finset.filter_congr
    intro w _
    have hs : ((List.ofFn w).map Fin.val).sum = ∑ i, (w i).val := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    simp only [a227259_PT, decide_eq_true_eq, a227259_runT_val, hs]
    omega
  rw [h1, a227259_card_bool (fun w : Fin n → Fin 3 => a227259_runT (List.ofFn w)) a227259_PT]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← a227259_cntT_vec]
  rfl

/-! ### Closed forms -/

theorem a227259_vs0 (n : ℕ) : a227259_vec (n + 1) 0 = 0 := rfl
theorem a227259_vs1 (n : ℕ) : a227259_vec (n + 1) 1 = a227259_vec n 0 + a227259_vec n 1 := rfl
theorem a227259_vs2 (n : ℕ) : a227259_vec (n + 1) 2 = a227259_vec n 0 + a227259_vec n 1 := rfl
theorem a227259_vs3 (n : ℕ) : a227259_vec (n + 1) 3 = a227259_vec n 0 + a227259_vec n 1 + a227259_vec n 3 + a227259_vec n 4 + a227259_vec n 8 + a227259_vec n 9 + a227259_vec n 14 := rfl
theorem a227259_vs4 (n : ℕ) : a227259_vec (n + 1) 4 = a227259_vec n 0 + a227259_vec n 4 + a227259_vec n 5 + a227259_vec n 9 + a227259_vec n 14 := rfl
theorem a227259_vs5 (n : ℕ) : a227259_vec (n + 1) 5 = a227259_vec n 1 := rfl
theorem a227259_vs6 (n : ℕ) : a227259_vec (n + 1) 6 = a227259_vec n 2 + a227259_vec n 7 := rfl
theorem a227259_vs7 (n : ℕ) : a227259_vec (n + 1) 7 = a227259_vec n 2 + a227259_vec n 7 := rfl
theorem a227259_vs8 (n : ℕ) : a227259_vec (n + 1) 8 = a227259_vec n 2 + a227259_vec n 5 + a227259_vec n 7 := rfl
theorem a227259_vs9 (n : ℕ) : a227259_vec (n + 1) 9 = a227259_vec n 2 := rfl
theorem a227259_vs11 (n : ℕ) : a227259_vec (n + 1) 11 = a227259_vec n 3 + a227259_vec n 11 + a227259_vec n 12 := rfl
theorem a227259_vs12 (n : ℕ) : a227259_vec (n + 1) 12 = a227259_vec n 6 + a227259_vec n 12 := rfl
theorem a227259_vs14 (n : ℕ) : a227259_vec (n + 1) 14 = a227259_vec n 7 := rfl
theorem a227259_vs15 (n : ℕ) : a227259_vec (n + 1) 15 = a227259_vec n 8 + a227259_vec n 15 := rfl
theorem a227259_vsT0 (n : ℕ) : a227259_vecT (n + 1) 0 = a227259_vecT n 0 := rfl
theorem a227259_vsT1 (n : ℕ) : a227259_vecT (n + 1) 1 = a227259_vecT n 0 + a227259_vecT n 1 := rfl
theorem a227259_vsT2 (n : ℕ) : a227259_vecT (n + 1) 2 = a227259_vecT n 0 + a227259_vecT n 1 + a227259_vecT n 2 := rfl
theorem a227259_vsT3 (n : ℕ) : a227259_vecT (n + 1) 3 = a227259_vecT n 1 + a227259_vecT n 2 + a227259_vecT n 3 := rfl
theorem a227259_vsT4 (n : ℕ) : a227259_vecT (n + 1) 4 = a227259_vecT n 2 + a227259_vecT n 3 + a227259_vecT n 4 := rfl

def a227259_P0 (n : ℚ) : ℚ := (0) / 24
def a227259_P1 (n : ℚ) : ℚ := ((24 : ℚ) * 1) / 24
def a227259_P2 (n : ℚ) : ℚ := ((24 : ℚ) * 1) / 24
def a227259_P3 (n : ℚ) : ℚ := ((-16 : ℚ) * n + (12 : ℚ) * n ^ 2 + (4 : ℚ) * n ^ 3) / 24
def a227259_P4 (n : ℚ) : ℚ := ((-12 : ℚ) * n + (12 : ℚ) * n ^ 2) / 24
def a227259_P5 (n : ℚ) : ℚ := ((24 : ℚ) * 1) / 24
def a227259_P6 (n : ℚ) : ℚ := ((-24 : ℚ) * 1 + (24 : ℚ) * n) / 24
def a227259_P7 (n : ℚ) : ℚ := ((-24 : ℚ) * 1 + (24 : ℚ) * n) / 24
def a227259_P8 (n : ℚ) : ℚ := ((24 : ℚ) * n) / 24
def a227259_P9 (n : ℚ) : ℚ := ((24 : ℚ) * 1) / 24
def a227259_P11 (n : ℚ) : ℚ := ((24 : ℚ) * 1 + (54 : ℚ) * n + (-37 : ℚ) * n ^ 2 + (6 : ℚ) * n ^ 3 + (1 : ℚ) * n ^ 4) / 24
def a227259_P12 (n : ℚ) : ℚ := ((24 : ℚ) * 1 + (-36 : ℚ) * n + (12 : ℚ) * n ^ 2) / 24
def a227259_P14 (n : ℚ) : ℚ := ((-48 : ℚ) * 1 + (24 : ℚ) * n) / 24
def a227259_P15 (n : ℚ) : ℚ := ((-48 : ℚ) * 1 + (-12 : ℚ) * n + (12 : ℚ) * n ^ 2) / 24
def a227259_Q0 (n : ℚ) : ℚ := ((24 : ℚ) * 1) / 24
def a227259_Q1 (n : ℚ) : ℚ := ((24 : ℚ) * n) / 24
def a227259_Q2 (n : ℚ) : ℚ := ((12 : ℚ) * n + (12 : ℚ) * n ^ 2) / 24
def a227259_Q3 (n : ℚ) : ℚ := ((-16 : ℚ) * n + (12 : ℚ) * n ^ 2 + (4 : ℚ) * n ^ 3) / 24
def a227259_Q4 (n : ℚ) : ℚ := ((6 : ℚ) * n + (-13 : ℚ) * n ^ 2 + (6 : ℚ) * n ^ 3 + (1 : ℚ) * n ^ 4) / 24

theorem a227259_closed (m : ℕ) :
    (a227259_vec (m + 3) 0 : ℚ) = a227259_P0 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 1 : ℚ) = a227259_P1 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 2 : ℚ) = a227259_P2 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 3 : ℚ) = a227259_P3 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 4 : ℚ) = a227259_P4 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 5 : ℚ) = a227259_P5 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 6 : ℚ) = a227259_P6 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 7 : ℚ) = a227259_P7 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 8 : ℚ) = a227259_P8 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 9 : ℚ) = a227259_P9 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 11 : ℚ) = a227259_P11 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 12 : ℚ) = a227259_P12 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 14 : ℚ) = a227259_P14 ((m : ℚ) + 3) ∧
    (a227259_vec (m + 3) 15 : ℚ) = a227259_P15 ((m : ℚ) + 3) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show a227259_vec (0 + 3) 0 = 0 by decide]; norm_num [a227259_P0]
    · rw [show a227259_vec (0 + 3) 1 = 1 by decide]; norm_num [a227259_P1]
    · rw [show a227259_vec (0 + 3) 2 = 1 by decide]; norm_num [a227259_P2]
    · rw [show a227259_vec (0 + 3) 3 = 7 by decide]; norm_num [a227259_P3]
    · rw [show a227259_vec (0 + 3) 4 = 3 by decide]; norm_num [a227259_P4]
    · rw [show a227259_vec (0 + 3) 5 = 1 by decide]; norm_num [a227259_P5]
    · rw [show a227259_vec (0 + 3) 6 = 2 by decide]; norm_num [a227259_P6]
    · rw [show a227259_vec (0 + 3) 7 = 2 by decide]; norm_num [a227259_P7]
    · rw [show a227259_vec (0 + 3) 8 = 3 by decide]; norm_num [a227259_P8]
    · rw [show a227259_vec (0 + 3) 9 = 1 by decide]; norm_num [a227259_P9]
    · rw [show a227259_vec (0 + 3) 11 = 4 by decide]; norm_num [a227259_P11]
    · rw [show a227259_vec (0 + 3) 12 = 1 by decide]; norm_num [a227259_P12]
    · rw [show a227259_vec (0 + 3) 14 = 1 by decide]; norm_num [a227259_P14]
    · rw [show a227259_vec (0 + 3) 15 = 1 by decide]; norm_num [a227259_P15]
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h14, h15⟩ := ih
    rw [show m + 1 + 3 = (m + 3) + 1 by ring]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a227259_vs0]; push_cast; simp only [a227259_P0] <;> push_cast <;> ring
    · rw [a227259_vs1]; push_cast; simp only [a227259_P1, h0, h1, a227259_P0] <;> push_cast <;> ring
    · rw [a227259_vs2]; push_cast; simp only [a227259_P2, h0, h1, a227259_P0, a227259_P1] <;> push_cast <;> ring
    · rw [a227259_vs3]; push_cast; simp only [a227259_P3, h0, h1, h3, h4, h8, h9, h14, a227259_P0, a227259_P1, a227259_P4, a227259_P8, a227259_P9, a227259_P14] <;> push_cast <;> ring
    · rw [a227259_vs4]; push_cast; simp only [a227259_P4, h0, h4, h5, h9, h14, a227259_P0, a227259_P5, a227259_P9, a227259_P14] <;> push_cast <;> ring
    · rw [a227259_vs5]; push_cast; simp only [a227259_P5, h1, a227259_P1] <;> push_cast <;> ring
    · rw [a227259_vs6]; push_cast; simp only [a227259_P6, h2, h7, a227259_P2, a227259_P7] <;> push_cast <;> ring
    · rw [a227259_vs7]; push_cast; simp only [a227259_P7, h2, h7, a227259_P2] <;> push_cast <;> ring
    · rw [a227259_vs8]; push_cast; simp only [a227259_P8, h2, h5, h7, a227259_P2, a227259_P5, a227259_P7] <;> push_cast <;> ring
    · rw [a227259_vs9]; push_cast; simp only [a227259_P9, h2, a227259_P2] <;> push_cast <;> ring
    · rw [a227259_vs11]; push_cast; simp only [a227259_P11, h3, h11, h12, a227259_P3, a227259_P12] <;> push_cast <;> ring
    · rw [a227259_vs12]; push_cast; simp only [a227259_P12, h6, h12, a227259_P6] <;> push_cast <;> ring
    · rw [a227259_vs14]; push_cast; simp only [a227259_P14, h7, a227259_P7] <;> push_cast <;> ring
    · rw [a227259_vs15]; push_cast; simp only [a227259_P15, h8, h15, a227259_P8] <;> push_cast <;> ring

theorem a227259_closedT (n : ℕ) :
    (a227259_vecT n 0 : ℚ) = a227259_Q0 (n : ℚ) ∧
    (a227259_vecT n 1 : ℚ) = a227259_Q1 (n : ℚ) ∧
    (a227259_vecT n 2 : ℚ) = a227259_Q2 (n : ℚ) ∧
    (a227259_vecT n 3 : ℚ) = a227259_Q3 (n : ℚ) ∧
    (a227259_vecT n 4 : ℚ) = a227259_Q4 (n : ℚ) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [a227259_vecT, a227259_Q0, a227259_Q1, a227259_Q2, a227259_Q3, a227259_Q4]
  | succ n ih =>
    obtain ⟨t0, t1, t2, t3, t4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [a227259_vsT0]; push_cast; simp only [a227259_Q0, t0] <;> push_cast <;> ring
    · rw [a227259_vsT1]; push_cast; simp only [a227259_Q1, t0, t1, a227259_Q0] <;> push_cast <;> ring
    · rw [a227259_vsT2]; push_cast; simp only [a227259_Q2, t0, t1, t2, a227259_Q0, a227259_Q1] <;> push_cast <;> ring
    · rw [a227259_vsT3]; push_cast; simp only [a227259_Q3, t1, t2, t3, a227259_Q1, a227259_Q2] <;> push_cast <;> ring
    · rw [a227259_vsT4]; push_cast; simp only [a227259_Q4, t2, t3, t4, a227259_Q2, a227259_Q3] <;> push_cast <;> ring

theorem a227259_sumA (v : Fin 16 → ℕ) :
    (∑ q, if a227259_acc q = true then v q else 0) = v 0 + v 1 + v 3 + v 4 + v 5 + v 8 + v 9 + v 11 + v 12 + v 14 + v 15 := by
  rw [← Finset.sum_filter]
  have hS : Finset.univ.filter (fun q => a227259_acc q = true) = ({0, 1, 3, 4, 5, 8, 9, 11, 12, 14, 15} : Finset (Fin 16)) := by
    decide +kernel
  rw [hS]
  simp [Finset.sum_insert]
  omega

theorem a227259_sumT (v : Fin 6 → ℕ) :
    (∑ s, if a227259_PT s = true then v s else 0) = v 0 + v 1 + v 2 + v 3 + v 4 := by
  rw [← Finset.sum_filter]
  have hS : Finset.univ.filter (fun s => a227259_PT s = true) = ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by
    decide +kernel
  rw [hS]
  simp [Finset.sum_insert]
  omega

theorem OMA.solution : OMA.R_oeis_a227259_R1.H1 := by
  intro n hn
  rw [a227259_array, a227259_ternary]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [a227259_sumA, a227259_sumT]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h14, h15⟩ := a227259_closed m
    obtain ⟨t0, t1, t2, t3, t4⟩ := a227259_closedT (m + 3)
    have key : ((a227259_vec (m + 3) 0 + a227259_vec (m + 3) 1 + a227259_vec (m + 3) 3 + a227259_vec (m + 3) 4 + a227259_vec (m + 3) 5 + a227259_vec (m + 3) 8 + a227259_vec (m + 3) 9 + a227259_vec (m + 3) 11 + a227259_vec (m + 3) 12 + a227259_vec (m + 3) 14 + a227259_vec (m + 3) 15 : ℕ) : ℚ) =
        ((a227259_vecT (m + 3) 0 + a227259_vecT (m + 3) 1 + a227259_vecT (m + 3) 2 + a227259_vecT (m + 3) 3 + a227259_vecT (m + 3) 4 : ℕ) : ℚ) := by
      push_cast
      rw [h0, h1, h3, h4, h5, h8, h9, h11, h12, h14, h15, t0, t1, t2, t3, t4]
      simp only [a227259_P0, a227259_P1, a227259_P3, a227259_P4, a227259_P5, a227259_P8, a227259_P9, a227259_P11, a227259_P12, a227259_P14, a227259_P15, a227259_Q0, a227259_Q1, a227259_Q2, a227259_Q3, a227259_Q4]
      push_cast
      ring
    exact_mod_cast key
