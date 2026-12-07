import OMAReductions.R_oeis_a330996_R1

/-! Step oeis-a330996.R1.H3: the finite data of the ratio comparison, namely
`p n * q (n + 1) ≤ p (n + 1) * q n` for `5 < n < 91`, `12 q m ≤ 11 q (m + 1)` for `2 ≤ m ≤ 32`,
`m ≠ 3`, `11 q 92 ≤ 12 q 91`, and `q 0, ..., q 6`.

We count partitions of `n` with all parts `≤ k` (`cP n k`) and those with distinct parts `≤ k`
(`cQ n k`). Splitting off one part equal to `k + 1` gives
`cP (m + (k + 1)) (k + 1) = cP (m + (k + 1)) k + cP m (k + 1)` and
`cQ (m + (k + 1)) (k + 1) = cQ (m + (k + 1)) k + cQ m k`. The kernel then builds the tables
row by row up to `k = 92` and checks the inequalities on them. -/

namespace A330996Data

open OMA.S_oeis_a330996 Finset

/-- Partitions of `n` with all parts at most `k`. -/
noncomputable def cP (n k : ℕ) : ℕ := #{π : n.Partition | ∀ i ∈ π.parts, i ≤ k}

/-- Partitions of `n` into distinct parts, all at most `k`. -/
noncomputable def cQ (n k : ℕ) : ℕ := #{π : n.Partition | π.parts.Nodup ∧ ∀ i ∈ π.parts, i ≤ k}

/-- Partitions of `m + a` satisfying `P` and containing the part `a` correspond to partitions of
`m` satisfying `Q`, when `P (a :: s) ↔ Q s`. -/
private theorem card_with_part {m a : ℕ} (ha : 0 < a) (P Q : Multiset ℕ → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ s, P (a ::ₘ s) ↔ Q s) :
    #{π : (m + a).Partition | P π.parts ∧ a ∈ π.parts} = #{σ : m.Partition | Q σ.parts} := by
  symm
  refine Finset.card_bij' (fun σ _ => (⟨a ::ₘ σ.parts, fun {i} hi => ?_, ?_⟩ : (m + a).Partition))
    (fun π hπ => (⟨π.parts.erase a, fun {i} hi => π.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩ :
      m.Partition)) ?_ ?_ ?_ ?_
  · rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact ha
    · exact σ.parts_pos hi
  · rw [Multiset.sum_cons, σ.parts_sum, add_comm]
  · have hmem : a ∈ π.parts := (Finset.mem_filter.mp hπ).2.2
    have h := Multiset.sum_erase hmem
    rw [π.parts_sum] at h
    omega
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨(hPQ _).mpr hσ, Multiset.mem_cons_self _ _⟩
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [← hPQ, Multiset.cons_erase hπ.2]
    exact hπ.1
  · intro σ _
    exact Nat.Partition.ext (Multiset.erase_cons_head _ _)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact Nat.Partition.ext (Multiset.cons_erase hπ.2)

private theorem part_le_sum {n : ℕ} (π : n.Partition) {i : ℕ} (hi : i ∈ π.parts) : i ≤ n := by
  rw [← π.parts_sum]
  exact Multiset.le_sum_of_mem hi

private theorem cP_succ (m k : ℕ) :
    cP (m + (k + 1)) (k + 1) = cP (m + (k + 1)) k + cP m (k + 1) := by
  unfold cP
  rw [← Finset.card_filter_add_card_filter_not (fun π => k + 1 ∈ π.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro π _
    constructor
    · rintro ⟨h1, h2⟩ i hi
      have := h1 i hi
      have : i ≠ k + 1 := fun e => h2 (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => (h i hi).trans (Nat.le_succ k), fun hk => by have := h _ hk; omega⟩
  · exact card_with_part (Nat.succ_pos k) (fun s => ∀ i ∈ s, i ≤ k + 1)
      (fun s => ∀ i ∈ s, i ≤ k + 1) (fun s => by
        simp only [Multiset.forall_mem_cons, le_refl, true_and])

private theorem cQ_succ (m k : ℕ) :
    cQ (m + (k + 1)) (k + 1) = cQ (m + (k + 1)) k + cQ m k := by
  unfold cQ
  rw [← Finset.card_filter_add_card_filter_not (fun π => k + 1 ∈ π.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    apply Finset.filter_congr
    intro π _
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun i hi => ?_⟩
      have := h1 i hi
      have : i ≠ k + 1 := fun e => h2 (e ▸ hi)
      omega
    · rintro ⟨h0, h⟩
      exact ⟨⟨h0, fun i hi => (h i hi).trans (Nat.le_succ k)⟩, fun hk => by have := h _ hk; omega⟩
  · refine card_with_part (Nat.succ_pos k) (fun s => s.Nodup ∧ ∀ i ∈ s, i ≤ k + 1)
      (fun s => s.Nodup ∧ ∀ i ∈ s, i ≤ k) (fun s => ?_)
    simp only [Multiset.nodup_cons, Multiset.forall_mem_cons, le_refl, true_and]
    constructor
    · rintro ⟨⟨hn, hs⟩, h⟩
      refine ⟨hs, fun i hi => ?_⟩
      have := h i hi
      have : i ≠ k + 1 := fun e => hn (by subst e; exact hi)
      omega
    · rintro ⟨hs, h⟩
      exact ⟨⟨fun hk => by have := h _ hk; omega, hs⟩, fun i hi => (h i hi).trans (Nat.le_succ k)⟩

private theorem cP_zero (n : ℕ) : cP n 0 = if n = 0 then 1 else 0 := by
  unfold cP
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    exact ⟨default, by ext π; simp [Unique.eq_default π]⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    have : π.parts = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => by
      have := hπ i hi; have := π.parts_pos hi; omega)
    have hs := π.parts_sum
    rw [this, Multiset.sum_zero] at hs
    exact h hs.symm

private theorem cQ_zero (n : ℕ) : cQ n 0 = if n = 0 then 1 else 0 := by
  unfold cQ
  split_ifs with h
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨default, ?_⟩
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Unique.eq_default π, iff_true]
    have : (default : (0 : ℕ).Partition).parts = 0 := by
      have hs := (default : (0 : ℕ).Partition).parts_sum
      exact Multiset.eq_zero_of_forall_notMem (fun i hi => by
        have := part_le_sum default hi; have := (default : (0 : ℕ).Partition).parts_pos hi; omega)
    rw [this]
    exact ⟨Multiset.nodup_zero, fun i hi => absurd hi (Multiset.notMem_zero i)⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    have : π.parts = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi => by
      have := hπ.2 i hi; have := π.parts_pos hi; omega)
    have hs := π.parts_sum
    rw [this, Multiset.sum_zero] at hs
    exact h hs.symm

private theorem cP_of_le {n k : ℕ} (h : n ≤ k) : cP n k = p n := by
  unfold cP p
  rw [Finset.filter_true_of_mem (fun π _ i hi => (part_le_sum π hi).trans h), Finset.card_univ]

private theorem cQ_of_le {n k : ℕ} (h : n ≤ k) : cQ n k = q n := by
  unfold cQ q Nat.Partition.distincts
  congr 1
  apply Finset.filter_congr
  intro π _
  exact ⟨fun h' => h'.1, fun h' => ⟨h', fun i hi => (part_le_sum π hi).trans h⟩⟩

private theorem cP_rec (k i : ℕ) :
    cP i (k + 1) = cP i k + (if k + 1 ≤ i then cP (i - (k + 1)) (k + 1) else 0) := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + (k + 1) := ⟨i - (k + 1), by omega⟩
    rw [Nat.add_sub_cancel, cP_succ]
  · rw [cP_of_le (by omega), cP_of_le (by omega), Nat.add_zero]

private theorem cQ_rec (k i : ℕ) :
    cQ i (k + 1) = cQ i k + (if k + 1 ≤ i then cQ (i - (k + 1)) k else 0) := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + (k + 1) := ⟨i - (k + 1), by omega⟩
    rw [Nat.add_sub_cancel, cQ_succ]
  · rw [cQ_of_le (by omega), cQ_of_le (by omega), Nat.add_zero]

/-! The row update for `cP` runs in linear time with a two-list queue; `pop`, `scan` and their
lemmas follow the finite partition tables of the merged proof `proofs/mo-479729.lean`. -/

abbrev Row := List ℕ

/-- Take the next queued value. -/
def pop : Row → Row → ℕ × Row × Row
  | x :: xs, back => (x, xs, back)
  | [], back => (back.reverse.headD 0, back.reverse.tail, [])

private theorem pop_spec (front back : Row) (nonempty : front ++ back.reverse ≠ []) :
    front ++ back.reverse = (pop front back).1 :: ((pop front back).2.1 ++ (pop front back).2.2.reverse) := by
  cases front with
  | cons => rfl
  | nil =>
    simp only [pop, List.nil_append, List.reverse_nil, List.append_nil] at nonempty ⊢
    cases e : back.reverse with
    | nil => contradiction
    | cons => rfl

/-- `scan source front back`: each output is the source entry plus the entry `k` places earlier
in the output (the queue starts with `k` zeros). -/
def scan : Row → Row → Row → Row
  | [], _, _ => []
  | a :: as, front, back =>
    let (x, rest, pending) := pop front back
    let y := a + x
    y :: scan as rest (y :: pending)

private theorem length_scan (source front back : Row) :
    (scan source front back).length = source.length := by
  induction source generalizing front back with
  | nil => rfl
  | cons a source ih =>
    obtain ⟨x, rest, pending, h⟩ : ∃ x rest pending, pop front back = (x, rest, pending) := by
      cases pop front back with | mk x q => cases q; exact ⟨_, _, _, rfl⟩
    simp only [scan, h, List.length_cons, ih]

private theorem scan_eq (source front back : Row) (nonempty : front ++ back.reverse ≠ []) :
    scan source front back =
      List.zipWith (· + ·) source (front ++ back.reverse ++ scan source front back) := by
  induction source generalizing front back with
  | nil => rfl
  | cons a source ih =>
    obtain ⟨x, rest, pending, h⟩ : ∃ x rest pending, pop front back = (x, rest, pending) := by
      cases pop front back with | mk x q => cases q; exact ⟨_, _, _, rfl⟩
    have e := pop_spec front back nonempty
    rw [h] at e
    change front ++ back.reverse = x :: (rest ++ pending.reverse) at e
    simp only [scan, h, e, List.cons_append, List.zipWith_cons_cons]
    congr 1
    have h' := ih rest ((a + x) :: pending) (by simp)
    simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] using h'

/-- The next row of the `cP` table. -/
def nextP (k : ℕ) (row : Row) : Row := scan row (List.replicate k 0) []

/-- The next row of the `cQ` table. -/
def nextQ (k : ℕ) (row : Row) : Row := List.zipWith (· + ·) row (List.replicate k 0 ++ row)

private theorem nextP_eq (k : ℕ) (row : Row) :
    nextP (k + 1) row = List.zipWith (· + ·) row (List.replicate (k + 1) 0 ++ nextP (k + 1) row) := by
  simpa only [nextP, List.reverse_nil, List.append_nil] using
    scan_eq row (List.replicate (k + 1) 0) [] (by simp)

private theorem nextP_length (k : ℕ) (row : Row) : (nextP k row).length = row.length :=
  length_scan _ _ _

private theorem nextQ_length (k : ℕ) (row : Row) : (nextQ k row).length = row.length := by
  simp [nextQ]

/-- `row` lists `c 0 k, c 1 k, ...`. -/
def Agrees (c : ℕ → ℕ → ℕ) (k : ℕ) (row : Row) : Prop := ∀ i (hi : i < row.length), row[i] = c i k

private theorem nextP_agrees (k : ℕ) (row : Row) (h : Agrees cP k row) :
    Agrees cP (k + 1) (nextP (k + 1) row) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have eq := nextP_eq k row
    have hi' : i < (List.zipWith (· + ·) row (List.replicate (k + 1) 0 ++ nextP (k + 1) row)).length := by
      rwa [← eq]
    rw [List.getElem_of_eq eq hi, List.getElem_zipWith, h, cP_rec]
    have hlen : i < row.length := by rw [nextP_length] at hi; exact hi
    by_cases hk : k + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simpa using hk)]
      simp only [List.length_replicate]
      rw [ih (i - (k + 1)) (by omega)]
    · rw [if_neg hk, List.getElem_append_left (by simpa using (show i < k + 1 by omega)),
        List.getElem_replicate]

private theorem nextQ_agrees (k : ℕ) (row : Row) (h : Agrees cQ k row) :
    Agrees cQ (k + 1) (nextQ (k + 1) row) := by
  intro i hi
  have hlen : i < row.length := by rw [nextQ_length] at hi; exact hi
  simp only [nextQ, List.getElem_zipWith]
  rw [h, cQ_rec]
  by_cases hk : k + 1 ≤ i
  · rw [if_pos hk, List.getElem_append_right (by simpa using hk)]
    simp only [List.length_replicate]
    rw [h (i - (k + 1)) (by omega)]
  · rw [if_neg hk, List.getElem_append_left (by simpa using (show i < k + 1 by omega)),
      List.getElem_replicate]

/-- Rows `k` of the two tables, for `n < 93`. -/
def rowP (k : ℕ) : Row := Nat.rec (1 :: List.replicate 92 0) (fun k row => nextP (k + 1) row) k

def rowQ (k : ℕ) : Row := Nat.rec (1 :: List.replicate 92 0) (fun k row => nextQ (k + 1) row) k

private theorem row0_agrees (c : ℕ → ℕ → ℕ) (hc : ∀ n, c n 0 = if n = 0 then 1 else 0) :
    Agrees c 0 (1 :: List.replicate 92 0) := by
  intro i hi
  rw [hc]
  cases i with
  | zero => rfl
  | succ i => simp only [List.getElem_cons_succ, List.getElem_replicate, Nat.add_one_ne_zero, if_false]

private theorem rowP_spec (k : ℕ) : (rowP k).length = 93 ∧ Agrees cP k (rowP k) := by
  induction k with
  | zero => exact ⟨rfl, row0_agrees cP cP_zero⟩
  | succ k ih =>
    exact ⟨(nextP_length _ _).trans ih.1, nextP_agrees k _ ih.2⟩

private theorem rowQ_spec (k : ℕ) : (rowQ k).length = 93 ∧ Agrees cQ k (rowQ k) := by
  induction k with
  | zero => exact ⟨rfl, row0_agrees cQ cQ_zero⟩
  | succ k ih =>
    exact ⟨(nextQ_length _ _).trans ih.1, nextQ_agrees k _ ih.2⟩

private theorem p_eq {n : ℕ} (hn : n < 93) : p n = (rowP 92).getD n 0 := by
  obtain ⟨hl, ha⟩ := rowP_spec 92
  rw [List.getD_eq_getElem _ _ (by omega), ha n (by omega), cP_of_le (by omega)]

private theorem q_eq {n : ℕ} (hn : n < 93) : q n = (rowQ 92).getD n 0 := by
  obtain ⟨hl, ha⟩ := rowQ_spec 92
  rw [List.getD_eq_getElem _ _ (by omega), ha n (by omega), cQ_of_le (by omega)]

private theorem check1 : ((List.range 85).all fun i =>
    Nat.ble ((rowP 92).getD (i + 6) 0 * (rowQ 92).getD (i + 7) 0)
      ((rowP 92).getD (i + 7) 0 * (rowQ 92).getD (i + 6) 0)) = true := by
  decide +kernel

private theorem check2 : ((List.range 31).all fun i =>
    Nat.beq (i + 2) 3 || Nat.ble (12 * (rowQ 92).getD (i + 2) 0) (11 * (rowQ 92).getD (i + 3) 0)) =
      true := by
  decide +kernel

private theorem check3 : Nat.ble (11 * (rowQ 92).getD 92 0) (12 * (rowQ 92).getD 91 0) = true := by
  decide +kernel

private theorem check4 : (List.range 7).map (fun i => (rowQ 92).getD i 0) = [1, 1, 1, 2, 2, 3, 4] := by
  decide +kernel

end A330996Data

open A330996Data OMA.S_oeis_a330996 in
theorem OMA.solution : OMA.R_oeis_a330996_R1.H3 := by
  refine ⟨fun n h1 h2 => ?_, fun m h1 h2 h3 => ?_, ?_, ?_⟩
  · have h := List.all_eq_true.mp check1 (n - 6) (List.mem_range.mpr (by omega))
    rw [show n - 6 + 6 = n by omega, show n - 6 + 7 = n + 1 by omega] at h
    rw [p_eq (by omega), p_eq (by omega), q_eq (by omega), q_eq (by omega)]
    exact Nat.le_of_ble_eq_true h
  · have h := List.all_eq_true.mp check2 (m - 2) (List.mem_range.mpr (by omega))
    rw [show m - 2 + 2 = m by omega, show m - 2 + 3 = m + 1 by omega] at h
    rw [q_eq (by omega), q_eq (by omega)]
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) h3
    · exact Nat.le_of_ble_eq_true h
  · rw [q_eq (by omega), q_eq (by omega)]
    exact Nat.le_of_ble_eq_true check3
  · have h := check4
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := h
    rw [q_eq (by omega), q_eq (by omega), q_eq (by omega), q_eq (by omega), q_eq (by omega),
      q_eq (by omega), q_eq (by omega)]
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
