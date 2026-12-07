import OMAReductions.R_mo_199797_R1
import Mathlib

/-!
# Error transfer for NFA growth rate approximation (mo-199797.R1.H2)

Proves `OMA.R_mo_199797_R1.H2`: from a `(3/4, 5/4)` multiplicative estimate `e` of
`wordCount B m` (where `B` retains useful states of `A` and edges inside strongly connected
components) and a `1 / (2k)`-accurate `m`-th root `z`, we have `|z - growthRate A| ≤ growthRate A / k`.

Source: https://lefttosolve.com/p/mo-199797.R1.H2
-/

open OMA.S_mo_199797

private def nfaPathAppend {α σ : Type*} {M : NFA α σ} :
    ∀ {s t u : σ} {x y : List α}, M.Path s t x → M.Path t u y → M.Path s u (x ++ y)
  | _, _, _, [], _, .nil _, q => q
  | _, _, _, _ :: _, _, .cons t s _ a x h p, q =>
    NFA.Path.cons t s _ a (x ++ _) h (nfaPathAppend p q)

private def nfaPathSplit {α σ : Type*} {M : NFA α σ} :
    ∀ {s u : σ} {w : List α}, M.Path s u w → ∀ i : ℕ, i ≤ w.length →
      Σ mid : σ, M.Path s mid (w.take i) × M.Path mid u (w.drop i)
  | s, _, [], .nil _, 0, _ => ⟨s, .nil s, .nil s⟩
  | _, _, [], .nil _, _ + 1, hi => absurd hi (by simp)
  | s, u, a :: x, .cons t _ _ _ _ h p, 0, _ => ⟨s, .nil s, .cons t s u a x h p⟩
  | _, u, a :: x, .cons t s _ _ _ h p, i + 1, hi =>
    let ⟨mid, p1, p2⟩ := nfaPathSplit p i (Nat.le_of_succ_le_succ hi)
    ⟨mid, .cons t s mid a (x.take i) h p1, p2⟩

private lemma nfaPathSplit_zero_fst {α σ : Type*} {M : NFA α σ}
    {s u : σ} {w : List α} (p : M.Path s u w) :
    (nfaPathSplit p 0 (Nat.zero_le _)).1 = s := by
  cases p <;> rfl

private lemma nfaPathSplit_len_fst {α σ : Type*} {M : NFA α σ} :
    ∀ {s u : σ} {w : List α} (p : M.Path s u w),
      (nfaPathSplit p w.length le_rfl).1 = u
  | _, _, [], .nil _ => rfl
  | _, _, _ :: _, .cons _ _ _ _ _ _ p => nfaPathSplit_len_fst p

private lemma nfaPathSplit_step {α σ : Type*} {M : NFA α σ} :
    ∀ {s u : σ} {w : List α} (p : M.Path s u w) (i : ℕ) (hi : i < w.length),
      (nfaPathSplit p (i + 1) hi).1 ∈ M.step (nfaPathSplit p i hi.le).1 w[i]
  | _, _, [], .nil _, i, hi => absurd hi (by simp)
  | _, _, _ :: _, .cons _ _ _ _ _ h p, 0, _ => by
    simpa [nfaPathSplit, nfaPathSplit_zero_fst p] using h
  | _, _, _ :: _, .cons _ _ _ _ _ _ p, i + 1, hi =>
    nfaPathSplit_step p i (Nat.lt_of_succ_lt_succ hi)

private lemma nfaPathSplit_cons_succ_fst {α σ : Type*} {M : NFA α σ}
    {t s u : σ} {a : α} {x : List α} (h : t ∈ M.step s a) (p : M.Path t u x)
    (i : ℕ) (hi : i + 1 ≤ (a :: x).length) :
    (nfaPathSplit (.cons t s u a x h p) (i + 1) hi).1 =
      (nfaPathSplit p i (Nat.le_of_succ_le_succ hi)).1 := rfl

private lemma nfaPathSplit_sub {α σ : Type*} {M : NFA α σ} :
    ∀ {s u : σ} {w : List α} (p : M.Path s u w) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length),
      Nonempty (M.Path (nfaPathSplit p i (hij.trans hj)).1 (nfaPathSplit p j hj).1 ((w.drop i).take (j - i)))
  | _, _, w, p, 0, j, _, hj => by
    rw [nfaPathSplit_zero_fst p, List.drop_zero, Nat.sub_zero]
    exact ⟨(nfaPathSplit p j hj).2.1⟩
  | _, _, [], .nil _, i + 1, _, hij, hj => by simp at hj; omega
  | _, _, a :: x, .cons t s u _ _ h p, i + 1, j + 1, hij, hj => by
    rw [nfaPathSplit_cons_succ_fst h p i _, nfaPathSplit_cons_succ_fst h p j _,
        List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
    exact nfaPathSplit_sub p i j (Nat.le_of_succ_le_succ hij) (Nat.le_of_succ_le_succ hj)
  | _, _, _ :: _, .cons _ _ _ _ _ _ _, i + 1, 0, hij, _ => absurd hij (by omega)

private lemma nfaPath_short_aux {α σ : Type*} [Fintype σ] {M : NFA α σ} :
    ∀ (k : ℕ) {s t : σ} {w : List α}, w.length ≤ k → Nonempty (M.Path s t w) →
      ∃ w' : List α, w'.length ≤ Fintype.card σ - 1 ∧ Nonempty (M.Path s t w')
  | k, s, t, w, hwk, ⟨p⟩ => by
    by_cases hlen : w.length ≤ Fintype.card σ - 1
    · exact ⟨w, hlen, ⟨p⟩⟩
    · have hcard : Fintype.card σ < w.length + 1 := by omega
      let v : Fin (w.length + 1) → σ :=
        fun i => (nfaPathSplit p i.val (Nat.lt_succ_iff.mp i.isLt)).1
      have hcard_lt : Fintype.card σ < Fintype.card (Fin (w.length + 1)) := by
        simpa using hcard
      obtain ⟨i, j, hij, hveq⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard_lt
      have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
      rcases hlt_or with hlt | hlt
      · have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
        have hj_le : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
        have p1 := (nfaPathSplit p i.val hi_le).2.1
        have p2 := (nfaPathSplit p j.val hj_le).2.2
        have hveq' : (nfaPathSplit p i.val hi_le).1 = (nfaPathSplit p j.val hj_le).1 := hveq
        rw [← hveq'] at p2
        have p' := nfaPathAppend p1 p2
        have hlen_lt : (w.take i.val ++ w.drop j.val).length < w.length := by
          simp only [List.length_append, List.length_take, List.length_drop]
          omega
        cases k with
        | zero => omega
        | succ k' => exact nfaPath_short_aux k' (by omega) ⟨p'⟩
      · have hj_le : j.val ≤ w.length := Nat.lt_succ_iff.mp j.isLt
        have hi_le : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
        have p1 := (nfaPathSplit p j.val hj_le).2.1
        have p2 := (nfaPathSplit p i.val hi_le).2.2
        have hveq' : (nfaPathSplit p j.val hj_le).1 = (nfaPathSplit p i.val hi_le).1 := hveq.symm
        rw [← hveq'] at p2
        have p' := nfaPathAppend p1 p2
        have hlen_lt : (w.take j.val ++ w.drop i.val).length < w.length := by
          simp only [List.length_append, List.length_take, List.length_drop]
          omega
        cases k with
        | zero => omega
        | succ k' => exact nfaPath_short_aux k' (by omega) ⟨p'⟩

private lemma nfaPath_short {α σ : Type*} [Fintype σ] {M : NFA α σ} {s t : σ} {w : List α}
    (hp : Nonempty (M.Path s t w)) :
    ∃ w' : List α, w'.length ≤ Fintype.card σ - 1 ∧ Nonempty (M.Path s t w') :=
  nfaPath_short_aux w.length le_rfl hp

open Classical in
private noncomputable abbrev mkB (A : InputNFA) : InputNFA :=
  let u := fun p : Fin A.stateCount =>
    (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
    (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w))
  { stateCount := A.stateCount
    alphabetSize := A.alphabetSize
    initial := fun p => decide (u p)
    final := fun p => decide (u p)
    transition := fun p a q => decide (A.transition p a q = true ∧
      ∃ w, Nonempty (A.toNFA.Path q p w)) }

open Classical in
private lemma mem_mkB_start {A : InputNFA} {q : Fin A.stateCount} :
    q ∈ (mkB A).toNFA.start ↔
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i q w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path q f w)) := by
  change (mkB A).initial q = true ↔ _
  simp only [decide_eq_true_eq]

open Classical in
private lemma mem_mkB_accept {A : InputNFA} {q : Fin A.stateCount} :
    q ∈ (mkB A).toNFA.accept ↔
      (∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i q w)) ∧
      (∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path q f w)) := by
  change (mkB A).final q = true ↔ _
  simp only [decide_eq_true_eq]

open Classical in
private lemma mem_mkB_step {A : InputNFA} {p q : Fin A.stateCount} {a : Fin A.alphabetSize} :
    q ∈ (mkB A).toNFA.step p a ↔
      A.transition p a q = true ∧ ∃ w, Nonempty (A.toNFA.Path q p w) := by
  change (mkB A).transition p a q = true ↔ _
  simp only [decide_eq_true_eq]

private def mkB_path_to_A {A : InputNFA} {s t : Fin A.stateCount} {w : List (Fin A.alphabetSize)} :
    (mkB A).toNFA.Path s t w → A.toNFA.Path s t w
  | .nil s => .nil s
  | .cons t s u a x h p => .cons t s u a x (mem_mkB_step.mp h).1 (mkB_path_to_A p)

private lemma mkB_path_rev {A : InputNFA} :
    ∀ {s t : Fin A.stateCount} {w : List (Fin A.alphabetSize)},
      (mkB A).toNFA.Path s t w → ∃ w_rev, Nonempty (A.toNFA.Path t s w_rev)
  | s, _, [], .nil _ => ⟨[], ⟨.nil s⟩⟩
  | _, _, _ :: _, .cons t s _ a x h p => by
    obtain ⟨w1, ⟨p1⟩⟩ := (mem_mkB_step.mp h).2
    obtain ⟨w2, ⟨p2⟩⟩ := mkB_path_rev p
    exact ⟨w2 ++ w1, ⟨nfaPathAppend p2 p1⟩⟩

private lemma A_prefix_to_mkB {A : InputNFA} :
    ∀ {s t : Fin A.stateCount} {w : List (Fin A.alphabetSize)} (p : A.toNFA.Path s t w)
      (hi : ℕ) (hhi : hi ≤ w.length),
      (∀ i (hi_lt : i < w.length), i < hi →
        (nfaPathSplit p (i + 1) hi_lt).1 ∈ (mkB A).toNFA.step (nfaPathSplit p i hi_lt.le).1 w[i]) →
      Nonempty ((mkB A).toNFA.Path s (nfaPathSplit p hi hhi).1 (w.take hi))
  | s, _, w, p, 0, _ => fun _ => by
    simp [nfaPathSplit_zero_fst p]
    exact ⟨.nil s⟩
  | s, _, [], .nil _, hi + 1, hhi => by simp at hhi
  | s, _, a :: x, .cons t _ u _ _ _ p, hi + 1, hhi => fun hgood => by
    have h0 := hgood 0 (by simp) (Nat.zero_lt_succ _)
    simp only [nfaPathSplit, nfaPathSplit_zero_fst p, List.getElem_cons_zero] at h0
    have hsub : ∀ i (hi_lt : i < x.length), i < hi →
        (nfaPathSplit p (i + 1) hi_lt).1 ∈ (mkB A).toNFA.step (nfaPathSplit p i hi_lt.le).1 x[i] :=
      fun i hi_lt hlt => hgood (i + 1) (Nat.succ_lt_succ hi_lt) (Nat.succ_lt_succ hlt)
    obtain ⟨pb⟩ := A_prefix_to_mkB p hi (Nat.le_of_succ_le_succ hhi) hsub
    simpa [nfaPathSplit, List.take_succ_cons] using ⟨.cons t s _ a (x.take hi) h0 pb⟩

private lemma A_subpath_to_mkB {A : InputNFA} :
    ∀ {s t : Fin A.stateCount} {w : List (Fin A.alphabetSize)} (p : A.toNFA.Path s t w)
      (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ w.length),
      (∀ i (hi_lt : i < w.length), lo ≤ i → i < hi →
        (nfaPathSplit p (i + 1) hi_lt).1 ∈ (mkB A).toNFA.step (nfaPathSplit p i hi_lt.le).1 w[i]) →
      Nonempty ((mkB A).toNFA.Path (nfaPathSplit p lo (hlo.trans hhi)).1
        (nfaPathSplit p hi hhi).1 ((w.drop lo).take (hi - lo)))
  | _, _, w, p, 0, hi, _, hhi, hgood => by
    rw [nfaPathSplit_zero_fst p, List.drop_zero, Nat.sub_zero]
    exact A_prefix_to_mkB p hi hhi (fun i hi_lt hlt => hgood i hi_lt (Nat.zero_le _) hlt)
  | _, _, [], .nil _, lo + 1, _, hlo, hhi, _ => by simp at hhi; omega
  | _, _, a :: x, .cons t s u _ _ h p, lo + 1, hi + 1, hlo, hhi, hgood => by
    rw [nfaPathSplit_cons_succ_fst h p lo _, nfaPathSplit_cons_succ_fst h p hi _,
        List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
    exact A_subpath_to_mkB p lo hi (Nat.le_of_succ_le_succ hlo) (Nat.le_of_succ_le_succ hhi)
      (fun i hi_lt h1 h2 => hgood (i + 1) (Nat.succ_lt_succ hi_lt) (Nat.succ_le_succ h1) (Nat.succ_lt_succ h2))
  | _, _, _ :: _, .cons _ _ _ _ _ _ _, _ + 1, 0, hlo, _, _ => absurd hlo (by omega)

private lemma A_path_to_mkB {A : InputNFA} {s t : Fin A.stateCount} {w : List (Fin A.alphabetSize)}
    (p : A.toNFA.Path s t w)
    (hgood : ∀ i (hi : i < w.length),
      (nfaPathSplit p (i + 1) hi).1 ∈ (mkB A).toNFA.step (nfaPathSplit p i hi.le).1 w[i]) :
    Nonempty ((mkB A).toNFA.Path s t w) := by
  have h := A_prefix_to_mkB p w.length le_rfl (fun i hi _ => hgood i hi)
  rw [nfaPathSplit_len_fst p, List.take_length] at h
  exact h

private lemma wordCount_A_zero_of_B1_zero {A : InputNFA} (hB : wordCount (mkB A) 1 = 0)
    {L : ℕ} (hL : A.stateCount ≤ L) : wordCount A L = 0 := by
  classical
  rw [wordCount, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hw⟩ => ?_⟩
  rw [NFA.accepts_iff_exists_path] at hw
  obtain ⟨s, hs, t, ht, ⟨p⟩⟩ := hw
  have hlen : (List.ofFn w).length = L := List.length_ofFn
  let v : Fin (L + 1) → Fin A.stateCount :=
    fun i => (nfaPathSplit p i.val (by rw [hlen]; omega)).1
  have hcard : Fintype.card (Fin A.stateCount) < Fintype.card (Fin (L + 1)) := by
    simp; omega
  obtain ⟨i, j, hij, hveq⟩ := Fintype.exists_ne_map_eq_of_card_lt v hcard
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm
    exact this j i hij.symm hveq.symm hgt
  have hi_lt : i.val < (List.ofFn w).length := by rw [hlen]; omega
  have hj_le : j.val ≤ (List.ofFn w).length := by rw [hlen]; omega
  set a := (List.ofFn w)[i.val]
  set q1 := (nfaPathSplit p i.val hi_lt.le).1
  set q2 := (nfaPathSplit p (i.val + 1) hi_lt).1
  have hstep : q2 ∈ A.toNFA.step q1 a := nfaPathSplit_step p i.val hi_lt
  obtain ⟨p_ret⟩ := nfaPathSplit_sub p (i.val + 1) j.val hlt hj_le
  have hq_eq : (nfaPathSplit p j.val hj_le).1 = q1 := hveq.symm
  rw [hq_eq] at p_ret
  have hu1 : q1 ∈ (mkB A).toNFA.start := by
    rw [mem_mkB_start]
    obtain ⟨p0i⟩ := nfaPathSplit_sub p 0 i.val (Nat.zero_le _) hi_lt.le
    obtain ⟨piL⟩ := nfaPathSplit_sub p i.val (List.ofFn w).length hi_lt.le le_rfl
    rw [nfaPathSplit_zero_fst p] at p0i
    rw [nfaPathSplit_len_fst p] at piL
    exact ⟨⟨s, hs, _, ⟨p0i⟩⟩, ⟨t, ht, _, ⟨piL⟩⟩⟩
  have hu2 : q2 ∈ (mkB A).toNFA.accept := by
    rw [mem_mkB_accept]
    obtain ⟨p0i1⟩ := nfaPathSplit_sub p 0 (i.val + 1) (Nat.zero_le _) hi_lt
    obtain ⟨pi1L⟩ := nfaPathSplit_sub p (i.val + 1) (List.ofFn w).length hi_lt le_rfl
    rw [nfaPathSplit_zero_fst p] at p0i1
    rw [nfaPathSplit_len_fst p] at pi1L
    exact ⟨⟨s, hs, _, ⟨p0i1⟩⟩, ⟨t, ht, _, ⟨pi1L⟩⟩⟩
  have hstepB : q2 ∈ (mkB A).toNFA.step q1 a := by
    rw [mem_mkB_step]
    change A.transition q1 a q2 = true at hstep
    exact ⟨hstep, _, ⟨p_ret⟩⟩
  let w1 : Fin 1 → Fin A.alphabetSize := fun _ => a
  have hw1 : List.ofFn w1 ∈ (mkB A).toNFA.accepts := by
    rw [NFA.accepts_iff_exists_path]
    refine ⟨q1, hu1, q2, hu2, ⟨.cons q2 q1 q2 a [] hstepB (.nil q2)⟩⟩
  have hpos : 0 < wordCount (mkB A) 1 := by
    rw [wordCount, Fintype.card_pos_iff]
    exact ⟨⟨w1, hw1⟩⟩
  omega

private lemma wordCount_B_pos {A : InputNFA} (hB1 : wordCount (mkB A) 1 ≠ 0) (m : ℕ) :
    0 < wordCount (mkB A) m := by
  classical
  have hpos1 : 0 < wordCount (mkB A) 1 := Nat.pos_of_ne_zero hB1
  rw [wordCount, Fintype.card_pos_iff] at hpos1
  obtain ⟨⟨w1, hw1⟩⟩ := hpos1
  rw [NFA.accepts_iff_exists_path] at hw1
  obtain ⟨p0, hp0, q_end, _, ⟨pb⟩⟩ := hw1
  have h1 : List.ofFn w1 = [w1 0] := by
    apply List.ext_getElem <;> simp
  rw [h1] at pb
  obtain ⟨q0, hstepB, ⟨hp_nil⟩⟩ :
      ∃ q0, q0 ∈ (mkB A).toNFA.step p0 (w1 0) ∧ Nonempty ((mkB A).toNFA.Path q0 q_end []) := by
    cases pb with
    | cons t _ _ _ _ h p' => exact ⟨t, h, ⟨p'⟩⟩
  have hq0_eq : q0 = q_end := by cases hp_nil; rfl
  have hp0_to_p0 : ∃ c ≥ 1, ∃ w_cyc : List (Fin A.alphabetSize),
      w_cyc.length = c ∧ Nonempty ((mkB A).toNFA.Path p0 p0 w_cyc) := by
    have hA_step : A.transition p0 (w1 0) q0 = true := (mem_mkB_step.mp hstepB).1
    have hA_ret : ∃ w_ret, Nonempty (A.toNFA.Path q0 p0 w_ret) := (mem_mkB_step.mp hstepB).2
    obtain ⟨w_ret, ⟨p_ret⟩⟩ := hA_ret
    have p_cyc : A.toNFA.Path p0 p0 (w1 0 :: w_ret) := .cons q0 p0 p0 (w1 0) w_ret hA_step p_ret
    have hgood : ∀ i (hi : i < (w1 0 :: w_ret).length),
        (nfaPathSplit p_cyc (i + 1) hi).1 ∈
          (mkB A).toNFA.step (nfaPathSplit p_cyc i hi.le).1 (w1 0 :: w_ret)[i] := by
      intro i hi
      have hs := nfaPathSplit_step p_cyc i hi
      change A.transition (nfaPathSplit p_cyc i hi.le).1 (w1 0 :: w_ret)[i] (nfaPathSplit p_cyc (i + 1) hi).1 = true at hs
      rw [mem_mkB_step]
      refine ⟨hs, ?_⟩
      obtain ⟨p_tail⟩ := nfaPathSplit_sub p_cyc (i + 1) (w1 0 :: w_ret).length hi le_rfl
      obtain ⟨p_head⟩ := nfaPathSplit_sub p_cyc 0 i (Nat.zero_le _) hi.le
      rw [nfaPathSplit_len_fst p_cyc] at p_tail
      rw [nfaPathSplit_zero_fst p_cyc] at p_head
      exact ⟨_, ⟨nfaPathAppend p_tail p_head⟩⟩
    exact ⟨(w1 0 :: w_ret).length, by simp, w1 0 :: w_ret, rfl, A_path_to_mkB p_cyc hgood⟩
  obtain ⟨c, hc1, w_cyc, hclen, ⟨p_cyc⟩⟩ := hp0_to_p0
  have pow_path : ∀ t : ℕ, ∃ w_t : List (Fin A.alphabetSize),
      w_t.length = t * c ∧ Nonempty ((mkB A).toNFA.Path p0 p0 w_t) := by
    intro t
    induction t with
    | zero => exact ⟨[], by simp, ⟨.nil p0⟩⟩
    | succ t ih =>
      obtain ⟨wt, hwt, ⟨pt⟩⟩ := ih
      exact ⟨w_cyc ++ wt, by simp [hclen, hwt, Nat.succ_mul]; omega, ⟨nfaPathAppend p_cyc pt⟩⟩
  obtain ⟨w_big, hbig_len, ⟨p_big⟩⟩ := pow_path m
  have hm_le : m ≤ w_big.length := by rw [hbig_len]; exact Nat.le_mul_of_pos_right m hc1
  let mid := (nfaPathSplit p_big m hm_le).1
  have p_pref := (nfaPathSplit p_big m hm_le).2.1
  have p_suff := (nfaPathSplit p_big m hm_le).2.2
  have hp0_u := hp0
  have hmid_acc : mid ∈ (mkB A).toNFA.accept := by
    rw [mem_mkB_accept]
    rw [mem_mkB_start] at hp0_u
    obtain ⟨⟨s, hs, ws, ⟨ps⟩⟩, ⟨f, hf, wf, ⟨pf⟩⟩⟩ := hp0_u
    exact ⟨⟨s, hs, _, ⟨nfaPathAppend ps (mkB_path_to_A p_pref)⟩⟩,
           ⟨f, hf, _, ⟨nfaPathAppend (mkB_path_to_A p_suff) pf⟩⟩⟩
  let wm : Fin m → Fin A.alphabetSize := fun i => (w_big.take m)[i.val]'(by
    rw [List.length_take, Nat.min_eq_left hm_le]; exact i.isLt)
  have hofFn : List.ofFn wm = w_big.take m := by
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hm_le]
    · intro i h1 h2; simp [wm]
  have hwm : List.ofFn wm ∈ (mkB A).toNFA.accepts := by
    rw [NFA.accepts_iff_exists_path, hofFn]
    exact ⟨p0, hp0, mid, hmid_acc, ⟨p_pref⟩⟩
  rw [wordCount, Fintype.card_pos_iff]
  exact ⟨⟨wm, hwm⟩⟩

private lemma finset_card_le_pow {α : Type*} [Fintype α] [LinearOrder α] (k : ℕ) :
    Fintype.card {S : Finset α // S.card ≤ k} ≤ (Fintype.card α + 1) ^ k := by
  classical
  let embed : {S : Finset α // S.card ≤ k} → (Fin k → Option α) := fun S i =>
    if hi : i.val < (S.1.sort (· ≤ ·)).length then some ((S.1.sort (· ≤ ·))[i.val]) else none
  have hinj : Function.Injective embed := by
    intro S1 S2 he
    ext x
    have hm1 : x ∈ S1.1 ↔ ∃ i : Fin k, embed S1 i = some x := by
      constructor
      · intro hx
        have hxs : x ∈ S1.1.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxs
        have hk : idx < k := lt_of_lt_of_le (by simpa [Finset.length_sort] using hidx) S1.2
        refine ⟨⟨idx, hk⟩, ?_⟩
        dsimp [embed]
        rw [dif_pos hidx, hget]
      · rintro ⟨i, hi⟩
        dsimp [embed] at hi
        split_ifs at hi with hlt
        cases hi
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
    have hm2 : x ∈ S2.1 ↔ ∃ i : Fin k, embed S2 i = some x := by
      constructor
      · intro hx
        have hxs : x ∈ S2.1.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxs
        have hk : idx < k := lt_of_lt_of_le (by simpa [Finset.length_sort] using hidx) S2.2
        refine ⟨⟨idx, hk⟩, ?_⟩
        dsimp [embed]
        rw [dif_pos hidx, hget]
      · rintro ⟨i, hi⟩
        dsimp [embed] at hi
        split_ifs at hi with hlt
        cases hi
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
    rw [hm1, hm2, he]
  calc Fintype.card {S : Finset α // S.card ≤ k}
      ≤ Fintype.card (Fin k → Option α) := Fintype.card_le_of_injective embed hinj
    _ = (Fintype.card α + 1) ^ k := by simp [Fintype.card_option]

private lemma wordCount_A_upper {A : InputNFA} (hB1 : wordCount (mkB A) 1 ≠ 0)
    (m : ℕ) (hm : 0 < m) (L : ℕ) :
    wordCount A L ≤ (L / m + 1) ^ (A.stateCount - 1) *
      A.alphabetSize ^ (m * (A.stateCount - 1) + L % m) *
      (wordCount (mkB A) m) ^ (L / m) := by
  classical
  have hB_pos : 0 < wordCount (mkB A) m := wordCount_B_pos hB1 m
  rw [wordCount, Fintype.card_pos_iff] at hB_pos
  obtain ⟨u0⟩ := hB_pos
  have hpos1 : 0 < wordCount (mkB A) 1 := Nat.pos_of_ne_zero hB1
  rw [wordCount, Fintype.card_pos_iff] at hpos1
  obtain ⟨⟨w_one, _⟩⟩ := hpos1
  let a0 : Fin A.alphabetSize := w_one 0
  let q := L / m
  let rem := L % m
  have hrem_lt : rem < m := Nat.mod_lt L hm
  have hL_eq : L = q * m + rem := by dsimp [q, rem]; rw [Nat.mul_comm]; exact (Nat.div_add_mod L m).symm
  have hqm_le : q * m ≤ L := by rw [hL_eq]; exact Nat.le_add_right _ _
  let BadSub := {S : Finset (Fin q) // S.card ≤ A.stateCount - 1}
  let GoodW := {u : Fin m → Fin A.alphabetSize // List.ofFn u ∈ (mkB A).toNFA.accepts}
  let Target := BadSub × (Fin (A.stateCount - 1) → (Fin m → Fin A.alphabetSize)) ×
    (Fin q → GoodW) × (Fin rem → Fin A.alphabetSize)
  have hTarget : Fintype.card Target =
      Fintype.card BadSub * (A.alphabetSize ^ m) ^ (A.stateCount - 1) *
      (wordCount (mkB A) m) ^ q * A.alphabetSize ^ rem := by
    dsimp only [Target, GoodW]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, wordCount]
    ring
  have hBadSub : Fintype.card BadSub ≤ (q + 1) ^ (A.stateCount - 1) := by
    simpa [BadSub, Fintype.card_fin] using finset_card_le_pow (α := Fin q) (A.stateCount - 1)
  have hmain : wordCount A L ≤ Fintype.card Target := by
    let blk : (Fin L → Fin A.alphabetSize) → Fin q → (Fin m → Fin A.alphabetSize) :=
      fun w j r => w ⟨j.val * m + r.val, by
        have hj1 : j.val + 1 ≤ L / m := j.isLt
        have hdiv : (L / m) * m ≤ L := Nat.div_mul_le_self L m
        nlinarith [r.isLt]⟩
    have extract_path : ∀ w : {w : Fin L → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts},
        ∃ (S : BadSub), ∀ j : Fin q, j ∉ S.1 → List.ofFn (blk w.1 j) ∈ (mkB A).toNFA.accepts := by
      intro ⟨w, hw⟩
      rw [NFA.accepts_iff_exists_path] at hw
      obtain ⟨s, hs, t, ht, ⟨p⟩⟩ := hw
      have hlen : (List.ofFn w).length = L := List.length_ofFn
      let badStep : Fin L → Prop := fun i =>
        ¬ ((nfaPathSplit p (i.val + 1) (by rw [hlen]; exact i.isLt)).1 ∈
          (mkB A).toNFA.step (nfaPathSplit p i.val (by rw [hlen]; exact i.isLt.le)).1 (w i))
      let badS : Finset (Fin L) := Finset.univ.filter badStep
      let R : ℕ → Finset (Fin A.stateCount) := fun k =>
        if hk : k ≤ (List.ofFn w).length then
          Finset.univ.filter (fun v =>
            ∃ x, Nonempty (A.toNFA.Path (nfaPathSplit p k hk).1 v x))
        else ∅
      have hR_bound : ∀ k (hk : k ≤ L),
          ((Finset.univ : Finset (Fin L)).filter (fun i => i.val < k ∧ i ∈ badS)).card + (R k).card ≤
            (R 0).card := by
        intro k
        induction k with
        | zero =>
          intro _
          simp
        | succ k ih =>
          intro hk1
          have hk : k ≤ L := Nat.le_of_succ_le hk1
          have hih := ih hk
          have hkL : k < (List.ofFn w).length := by rw [hlen]; omega
          have hsub_set : R (k + 1) ⊆ R k := by
            intro v hv
            dsimp [R] at hv ⊢
            rw [dif_pos (by rw [hlen]; exact hk1)] at hv
            rw [dif_pos (by rw [hlen]; exact hk)]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            obtain ⟨x, ⟨px⟩⟩ := hv
            have hstep := nfaPathSplit_step p k hkL
            exact ⟨_ :: x, ⟨.cons _ _ _ _ _ hstep px⟩⟩
          have hf_eq : (Finset.univ.filter (fun i : Fin L => i.val < k + 1 ∧ i ∈ badS)).card =
              (Finset.univ.filter (fun i : Fin L => i.val < k ∧ i ∈ badS)).card +
              (if (⟨k, hk1⟩ : Fin L) ∈ badS then 1 else 0) := by
            by_cases hb : (⟨k, hk1⟩ : Fin L) ∈ badS
            · rw [if_pos hb]
              have hsplit : Finset.univ.filter (fun i : Fin L => i.val < k + 1 ∧ i ∈ badS) =
                  insert ⟨k, hk1⟩ (Finset.univ.filter (fun i : Fin L => i.val < k ∧ i ∈ badS)) := by
                ext i
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨hlt, hi⟩
                  by_cases heq : i.val = k
                  · exact Or.inl (Fin.ext heq)
                  · exact Or.inr ⟨by omega, hi⟩
                · rintro (rfl | ⟨hlt, hi⟩)
                  · exact ⟨Nat.lt_succ_self k, hb⟩
                  · exact ⟨hlt.trans (Nat.lt_succ_self k), hi⟩
              rw [hsplit, Finset.card_insert_of_notMem]
              simp
            · rw [if_neg hb, add_zero]
              apply congrArg Finset.card
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hlt, hi⟩
                refine ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ?_, hi⟩
                intro heq
                have : i = ⟨k, hk1⟩ := Fin.ext heq
                subst this; exact hb hi
              · rintro ⟨hlt, hi⟩; exact ⟨hlt.trans (Nat.lt_succ_self k), hi⟩
          rw [hf_eq]
          by_cases hb : (⟨k, hk1⟩ : Fin L) ∈ badS
          · rw [if_pos hb]
            have hnotin : (nfaPathSplit p k hkL.le).1 ∉ R (k + 1) := by
              intro hmem
              dsimp [R] at hmem
              rw [dif_pos (by rw [hlen]; exact hk1)] at hmem
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              obtain ⟨x, ⟨pret⟩⟩ := hmem
              have hstepA := nfaPathSplit_step p k hkL
              simp only [badS, badStep, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              apply hb
              rw [mem_mkB_step]
              change A.transition (nfaPathSplit p k hkL.le).1 (List.ofFn w)[k] (nfaPathSplit p (k + 1) hkL).1 = true at hstepA
              refine ⟨?_, x, ⟨pret⟩⟩
              simpa [List.getElem_ofFn] using hstepA
            have hin : (nfaPathSplit p k hkL.le).1 ∈ R k := by
              dsimp [R]
              rw [dif_pos (by rw [hlen]; exact hk)]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨[], ⟨.nil _⟩⟩
            have hlt_card : (R (k + 1)).card < (R k).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_set, fun heq => by
                rw [heq] at hnotin; exact hnotin hin⟩)
            omega
          · rw [if_neg hb, Nat.add_zero]
            have hle_card : (R (k + 1)).card ≤ (R k).card := Finset.card_le_card hsub_set
            omega
      have hbadS_card : badS.card ≤ A.stateCount - 1 := by
        have hbL := hR_bound L le_rfl
        have hf : Finset.univ.filter (fun i : Fin L => i.val < L ∧ i ∈ badS) = badS := by
          ext i; simp
        rw [hf] at hbL
        have hRL : 1 ≤ (R L).card := by
          rw [Finset.one_le_card]
          refine ⟨(nfaPathSplit p L (by rw [hlen])).1, ?_⟩
          dsimp [R]
          rw [dif_pos (by rw [hlen])]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨[], ⟨.nil _⟩⟩
        have hR0 : (R 0).card ≤ A.stateCount := by
          calc (R 0).card ≤ (Finset.univ : Finset (Fin A.stateCount)).card := Finset.card_le_univ _
            _ = A.stateCount := Fintype.card_fin _
        omega
      let badBlk : Finset (Fin q) :=
        Finset.univ.filter (fun j : Fin q => ∃ r : Fin m,
          (⟨j.val * m + r.val, by
            have hj1 : j.val + 1 ≤ L / m := j.isLt
            have hdiv : (L / m) * m ≤ L := Nat.div_mul_le_self L m
            nlinarith [r.isLt]⟩ : Fin L) ∈ badS)
      have hbadBlk_card : badBlk.card ≤ badS.card := by
        have hpick : ∀ j : Fin q, j ∈ badBlk →
            ∃ i : Fin L, i ∈ badS ∧ i.val / m = j.val := by
          intro j hj
          simp only [badBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨r, hr⟩ := hj
          have hdiv : (j.val * m + r.val) / m = j.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
          exact ⟨_, hr, hdiv⟩
        choose f hf_mem hf_div using fun j : {j // j ∈ badBlk} => hpick j.1 j.2
        have hinj : Function.Injective f := by
          intro j1 j2 heq
          have h1 := hf_div j1
          have h2 := hf_div j2
          rw [heq] at h1
          exact Subtype.ext (Fin.ext (h1.symm.trans h2))
        calc badBlk.card = Fintype.card {j // j ∈ badBlk} := (Fintype.card_coe badBlk).symm
          _ ≤ Fintype.card {i : Fin L // i ∈ badS} :=
              Fintype.card_le_of_injective (fun j => ⟨f j, hf_mem j⟩)
                (fun j1 j2 he => hinj (congrArg Subtype.val he))
          _ = badS.card := Fintype.card_coe badS
      refine ⟨⟨badBlk, hbadBlk_card.trans hbadS_card⟩, fun j hj => ?_⟩
      rw [NFA.accepts_iff_exists_path]
      have hj_lo : j.val * m ≤ (List.ofFn w).length := by
        rw [hlen]; have hdiv := Nat.div_mul_le_self L m; nlinarith [j.isLt]
      have hj_hi : j.val * m + m ≤ (List.ofFn w).length := by
        rw [hlen]; have hj1 : j.val + 1 ≤ L / m := j.isLt; have hdiv := Nat.div_mul_le_self L m; nlinarith
      have hgood_blk : ∀ i (hi_lt : i < (List.ofFn w).length), j.val * m ≤ i → i < j.val * m + m →
          (nfaPathSplit p (i + 1) hi_lt).1 ∈
            (mkB A).toNFA.step (nfaPathSplit p i hi_lt.le).1 (List.ofFn w)[i] := by
        intro i hi_lt hlo hhi
        have hiL : i < L := by omega
        have hr_lt : i - j.val * m < m := by omega
        have hnotbad : (⟨i, hiL⟩ : Fin L) ∉ badS := by
          intro hmem
          apply hj
          simp only [badBlk, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨i - j.val * m, hr_lt⟩, ?_⟩
          have heq_sum : j.val * m + (i - j.val * m) = i := Nat.add_sub_of_le hlo
          have hfin : (⟨j.val * m + (i - j.val * m), heq_sum.symm ▸ hiL⟩ : Fin L) = ⟨i, hiL⟩ :=
            Fin.ext heq_sum
          rwa [hfin]
        simp only [badS, badStep, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotbad
        simpa [List.getElem_ofFn] using hnotbad
      obtain ⟨p_blk⟩ := A_subpath_to_mkB p (j.val * m) (j.val * m + m) (Nat.le_add_right _ _) hj_hi hgood_blk
      have hlist : ((List.ofFn w).drop (j.val * m)).take m = List.ofFn (blk w j) := by
        apply List.ext_getElem
        · simp [hlen]; omega
        · intro r hr1 hr2
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, blk]
      rw [Nat.add_sub_cancel_left, hlist] at p_blk
      have hu_start : (nfaPathSplit p (j.val * m) hj_lo).1 ∈ (mkB A).toNFA.start := by
        rw [mem_mkB_start]
        obtain ⟨p0j⟩ := nfaPathSplit_sub p 0 (j.val * m) (Nat.zero_le _) hj_lo
        obtain ⟨pjL⟩ := nfaPathSplit_sub p (j.val * m) (List.ofFn w).length hj_lo le_rfl
        rw [nfaPathSplit_zero_fst p] at p0j
        rw [nfaPathSplit_len_fst p] at pjL
        exact ⟨⟨s, hs, _, ⟨p0j⟩⟩, ⟨t, ht, _, ⟨pjL⟩⟩⟩
      have hu_end : (nfaPathSplit p (j.val * m + m) hj_hi).1 ∈ (mkB A).toNFA.accept := by
        rw [mem_mkB_accept]
        obtain ⟨p0j1⟩ := nfaPathSplit_sub p 0 (j.val * m + m) (Nat.zero_le _) hj_hi
        obtain ⟨pj1L⟩ := nfaPathSplit_sub p (j.val * m + m) (List.ofFn w).length hj_hi le_rfl
        rw [nfaPathSplit_zero_fst p] at p0j1
        rw [nfaPathSplit_len_fst p] at pj1L
        exact ⟨⟨s, hs, _, ⟨p0j1⟩⟩, ⟨t, ht, _, ⟨pj1L⟩⟩⟩
      exact ⟨_, hu_start, _, hu_end, ⟨p_blk⟩⟩
    choose S_of hS_good using extract_path
    let enc : {w : Fin L → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts} → Target := fun w =>
      (S_of w,
       fun k => if hk : k.val < ((S_of w).1.sort (· ≤ ·)).length then
                  blk w.1 ((S_of w).1.sort (· ≤ ·))[k.val]
                else fun _ => a0,
       fun j => if hj : j ∈ (S_of w).1 then u0 else ⟨blk w.1 j, hS_good w j hj⟩,
       fun r => w.1 ⟨q * m + r.val, by
          have : q * m + r.val < q * m + rem := Nat.add_lt_add_left r.isLt _
          omega⟩)
    have henc_inj : Function.Injective enc := by
      intro w1 w2 heq
      have hS_eq : S_of w1 = S_of w2 := congrArg Prod.fst heq
      have hf_eq : (fun k : Fin (A.stateCount - 1) =>
          if hk : k.val < ((S_of w1).1.sort (· ≤ ·)).length then
            blk w1.1 ((S_of w1).1.sort (· ≤ ·))[k.val] else fun _ => a0) =
          (fun k : Fin (A.stateCount - 1) =>
          if hk : k.val < ((S_of w2).1.sort (· ≤ ·)).length then
            blk w2.1 ((S_of w2).1.sort (· ≤ ·))[k.val] else fun _ => a0) :=
        congrArg (fun p => p.2.1) heq
      have hg_eq : (fun j : Fin q =>
          if hj : j ∈ (S_of w1).1 then u0 else ⟨blk w1.1 j, hS_good w1 j hj⟩) =
          (fun j : Fin q =>
          if hj : j ∈ (S_of w2).1 then u0 else ⟨blk w2.1 j, hS_good w2 j hj⟩) :=
        congrArg (fun p => p.2.2.1) heq
      have htail_eq : (fun r : Fin rem => w1.1 ⟨q * m + r.val, by omega⟩) =
          (fun r : Fin rem => w2.1 ⟨q * m + r.val, by omega⟩) :=
        congrArg (fun p => p.2.2.2) heq
      apply Subtype.ext
      funext i
      by_cases hlt_qm : i.val < q * m
      · let j : Fin q := ⟨i.val / m, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_qm)⟩
        let r : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
        have hjr : j.val * m + r.val = i.val := by
          dsimp [j, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.val m
        have hi_blk1 : w1.1 i = blk w1.1 j r := congrArg w1.1 (Fin.ext hjr.symm)
        have hi_blk2 : w2.1 i = blk w2.1 j r := congrArg w2.1 (Fin.ext hjr.symm)
        rw [hi_blk1, hi_blk2]
        by_cases hjS : j ∈ (S_of w1).1
        · have hmem : j ∈ (S_of w1).1.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hjS
          obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
          have hk_lt : idx < A.stateCount - 1 :=
            lt_of_lt_of_le (by simpa [Finset.length_sort] using hidx) (S_of w1).2
          have hfk := congrFun hf_eq ⟨idx, hk_lt⟩
          have hidx2 : idx < ((S_of w2).1.sort (· ≤ ·)).length := by rw [← hS_eq]; exact hidx
          rw [dif_pos hidx, dif_pos hidx2] at hfk
          have hget2 : ((S_of w2).1.sort (· ≤ ·))[idx] = j := by
            simpa [← hS_eq] using hget
          rw [hget, hget2] at hfk
          exact congrFun hfk r
        · have hjS2 : j ∉ (S_of w2).1 := by rw [← hS_eq]; exact hjS
          have hgj := congrFun hg_eq j
          rw [dif_neg hjS, dif_neg hjS2] at hgj
          exact congrFun (congrArg Subtype.val hgj) r
      · have hrem_lt : i.val - q * m < rem := by omega
        have htr := congrFun htail_eq ⟨i.val - q * m, hrem_lt⟩
        have heq_sum : q * m + (i.val - q * m) = i.val := by omega
        have heq_i : (⟨q * m + (i.val - q * m), by rw [heq_sum]; exact i.isLt⟩ : Fin L) = i :=
          Fin.ext heq_sum
        simpa [heq_i] using htr
    exact Fintype.card_le_of_injective enc henc_inj
  calc wordCount A L ≤ Fintype.card Target := hmain
    _ = Fintype.card BadSub * (A.alphabetSize ^ m) ^ (A.stateCount - 1) *
          (wordCount (mkB A) m) ^ q * A.alphabetSize ^ rem := hTarget
    _ ≤ (q + 1) ^ (A.stateCount - 1) * A.alphabetSize ^ (m * (A.stateCount - 1) + rem) *
          (wordCount (mkB A) m) ^ q := by
        have h1 : Fintype.card BadSub * (A.alphabetSize ^ m) ^ (A.stateCount - 1) *
              (wordCount (mkB A) m) ^ q * A.alphabetSize ^ rem ≤
            (q + 1) ^ (A.stateCount - 1) * (A.alphabetSize ^ m) ^ (A.stateCount - 1) *
              (wordCount (mkB A) m) ^ q * A.alphabetSize ^ rem := by gcongr
        calc _ ≤ (q + 1) ^ (A.stateCount - 1) * (A.alphabetSize ^ m) ^ (A.stateCount - 1) *
              (wordCount (mkB A) m) ^ q * A.alphabetSize ^ rem := h1
          _ = (q + 1) ^ (A.stateCount - 1) * A.alphabetSize ^ (m * (A.stateCount - 1) + rem) *
              (wordCount (mkB A) m) ^ q := by rw [← pow_mul, pow_add]; ring

private def joinBlocks {α : Type*} (v : List α) : (t : ℕ) → (Fin t → List α) → List α
  | 0, _ => []
  | t + 1, f => v ++ f 0 ++ joinBlocks v t (fun i => f i.succ)

private lemma joinBlocks_length {α : Type*} (v : List α) (m : ℕ) :
    ∀ (t : ℕ) (f : Fin t → List α), (∀ i, (f i).length = m) →
      (joinBlocks v t f).length = t * (v.length + m)
  | 0, _, _ => by simp [joinBlocks]
  | t + 1, f, hlen => by
    simp only [joinBlocks, List.length_append, hlen 0,
      joinBlocks_length v m t (fun i => f i.succ) (fun i => hlen i.succ)]
    ring

private lemma joinBlocks_path {α σ : Type*} {M : NFA α σ} {p q : σ} {v : List α}
    (pv : M.Path q p v) :
    ∀ (t : ℕ) (f : Fin t → List α), (∀ i, Nonempty (M.Path p q (f i))) →
      Nonempty (M.Path q q (joinBlocks v t f))
  | 0, _, _ => ⟨.nil q⟩
  | t + 1, f, hf => by
    obtain ⟨pf0⟩ := hf 0
    obtain ⟨pt⟩ := joinBlocks_path pv t (fun i => f i.succ) (fun i => hf i.succ)
    exact ⟨nfaPathAppend (nfaPathAppend pv pf0) pt⟩

private lemma joinBlocks_inj {α : Type*} (v : List α) (m : ℕ) :
    ∀ (t : ℕ) (f1 f2 : Fin t → List α),
      (∀ i, (f1 i).length = m) → (∀ i, (f2 i).length = m) →
      joinBlocks v t f1 = joinBlocks v t f2 → f1 = f2
  | 0, f1, f2, _, _, _ => Subsingleton.elim f1 f2
  | t + 1, f1, f2, h1, h2, heq => by
    dsimp [joinBlocks] at heq
    rw [List.append_assoc, List.append_assoc] at heq
    have heq' := List.append_cancel_left heq
    have he0 : f1 0 = f2 0 ∧
        joinBlocks v t (fun i => f1 i.succ) = joinBlocks v t (fun i => f2 i.succ) :=
      List.append_inj heq' (by rw [h1 0, h2 0])
    have hsucc := joinBlocks_inj v m t (fun i => f1 i.succ) (fun i => f2 i.succ)
      (fun i => h1 i.succ) (fun i => h2 i.succ) he0.2
    funext i
    refine Fin.cases he0.1 (fun j => congrFun hsucc j) i

private lemma wordCount_A_lower {A : InputNFA} (hB1 : wordCount (mkB A) 1 ≠ 0)
    (m : ℕ) :
    ∃ (c a b : ℕ) (M : ℕ), c ≤ A.stateCount - 1 ∧
      wordCount (mkB A) m ≤ A.stateCount ^ 2 * M ∧ 0 < M ∧
      ∀ s : ℕ, M ^ (s + 1) ≤ wordCount A (a + (s + 1) * m + s * c + b) := by
  classical
  have hB_pos : 0 < wordCount (mkB A) m := wordCount_B_pos hB1 m
  let Fiber (p q : Fin A.stateCount) :=
    {w : Fin m → Fin A.alphabetSize // p ∈ (mkB A).toNFA.start ∧
      q ∈ (mkB A).toNFA.accept ∧ Nonempty ((mkB A).toNFA.Path p q (List.ofFn w))}
  have hsum : wordCount (mkB A) m ≤
      ∑ pq : Fin A.stateCount × Fin A.stateCount, Fintype.card (Fiber pq.1 pq.2) := by
    have hpick : ∀ w : {w : Fin m → Fin A.alphabetSize // List.ofFn w ∈ (mkB A).toNFA.accepts},
        ∃ pq : Fin A.stateCount × Fin A.stateCount,
          pq.1 ∈ (mkB A).toNFA.start ∧ pq.2 ∈ (mkB A).toNFA.accept ∧
            Nonempty ((mkB A).toNFA.Path pq.1 pq.2 (List.ofFn w.1)) := by
      intro ⟨w, hw⟩
      rw [NFA.accepts_iff_exists_path] at hw
      obtain ⟨p, hp, q, hq, hpath⟩ := hw
      exact ⟨(p, q), hp, hq, hpath⟩
    choose pq_of hpq_of using hpick
    let enc : {w : Fin m → Fin A.alphabetSize // List.ofFn w ∈ (mkB A).toNFA.accepts} →
        Σ pq : Fin A.stateCount × Fin A.stateCount, Fiber pq.1 pq.2 :=
      fun w => ⟨pq_of w, ⟨w.1, hpq_of w⟩⟩
    have hinj : Function.Injective enc := fun w1 w2 h =>
      Subtype.ext (congrArg (fun z => z.2.1) h)
    calc wordCount (mkB A) m
        ≤ Fintype.card (Σ pq : Fin A.stateCount × Fin A.stateCount, Fiber pq.1 pq.2) :=
            Fintype.card_le_of_injective enc hinj
      _ = ∑ pq : Fin A.stateCount × Fin A.stateCount, Fintype.card (Fiber pq.1 pq.2) :=
            Fintype.card_sigma
  have hN_pos : 0 < A.stateCount := by
    by_contra h0
    have h0' : A.stateCount = 0 := by omega
    rw [wordCount, Fintype.card_pos_iff] at hB_pos
    obtain ⟨⟨w, hw⟩⟩ := hB_pos
    rw [NFA.accepts_iff_exists_path] at hw
    obtain ⟨p, _, _⟩ := hw
    have : Fin A.stateCount := p
    rw [h0'] at this
    exact Fin.elim0 this
  have : Nonempty (Fin A.stateCount × Fin A.stateCount) :=
    ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩)⟩
  obtain ⟨⟨p0, q0⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin A.stateCount × Fin A.stateCount))
    (fun pq => Fintype.card (Fiber pq.1 pq.2)) Finset.univ_nonempty
  let M := Fintype.card (Fiber p0 q0)
  have hbound : wordCount (mkB A) m ≤ A.stateCount ^ 2 * M := by
    calc wordCount (mkB A) m
        ≤ ∑ pq : Fin A.stateCount × Fin A.stateCount, Fintype.card (Fiber pq.1 pq.2) := hsum
      _ ≤ ∑ _pq : Fin A.stateCount × Fin A.stateCount, M :=
          Finset.sum_le_sum (fun pq _ => hmax pq (Finset.mem_univ pq))
      _ = A.stateCount ^ 2 * M := by simp [M, pow_two]
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at hbound
    omega
  have hw_ex : Nonempty (Fiber p0 q0) := Fintype.card_pos_iff.mp hM_pos
  obtain ⟨⟨w_ex, hp0_s, hq0_a, ⟨p_ex⟩⟩⟩ := hw_ex
  have h_s0 : ∃ s_init ∈ A.toNFA.start, ∃ s0 : List (Fin A.alphabetSize),
      Nonempty (A.toNFA.Path s_init p0 s0) := (mem_mkB_start.mp hp0_s).1
  have h_f0 : ∃ t_acc ∈ A.toNFA.accept, ∃ f0 : List (Fin A.alphabetSize),
      Nonempty (A.toNFA.Path q0 t_acc f0) := (mem_mkB_accept.mp hq0_a).2
  obtain ⟨s_init, hs_init, s0, ⟨ps0⟩⟩ := h_s0
  obtain ⟨t_acc, ht_acc, f0, ⟨pf0⟩⟩ := h_f0
  obtain ⟨w_ret, ⟨p_ret⟩⟩ := mkB_path_rev p_ex
  obtain ⟨v, hv_len, ⟨pv⟩⟩ := nfaPath_short ⟨p_ret⟩
  have hv_le : v.length ≤ A.stateCount - 1 := by simpa using hv_len
  refine ⟨v.length, s0.length, f0.length, M, hv_le, hbound, hM_pos, fun s => ?_⟩
  let L := s0.length + (s + 1) * m + s * v.length + f0.length
  let makeList : Fiber p0 q0 × (Fin s → Fiber p0 q0) → List (Fin A.alphabetSize) :=
    fun ⟨w0, rest⟩ => s0 ++ List.ofFn w0.1 ++ joinBlocks v s (fun i => List.ofFn (rest i).1) ++ f0
  have hmake_len : ∀ x, (makeList x).length = L := by
    intro ⟨w0, rest⟩
    have hj := joinBlocks_length v m s (fun i => List.ofFn (rest i).1) (fun _ => List.length_ofFn)
    simp only [makeList, List.length_append, List.length_ofFn, hj]
    ring
  have hmake_inj : Function.Injective makeList := by
    intro ⟨w1, r1⟩ ⟨w2, r2⟩ heq
    dsimp [makeList] at heq
    simp only [List.append_assoc] at heq
    have h1 := List.append_cancel_left heq
    rw [← List.append_assoc, ← List.append_assoc] at h1
    have h2 := List.append_cancel_right h1
    have h3 := List.append_inj h2 (by simp)
    have hw_eq : w1 = w2 := by
      apply Subtype.ext
      funext i
      have hg := (List.ext_getElem_iff.mp h3.1).2 i.val (by simp) (by simp)
      simpa using hg
    have hr_eq : r1 = r2 := by
      have hjb := joinBlocks_inj v m s (fun i => List.ofFn (r1 i).1) (fun i => List.ofFn (r2 i).1)
        (fun _ => List.length_ofFn) (fun _ => List.length_ofFn) h3.2
      funext i
      apply Subtype.ext
      have hli := congrFun hjb i
      funext k
      have hg := (List.ext_getElem_iff.mp hli).2 k.val (by simp) (by simp)
      simpa using hg
    exact Prod.ext hw_eq hr_eq
  let enc : Fiber p0 q0 × (Fin s → Fiber p0 q0) →
      {w : Fin L → Fin A.alphabetSize // List.ofFn w ∈ A.toNFA.accepts} :=
    fun x =>
      ⟨fun i => (makeList x)[i.val]'(by rw [hmake_len]; exact i.isLt), by
        have hofFn : List.ofFn (fun i : Fin L => (makeList x)[i.val]'(by rw [hmake_len]; exact i.isLt)) =
            makeList x := by
          apply List.ext_getElem
          · simp [hmake_len]
          · intro i _ _; simp
        rw [hofFn, NFA.accepts_iff_exists_path]
        rcases x with ⟨w0, rest⟩
        obtain ⟨pw0⟩ := w0.2.2.2
        obtain ⟨pjb⟩ := joinBlocks_path pv s (fun i => List.ofFn (rest i).1)
          (fun i => ⟨mkB_path_to_A (Classical.choice (rest i).2.2.2)⟩)
        exact ⟨s_init, hs_init, t_acc, ht_acc,
          ⟨nfaPathAppend (nfaPathAppend (nfaPathAppend ps0 (mkB_path_to_A pw0)) pjb) pf0⟩⟩⟩
  have henc_inj : Function.Injective enc := by
    intro x1 x2 heq
    apply hmake_inj
    have hv := congrArg (fun z => List.ofFn z.1) heq
    have hof1 : List.ofFn (enc x1).1 = makeList x1 := by
      apply List.ext_getElem <;> simp [enc, hmake_len]
    have hof2 : List.ofFn (enc x2).1 = makeList x2 := by
      apply List.ext_getElem <;> simp [enc, hmake_len]
    rw [← hof1, ← hof2, hv]
  calc M ^ (s + 1) = Fintype.card (Fiber p0 q0 × (Fin s → Fiber p0 q0)) := by
        simp [M, Fintype.card_prod, Fintype.card_pi, pow_succ']
    _ ≤ wordCount A L := Fintype.card_le_of_injective enc henc_inj

private lemma one_add_delta_pow_le :
    ∀ (r : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → (1 + δ) ^ r ≤ 1 + ((2 ^ r - 1 : ℕ) : ℝ) * δ
  | 0, δ, _, _ => by simp
  | r + 1, δ, hδ0, hδ1 => by
    have ih := one_add_delta_pow_le r hδ0 hδ1
    have h2 : (1 : ℝ) ≤ (2 ^ r : ℕ) := by exact_mod_cast Nat.one_le_pow r 2 (by decide)
    have hcast1 : ((2 ^ r - 1 : ℕ) : ℝ) = (2 ^ r : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; simp
    have hcast2 : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) = 2 * (2 ^ r : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow (r + 1) 2 (by decide)), Nat.pow_succ]; push_cast; ring
    rw [hcast1] at ih
    rw [hcast2, pow_succ]
    have hmul : (1 + δ) ^ r * (1 + δ) ≤ (1 + ((2 ^ r : ℝ) - 1) * δ) * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : δ ^ 2 ≤ δ := by nlinarith
    have hge0 : (0 : ℝ) ≤ (2 ^ r : ℝ) - 1 := by linarith
    nlinarith

private lemma one_add_eps_pow_ge {ε : ℝ} (hε : 0 < ε) (r : ℕ) (C : ℝ) :
    ∀ᶠ L : ℕ in Filter.atTop, C * ((L : ℝ) + 1) ^ r ≤ (1 + ε) ^ L := by
  let δ : ℝ := min 1 (ε / ((2 ^ (r + 1) : ℕ) : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hpow_le : (1 + δ) ^ (r + 1) ≤ 1 + ε := by
    have h1 := one_add_delta_pow_le (r + 1) hδ_pos.le hδ_le1
    have h2 : ((2 ^ (r + 1) - 1 : ℕ) : ℝ) * δ ≤ (2 ^ (r + 1) : ℝ) * (ε / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
      apply mul_le_mul _ (min_le_right _ _) hδ_pos.le (by positivity)
      exact_mod_cast Nat.sub_le (2 ^ (r + 1)) 1
    have h2' : (2 ^ (r + 1) : ℝ) * (ε / ((2 ^ (r + 1) : ℕ) : ℝ)) = ε := by
      have hpos : ((2 ^ (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 C)
  have hK_pos : 0 < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
  have hCK : C ≤ (K : ℝ) := (le_max_right 0 C).trans hK.le
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * (K : ℝ) / δ ^ 2 + 4)
  rw [Filter.eventually_atTop]
  refine ⟨M + 2, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := by omega
  have hchoose : ((Nat.choose L 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ L := by
    have hmem : 2 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    rw [add_comm 1 δ, add_pow]
    have hs := Finset.single_le_sum (f := fun m => δ ^ m * (1 : ℝ) ^ (L - m) * (L.choose m : ℝ))
      (fun _ _ => by positivity) hmem
    simpa [mul_comm, mul_assoc] using hs
  have hch_eq : ((Nat.choose L 2 : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have hL1 : 1 ≤ L := by omega
    have hdvd : 2 ∣ L * (L - 1) := Nat.even_mul_pred_self L |>.two_dvd
    have hcast : ((L * (L - 1) : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hL1, Nat.cast_one]
    rw [Nat.cast_div hdvd (by norm_num), hcast]
    simp
  have hL_ge : 4 * (K : ℝ) / δ ^ 2 + 4 ≤ (L : ℝ) := by
    have : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : M ≤ L)
    linarith
  have hlin : (K : ℝ) * ((L : ℝ) + 1) ≤ (1 + δ) ^ L := by
    have hL4 : (4 : ℝ) ≤ (L : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ 4 * (K : ℝ) / δ ^ 2 := by positivity
      linarith
    have h_quad : (K : ℝ) * ((L : ℝ) + 1) ≤ ((L : ℝ) * ((L : ℝ) - 1) / 2) * δ ^ 2 := by
      have h1 : 4 * (K : ℝ) ≤ ((L : ℝ) - 4) * δ ^ 2 := by
        have hlt : 4 * (K : ℝ) / δ ^ 2 ≤ (L : ℝ) - 4 := by linarith
        exact (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hlt
      have h2 : 4 * ((L : ℝ) + 1) ≤ 2 * (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := hK_pos.le
      have hmul1 : 4 * (K : ℝ) * ((L : ℝ) + 1) ≤ ((L : ℝ) - 4) * δ ^ 2 * ((L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hmul2 : ((L : ℝ) - 4) * ((L : ℝ) + 1) ≤ 2 * ((L : ℝ) * ((L : ℝ) - 1)) := by nlinarith
      have hmul3 : ((L : ℝ) - 4) * δ ^ 2 * ((L : ℝ) + 1) ≤ 2 * ((L : ℝ) * ((L : ℝ) - 1)) * δ ^ 2 := by
        nlinarith [sq_nonneg δ]
      linarith
    rw [← hch_eq] at h_quad
    exact h_quad.trans hchoose
  have hpow_r : (K : ℝ) * ((L : ℝ) + 1) ^ r ≤ ((K : ℝ) * ((L : ℝ) + 1)) ^ (r + 1) := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hK_pos : 0 < K)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
    calc (K : ℝ) * ((L : ℝ) + 1) ^ r
        ≤ (K : ℝ) ^ (r + 1) * ((L : ℝ) + 1) ^ r := by
            gcongr; exact le_self_pow₀ hK1 (Nat.succ_ne_zero r)
      _ ≤ (K : ℝ) ^ (r + 1) * ((L : ℝ) + 1) ^ (r + 1) := by
            gcongr; exact Nat.le_succ r
      _ = ((K : ℝ) * ((L : ℝ) + 1)) ^ (r + 1) := by rw [mul_pow]
  have hC_le : C * ((L : ℝ) + 1) ^ r ≤ (K : ℝ) * ((L : ℝ) + 1) ^ r := by gcongr
  calc C * ((L : ℝ) + 1) ^ r
      ≤ (K : ℝ) * ((L : ℝ) + 1) ^ r := hC_le
    _ ≤ ((K : ℝ) * ((L : ℝ) + 1)) ^ (r + 1) := hpow_r
    _ ≤ ((1 + δ) ^ L) ^ (r + 1) := pow_le_pow_left₀ (by positivity) hlin _
    _ = ((1 + δ) ^ (r + 1)) ^ L := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (1 + ε) ^ L := pow_le_pow_left₀ (by positivity) hpow_le _

private lemma growthRate_zero_of_B1_zero {A : InputNFA} (hB1 : wordCount (mkB A) 1 = 0) :
    growthRate A = 0 := by
  rw [growthRate]
  have hev : (fun m : ℕ => Real.rpow (wordCount A (m + 1) : ℝ) (1 / ((m : ℝ) + 1))) =ᶠ[Filter.atTop]
      fun _ => (0 : ℝ) := by
    change ∀ᶠ m : ℕ in Filter.atTop, _
    rw [Filter.eventually_atTop]
    refine ⟨A.stateCount, fun m hm => ?_⟩
    have hm_ge : A.stateCount ≤ m + 1 := by omega
    change Real.rpow (wordCount A (m + 1) : ℝ) (1 / ((m : ℝ) + 1)) = 0
    rw [wordCount_A_zero_of_B1_zero hB1 hm_ge, Nat.cast_zero]
    exact Real.zero_rpow (one_div_ne_zero (by positivity))
  rw [Filter.limsup_congr hev, Filter.limsup_const]

private lemma real_le_exp_half {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (x / 2) := by
  have hsum := Real.sum_le_exp_of_nonneg (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2)) 3
  have h3 : (∑ i ∈ Finset.range 3, (x / 2) ^ i / (Nat.factorial i : ℝ)) =
      1 + x / 2 + (x / 2) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [h3] at hsum
  nlinarith [sq_nonneg (x - 2)]

private lemma growthRate_seq_le_sigma (A : InputNFA) (L : ℕ) :
    Real.rpow (wordCount A (L + 1) : ℝ) (1 / ((L : ℝ) + 1)) ≤ (A.alphabetSize : ℝ) := by
  classical
  have hwc : wordCount A (L + 1) ≤ A.alphabetSize ^ (L + 1) := by
    calc wordCount A (L + 1) ≤ Fintype.card (Fin (L + 1) → Fin A.alphabetSize) :=
          Fintype.card_subtype_le _
      _ = A.alphabetSize ^ (L + 1) := by simp
  have hwcR : (wordCount A (L + 1) : ℝ) ≤ (A.alphabetSize : ℝ) ^ (L + 1) := by
    exact_mod_cast hwc
  calc Real.rpow (wordCount A (L + 1) : ℝ) (1 / ((L : ℝ) + 1))
      ≤ ((A.alphabetSize : ℝ) ^ (L + 1)) ^ (1 / ((L : ℝ) + 1)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hwcR (by positivity)
    _ = (A.alphabetSize : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        push_cast
        rw [mul_one_div_cancel (by positivity), Real.rpow_one]

private lemma growthRate_bdd (A : InputNFA) :
    Filter.atTop.IsBoundedUnder (· ≤ ·)
      (fun L => Real.rpow (wordCount A (L + 1) : ℝ) (1 / ((L : ℝ) + 1))) :=
  ⟨(A.alphabetSize : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall (growthRate_seq_le_sigma A))⟩

private lemma growthRate_cobdd (A : InputNFA) :
    Filter.atTop.IsCoboundedUnder (· ≤ ·)
      (fun L => Real.rpow (wordCount A (L + 1) : ℝ) (1 / ((L : ℝ) + 1))) :=
  ⟨0, fun _ hb =>
    let ⟨_, hn⟩ := (Filter.eventually_map.mp hb).exists
    (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hn⟩

private lemma growthRate_upper_bound (A : InputNFA) (hB1 : wordCount (mkB A) 1 ≠ 0)
    (m : ℕ) (hm2 : 2 ≤ m) (hσ_pos : 0 < A.alphabetSize) (hW_pos : 0 < wordCount (mkB A) m) :
    growthRate A ≤ (wordCount (mkB A) m : ℝ) ^ (1 / (m : ℝ)) := by
  classical
  have hm_pos : 0 < m := by omega
  have hW_ge1 : (1 : ℝ) ≤ (wordCount (mkB A) m : ℝ) := by exact_mod_cast hW_pos
  let f : ℕ → ℝ := fun L => Real.rpow (wordCount A (L + 1) : ℝ) (1 / ((L : ℝ) + 1))
  by_contra hlt
  push Not at hlt
  set target := (wordCount (mkB A) m : ℝ) ^ (1 / (m : ℝ))
  have htarget_pos : 0 < target := Real.rpow_pos_of_pos (by linarith) _
  set ε := (growthRate A - target) / (2 * target)
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hpoly := one_add_eps_pow_ge hε (A.stateCount - 1) ((A.alphabetSize : ℝ) ^ (m * A.stateCount))
  have hev : ∀ᶠ L : ℕ in Filter.atTop, f L ≤ (1 + ε) * target := by
    refine hpoly.mono fun L hL => ?_
    have hup := wordCount_A_upper hB1 m hm_pos (L + 1)
    have hq_nat : (L + 1) / m + 1 ≤ L + 1 := by
      have hdiv : (L + 1) / m ≤ L := by
        have := Nat.div_mul_le_self (L + 1) m
        nlinarith
      omega
    have hq_le : (((L + 1) / m : ℕ) : ℝ) + 1 ≤ (L : ℝ) + 1 := by exact_mod_cast hq_nat
    have hrem_lt : (L + 1) % m < m := Nat.mod_lt _ hm_pos
    have hN_pos : 0 < A.stateCount := by
      by_contra h0
      have h0' : A.stateCount = 0 := by omega
      have hpos1 : 0 < wordCount (mkB A) 1 := Nat.pos_of_ne_zero hB1
      rw [wordCount, Fintype.card_pos_iff] at hpos1
      obtain ⟨⟨w, hw⟩⟩ := hpos1
      rw [NFA.accepts_iff_exists_path] at hw
      obtain ⟨p, _, _⟩ := hw
      have : Fin A.stateCount := p
      rw [h0'] at this
      exact Fin.elim0 this
    have hexp_le : m * (A.stateCount - 1) + (L + 1) % m ≤ m * A.stateCount := by
      have hN1 : A.stateCount = (A.stateCount - 1) + 1 := by omega
      conv_rhs => rw [hN1, Nat.mul_add, Nat.mul_one]
      omega
    have hsig1 : (1 : ℝ) ≤ (A.alphabetSize : ℝ) := by exact_mod_cast hσ_pos
    have hupR : (wordCount A (L + 1) : ℝ) ≤
        ((A.alphabetSize : ℝ) ^ (m * A.stateCount) * ((L : ℝ) + 1) ^ (A.stateCount - 1)) *
        (wordCount (mkB A) m : ℝ) ^ ((L + 1) / m) := by
      calc (wordCount A (L + 1) : ℝ)
          ≤ (((L + 1) / m : ℕ) + 1 : ℝ) ^ (A.stateCount - 1) *
              (A.alphabetSize : ℝ) ^ (m * (A.stateCount - 1) + (L + 1) % m) *
              (wordCount (mkB A) m : ℝ) ^ ((L + 1) / m) := by exact_mod_cast hup
        _ ≤ ((L : ℝ) + 1) ^ (A.stateCount - 1) *
              (A.alphabetSize : ℝ) ^ (m * A.stateCount) *
              (wordCount (mkB A) m : ℝ) ^ ((L + 1) / m) := by gcongr
        _ = _ := by ring
    have hW_sub : (wordCount (mkB A) m : ℝ) ^ (((L + 1) / m : ℕ) : ℝ) ≤
        (wordCount (mkB A) m : ℝ) ^ (((L : ℝ) + 1) / (m : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hW_ge1
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.div_mul_le_self (L + 1) m)
    have hW_mul : (wordCount (mkB A) m : ℝ) ^ ((L + 1) / m) ≤
        (wordCount (mkB A) m : ℝ) ^ (((L : ℝ) + 1) / (m : ℝ)) := by
      rwa [← Real.rpow_natCast]
    have hpow_comb : (wordCount A (L + 1) : ℝ) ≤
        (1 + ε) ^ (L + 1) * (wordCount (mkB A) m : ℝ) ^ (((L : ℝ) + 1) / (m : ℝ)) := by
      have hL1 : (1 + ε) ^ L ≤ (1 + ε) ^ (L + 1) :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + ε) (Nat.le_succ L)
      exact hupR.trans (mul_le_mul (hL.trans hL1) hW_mul (by positivity) (by positivity))
    calc f L ≤ ((1 + ε) ^ (L + 1) * (wordCount (mkB A) m : ℝ) ^ (((L : ℝ) + 1) / (m : ℝ))) ^
            (1 / ((L : ℝ) + 1)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hpow_comb (by positivity)
      _ = ((1 + ε) ^ (L + 1)) ^ (1 / ((L : ℝ) + 1)) *
            ((wordCount (mkB A) m : ℝ) ^ (((L : ℝ) + 1) / (m : ℝ))) ^ (1 / ((L : ℝ) + 1)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (1 + ε) * target := by
          congr 1
          · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            push_cast
            rw [mul_one_div_cancel (by positivity), Real.rpow_one]
          · rw [← Real.rpow_mul (by positivity)]
            congr 1
            have hmR : (m : ℝ) ≠ 0 := by positivity
            have hL1R : (L : ℝ) + 1 ≠ 0 := by positivity
            field_simp
  have hsup : growthRate A ≤ (1 + ε) * target :=
    Filter.limsup_le_of_le (growthRate_cobdd A) hev
  have h_eq : (1 + ε) * target = (growthRate A + target) / 2 := by
    dsimp [ε]; field_simp; ring
  linarith

private lemma growthRate_ge_one (A : InputNFA) (hB1 : wordCount (mkB A) 1 ≠ 0)
    (m : ℕ) (hm_pos : 0 < m) :
    1 ≤ growthRate A := by
  obtain ⟨c, a, b, M, _, _, hM_pos, hpow_lower⟩ := wordCount_A_lower hB1 m
  let L_seq : ℕ → ℕ := fun s => a + (s + 1) * m + s * c + b
  have hL_pos : ∀ s, 0 < L_seq s := fun s => by dsimp [L_seq]; nlinarith
  rw [growthRate]
  apply Filter.le_limsup_of_le (growthRate_bdd A)
  intro u hu
  rw [Filter.eventually_atTop] at hu
  obtain ⟨N0, hN0⟩ := hu
  have hL_ge : N0 + 1 ≤ L_seq N0 := by
    have hmul : N0 + 1 ≤ (N0 + 1) * m := Nat.le_mul_of_pos_right _ hm_pos
    dsimp [L_seq]
    omega
  have hu1 := hN0 (L_seq N0 - 1) (by omega)
  have hsub1 : L_seq N0 - 1 + 1 = L_seq N0 := Nat.sub_add_cancel (hL_pos N0)
  have hwc1 : 1 ≤ wordCount A (L_seq N0) := by
    calc 1 ≤ M ^ (N0 + 1) := Nat.one_le_pow (N0 + 1) M hM_pos
      _ ≤ wordCount A (L_seq N0) := hpow_lower N0
  have hf1 : (1 : ℝ) ≤ Real.rpow (wordCount A (L_seq N0 - 1 + 1) : ℝ) (1 / ((L_seq N0 - 1 : ℕ) + 1 : ℝ)) := by
    rw [hsub1]
    have h1 : (1 : ℝ) ≤ (wordCount A (L_seq N0) : ℝ) := by exact_mod_cast hwc1
    exact Real.one_le_rpow h1 (by positivity)
  exact hf1.trans (by simpa [Nat.cast_add, Nat.cast_one] using hu1)

private lemma growthRate_lower_bound (A : InputNFA)
    (m : ℕ) (hm_pos : 0 < m) (hN_pos : 0 < A.stateCount)
    (hW_pos : 0 < wordCount (mkB A) m) (hlam_ge1 : 1 ≤ growthRate A)
    {c a b M : ℕ} (hW_bound : wordCount (mkB A) m ≤ A.stateCount ^ 2 * M) (_hM_pos : 0 < M)
    (hpow_lower : ∀ s : ℕ, M ^ (s + 1) ≤ wordCount A (a + (s + 1) * m + s * c + b)) :
    ((wordCount (mkB A) m : ℝ) / (A.stateCount : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) ≤ growthRate A := by
  let L_seq : ℕ → ℕ := fun s => a + (s + 1) * m + s * c + b
  have hL_pos : ∀ s, 0 < L_seq s := fun s => by dsimp [L_seq]; nlinarith
  have hW_posR : (0 : ℝ) < (wordCount (mkB A) m : ℝ) := by exact_mod_cast hW_pos
  have hW_leM : (wordCount (mkB A) m : ℝ) ≤ (A.stateCount : ℝ) ^ 2 * (M : ℝ) := by
    have h0 : (wordCount (mkB A) m : ℝ) ≤ ((A.stateCount ^ 2 * M : ℕ) : ℝ) := Nat.cast_le.mpr hW_bound
    push_cast at h0
    exact h0
  set q_base := (wordCount (mkB A) m : ℝ) / (A.stateCount : ℝ) ^ 2
  have hq_pos : 0 < q_base := div_pos hW_posR (by positivity)
  have hM_ge_q : q_base ≤ (M : ℝ) := by
    dsimp [q_base]
    rw [div_le_iff₀ (by positivity)]
    linarith
  by_cases hq_le1 : q_base ≤ 1
  · exact (Real.rpow_le_one hq_pos.le hq_le1 (by positivity)).trans hlam_ge1
  · have hq_gt1 : 1 < q_base := lt_of_not_ge hq_le1
    have hcont : ContinuousAt (fun x : ℝ => q_base ^ x) (1 / ((m + c : ℕ) : ℝ)) :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hq_pos.ne')
    have htend_exp : Filter.Tendsto (fun s : ℕ => ((s : ℝ) + 1) / (L_seq s : ℝ))
        Filter.atTop (nhds (1 / ((m + c : ℕ) : ℝ))) := by
      have h_inv : ∀ s : ℕ, ((s : ℝ) + 1) / (L_seq s : ℝ) =
          1 / (((m : ℝ) + (c : ℝ)) + ((a : ℝ) + (b : ℝ) - (c : ℝ)) / ((s : ℝ) + 1)) := by
        intro s
        have hL_eq : (L_seq s : ℝ) = ((s : ℝ) + 1) * ((m : ℝ) + (c : ℝ)) + ((a : ℝ) + (b : ℝ) - (c : ℝ)) := by
          dsimp [L_seq]; push_cast; ring
        rw [hL_eq]
        have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
        have hL0 : ((s : ℝ) + 1) * ((m : ℝ) + (c : ℝ)) + ((a : ℝ) + (b : ℝ) - (c : ℝ)) ≠ 0 := by
          rw [← hL_eq]; exact_mod_cast (hL_pos s).ne'
        field_simp
      simp_rw [h_inv]
      have hdiv0 : Filter.Tendsto (fun s : ℕ => ((a : ℝ) + (b : ℝ) - (c : ℝ)) / ((s : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hden : Filter.Tendsto (fun s : ℕ => ((m : ℝ) + (c : ℝ)) +
          ((a : ℝ) + (b : ℝ) - (c : ℝ)) / ((s : ℝ) + 1)) Filter.atTop (nhds (((m : ℝ) + (c : ℝ)) + 0)) :=
        tendsto_const_nhds.add hdiv0
      rw [add_zero] at hden
      have hdiv_tend : Filter.Tendsto (fun s : ℕ => (1 : ℝ) / (((m : ℝ) + (c : ℝ)) +
          ((a : ℝ) + (b : ℝ) - (c : ℝ)) / ((s : ℝ) + 1))) Filter.atTop (nhds (1 / ((m : ℝ) + (c : ℝ)))) :=
        tendsto_const_nhds.div hden (by positivity)
      simpa [Nat.cast_add] using hdiv_tend
    have htend := hcont.tendsto.comp htend_exp
    rw [growthRate]
    apply Filter.le_limsup_of_le (growthRate_bdd A)
    intro u hu
    rw [Filter.eventually_atTop] at hu
    obtain ⟨N0, hN0⟩ := hu
    have hle_ev : ∀ᶠ s : ℕ in Filter.atTop, q_base ^ (((s : ℝ) + 1) / (L_seq s : ℝ)) ≤ u := by
      rw [Filter.eventually_atTop]
      refine ⟨N0 + 1, fun s hs => ?_⟩
      have hsN0 : N0 + 1 ≤ L_seq s := by
        have hmul : s ≤ s * m := Nat.le_mul_of_pos_right s hm_pos
        have hL_def : L_seq s = a + (s + 1) * m + s * c + b := rfl
        nlinarith
      have h_fu := hN0 (L_seq s - 1) (by omega)
      have hsub1 : L_seq s - 1 + 1 = L_seq s := Nat.sub_add_cancel (hL_pos s)
      have hsub1_R : ((L_seq s - 1 : ℕ) : ℝ) + 1 = (L_seq s : ℝ) := by
        rw [Nat.cast_sub (hL_pos s), Nat.cast_one]; ring
      have hpow_q : q_base ^ (((s : ℝ) + 1) / (L_seq s : ℝ)) ≤
          Real.rpow (wordCount A (L_seq s - 1 + 1) : ℝ) (1 / (((L_seq s - 1 : ℕ) : ℝ) + 1)) := by
        have hM_le_wc : ((M : ℝ) ^ (s + 1)) ≤ (wordCount A (L_seq s) : ℝ) := by
          exact_mod_cast hpow_lower s
        have hq_pow : q_base ^ (s + 1) ≤ (wordCount A (L_seq s) : ℝ) := by
          calc q_base ^ (s + 1) ≤ (M : ℝ) ^ (s + 1) := pow_le_pow_left₀ hq_pos.le hM_ge_q _
            _ ≤ (wordCount A (L_seq s) : ℝ) := hM_le_wc
        have hq_rpow : q_base ^ ((s : ℝ) + 1) ≤ (wordCount A (L_seq s) : ℝ) := by
          simpa [← Real.rpow_natCast] using hq_pow
        calc q_base ^ (((s : ℝ) + 1) / (L_seq s : ℝ))
            = (q_base ^ ((s : ℝ) + 1)) ^ (1 / (L_seq s : ℝ)) := by
                rw [← Real.rpow_mul hq_pos.le]; congr 1; ring
          _ ≤ (wordCount A (L_seq s) : ℝ) ^ (1 / (L_seq s : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hq_rpow (by positivity)
          _ = Real.rpow (wordCount A (L_seq s - 1 + 1) : ℝ) (1 / (((L_seq s - 1 : ℕ) : ℝ) + 1)) := by
                rw [hsub1, hsub1_R]; rfl
      exact hpow_q.trans h_fu
    exact isClosed_Iic.mem_of_tendsto htend hle_ev

private lemma W_rpow_split (W lam : ℝ) (N σ m c : ℕ)
    (hW_pos : 0 < W) (hW_le_pow : W ≤ (σ : ℝ) ^ m) (hm_pos : 0 < m)
    (hN_pos : 0 < N) (hσ_pos : 0 < σ) (hc_le : c ≤ N - 1) (hlam_ge1 : 1 ≤ lam)
    (hlam_lower : (W / (N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) ≤ lam) :
    W ^ (1 / (m : ℝ)) ≤ (N : ℝ) ^ (2 / (m : ℝ)) * (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) * lam := by
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmc_pos : (0 : ℝ) < ((m + c : ℕ) : ℝ) := by positivity
  have hexp_sum : 1 / (m : ℝ) = 1 / ((m + c : ℕ) : ℝ) + (c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ)) := by
    push_cast; field_simp
  have hW_eq : W ^ (1 / (m : ℝ)) = W ^ (1 / ((m + c : ℕ) : ℝ)) * W ^ ((c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ))) := by
    rw [hexp_sum, Real.rpow_add hW_pos]
  have hW_part1 : W ^ (1 / ((m + c : ℕ) : ℝ)) ≤ (N : ℝ) ^ (2 / (m : ℝ)) * lam := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    have hdiv : (W / (N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) =
        W ^ (1 / ((m + c : ℕ) : ℝ)) / ((N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) :=
      Real.div_rpow hW_pos.le (by positivity) _
    rw [hdiv] at hlam_lower
    have hN_pow : ((N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) ≤ (N : ℝ) ^ (2 / (m : ℝ)) := by
      have h1 : ((N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) = (N : ℝ) ^ (2 / ((m + c : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; congr 1; ring
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le hN_ge1
      exact div_le_div_of_nonneg_left (by norm_num) hmR_pos (by exact_mod_cast (by omega : m ≤ m + c))
    have hN2_pos : 0 < ((N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) := by positivity
    rw [div_le_iff₀ hN2_pos] at hlam_lower
    calc W ^ (1 / ((m + c : ℕ) : ℝ))
        ≤ lam * ((N : ℝ) ^ 2) ^ (1 / ((m + c : ℕ) : ℝ)) := hlam_lower
      _ ≤ lam * (N : ℝ) ^ (2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hN_pow (by linarith)
      _ = (N : ℝ) ^ (2 / (m : ℝ)) * lam := mul_comm _ _
  have hW_part2 : W ^ ((c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ))) ≤
      (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) := by
    have hsig_ge1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ_pos
    calc W ^ ((c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ)))
        ≤ ((σ : ℝ) ^ m) ^ ((c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ))) :=
          Real.rpow_le_rpow hW_pos.le hW_le_pow (by positivity)
      _ = (σ : ℝ) ^ ((c : ℝ) / ((m + c : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; field_simp
      _ ≤ (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hsig_ge1
          have hc1 : (c : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
          calc (c : ℝ) / ((m + c : ℕ) : ℝ) ≤ (c : ℝ) / (m : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmR_pos (by exact_mod_cast (by omega : m ≤ m + c))
            _ ≤ ((N - 1 : ℕ) : ℝ) / (m : ℝ) :=
                div_le_div_of_nonneg_right hc1 hmR_pos.le
  calc W ^ (1 / (m : ℝ)) = W ^ (1 / ((m + c : ℕ) : ℝ)) * W ^ ((c : ℝ) / ((m : ℝ) * ((m + c : ℕ) : ℝ))) := hW_eq
    _ ≤ ((N : ℝ) ^ (2 / (m : ℝ)) * lam) * (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) :=
        mul_le_mul hW_part1 hW_part2 (by positivity) (by positivity)
    _ = (N : ℝ) ^ (2 / (m : ℝ)) * (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) * lam := by ring

private lemma factor_upper_bound (k m N σ : ℕ) (hk : 2 ≤ k)
    (hm_eq : m = 2 * k * (1 + 2 * N + σ * (N - 1))) (hN_pos : 0 < N) (hσ_pos : 0 < σ) :
    (5 / 4 : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (2 / (m : ℝ)) *
      (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 + 1 / (2 * (k : ℝ)) := by
  set S := 1 + 2 * N + σ * (N - 1)
  have hS_pos : 0 < S := by dsimp [S]; omega
  have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
  have hN_exp : (N : ℝ) ^ (2 : ℕ) ≤ Real.exp (N : ℝ) := by
    calc (N : ℝ) ^ (2 : ℕ) ≤ (Real.exp ((N : ℝ) / 2)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (real_le_exp_half (Nat.cast_nonneg _)) 2
      _ = Real.exp ((2 : ℕ) * ((N : ℝ) / 2)) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (N : ℝ) := by congr 1; ring
  have hsig_exp : (σ : ℝ) ^ (N - 1) ≤ Real.exp (((σ * (N - 1) : ℕ) : ℝ) / 2) := by
    calc (σ : ℝ) ^ (N - 1) ≤ (Real.exp ((σ : ℝ) / 2)) ^ (N - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (real_le_exp_half (Nat.cast_nonneg _)) _
      _ = Real.exp (((N - 1 : ℕ) : ℝ) * ((σ : ℝ) / 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (((σ * (N - 1) : ℕ) : ℝ) / 2) := by push_cast; congr 1; ring
  have hprod_exp : (5 / 4 : ℝ) * (N : ℝ) ^ 2 * (σ : ℝ) ^ (N - 1) ≤ Real.exp ((S : ℝ) / 2) := by
    calc (5 / 4 : ℝ) * (N : ℝ) ^ 2 * (σ : ℝ) ^ (N - 1)
        ≤ Real.exp (1 / 2) * Real.exp (N : ℝ) * Real.exp (((σ * (N - 1) : ℕ) : ℝ) / 2) := by
          gcongr
      _ = Real.exp (1 / 2 + (N : ℝ) + ((σ * (N - 1) : ℕ) : ℝ) / 2) := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.exp ((S : ℝ) / 2) := by
          dsimp [S]; push_cast; congr 1; ring
  have hrpow_prod : ((5 / 4 : ℝ) * (N : ℝ) ^ 2 * (σ : ℝ) ^ (N - 1)) ^ (1 / (m : ℝ)) =
      (5 / 4 : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (2 / (m : ℝ)) * (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    · congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      push_cast; congr 1; ring
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
  have hexp_bound : Real.exp (1 / (4 * (k : ℝ))) ≤ 1 + 1 / (2 * (k : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hu1 : 0 < 1 - 1 / (4 * (k : ℝ)) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hneg := Real.add_one_le_exp (-(1 / (4 * (k : ℝ))))
    rw [Real.exp_neg] at hneg
    have hinv : Real.exp (1 / (4 * (k : ℝ))) ≤ (1 - 1 / (4 * (k : ℝ)))⁻¹ := by
      have : 1 - 1 / (4 * (k : ℝ)) ≤ (Real.exp (1 / (4 * (k : ℝ))))⁻¹ := by linarith
      simpa using inv_anti₀ hu1 this
    have hrat : (1 - 1 / (4 * (k : ℝ)))⁻¹ ≤ 1 + 1 / (2 * (k : ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ hu1]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      field_simp
      nlinarith
    exact hinv.trans hrat
  calc (5 / 4 : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (2 / (m : ℝ)) *
          (σ : ℝ) ^ (((N - 1 : ℕ) : ℝ) / (m : ℝ))
      = ((5 / 4 : ℝ) * (N : ℝ) ^ 2 * (σ : ℝ) ^ (N - 1)) ^ (1 / (m : ℝ)) := hrpow_prod.symm
    _ ≤ (Real.exp ((S : ℝ) / 2)) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hprod_exp (by positivity)
    _ = Real.exp ((S : ℝ) / 2 * (1 / (m : ℝ))) := (Real.exp_mul _ _).symm
    _ = Real.exp (1 / (4 * (k : ℝ))) := by
        have hmR : (m : ℝ) = 2 * (k : ℝ) * (S : ℝ) := by rw [hm_eq]; push_cast; rfl
        have hSR : (S : ℝ) ≠ 0 := by exact_mod_cast hS_pos.ne'
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        rw [hmR]; congr 1; field_simp; ring
    _ ≤ 1 + 1 / (2 * (k : ℝ)) := hexp_bound

private lemma factor_lower_bound (k m : ℕ) (hk : 2 ≤ k) (hm6k : 6 * k ≤ m) :
    1 - 1 / (2 * (k : ℝ)) ≤ (3 / 4 : ℝ) ^ (1 / (m : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h34 : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hlin : 1 - 1 / (2 * (k : ℝ)) ≤ Real.exp (-(1 / (2 * (m : ℝ)))) := by
    have h1 : 1 - 1 / (2 * (m : ℝ)) ≤ Real.exp (-(1 / (2 * (m : ℝ)))) := by
      have := Real.add_one_le_exp (-(1 / (2 * (m : ℝ)))); linarith
    have hm6kR : 6 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6k
    have hfrac : 1 / (2 * (m : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  calc 1 - 1 / (2 * (k : ℝ)) ≤ Real.exp (-(1 / (2 * (m : ℝ)))) := hlin
    _ = Real.exp (-(1 / 2 : ℝ) * (1 / (m : ℝ))) := by congr 1; ring
    _ = (Real.exp (-(1 / 2 : ℝ))) ^ (1 / (m : ℝ)) := Real.exp_mul _ _
    _ ≤ (3 / 4 : ℝ) ^ (1 / (m : ℝ)) :=
        Real.rpow_le_rpow (Real.exp_pos _).le h34 (by positivity)

open Classical in
theorem OMA.solution : OMA.R_mo_199797_R1.H2 := by
  intro A k hk
  dsimp only
  have h_mkB :
      ∀ (i1 : ∀ p, Decidable ((∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
          ∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w)))
        (i2 : ∀ p, Decidable ((∃ i ∈ A.toNFA.start, ∃ w, Nonempty (A.toNFA.Path i p w)) ∧
          ∃ f ∈ A.toNFA.accept, ∃ w, Nonempty (A.toNFA.Path p f w)))
        (i3 : ∀ p a q, Decidable (A.transition p a q = true ∧ ∃ w, Nonempty (A.toNFA.Path q p w))),
      ({ stateCount := A.stateCount
         alphabetSize := A.alphabetSize
         initial := fun p => @decide _ (i1 p)
         final := fun p => @decide _ (i2 p)
         transition := fun p a q => @decide _ (i3 p a q) } : InputNFA) = mkB A := by
    intro i1 i2 i3
    dsimp [mkB]
    congr 1 <;> funext <;> exact decide_eq_decide.mpr Iff.rfl
  intro e z hz
  rw [h_mkB] at hz
  clear h_mkB
  set m := 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1))
  have hm_def : m = 2 * k * (1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1)) := rfl
  by_cases hB1 : wordCount (mkB A) 1 = 0
  · rw [if_pos hB1] at hz
    subst hz
    rw [growthRate_zero_of_B1_zero hB1]
    simp
  · rw [if_neg hB1] at hz
    rcases hz with ⟨he_lo, he_hi, hz_err⟩
    have hpos1 : 0 < wordCount (mkB A) 1 := Nat.pos_of_ne_zero hB1
    have hN_pos : 0 < A.stateCount := by
      by_contra h0
      have h0' : A.stateCount = 0 := by omega
      rw [wordCount, Fintype.card_pos_iff] at hpos1
      obtain ⟨⟨w, hw⟩⟩ := hpos1
      rw [NFA.accepts_iff_exists_path] at hw
      obtain ⟨p, _, _⟩ := hw
      have : Fin A.stateCount := p
      rw [h0'] at this
      exact Fin.elim0 this
    have hσ_pos : 0 < A.alphabetSize := by
      by_contra h0
      have h0' : A.alphabetSize = 0 := by omega
      rw [wordCount, Fintype.card_pos_iff] at hpos1
      obtain ⟨⟨w, _⟩⟩ := hpos1
      have : Fin A.alphabetSize := w 0
      rw [h0'] at this
      exact Fin.elim0 this
    set S := 1 + 2 * A.stateCount + A.alphabetSize * (A.stateCount - 1)
    have hS_ge3 : 3 ≤ S := by dsimp [S]; omega
    have hm_pos : 0 < m := by rw [hm_def]; nlinarith
    have hm2 : 2 ≤ m := by rw [hm_def]; nlinarith
    have hm_ge6k : 6 * k ≤ m := by rw [hm_def]; nlinarith [hS_ge3]
    have hW_pos : 0 < wordCount (mkB A) m := wordCount_B_pos hB1 m
    have hW_le_pow : wordCount (mkB A) m ≤ A.alphabetSize ^ m := by
      calc wordCount (mkB A) m ≤ Fintype.card (Fin m → Fin A.alphabetSize) :=
            Fintype.card_subtype_le _
        _ = A.alphabetSize ^ m := by simp
    have hW_le_powR : (wordCount (mkB A) m : ℝ) ≤ (A.alphabetSize : ℝ) ^ m := by exact_mod_cast hW_le_pow
    have hlam_upper := growthRate_upper_bound A hB1 m hm2 hσ_pos hW_pos
    have hlam_ge1 := growthRate_ge_one A hB1 m hm_pos
    obtain ⟨c, a, b, M, hc_le, hW_bound, hM_pos, hpow_lower⟩ := wordCount_A_lower hB1 m
    have hlam_lower := growthRate_lower_bound A m hm_pos hN_pos hW_pos hlam_ge1 hW_bound hM_pos hpow_lower
    have hW_posR : (0 : ℝ) < (wordCount (mkB A) m : ℝ) := by exact_mod_cast hW_pos
    have hW_split := W_rpow_split (wordCount (mkB A) m : ℝ) (growthRate A)
      A.stateCount A.alphabetSize m c hW_posR hW_le_powR hm_pos hN_pos hσ_pos hc_le hlam_ge1 hlam_lower
    have hfactor_upper := factor_upper_bound k m A.stateCount A.alphabetSize hk hm_def hN_pos hσ_pos
    have hfactor_lower := factor_lower_bound k m hk hm_ge6k
    set W : ℝ := (wordCount (mkB A) m : ℝ)
    have he_pos : 0 < e := by linarith
    have he_upper : e ^ (1 / (m : ℝ)) ≤ (1 + 1 / (2 * (k : ℝ))) * growthRate A := by
      calc e ^ (1 / (m : ℝ)) ≤ ((5 / 4 : ℝ) * W) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow he_pos.le he_hi (by positivity)
        _ = (5 / 4 : ℝ) ^ (1 / (m : ℝ)) * W ^ (1 / (m : ℝ)) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (5 / 4 : ℝ) ^ (1 / (m : ℝ)) * ((A.stateCount : ℝ) ^ (2 / (m : ℝ)) *
              (A.alphabetSize : ℝ) ^ (((A.stateCount - 1 : ℕ) : ℝ) / (m : ℝ)) * growthRate A) :=
            mul_le_mul_of_nonneg_left hW_split (by positivity)
        _ = ((5 / 4 : ℝ) ^ (1 / (m : ℝ)) * (A.stateCount : ℝ) ^ (2 / (m : ℝ)) *
              (A.alphabetSize : ℝ) ^ (((A.stateCount - 1 : ℕ) : ℝ) / (m : ℝ))) * growthRate A := by ring
        _ ≤ (1 + 1 / (2 * (k : ℝ))) * growthRate A :=
            mul_le_mul_of_nonneg_right hfactor_upper (by linarith)
    have he_lower : (1 - 1 / (2 * (k : ℝ))) * growthRate A ≤ e ^ (1 / (m : ℝ)) := by
      calc (1 - 1 / (2 * (k : ℝ))) * growthRate A
          ≤ (3 / 4 : ℝ) ^ (1 / (m : ℝ)) * growthRate A :=
            mul_le_mul_of_nonneg_right hfactor_lower (by linarith)
        _ ≤ (3 / 4 : ℝ) ^ (1 / (m : ℝ)) * W ^ (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlam_upper (by positivity)
        _ = ((3 / 4 : ℝ) * W) ^ (1 / (m : ℝ)) :=
            (Real.mul_rpow (by positivity) (by positivity)).symm
        _ ≤ e ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (by positivity) he_lo (by positivity)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hz_abs := abs_le.mp hz_err
    have hlam_inv_ge : 1 / (2 * (k : ℝ)) ≤ growthRate A / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hlam_ge1 (by positivity)
    have hz_upper : z - growthRate A ≤ growthRate A / (k : ℝ) := by
      have h_eq : (1 + 1 / (2 * (k : ℝ))) * growthRate A = growthRate A + growthRate A / (2 * (k : ℝ)) := by
        field_simp
      have h2k : growthRate A / (2 * (k : ℝ)) + growthRate A / (2 * (k : ℝ)) = growthRate A / (k : ℝ) := by
        ring
      linarith
    have hz_lower : -(growthRate A / (k : ℝ)) ≤ z - growthRate A := by
      have h_eq : (1 - 1 / (2 * (k : ℝ))) * growthRate A = growthRate A - growthRate A / (2 * (k : ℝ)) := by
        field_simp
      have h2k : growthRate A / (2 * (k : ℝ)) + growthRate A / (2 * (k : ℝ)) = growthRate A / (k : ℝ) := by
        ring
      linarith
    exact abs_le.mpr ⟨hz_lower, hz_upper⟩
