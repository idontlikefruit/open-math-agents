import OMAReductions.R_oeis_a117150_R1

open OMA.S_oeis_a117150

private noncomputable def mex (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l}

private theorem list_bound (l : List ℕ) : ∃ b : ℕ, ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max a b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hb x hx).trans (le_max_right _ _)

private theorem mex_spec (l : List ℕ) : 0 < mex l ∧ mex l ∉ l := by
  obtain ⟨b, hb⟩ := list_bound l
  have h : ({m : ℕ | 0 < m ∧ m ∉ l} : Set ℕ).Nonempty := by
    refine ⟨b + 1, Nat.zero_lt_succ b, ?_⟩
    intro hm
    have := hb _ hm
    omega
  exact Nat.sInf_mem h

private theorem mex_le {l : List ℕ} {x : ℕ} (hx : 0 < x) (hm : x ∉ l) :
    mex l ≤ x :=
  Nat.sInf_le (show x ∈ {m : ℕ | 0 < m ∧ m ∉ l} from ⟨hx, hm⟩)

private theorem mex_append (l : List ℕ) (x : ℕ) : mex l ≤ mex (l ++ [x]) :=
  mex_le (mex_spec _).1 (fun h => (mex_spec (l ++ [x])).2 (List.mem_append_left _ h))

private theorem mex_append_self (l : List ℕ) : mex l < mex (l ++ [mex l]) := by
  apply lt_of_le_of_ne (mex_append _ _)
  intro he
  exact (mex_spec (l ++ [mex l])).2 (by rw [← he]; simp)

private theorem build_length (n : ℕ) : (build n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [build, step]
    split <;> simp [ih, Nat.add_assoc]

private theorem build_even_insert (k : ℕ) :
    build (2 * k + 1) =
      build (2 * k) ++ [(build (2 * k)).getLastD 0 + (2 * k + 2)] := by
  rw [build, step, build_length, if_pos (by omega)]

private theorem build_odd_insert (k : ℕ) :
    build (2 * k + 2) = build (2 * k + 1) ++ [mex (build (2 * k + 1))] := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, build, step, build_length,
    if_neg (by omega)]
  rfl

private theorem last_snoc (l : List ℕ) (a : ℕ) : (l ++ [a]).getLastD 0 = a := by
  simp

-- At an odd index, the next even insertion is larger than all entries so far.
-- Each pair of insertions also increases the least missing positive integer.
private theorem odd_state (k : ℕ) :
    (∀ x ∈ build (2*k), x ≤ (build (2*k)).getLastD 0 + (2*k+1)) ∧
    (build (2*k)).getLastD 0 < mex (build (2*k)) ∧
    k + 2 ≤ mex (build (2*k)) := by
  induction k with
  | zero =>
    have hm := mex_spec [1]
    change (∀ x ∈ [1], x ≤ 1 + 1) ∧ 1 < mex [1] ∧ 2 ≤ mex [1]
    have hne : mex [1] ≠ 1 := fun h => hm.2 (by simp [h])
    exact ⟨by simp, by omega, by omega⟩
  | succ k ih =>
    rw [show 2 * (k + 1) = 2*k+2 by omega, build_odd_insert, last_snoc]
    have hmono : mex (build (2*k)) ≤ mex (build (2*k+1)) := by
      rw [build_even_insert]
      exact mex_append _ _
    have hinc := mex_append_self (build (2*k+1))
    refine ⟨?_, hinc, by omega⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [build_even_insert] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hb := ih.1 x hx
        have hl := ih.2.1
        omega
      · simp only [List.mem_singleton] at hx
        have hl := ih.2.1
        omega
    · simp only [List.mem_singleton] at hx
      omega

private theorem build_fresh (n : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ∉ build n ∧ build (n+1) = build n ++ [t] := by
  by_cases h : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, build_even_insert]
    refine ⟨_, by omega, ?_, rfl⟩
    intro ht
    have := (odd_state (n/2)).1 _ ht
    omega
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2) + 2 by omega, build_odd_insert]
    exact ⟨_, (mex_spec _).1, (mex_spec _).2, rfl⟩

private theorem last_positive (n : ℕ) : 0 < (build n).getLastD 0 := by
  cases n with
  | zero => decide
  | succ n =>
    obtain ⟨t, ht, _, he⟩ := build_fresh n
    rw [he, last_snoc]
    exact ht

private theorem occurs_iff (x n : ℕ) :
    x ∈ build n ↔ ∃ k ≤ n, (build k).getLastD 0 = x := by
  induction n with
  | zero => simp [build, eq_comm]
  | succ n ih =>
    obtain ⟨t, _, _, he⟩ := build_fresh n
    constructor
    · rw [he, List.mem_append]
      rintro (hx | hx)
      · obtain ⟨k, hk, hkx⟩ := ih.mp hx
        exact ⟨k, by omega, hkx⟩
      · exact ⟨n+1, le_rfl, by simpa [he, last_snoc, eq_comm] using hx⟩
    · rintro ⟨k, hk, hkx⟩
      by_cases hk' : k ≤ n
      · rw [he]
        exact List.mem_append_left _ (ih.mpr ⟨k, hk', hkx⟩)
      · have hkn : k = n + 1 := by omega
        simp [hkn, he] at hkx
        simp [he, hkx]

private theorem last_injective : Function.Injective (fun n => (build n).getLastD 0) := by
  intro i j he
  have no_lt : ∀ a b : ℕ, a < b → (build a).getLastD 0 ≠ (build b).getLastD 0 := by
    intro a b hab hab'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    obtain ⟨t, _, hnot, heq⟩ := build_fresh n
    rw [heq, last_snoc] at hab'
    exact hnot ((occurs_iff t n).mpr ⟨a, by omega, hab'⟩)
  exact le_antisymm (by by_contra! h; exact no_lt j i h he.symm)
    (by by_contra! h; exact no_lt i j h he)

theorem OMA.solution : OMA.R_oeis_a117150_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact last_positive (n-1)
  · intro i hi j hj he
    have hij := last_injective he
    change 0 < i at hi
    change 0 < j at hj
    omega
  · intro x hx
    change 0 < x at hx
    have hm : x ∈ build (2*x) := by
      by_contra hn
      have hle := mex_le hx hn
      have hge := (odd_state x).2.2
      omega
    obtain ⟨k, _, hk⟩ := (occurs_iff x (2*x)).mp hm
    exact ⟨k + 1, Nat.zero_lt_succ k, by simpa [A094077] using hk⟩
