import OMAStatements.S_arxiv_2306_17816
import Mathlib

open OMA.S_arxiv_2306_17816 in
theorem OMA.qh (m : ℕ) :
    quarterSquare (((m + 2 : ℕ)) : ℤ) = quarterSquare (m : ℤ) + m + 1 ∧
    halfSquare (((m + 2 : ℕ)) : ℤ) = halfSquare (m : ℤ) + 2 * m + 2 ∧
    2 * quarterSquare (((m + 2 : ℕ)) : ℤ) ≤ halfSquare (((m + 2 : ℕ)) : ℤ) := by
  unfold quarterSquare halfSquare
  push_cast
  have e : ((m : ℤ) + 2) ^ 2 = (m : ℤ) ^ 2 + 4 * m + 4 := by ring
  rw [e]
  generalize (m : ℤ) ^ 2 = s
  omega

open OMA.S_arxiv_2306_17816 in
theorem OMA.level (T S : Support) (hs : SkeinSupports T S) (m : ℕ) (hm : 0 < m)
    (ih : ∀ i, i < m → ∀ h q : ℤ,
      (T m i h q → tRegion m i h q) ∧ (S m i h q → sRegion m i h q)) :
    ∀ i, i < m + 2 → ∀ h q : ℤ,
      (T (m + 2) i h q → tRegion ((m + 2 : ℕ) : ℤ) i h q) ∧
      (S (m + 2) i h q → sRegion ((m + 2 : ℕ) : ℤ) i h q) := by
  obtain ⟨hQ, hH, hQH⟩ := OMA.qh m
  have hT : ∀ i, i < m + 2 → ∀ h q : ℤ,
      T (m + 2) i h q → tRegion ((m + 2 : ℕ) : ℤ) i h q := by
    intro i
    induction i with
    | zero =>
      intro _ h q ht
      have := (ih (m - 1) (by omega) h q).2 (hs.tZero m h q hm ht)
      simp only [tRegion, sRegion] at *
      push_cast at *
      omega
    | succ i ihi =>
      intro hi h q ht
      rcases hs.tStep m i h q hm (by omega) ht with h1 | ⟨h2, h3⟩ | ⟨h2, e, he, h3⟩
      · have := ihi (by omega) h (q - 1) h1
        simp only [tRegion] at *
        push_cast at *
        omega
      · have := (ih i h2 _ _).1 h3
        simp only [tRegion] at *
        push_cast at *
        omega
      · have := (ih (m - 1) (by omega) _ _).1 h3
        simp only [tRegion] at *
        push_cast at *
        omega
  have hS0 : ∀ h q : ℤ, S (m + 2) 0 h q → sRegion ((m + 2 : ℕ) : ℤ) (0 : ℕ) h q := by
    intro h q hsq
    have := hT (m + 1) (by omega) h q (hs.sZero (m + 1) h q hsq)
    simp only [tRegion, sRegion] at *
    push_cast at *
    omega
  have hSi : ∀ i, i < m + 2 → ∀ h q : ℤ,
      S (m + 2) i h q → sRegion ((m + 2 : ℕ) : ℤ) i h q := by
    intro i
    induction i with
    | zero => intro _ h q hsq; exact hS0 h q hsq
    | succ i ihi =>
      intro hi h q hsq
      rcases hs.sStep m i h q hm (by omega) hsq with h1 | ⟨h2, h3⟩ | ⟨h2, e, he, h3⟩
      · have := ihi (by omega) h (q - 1) h1
        simp only [sRegion] at *
        push_cast at *
        omega
      · have := (ih (i - 1) (by omega) _ _).2 h3
        simp only [sRegion] at *
        push_cast at *
        omega
      · subst h2
        have := (ih 0 (by omega) _ _).2 h3
        simp only [sRegion] at *
        push_cast at *
        omega
  intro i hi h q
  exact ⟨hT i hi h q, hSi i hi h q⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S hs n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => intro i hi; omega
    | 1 =>
      intro i hi h q
      have hi0 : i = 0 := by omega
      subst hi0
      constructor
      · intro ht
        obtain ⟨h1, h2⟩ := hs.tOne h q ht
        simp only [OMA.S_arxiv_2306_17816.tRegion, OMA.S_arxiv_2306_17816.quarterSquare,
          OMA.S_arxiv_2306_17816.halfSquare]
        norm_num
        omega
      · intro ht
        obtain ⟨h1, h2⟩ := hs.sOne h q ht
        simp only [OMA.S_arxiv_2306_17816.sRegion, OMA.S_arxiv_2306_17816.quarterSquare,
          OMA.S_arxiv_2306_17816.halfSquare]
        norm_num
        omega
    | 2 =>
      intro i hi h q
      have hT21 : ∀ h q, T 2 1 h q → OMA.S_arxiv_2306_17816.tRegion ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) h q := by
        intro h q ht
        have := hs.tTwoOne h q ht
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at this
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hf
        all_goals first
          | exact hf.elim
          | norm_num [OMA.S_arxiv_2306_17816.tRegion, OMA.S_arxiv_2306_17816.quarterSquare,
              OMA.S_arxiv_2306_17816.halfSquare]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · constructor
        · intro ht
          obtain ⟨h1, h2⟩ := hs.tTwoZero h q ht
          simp only [OMA.S_arxiv_2306_17816.tRegion, OMA.S_arxiv_2306_17816.quarterSquare,
            OMA.S_arxiv_2306_17816.halfSquare]
          norm_num
          omega
        · intro hsq
          have := hT21 h q (hs.sZero 1 h q hsq)
          simp only [OMA.S_arxiv_2306_17816.tRegion, OMA.S_arxiv_2306_17816.sRegion,
            OMA.S_arxiv_2306_17816.quarterSquare, OMA.S_arxiv_2306_17816.halfSquare] at this ⊢
          norm_num at this ⊢
          omega
      · constructor
        · exact hT21 h q
        · intro hsq
          have := hs.sTwoOne h q hsq
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil] at this
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | hf
          all_goals first
            | exact hf.elim
            | norm_num [OMA.S_arxiv_2306_17816.sRegion, OMA.S_arxiv_2306_17816.quarterSquare,
                OMA.S_arxiv_2306_17816.halfSquare]
    | k + 3 =>
      exact OMA.level T S hs (k + 1) (by omega) (ih (k + 1) (by omega))
