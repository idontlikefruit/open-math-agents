import OMAStatements.S_mo_260431
import Mathlib.Tactic

open OMA.S_mo_260431

private lemma mem_D_left {s : Set ℝ} (hsub : s ⊆ Set.Icc (0 : ℝ) 1) (h : s.OrdConnected) : s ∈ D :=
  ⟨hsub, Or.inl h⟩

private lemma mem_D_right {s : Set ℝ} (hsub : s ⊆ Set.Icc (0 : ℝ) 1)
    (h : (Set.Icc (0 : ℝ) 1 \ s).OrdConnected) : s ∈ D :=
  ⟨hsub, Or.inr h⟩

private lemma Icc_sub_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨h1, h2⟩
  exact ⟨le_trans ha h1, le_trans h2 hb⟩

private lemma singleton_sub_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ({x} : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨h0, h1⟩

private lemma P3_sub : ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; norm_num

private lemma cut_empty :
    (∅ : Set ℝ) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = ∅ := by
  simp

private lemma cut_left :
    ({1/4} : Set ℝ) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = {1/4} := by
  ext x
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by rw [h]; simp⟩

private lemma cut_mid :
    ({1/2} : Set ℝ) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = {1/2} := by
  ext x
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by rw [h]; simp⟩

private lemma cut_right :
    ({3/4} : Set ℝ) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = {3/4} := by
  ext x
  constructor
  · intro h; exact h.1
  · intro h; exact ⟨h, by rw [h]; simp⟩

private lemma cut_leftmid :
    Set.Icc (1/4 : ℝ) (1/2) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = ({(1/4 : ℝ), (1/2 : ℝ)} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨hI, hP⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have h2 : (3/4 : ℝ) ≤ 1/2 := hI.2
      norm_num at h2
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩

private lemma cut_midright :
    Set.Icc (1/2 : ℝ) (3/4) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = ({(1/2 : ℝ), (3/4 : ℝ)} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨hI, hP⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exfalso
      have h2 : (1/2 : ℝ) ≤ 1/4 := hI.1
      norm_num at h2
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩

private lemma diff_compl :
    Set.Icc (0 : ℝ) 1 \ (Set.Icc (0 : ℝ) 1 \ Set.Ioo (3/8 : ℝ) (5/8)) = Set.Ioo (3/8 : ℝ) (5/8) := by
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    by_contra hx
    exact hx2 ⟨hx1, hx⟩
  · intro hx
    have hsub : Set.Ioo (3/8 : ℝ) (5/8) ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro y ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    exact ⟨hsub hx, fun h => h.2 hx⟩

private lemma cut_outer :
    (Set.Icc (0 : ℝ) 1 \ Set.Ioo (3/8 : ℝ) (5/8)) ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = ({(1/4 : ℝ), (3/4 : ℝ)} : Set ℝ) := by
  ext x
  constructor
  · rintro ⟨⟨hI1, hI2⟩, hP⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      apply hI2
      norm_num [Set.mem_Ioo]
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨by norm_num, fun h => ?_⟩, by simp⟩
      norm_num [Set.mem_Ioo] at h
    · refine ⟨⟨by norm_num, fun h => ?_⟩, by simp⟩
      norm_num [Set.mem_Ioo] at h

private lemma cut_univ :
    Set.Icc (0 : ℝ) 1 ∩ ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) = ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) := by
  ext x
  constructor
  · intro h; exact h.2
  · intro hx; exact ⟨P3_sub hx, hx⟩

private lemma three_shattered : Shatters D ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) := by
  intro Q hQ
  by_cases h1 : (1/4 : ℝ) ∈ Q
  · by_cases h2 : (1/2 : ℝ) ∈ Q
    · by_cases h3 : (3/4 : ℝ) ∈ Q
      · have hQeq : Q = ((({1/4, 1/2, 3/4} : Finset ℝ)) : Set ℝ) := by
          ext x
          constructor
          · intro hx; exact hQ hx
          · intro hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with h | h | h
            · rw [h]; exact h1
            · rw [h]; exact h2
            · rw [h]; exact h3
        rw [hQeq]
        exact ⟨Set.Icc (0 : ℝ) 1, mem_D_left (subset_refl _) Set.ordConnected_Icc, cut_univ⟩
      · have hQeq : Q = ({(1/4 : ℝ), (1/2 : ℝ)} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ hx) h3
          · rintro (h | h)
            · rw [h]; exact h1
            · rw [h]; exact h2
        rw [hQeq]
        exact ⟨Set.Icc (1/4 : ℝ) (1/2), mem_D_left (Icc_sub_Icc (by norm_num) (by norm_num)) Set.ordConnected_Icc, cut_leftmid⟩
    · by_cases h3 : (3/4 : ℝ) ∈ Q
      · have hQeq : Q = ({(1/4 : ℝ), (3/4 : ℝ)} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact Or.inl h
            · exact absurd (h ▸ hx) h2
            · exact Or.inr h
          · rintro (h | h)
            · rw [h]; exact h1
            · rw [h]; exact h3
        rw [hQeq]
        refine ⟨Set.Icc (0 : ℝ) 1 \ Set.Ioo (3/8 : ℝ) (5/8), mem_D_right Set.sdiff_subset ?_, cut_outer⟩
        rw [diff_compl]
        exact Set.ordConnected_Ioo
      · have hQeq : Q = ({1/4} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact h
            · exact absurd (h ▸ hx) h2
            · exact absurd (h ▸ hx) h3
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            rw [hx]; exact h1
        rw [hQeq]
        exact ⟨{1/4}, mem_D_left (singleton_sub_Icc (by norm_num) (by norm_num)) Set.ordConnected_singleton, cut_left⟩
  · by_cases h2 : (1/2 : ℝ) ∈ Q
    · by_cases h3 : (3/4 : ℝ) ∈ Q
      · have hQeq : Q = ({(1/2 : ℝ), (3/4 : ℝ)} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact absurd (h ▸ hx) h1
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · rw [h]; exact h2
            · rw [h]; exact h3
        rw [hQeq]
        exact ⟨Set.Icc (1/2 : ℝ) (3/4), mem_D_left (Icc_sub_Icc (by norm_num) (by norm_num)) Set.ordConnected_Icc, cut_midright⟩
      · have hQeq : Q = ({1/2} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact absurd (h ▸ hx) h1
            · exact h
            · exact absurd (h ▸ hx) h3
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            rw [hx]; exact h2
        rw [hQeq]
        exact ⟨{1/2}, mem_D_left (singleton_sub_Icc (by norm_num) (by norm_num)) Set.ordConnected_singleton, cut_mid⟩
    · by_cases h3 : (3/4 : ℝ) ∈ Q
      · have hQeq : Q = ({3/4} : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact absurd (h ▸ hx) h1
            · exact absurd (h ▸ hx) h2
            · exact h
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            rw [hx]; exact h3
        rw [hQeq]
        exact ⟨{3/4}, mem_D_left (singleton_sub_Icc (by norm_num) (by norm_num)) Set.ordConnected_singleton, cut_right⟩
      · have hQeq : Q = (∅ : Set ℝ) := by
          ext x
          constructor
          · intro hx
            have hx' := hQ hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx'
            rcases hx' with h | h | h
            · exact absurd (h ▸ hx) h1
            · exact absurd (h ▸ hx) h2
            · exact absurd (h ▸ hx) h3
          · intro hx
            exact absurd hx (Set.notMem_empty x)
        rw [hQeq]
        exact ⟨∅, mem_D_left (Set.empty_subset _) Set.ordConnected_empty, cut_empty⟩

private lemma not_shatter_four (P : Finset ℝ) (h4 : 4 ≤ P.card) (hsub : (P : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1) :
    ¬ Shatters D (P : Set ℝ) := by
  intro hsh
  obtain ⟨t, htP, htc⟩ := Finset.exists_subset_card_eq (s := P) (n := 4) h4
  let e : Fin 4 ↪o ℝ := t.orderEmbOfFin htc
  have hmem : ∀ i : Fin 4, e i ∈ (P : Set ℝ) := by
    intro i
    exact htP (Finset.orderEmbOfFin_mem t htc i)
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have hQ : ({(e 0), (e 2)} : Set ℝ) ⊆ (P : Set ℝ) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h
    · rw [h]; exact hmem 0
    · rw [h]; exact hmem 2
  obtain ⟨s, hsD, hcut⟩ := hsh ({(e 0), (e 2)} : Set ℝ) hQ
  have h0s : e 0 ∈ s := by
    have h : e 0 ∈ s ∩ (P : Set ℝ) := by rw [hcut]; simp
    exact h.1
  have h2s : e 2 ∈ s := by
    have h : e 2 ∈ s ∩ (P : Set ℝ) := by rw [hcut]; simp
    exact h.1
  rcases hsD with ⟨hsIcc, hsOrd | hsComp⟩
  · have h1s : e 1 ∈ s :=
      hsOrd.out' h0s h2s ⟨le_of_lt h01, le_of_lt h12⟩
    have hb : e 1 ∈ ({(e 0), (e 2)} : Set ℝ) := by
      rw [← hcut]; exact ⟨h1s, hmem 1⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h
    · exact absurd (h ▸ h01) (lt_irrefl _)
    · exact absurd (h ▸ h12) (lt_irrefl _)
  · have h1not : e 1 ∉ s := by
      intro h1s
      have hb : e 1 ∈ ({(e 0), (e 2)} : Set ℝ) := by
        rw [← hcut]; exact ⟨h1s, hmem 1⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h | h
      · exact absurd (h ▸ h01) (lt_irrefl _)
      · exact absurd (h ▸ h12) (lt_irrefl _)
    have h3not : e 3 ∉ s := by
      intro h3s
      have hb : e 3 ∈ ({(e 0), (e 2)} : Set ℝ) := by
        rw [← hcut]; exact ⟨h3s, hmem 3⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases hb with h | h
      · have h03 : e 0 < e 3 := lt_trans h01 (lt_trans h12 h23)
        exact absurd (h ▸ h03) (lt_irrefl _)
      · have h23' : e 2 < e 3 := h23
        exact absurd (h ▸ h23') (lt_irrefl _)
    have h1c : e 1 ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub (hmem 1), h1not⟩
    have h3c : e 3 ∈ Set.Icc (0 : ℝ) 1 \ s := ⟨hsub (hmem 3), h3not⟩
    have h2c : e 2 ∈ Set.Icc (0 : ℝ) 1 \ s :=
      hsComp.out' h1c h3c ⟨le_of_lt h12, le_of_lt h23⟩
    exact h2c.2 h2s

theorem OMA.solution : type_of% @OMA.S_mo_260431.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨({1/4, 1/2, 3/4} : Finset ℝ), ?_, P3_sub, three_shattered⟩
    rw [Finset.card_insert_of_notMem (by norm_num [Finset.mem_insert, Finset.mem_singleton]),
      Finset.card_insert_of_notMem (by norm_num [Finset.mem_singleton]),
      Finset.card_singleton]
  · intro P h4 hsub hsh
    exact not_shatter_four P h4 hsub hsh
