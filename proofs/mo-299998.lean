import OMAStatements.S_mo_299998
import Mathlib

def Pvec (K : Type) [Field K] (n : ℕ) (i : Fin n) (y : Fin i.val → K) : Fin n → K :=
  fun j => if h : j.val < i.val then y ⟨j.val, h⟩ else if j = i then 1 else 0

theorem Pvec_self (K : Type) [Field K] (n : ℕ) (i : Fin n) (y : Fin i.val → K) :
    Pvec K n i y i = 1 := by simp [Pvec]

theorem Pvec_gt (K : Type) [Field K] (n : ℕ) (i j : Fin n) (y : Fin i.val → K) (h : i < j) :
    Pvec K n i y j = 0 := by
  have h1 : ¬ j.val < i.val := by have := Fin.lt_def.mp h; omega
  have h2 : j ≠ i := ne_of_gt h
  simp [Pvec, h1, h2]

theorem Pvec_lt (K : Type) [Field K] (n : ℕ) (i : Fin n) (y : Fin i.val → K) (j : ℕ) (hj : j < i.val) :
    Pvec K n i y ⟨j, lt_trans hj i.2⟩ = y ⟨j, hj⟩ := by simp [Pvec, hj]

theorem Pvec_ne (K : Type) [Field K] (n : ℕ) (i : Fin n) (y : Fin i.val → K) : Pvec K n i y ≠ 0 := by
  intro h; have := congrFun h i; rw [Pvec_self] at this; simp at this

theorem Pequiv (K : Type) [Field K] (n : ℕ) :
    Nonempty ((Σ i : Fin n, (Fin i.val → K)) ≃ Projectivization K (Fin n → K)) := by
  classical
  let φ : (Σ i : Fin n, (Fin i.val → K)) → Projectivization K (Fin n → K) :=
    fun p => Projectivization.mk K (Pvec K n p.1 p.2) (Pvec_ne K n p.1 p.2)
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩⟩
  · rintro ⟨i, y⟩ ⟨i', y'⟩ h
    simp only [φ] at h
    rw [Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    have hii : i = i' := by
      rcases lt_trichotomy i i' with hl | he | hg
      · exfalso
        have h1 := congrFun ha i'
        have h2 := congrFun ha i
        rw [Pi.smul_apply, Pvec_self, Pvec_gt K n i i' y hl, smul_eq_mul, mul_one] at h1
        rw [Pi.smul_apply, Pvec_self, smul_eq_mul, h1, zero_mul] at h2
        exact zero_ne_one h2
      · exact he
      · exfalso
        have h2 := congrFun ha i
        rw [Pi.smul_apply, Pvec_self, Pvec_gt K n i' i y' hg, smul_eq_mul, mul_zero] at h2
        exact zero_ne_one h2
    subst hii
    have h1 := congrFun ha i
    rw [Pi.smul_apply, Pvec_self, Pvec_self, smul_eq_mul, mul_one] at h1
    subst h1
    rw [one_smul] at ha
    congr 1
    funext j
    have := congrFun ha ⟨j.val, lt_trans j.2 i.2⟩
    rw [Pvec_lt, Pvec_lt] at this
    exact this.symm
  · intro p
    induction p using Projectivization.ind with
    | h x hx =>
      have hne : (Finset.univ.filter (fun j => x j ≠ 0)).Nonempty := by
        by_contra hc
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hc
        exact hx (funext fun j => by simpa using hc (Finset.mem_univ j))
      set i := (Finset.univ.filter (fun j => x j ≠ 0)).max' hne with hi
      have hxi : x i ≠ 0 := by
        have := Finset.max'_mem _ hne
        rw [← hi] at this
        simpa using this
      have hmax : ∀ j, i < j → x j = 0 := by
        intro j hj
        by_contra hc
        have : j ≤ i := Finset.le_max' _ j (by simpa using hc)
        exact absurd hj (not_lt.mpr this)
      refine ⟨⟨i, fun k => x ⟨k.val, lt_trans k.2 i.2⟩ / x i⟩, ?_⟩
      simp only [φ]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(x i)⁻¹, funext fun j => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      rcases lt_trichotomy j i with hl | he | hg
      · have hj : j.val < i.val := hl
        have : j = ⟨j.val, lt_trans hj i.2⟩ := rfl
        rw [this, Pvec_lt K n i _ j.val hj]
        field_simp
      · subst he; rw [Pvec_self]; field_simp
      · rw [Pvec_gt K n i j _ hg, hmax j hg, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  refine ⟨fun K _ n => Pequiv K n, ?_, ?_⟩
  · intro K _ _ n
    obtain ⟨e⟩ := Pequiv K n
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp
