import OMAStatements.S_mo_250387
import Mathlib

universe u

namespace P250387

open OMA.S_mo_250387

variable {K : Type u} [Field K] (G : Subgroup Kˣ)

def inG (x : K) : Prop := ∃ g ∈ G, (g : K) = x

variable {G}

theorem inG_units (g : Kˣ) : inG G g ↔ g ∈ G := by
  constructor
  · rintro ⟨h, hh, e⟩
    rwa [← Units.ext e]
  · intro h; exact ⟨g, h, rfl⟩

theorem inG_ne {x : K} (hx : inG G x) : x ≠ 0 := by
  obtain ⟨g, _, rfl⟩ := hx; exact g.ne_zero

theorem inG_mul {x y : K} (hx : inG G x) (hy : inG G y) : inG G (x * y) := by
  obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨h, hh, rfl⟩ := hy
  exact ⟨g * h, G.mul_mem hg hh, by push_cast; rfl⟩

theorem inG_inv {x : K} (hx : inG G x) : inG G x⁻¹ := by
  obtain ⟨g, hg, rfl⟩ := hx
  exact ⟨g⁻¹, G.inv_mem hg, by simp⟩

theorem inG_one : inG G (1 : K) := ⟨1, G.one_mem, by simp⟩

theorem M0 : InM G (0 : K) := fun g hg => ⟨1, G.one_mem, by simp⟩

theorem M_oneadd {m : K} (hm : InM G m) : inG G (1 + m) := by
  obtain ⟨h, hh, e⟩ := hm 1 G.one_mem
  exact ⟨h, hh, by simpa using e⟩

theorem M_mulG {m x : K} (hm : InM G m) (hx : inG G x) : InM G (m * x) := by
  intro g' hg'
  obtain ⟨g0, hg0, rfl⟩ := hx
  obtain ⟨h, hh, e⟩ := hm (g0 * g') (G.mul_mem hg0 hg')
  exact ⟨h, hh, by rw [e]; push_cast; ring⟩

theorem M_addG {m x : K} (hm : InM G m) (hx : inG G x) : inG G (x + m) := by
  obtain ⟨g0, hg0, rfl⟩ := hx
  obtain ⟨h, hh, e⟩ := hm g0⁻¹ (G.inv_mem hg0)
  refine ⟨g0 * h, G.mul_mem hg0 hh, ?_⟩
  have hne : (g0 : K) ≠ 0 := g0.ne_zero
  push_cast
  rw [e]
  simp only [Units.val_inv_eq_inv_val]
  field_simp

section A

variable (hA : ∀ x : Kˣ, x ∈ G ∨ InM G (x : K) ∨ InM G ((x : K)⁻¹))
include hA

theorem negone : inG G (-1 : K) := by
  rcases hA (-1) with h | h | h
  · exact ⟨-1, h, by simp⟩
  · exfalso
    obtain ⟨g, _, e⟩ := h 1 G.one_mem
    simp at e
  · exfalso
    obtain ⟨g, _, e⟩ := h 1 G.one_mem
    simp at e

theorem inG_neg {x : K} (hx : inG G x) : inG G (-x) := by
  have := inG_mul (negone hA) hx
  simpa using this

theorem M_notG {m : K} (hm : InM G m) (hg : inG G m) : False := by
  have hm0 := inG_ne hg
  have hn : inG G (-1 * m⁻¹) := inG_mul (negone hA) (inG_inv hg)
  obtain ⟨g, hgG, e⟩ := hn
  obtain ⟨h, _, e2⟩ := hm g hgG
  rw [e] at e2
  field_simp at e2
  have : (h : K) = 0 := by rw [e2]; ring
  exact h.ne_zero this

theorem M_notinv {m : K} (hm : InM G m) (hmi : InM G m⁻¹) (h0 : m ≠ 0) : False := by
  have h1 := M_oneadd hm
  have h2 := M_oneadd hmi
  have h1ne := inG_ne h1
  have : inG G m⁻¹ := by
    have := inG_mul h2 (inG_inv h1)
    convert this using 1
    field_simp
    ring
  exact M_notG hA hmi this

theorem trich {x : K} (hx : x ≠ 0) : inG G x ∨ InM G x ∨ InM G x⁻¹ := by
  rcases hA (Units.mk0 x hx) with h | h | h
  · exact Or.inl ⟨_, h, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

variable (hB : ∀ x y : K, InM G x → InM G y → InM G (x + y))
include hB

theorem M_mul {m n : K} (hm : InM G m) (hn : InM G n) : InM G (m * n) := by
  by_cases h0 : m * n = 0
  · rw [h0]; exact M0
  have hm0 : m ≠ 0 := left_ne_zero_of_mul h0
  have hn0 : n ≠ 0 := right_ne_zero_of_mul h0
  rcases trich hA h0 with h | h | h
  · exfalso
    have : InM G (m * (m * n)⁻¹) := M_mulG hm (inG_inv h)
    rw [show m * (m * n)⁻¹ = n⁻¹ by field_simp] at this
    exact M_notinv hA hn this hn0
  · exact h
  · exfalso
    have hs : InM G (m + n) := hB _ _ hm hn
    have h1s : inG G (1 + (m + n)) := M_oneadd hs
    have hq : InM G ((m * n)⁻¹ * (1 + (m + n))) := M_mulG h h1s
    have h2 : inG G (1 + (m * n)⁻¹ * (1 + (m + n))) := M_oneadd hq
    have h3 : inG G ((1 + m) * (1 + n)) := inG_mul (M_oneadd hm) (M_oneadd hn)
    have h2ne := inG_ne h2
    have h4 : inG G ((1 + m) * (1 + n) * (1 + (m * n)⁻¹ * (1 + (m + n)))⁻¹) :=
      inG_mul h3 (inG_inv h2)
    have e : (1 + m) * (1 + n) * (1 + (m * n)⁻¹ * (1 + (m + n)))⁻¹ = m * n := by
      have e2 : 1 + (m * n)⁻¹ * (1 + (m + n)) = (m * n)⁻¹ * ((1 + m) * (1 + n)) := by
        field_simp; ring
      rw [e2]
      have : (1 + m) * (1 + n) ≠ 0 := by
        rw [e2] at h2ne; exact right_ne_zero_of_mul h2ne
      field_simp
      exact div_self this
    rw [e] at h4
    exact M_notG hA h (inG_inv h4)

def R : ValuationSubring K where
  carrier := {x | InM G x ∨ inG G x}
  zero_mem' := Or.inl M0
  one_mem' := Or.inr inG_one
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hB _ _ hx hy)
    · right; rw [add_comm]; exact M_addG hx hy
    · exact Or.inr (M_addG hy hx)
    · have hx0 := inG_ne hx
      have hu : inG G (x⁻¹ * y) := inG_mul (inG_inv hx) hy
      have exy : x + y = x * (1 + x⁻¹ * y) := by field_simp
      by_cases h1 : 1 + x⁻¹ * y = 0
      · left; rw [exy, h1, mul_zero]; exact M0
      rcases trich hA h1 with h | h | h
      · right; rw [exy]; exact inG_mul hx h
      · left; rw [exy, mul_comm]; exact M_mulG h hx
      · exfalso
        have hw1 : inG G (1 + (1 + x⁻¹ * y)⁻¹ * -1) := M_oneadd (M_mulG h (negone hA))
        have hxy : x + y ≠ 0 := by rw [exy]; exact mul_ne_zero hx0 h1
        have e : 1 + (1 + x⁻¹ * y)⁻¹ * -1 = (1 + x⁻¹ * y)⁻¹ * (x⁻¹ * y) := by
          rw [show (1 + x⁻¹ * y) = x⁻¹ * (x + y) by field_simp]
          field_simp
          ring
        rw [e] at hw1
        have hw : inG G (1 + x⁻¹ * y)⁻¹ := by
          have := inG_mul hw1 (inG_inv hu)
          have hu0 := inG_ne hu
          rwa [mul_assoc, mul_inv_cancel₀ hu0, mul_one] at this
        exact M_notG hA h hw
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rcases hx with hx | hx
    · left
      have := M_mulG hx (negone hA)
      simpa using this
    · exact Or.inr (inG_neg hA hx)
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (M_mul hA hB hx hy)
    · exact Or.inl (M_mulG hx hy)
    · left; rw [mul_comm]; exact M_mulG hy hx
    · exact Or.inr (inG_mul hx hy)
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x = 0
    · left; rw [hx]; exact Or.inl M0
    rcases trich hA hx with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem R_mem (x : K) : x ∈ R hA hB ↔ InM G x ∨ inG G x := Iff.rfl

end A

end P250387

open OMA.S_mo_250387 P250387 in
theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hv⟩
    have key2 : ∀ x : K, v x < 1 → InM G x := by
      intro x hx g hg
      have hvg : v (g : K) = 1 := (hv g).mp hg
      have hlt : v (x * g) < 1 := by rw [map_mul, hvg, mul_one]; exact hx
      have h1 : v (1 + x * g) = 1 := v.map_one_add_of_lt hlt
      have hne : (1 + x * (g : K)) ≠ 0 := by
        intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
      exact ⟨Units.mk0 _ hne, (hv _).mpr (by simpa using h1), rfl⟩
    have key1 : ∀ x : K, InM G x → v x < 1 := by
      intro x hx
      by_contra hle
      push Not at hle
      rcases hle.lt_or_eq with hgt | heq
      · obtain ⟨h, hh, e⟩ := hx 1 G.one_mem
        have hvh := (hv h).mp hh
        rw [e, Units.val_one, mul_one, v.map_add_eq_of_lt_right (by rw [map_one]; exact hgt)] at hvh
        rw [hvh] at hgt; exact lt_irrefl _ hgt
      · have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at heq; exact one_ne_zero heq
        have hg : Units.mk0 (-x⁻¹) (by simpa using hx0) ∈ G := by
          rw [hv]; simp [map_neg, map_inv₀, ← heq]
        obtain ⟨h, _, e⟩ := hx _ hg
        simp only [Units.val_mk0] at e
        rw [show 1 + x * -x⁻¹ = 0 by field_simp; ring] at e
        exact h.ne_zero e
    refine ⟨fun x => ?_, fun x y hx hy => key2 _ ?_⟩
    · rcases lt_trichotomy (v (x : K)) 1 with h | h | h
      · exact Or.inr (Or.inl (key2 _ h))
      · exact Or.inl ((hv x).mpr h)
      · right; right
        apply key2
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
    · exact v.map_add_lt (key1 _ hx) (key1 _ hy)
  · rintro ⟨hA, hB⟩
    refine ⟨_, inferInstance, (R hA hB).valuation, fun x => ?_⟩
    have hx0 : (x : K) ≠ 0 := x.ne_zero
    have hvx0 : (R hA hB).valuation (x : K) ≠ 0 := by simpa using hx0
    have hle1 := (R hA hB).valuation_le_one_iff (x : K)
    have hle2 := (R hA hB).valuation_le_one_iff ((x : K)⁻¹)
    rw [map_inv₀] at hle2
    constructor
    · intro hx
      have h1 : (x : K) ∈ R hA hB := Or.inr ⟨x, hx, rfl⟩
      have h2 : (x : K)⁻¹ ∈ R hA hB := Or.inr (inG_inv ⟨x, hx, rfl⟩)
      have a1 := hle1.mpr h1
      have a2 := hle2.mpr h2
      rw [inv_le_one₀ (zero_lt_iff.mpr hvx0)] at a2
      exact le_antisymm a1 a2
    · intro hv
      have h1 : (x : K) ∈ R hA hB := hle1.mp hv.le
      have h2 : (x : K)⁻¹ ∈ R hA hB := hle2.mp (by rw [hv, inv_one])
      rw [R_mem] at h1 h2
      rcases h1 with h1 | h1
      · rcases h2 with h2 | h2
        · exact (M_notinv hA h1 h2 hx0).elim
        · exact (M_notG hA h1 (by simpa using inG_inv h2)).elim
      · exact (inG_units x).mp h1
