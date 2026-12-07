import OMAStatements.S_mo_512936
import Mathlib

theorem Ycase {K : Type} [Field K] (x s : K) (h : x ^ 2 = s * x) : x = 0 ∨ s = x := by
  have : x * (x - s) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.1 h1).symm

theorem Ystep {K : Type} [Field K] (a b c d : K) (hdet : a*d - b*c ≠ 0)
    (h1 : 1*a^2 + 1*a*b + 1*b^2 = a*d - b*c)
    (h2 : 1*(2*a*c) + 1*(a*d+b*c) + 1*(2*b*d) = a*d - b*c)
    (h3 : 1*c^2 + 1*c*d + 1*d^2 = a*d - b*c) :
    OMA.S_mo_512936.act a b c d ((1, 1, 1) : OMA.S_mo_512936.V K) = (1, 1, 1) := by
  simp only [OMA.S_mo_512936.act]
  rw [h1, h2, h3, div_self hdet]

theorem Yv23 {K : Type} [Field K] [CharP K 2] (v1 v2 v3 s : K) (e1 : v1 + v2 + v3 = s * v1)
    (e2 : v2 + v3 * 2 = s * v2) (e3 : v3 = s * v3) : v2 = v3 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  by_cases hs : s = 1
  · subst hs
    have : v2 + v3 = 0 := by linear_combination e1
    have h' : v2 = -v3 := eq_neg_of_add_eq_zero_left this
    rw [h', CharTwo.neg_eq]
  · have hs' : s - 1 ≠ 0 := sub_ne_zero.2 hs
    have hv3 : v3 = 0 := by
      have : (s - 1) * v3 = 0 := by linear_combination -e3
      exact (mul_eq_zero.1 this).resolve_left hs'
    have hv2 : v2 = 0 := by
      have : (s - 1) * v2 = 0 := by linear_combination -e2 + v3 * h2
      exact (mul_eq_zero.1 this).resolve_left hs'
    rw [hv2, hv3]

theorem OMA.solution : type_of% @OMA.S_mo_512936.main := by
  intro K _ _ _
  classical
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d e f g h v hd1 hd2
    obtain ⟨v1, v2, v3⟩ := v
    simp only [OMA.S_mo_512936.act, Prod.mk.injEq]
    have hd3 : (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) = (a*d-b*c)*(e*h-f*g) := by ring
    rw [hd3]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro s a b c d v hs
    obtain ⟨v1, v2, v3⟩ := v
    simp only [OMA.S_mo_512936.act, Prod.mk.injEq]
    have hd3 : s*a*(s*d) - s*b*(s*c) = s^2 * (a*d-b*c) := by ring
    rw [hd3]
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine ⟨?_, ?_, ?_⟩
    · rw [show v1 * (s * a) ^ 2 + v2 * (s * a) * (s * b) + v3 * (s * b) ^ 2 =
        s ^ 2 * (v1 * a ^ 2 + v2 * a * b + v3 * b ^ 2) by ring, mul_div_mul_left _ _ hs2]
    · rw [show v1 * (2 * (s * a) * (s * c)) + v2 * (s * a * (s * d) + s * b * (s * c)) +
        v3 * (2 * (s * b) * (s * d)) =
        s ^ 2 * (v1 * (2 * a * c) + v2 * (a * d + b * c) + v3 * (2 * b * d)) by ring,
        mul_div_mul_left _ _ hs2]
    · rw [show v1 * (s * c) ^ 2 + v2 * (s * c) * (s * d) + v3 * (s * d) ^ 2 =
        s ^ 2 * (v1 * c ^ 2 + v2 * c * d + v3 * d ^ 2) by ring, mul_div_mul_left _ _ hs2]
  · refine ⟨(1, 1, 1), by simp, ?_⟩
    rintro a b c d hdet ⟨s, hs, ha, hb, hc, hd⟩
    rcases Ycase a s ha with rfl | rfl <;> rcases Ycase b s hb with rfl | rfl <;>
      rcases Ycase c s hc with rfl | rfl <;> rcases Ycase d s hd with rfl | rfl <;>
      first
      | (exfalso; apply hdet; ring1)
      | (apply Ystep _ _ _ _ hdet <;>
          first
          | ring1
          | linear_combination (s^2) * h2
          | linear_combination (-s^2) * h2
          | linear_combination (2*s^2) * h2
          | linear_combination (-2*s^2) * h2)
  · rintro ⟨⟨v1, v2, v3⟩, hv0, hv⟩
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    have ht0 : t ≠ 0 := fun h => ht (by simp [h])
    have ht1 : t ≠ 1 := fun h => ht (by simp [h])
    obtain ⟨s1, hs1⟩ := hv 1 1 0 1 (by norm_num)
    obtain ⟨s2, hs2⟩ := hv 1 0 1 1 (by norm_num)
    obtain ⟨s3, hs3⟩ := hv 1 0 0 t (by simpa using ht0)
    simp only [OMA.S_mo_512936.act, OMA.S_mo_512936.scale, Prod.mk.injEq] at hs1 hs2 hs3
    norm_num at hs1 hs2 hs3
    have e23 : v2 = v3 := Yv23 v1 v2 v3 s1 hs1.1 hs1.2.1 hs1.2.2
    have e21 : v2 = v1 := Yv23 v3 v2 v1 s2 (by linear_combination hs2.2.2) (by linear_combination hs2.2.1)
      hs2.1
    subst e23
    rw [← e21] at hs3 hv0
    have hw : v2 ≠ 0 := fun h => hv0 (by rw [h])
    obtain ⟨k1, k2, _⟩ := hs3
    rw [mul_div_assoc, div_self ht0, mul_one] at k2
    have hs3' : s3 = 1 := by
      have : (s3 - 1) * v2 = 0 := by linear_combination -k2
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
    rw [hs3', one_mul, div_eq_iff ht0] at k1
    apply ht1
    have : v2 * (t - 1) = 0 := by linear_combination -k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hw)
