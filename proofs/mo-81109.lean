import OMAStatements.S_mo_81109
import Mathlib

open OMA.S_mo_81109

theorem half81109 (α β γ : ℝ) : Convex ℝ {q : Point | 0 ≤ α * q.1 + β * q.2 + γ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  have h := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have e : α * (a * x.1 + b * y.1) + β * (a * x.2 + b * y.2) + γ =
      a * (α * x.1 + β * x.2 + γ) + b * (α * y.1 + β * y.2 + γ) := by
    linear_combination (-γ) * hab
  rw [e]; exact h

theorem mem3_81109 {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) (i j k : Fin n)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (p : Point) (hp : p = a • A i + b • A j + c • A k) :
    p ∈ face A S := by
  have hcv := convex_convexHull ℝ (A '' (S : Set (Fin n)))
  have mi : A i ∈ convexHull ℝ (A '' (S : Set (Fin n))) := subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have mj : A j ∈ convexHull ℝ (A '' (S : Set (Fin n))) := subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  have mk : A k ∈ convexHull ℝ (A '' (S : Set (Fin n))) := subset_convexHull ℝ _ ⟨k, hk, rfl⟩
  have := hcv.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![A i, A j, A k])
    (by intro t _; fin_cases t <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, hs])
    (by intro t _; fin_cases t <;> simp [mi, mj, mk])
  rw [hp]
  simpa [Fin.sum_univ_three, face, add_assoc] using this

theorem sep81109 {n : ℕ} (A : Fin n → Point) (S U : Finset (Fin n)) (α β γ : ℝ)
    (hS : ∀ i ∈ S, i ∉ U → α * (A i).1 + β * (A i).2 + γ < 0)
    (hSU : ∀ i ∈ S, i ∈ U → α * (A i).1 + β * (A i).2 + γ = 0)
    (hU : ∀ j ∈ U, j ∉ S → 0 < α * (A j).1 + β * (A j).2 + γ) :
    face A S ∩ face A U = face A (S ∩ U) := by
  classical
  apply Set.Subset.antisymm
  · rintro p ⟨hpS, hpU⟩
    have h1 : 0 ≤ (-α) * p.1 + (-β) * p.2 + (-γ) := by
      refine convexHull_min ?_ (half81109 (-α) (-β) (-γ)) hpS
      rintro _ ⟨i, hi, rfl⟩
      show 0 ≤ (-α) * (A i).1 + (-β) * (A i).2 + (-γ)
      by_cases hiU : i ∈ U
      · have := hSU i hi hiU; linarith
      · have := hS i hi hiU; linarith
    have h2 : 0 ≤ α * p.1 + β * p.2 + γ := by
      refine convexHull_min ?_ (half81109 α β γ) hpU
      rintro _ ⟨j, hj, rfl⟩
      show 0 ≤ α * (A j).1 + β * (A j).2 + γ
      by_cases hjS : j ∈ S
      · have := hSU j hjS hj; linarith
      · have := hU j hj hjS; linarith
    unfold face at hpS ⊢
    rw [← Finset.coe_image] at hpS ⊢
    rw [Finset.mem_convexHull'] at hpS ⊢
    obtain ⟨w, hw0, hw1, hwp⟩ := hpS
    set s := S.image A with hs
    have hy : ∀ y ∈ s, α * y.1 + β * y.2 + γ ≤ 0 := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      by_cases hiU : i ∈ U
      · exact (hSU i hi hiU).le
      · exact (hS i hi hiU).le
    have e1 : p.1 = ∑ y ∈ s, w y * y.1 := by rw [← hwp, Prod.fst_sum]; simp [smul_eq_mul]
    have e2 : p.2 = ∑ y ∈ s, w y * y.2 := by rw [← hwp, Prod.snd_sum]; simp [smul_eq_mul]
    have hsum : ∑ y ∈ s, w y * (α * y.1 + β * y.2 + γ) = 0 := by
      have : ∑ y ∈ s, w y * (α * y.1 + β * y.2 + γ) =
          α * ∑ y ∈ s, w y * y.1 + β * ∑ y ∈ s, w y * y.2 + γ * ∑ y ∈ s, w y := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ => by ring)
      rw [this, hw1, ← e1, ← e2]
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun y hy' =>
      mul_nonpos_of_nonneg_of_nonpos (hw0 y hy') (hy y hy'))).mp hsum
    have hsub : (S ∩ U).image A ⊆ s := Finset.image_subset_image Finset.inter_subset_left
    have hwz : ∀ y ∈ s, y ∉ (S ∩ U).image A → w y = 0 := by
      intro y hys hyn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hys
      have hiU : i ∉ U := fun hiU => hyn (Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hiU⟩, rfl⟩)
      have hneg := hS i hi hiU
      have := hzero _ hys
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    refine ⟨w, fun y hy' => hw0 y (hsub hy'), ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_subset hsub (fun y hys hyn => hwz y hys hyn)
    · rw [← hwp]
      exact Finset.sum_subset hsub (fun y hys hyn => by rw [hwz y hys hyn, zero_smul])
  · intro p hp
    refine ⟨convexHull_mono ?_ hp, convexHull_mono ?_ hp⟩
    · exact Set.image_mono (by simp)
    · exact Set.image_mono (by simp)

theorem aff3_81109 {n : ℕ} (A : Fin n → Point) (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k)
    (hdet : ((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
      ((A k).1 - (A i).1) * ((A j).2 - (A i).2) ≠ 0) :
    AffineIndependent ℝ (fun x : ({i, j, k} : Finset (Fin n)) => A x) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hwv
  let w' : Fin n → ℝ := fun x => if h : x ∈ ({i, j, k} : Finset (Fin n)) then w ⟨x, h⟩ else 0
  have hconv : ∀ F : Fin n → ℝ × ℝ, ∑ x : ({i, j, k} : Finset (Fin n)), w x • F x.1 = ∑ x ∈ ({i, j, k} : Finset (Fin n)), w' x • F x := by
    intro F
    rw [← Finset.sum_coe_sort ({i, j, k} : Finset (Fin n)) (fun x => w' x • F x)]
    exact Finset.sum_congr rfl (fun x _ => by
      show w x • F x.1 = w' x.1 • F x.1
      rw [show w' x.1 = w x from dif_pos x.2])
  have hconv' : ∑ x : ({i, j, k} : Finset (Fin n)), w x = ∑ x ∈ ({i, j, k} : Finset (Fin n)), w' x := by
    rw [← Finset.sum_coe_sort ({i, j, k} : Finset (Fin n)) w']
    exact Finset.sum_congr rfl (fun x _ => by
      show w x = w' x.1
      rw [show w' x.1 = w x from dif_pos x.2])
  have hjk' : j ∉ ({k} : Finset (Fin n)) := by simpa using hjk
  have hijk : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hik]
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 (0 : ℝ × ℝ),
    Finset.weightedVSubOfPoint_apply] at hwv
  simp only [vsub_eq_sub, sub_zero] at hwv
  rw [hconv A, Finset.sum_insert hijk, Finset.sum_insert hjk', Finset.sum_singleton] at hwv
  rw [hconv', Finset.sum_insert hijk, Finset.sum_insert hjk', Finset.sum_singleton] at hw0
  have E1 := congrArg Prod.fst hwv
  have E2 := congrArg Prod.snd hwv
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at E1 E2
  set a := w' i
  set b := w' j
  set c := w' k
  have hb : b = 0 := by
    have : b * (((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
      ((A k).1 - (A i).1) * ((A j).2 - (A i).2)) = 0 := by
      linear_combination ((A k).2 - (A i).2) * E1 - ((A k).1 - (A i).1) * E2 +
        ((A k).1 * (A i).2 - (A k).2 * (A i).1) * hw0
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hdet
  have hc : c = 0 := by
    have : c * (((A j).1 - (A i).1) * ((A k).2 - (A i).2) -
      ((A k).1 - (A i).1) * ((A j).2 - (A i).2)) = 0 := by
      linear_combination ((A j).1 - (A i).1) * E2 - ((A j).2 - (A i).2) * E1 +
        ((A j).2 * (A i).1 - (A j).1 * (A i).2) * hw0
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hdet
  have ha : a = 0 := by linarith
  rintro ⟨x, hx⟩
  have : w ⟨x, hx⟩ = w' x := by rw [show w' x = w ⟨x, hx⟩ from dif_pos hx]
  rw [this]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem tri81109 : Triangulates points triangles := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> (try rfl) <;> (simp [points, Prod.ext_iff] at h) <;> norm_num at h
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [triangles], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [triangles], by simp⟩
    · exact ⟨{0, 1, 4}, by simp [triangles], by simp⟩
    · exact ⟨{1, 2, 5}, by simp [triangles], by simp⟩
  · intro S hS
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, aff3_81109 points 0 1 4 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 0 2 3 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 0 3 4 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 1 2 5 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 1 4 5 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 2 3 5 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
    · exact ⟨rfl, aff3_81109 points 3 4 5 (by decide) (by decide) (by decide) (by simp [points] <;> norm_num)⟩
  · apply Set.Subset.antisymm
    · simp only [Set.iUnion_subset_iff]
      intro S _
      exact convexHull_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨i, rfl⟩)
    · intro p hp
      have h1 : 0 ≤ 1 * p.1 + 0 * p.2 + 0 := by
        refine convexHull_min ?_ (half81109 1 0 0) hp
        rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [points]
      have h2 : 0 ≤ 0 * p.1 + 1 * p.2 + 0 := by
        refine convexHull_min ?_ (half81109 0 1 0) hp
        rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [points]
      have h3 : 0 ≤ (-1) * p.1 + (-1) * p.2 + 4 := by
        refine convexHull_min ?_ (half81109 (-1) (-1) 4) hp
        rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [points] <;> norm_num
      obtain ⟨x, y⟩ := p
      simp only at h1 h2 h3
      rw [Set.mem_iUnion₂]
      rcases le_total 0 ((-2:ℝ) * x + (-3:ℝ) * y + (8:ℝ)) with hs1 | hs1
      · rcases le_total 0 ((-1:ℝ) * x + (-2:ℝ) * y + (4:ℝ)) with hs2 | hs2
        · rcases le_total 0 ((-1:ℝ) * x + (-1:ℝ) * y + (3:ℝ)) with hs3 | hs3
          · rcases le_total 0 ((-1:ℝ) * x + (1:ℝ) * y + (0:ℝ)) with hs4 | hs4
            · rcases le_total 0 ((0:ℝ) * x + (-1:ℝ) * y + (1:ℝ)) with hs5 | hs5
              · exact ⟨{1, 2, 5}, by simp [triangles], mem3_81109 points _ 1 2 5 (by simp) (by simp) (by simp)
                  ((0:ℝ) + ((-1:ℝ)/4) * x + ((1:ℝ)/4) * y) ((1:ℝ) + ((-3:ℝ)/4) * x + ((-1:ℝ)/4) * y) ((0:ℝ) + (1:ℝ) * x + (0:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                  (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
              · rcases le_total 0 ((1:ℝ) * x + (0:ℝ) * y + (-1:ℝ)) with hs6 | hs6
                · exact ⟨{3, 4, 5}, by simp [triangles], mem3_81109 points _ 3 4 5 (by simp) (by simp) (by simp)
                    ((-1:ℝ) + (1:ℝ) * x + (0:ℝ) * y) ((-1:ℝ) + (0:ℝ) * x + (1:ℝ) * y) ((3:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
                · rcases le_total 0 ((3:ℝ) * x + (1:ℝ) * y + (-4:ℝ)) with hs7 | hs7
                  · exact ⟨{1, 4, 5}, by simp [triangles], mem3_81109 points _ 1 4 5 (by simp) (by simp) (by simp)
                      ((1:ℝ) + (-1:ℝ) * x + (0:ℝ) * y) ((-4:ℝ) + (3:ℝ) * x + (1:ℝ) * y) ((4:ℝ) + (-2:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                      (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
                  · exact ⟨{1, 2, 5}, by simp [triangles], mem3_81109 points _ 1 2 5 (by simp) (by simp) (by simp)
                      ((0:ℝ) + ((-1:ℝ)/4) * x + ((1:ℝ)/4) * y) ((1:ℝ) + ((-3:ℝ)/4) * x + ((-1:ℝ)/4) * y) ((0:ℝ) + (1:ℝ) * x + (0:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                      (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
            · rcases le_total 0 ((-1:ℝ) * x + (2:ℝ) * y + (0:ℝ)) with hs8 | hs8
              · rcases le_total 0 ((0:ℝ) * x + (-1:ℝ) * y + (1:ℝ)) with hs9 | hs9
                · exact ⟨{2, 3, 5}, by simp [triangles], mem3_81109 points _ 2 3 5 (by simp) (by simp) (by simp)
                    ((1:ℝ) + (0:ℝ) * x + (-1:ℝ) * y) ((0:ℝ) + (1:ℝ) * x + (-1:ℝ) * y) ((0:ℝ) + (-1:ℝ) * x + (2:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
                · exact ⟨{3, 4, 5}, by simp [triangles], mem3_81109 points _ 3 4 5 (by simp) (by simp) (by simp)
                    ((-1:ℝ) + (1:ℝ) * x + (0:ℝ) * y) ((-1:ℝ) + (0:ℝ) * x + (1:ℝ) * y) ((3:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
              · exact ⟨{0, 2, 3}, by simp [triangles], mem3_81109 points _ 0 2 3 (by simp) (by simp) (by simp)
                  ((0:ℝ) + ((1:ℝ)/4) * x + ((-1:ℝ)/2) * y) ((1:ℝ) + ((-1:ℝ)/4) * x + ((-1:ℝ)/2) * y) ((0:ℝ) + (0:ℝ) * x + (1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                  (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
          · exact ⟨{0, 2, 3}, by simp [triangles], mem3_81109 points _ 0 2 3 (by simp) (by simp) (by simp)
              ((0:ℝ) + ((1:ℝ)/4) * x + ((-1:ℝ)/2) * y) ((1:ℝ) + ((-1:ℝ)/4) * x + ((-1:ℝ)/2) * y) ((0:ℝ) + (0:ℝ) * x + (1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
              (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
        · rcases le_total 0 ((-1:ℝ) * x + (-1:ℝ) * y + (3:ℝ)) with hs10 | hs10
          · rcases le_total 0 ((-1:ℝ) * x + (1:ℝ) * y + (0:ℝ)) with hs11 | hs11
            · rcases le_total 0 ((1:ℝ) * x + (0:ℝ) * y + (-1:ℝ)) with hs12 | hs12
              · exact ⟨{3, 4, 5}, by simp [triangles], mem3_81109 points _ 3 4 5 (by simp) (by simp) (by simp)
                  ((-1:ℝ) + (1:ℝ) * x + (0:ℝ) * y) ((-1:ℝ) + (0:ℝ) * x + (1:ℝ) * y) ((3:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                  (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
              · rcases le_total 0 ((3:ℝ) * x + (1:ℝ) * y + (-4:ℝ)) with hs13 | hs13
                · exact ⟨{1, 4, 5}, by simp [triangles], mem3_81109 points _ 1 4 5 (by simp) (by simp) (by simp)
                    ((1:ℝ) + (-1:ℝ) * x + (0:ℝ) * y) ((-4:ℝ) + (3:ℝ) * x + (1:ℝ) * y) ((4:ℝ) + (-2:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
                · exact ⟨{1, 2, 5}, by simp [triangles], mem3_81109 points _ 1 2 5 (by simp) (by simp) (by simp)
                    ((0:ℝ) + ((-1:ℝ)/4) * x + ((1:ℝ)/4) * y) ((1:ℝ) + ((-3:ℝ)/4) * x + ((-1:ℝ)/4) * y) ((0:ℝ) + (1:ℝ) * x + (0:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
            · exact ⟨{3, 4, 5}, by simp [triangles], mem3_81109 points _ 3 4 5 (by simp) (by simp) (by simp)
                ((-1:ℝ) + (1:ℝ) * x + (0:ℝ) * y) ((-1:ℝ) + (0:ℝ) * x + (1:ℝ) * y) ((3:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
          · exact ⟨{0, 3, 4}, by simp [triangles], mem3_81109 points _ 0 3 4 (by simp) (by simp) (by simp)
              ((-3:ℝ) + (1:ℝ) * x + (1:ℝ) * y) ((8:ℝ) + (-2:ℝ) * x + (-3:ℝ) * y) ((-4:ℝ) + (1:ℝ) * x + (2:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
              (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
      · rcases le_total 0 ((-1:ℝ) * x + (-1:ℝ) * y + (3:ℝ)) with hs14 | hs14
        · rcases le_total 0 ((3:ℝ) * x + (1:ℝ) * y + (-4:ℝ)) with hs15 | hs15
          · exact ⟨{1, 4, 5}, by simp [triangles], mem3_81109 points _ 1 4 5 (by simp) (by simp) (by simp)
              ((1:ℝ) + (-1:ℝ) * x + (0:ℝ) * y) ((-4:ℝ) + (3:ℝ) * x + (1:ℝ) * y) ((4:ℝ) + (-2:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
              (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
          · exact ⟨{1, 2, 5}, by simp [triangles], mem3_81109 points _ 1 2 5 (by simp) (by simp) (by simp)
              ((0:ℝ) + ((-1:ℝ)/4) * x + ((1:ℝ)/4) * y) ((1:ℝ) + ((-3:ℝ)/4) * x + ((-1:ℝ)/4) * y) ((0:ℝ) + (1:ℝ) * x + (0:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
              (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
        · rcases le_total 0 ((-1:ℝ) * x + (1:ℝ) * y + (0:ℝ)) with hs16 | hs16
          · rcases le_total 0 ((1:ℝ) * x + (0:ℝ) * y + (-1:ℝ)) with hs17 | hs17
            · exact ⟨{0, 1, 4}, by simp [triangles], mem3_81109 points _ 0 1 4 (by simp) (by simp) (by simp)
                ((-1:ℝ) + ((1:ℝ)/2) * x + ((1:ℝ)/4) * y) ((-2:ℝ) + ((1:ℝ)/2) * x + ((3:ℝ)/4) * y) ((4:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
            · rcases le_total 0 ((2:ℝ) * x + (1:ℝ) * y + (-4:ℝ)) with hs18 | hs18
              · exact ⟨{0, 1, 4}, by simp [triangles], mem3_81109 points _ 0 1 4 (by simp) (by simp) (by simp)
                  ((-1:ℝ) + ((1:ℝ)/2) * x + ((1:ℝ)/4) * y) ((-2:ℝ) + ((1:ℝ)/2) * x + ((3:ℝ)/4) * y) ((4:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                  (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
              · rcases le_total 0 ((3:ℝ) * x + (1:ℝ) * y + (-4:ℝ)) with hs19 | hs19
                · exact ⟨{1, 4, 5}, by simp [triangles], mem3_81109 points _ 1 4 5 (by simp) (by simp) (by simp)
                    ((1:ℝ) + (-1:ℝ) * x + (0:ℝ) * y) ((-4:ℝ) + (3:ℝ) * x + (1:ℝ) * y) ((4:ℝ) + (-2:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
                · exact ⟨{1, 2, 5}, by simp [triangles], mem3_81109 points _ 1 2 5 (by simp) (by simp) (by simp)
                    ((0:ℝ) + ((-1:ℝ)/4) * x + ((1:ℝ)/4) * y) ((1:ℝ) + ((-3:ℝ)/4) * x + ((-1:ℝ)/4) * y) ((0:ℝ) + (1:ℝ) * x + (0:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
                    (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
          · exact ⟨{0, 1, 4}, by simp [triangles], mem3_81109 points _ 0 1 4 (by simp) (by simp) (by simp)
              ((-1:ℝ) + ((1:ℝ)/2) * x + ((1:ℝ)/4) * y) ((-2:ℝ) + ((1:ℝ)/2) * x + ((3:ℝ)/4) * y) ((4:ℝ) + (-1:ℝ) * x + (-1:ℝ) * y) (by linarith) (by linarith) (by linarith) (by ring) _
              (Prod.ext (by simp [points] <;> ring) (by simp [points] <;> ring))⟩
  · intro S hS U hU
    simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS hU
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · exact sep81109 points {0, 1, 4} {0, 2, 3} (-3:ℝ) (-5:ℝ) (12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 1, 4} {0, 3, 4} (-4:ℝ) (-6:ℝ) (16:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 1, 4} {1, 2, 5} (-5:ℝ) (-2:ℝ) (8:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 1, 4} {1, 4, 5} (-6:ℝ) (-3:ℝ) (12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 1, 4} {2, 3, 5} (-4:ℝ) (-6:ℝ) (15:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 1, 4} {3, 4, 5} (-5:ℝ) (-6:ℝ) (17:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {0, 2, 3} (-3:ℝ) (-5:ℝ) (12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp
    · exact sep81109 points {0, 2, 3} {0, 3, 4} (3:ℝ) (6:ℝ) (-12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 2, 3} {1, 2, 5} (-5:ℝ) (6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 2, 3} {1, 4, 5} (-4:ℝ) (6:ℝ) (-1:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 2, 3} {2, 3, 5} (-3:ℝ) (6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 2, 3} {3, 4, 5} (-2:ℝ) (6:ℝ) (-2:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {0, 3, 4} (-4:ℝ) (-6:ℝ) (16:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 2, 3} {0, 3, 4} (3:ℝ) (6:ℝ) (-12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp
    · exact sep81109 points {0, 3, 4} {1, 2, 5} (-6:ℝ) (-2:ℝ) (9:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 3, 4} {1, 4, 5} (-5:ℝ) (-2:ℝ) (9:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 3, 4} {2, 3, 5} (-4:ℝ) (-6:ℝ) (14:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {0, 3, 4} {3, 4, 5} (-6:ℝ) (-6:ℝ) (18:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {1, 2, 5} (-5:ℝ) (-2:ℝ) (8:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 2, 3} {1, 2, 5} (-5:ℝ) (6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 3, 4} {1, 2, 5} (-6:ℝ) (-2:ℝ) (9:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp
    · exact sep81109 points {1, 2, 5} {1, 4, 5} (6:ℝ) (2:ℝ) (-8:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {1, 2, 5} {2, 3, 5} (6:ℝ) (-6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {1, 2, 5} {3, 4, 5} (4:ℝ) (1:ℝ) (-5:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {1, 4, 5} (-6:ℝ) (-3:ℝ) (12:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 2, 3} {1, 4, 5} (-4:ℝ) (6:ℝ) (-1:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 3, 4} {1, 4, 5} (-5:ℝ) (-2:ℝ) (9:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {1, 2, 5} {1, 4, 5} (6:ℝ) (2:ℝ) (-8:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp
    · exact sep81109 points {1, 4, 5} {2, 3, 5} (5:ℝ) (-6:ℝ) (1:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · exact sep81109 points {1, 4, 5} {3, 4, 5} (6:ℝ) (0:ℝ) (-6:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {2, 3, 5} (-4:ℝ) (-6:ℝ) (15:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 2, 3} {2, 3, 5} (-3:ℝ) (6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 3, 4} {2, 3, 5} (-4:ℝ) (-6:ℝ) (14:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {1, 2, 5} {2, 3, 5} (6:ℝ) (-6:ℝ) (0:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {1, 4, 5} {2, 3, 5} (5:ℝ) (-6:ℝ) (1:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp
    · exact sep81109 points {2, 3, 5} {3, 4, 5} (0:ℝ) (6:ℝ) (-6:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 1, 4} {3, 4, 5} (-5:ℝ) (-6:ℝ) (17:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 2, 3} {3, 4, 5} (-2:ℝ) (6:ℝ) (-2:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {0, 3, 4} {3, 4, 5} (-6:ℝ) (-6:ℝ) (18:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {1, 2, 5} {3, 4, 5} (4:ℝ) (1:ℝ) (-5:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {1, 4, 5} {3, 4, 5} (6:ℝ) (0:ℝ) (-6:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · rw [Set.inter_comm, Finset.inter_comm]; exact sep81109 points {2, 3, 5} {3, 4, 5} (0:ℝ) (6:ℝ) (-6:ℝ)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
        (by intro i hi hi'; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi'; rcases hi with rfl | rfl | rfl <;> simp_all [points] <;> norm_num)
    · simp

theorem noncoh81109 : ¬ Coherent points triangles := by
  rintro ⟨h, hl⟩
  obtain ⟨l1, e1, s1⟩ := hl {0, 1, 4} (by simp [triangles])
  obtain ⟨l2, e2, s2⟩ := hl {0, 2, 3} (by simp [triangles])
  obtain ⟨l3, e3, s3⟩ := hl {1, 2, 5} (by simp [triangles])
  have r1 : ray (points 3) = ((1:ℝ)/4) • ray (points 0) + ((-1:ℝ)/4) • ray (points 1) +
      (1:ℝ) • ray (points 4) := by
    ext t; fin_cases t <;> simp [ray, points] <;> norm_num
  have r2 : ray (points 5) = ((-1:ℝ)/4) • ray (points 0) + ((1:ℝ)/4) • ray (points 2) +
      (1:ℝ) • ray (points 3) := by
    ext t; fin_cases t <;> simp [ray, points] <;> norm_num
  have r3 : ray (points 4) = ((1:ℝ)/4) • ray (points 1) + ((-1:ℝ)/4) • ray (points 2) +
      (1:ℝ) • ray (points 5) := by
    ext t; fin_cases t <;> simp [ray, points] <;> norm_num
  have q1 := s1 3 (by decide)
  have q2 := s2 5 (by decide)
  have q3 := s3 4 (by decide)
  rw [r1, map_add, map_add, map_smul, map_smul, map_smul, e1 0 (by decide), e1 1 (by decide),
    e1 4 (by decide)] at q1
  rw [r2, map_add, map_add, map_smul, map_smul, map_smul, e2 0 (by decide), e2 2 (by decide),
    e2 3 (by decide)] at q2
  rw [r3, map_add, map_add, map_smul, map_smul, map_smul, e3 1 (by decide), e3 2 (by decide),
    e3 5 (by decide)] at q3
  simp only [smul_eq_mul] at q1 q2 q3
  linarith

theorem coneconv81109 {n : ℕ} (A : Fin n → Point) : Convex ℝ (cone A Finset.univ) := by
  rintro v ⟨c, hc, rfl⟩ w ⟨d, hd, rfl⟩ a b ha hb _
  refine ⟨fun i => a * c i + b * d i,
    fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

theorem fwd81109 {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hcov : ∀ i, ∃ S ∈ T, i ∈ S) (hc : Coherent A T) : HasConvexSupport A T := by
  classical
  obtain ⟨h, hl⟩ := hc
  choose l hl1 hl2 using hl
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    exact ⟨fun _ => 0, convexOn_const 0 (coneconv81109 A),
      fun S hS => absurd hS (Finset.notMem_empty S)⟩
  have hne : T.attach.Nonempty := Finset.attach_nonempty_iff.mpr hT
  let H : HomogeneousPoint → ℝ := fun v => T.attach.sup' hne (fun S => l S.1 S.2 v)
  have hle : ∀ U (hU : U ∈ T) v, l U hU v ≤ H v := fun U hU v =>
    Finset.le_sup' (fun S : T => l S.1 S.2 v) (Finset.mem_attach _ ⟨U, hU⟩)
  have hlh : ∀ U (hU : U ∈ T) i, l U hU (ray (A i)) ≤ h i := fun U hU i => by
    by_cases hi : i ∈ U
    · exact (hl1 U hU i hi).le
    · exact (hl2 U hU i hi).le
  refine ⟨H, ⟨coneconv81109 A, ?_⟩, fun S hS => ⟨l S hS, ?_, ?_⟩⟩
  · intro v _ w _ a b ha hb _
    apply Finset.sup'_le
    intro U _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle _ _ v) ha)
      (mul_le_mul_of_nonneg_left (hle _ _ w) hb)
  · rintro v ⟨c, hc, rfl⟩
    apply le_antisymm
    · apply Finset.sup'_le
      intro U _
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_le_sum
      intro i hi
      rw [hl1 S hS i hi]
      exact mul_le_mul_of_nonneg_left (hlh _ _ i) (hc i)
    · exact hle S hS _
  · intro i hi
    obtain ⟨U, hU, hiU⟩ := hcov i
    calc l S hS (ray (A i)) < h i := hl2 S hS i hi
      _ = l U hU (ray (A i)) := (hl1 U hU i hiU).symm
      _ ≤ H (ray (A i)) := hle U hU _

theorem bwd81109 {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hc : HasConvexSupport A T) : Coherent A T := by
  classical
  obtain ⟨H, -, hl⟩ := hc
  refine ⟨fun i => H (ray (A i)), fun S hS => ?_⟩
  obtain ⟨l, h1, h2⟩ := hl S hS
  refine ⟨l, fun i hi => ?_, h2⟩
  have : ray (A i) ∈ cone A S :=
    ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, by
      simp [ite_smul, hi]⟩
  exact (h1 _ this).symm

theorem OMA.solution : type_of% @OMA.S_mo_81109.main :=
  ⟨fun _ A T hT => ⟨fwd81109 A T hT.2.1, bwd81109 A T⟩, tri81109, noncoh81109⟩
