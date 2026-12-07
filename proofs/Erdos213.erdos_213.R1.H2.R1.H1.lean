import OMAReductions.R_Erdos213_erdos_213_R1_H2_R1

/-!
# Proof of Erdos213.erdos_213.R1.H2.R1.H1

Constructs integral point sets in general position in `ℝ²` (no three collinear, no four
concyclic) for every `n` with `4 ≤ n ≤ 6` by taking `n`-point subsets of the first six
points of the Kreisel–Kurz (2008) integral heptagon.
-/

open EuclideanGeometry

namespace OMA.E213_small

noncomputable def pt (a b : ℝ) : ℝ² := !₂[a, b * Real.sqrt 2002]

private lemma pt0 (a b : ℝ) : (pt a b) 0 = a := by simp [pt]
private lemma pt1 (a b : ℝ) : (pt a b) 1 = b * Real.sqrt 2002 := by simp [pt]

private lemma dist_pt (a b c d : ℝ) :
    dist (pt a b) (pt c d) = Real.sqrt ((a - c) ^ 2 + 2002 * (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt0, pt1, pt1]
  simp only [Real.dist_eq, sq_abs]
  congr 1
  have hs : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  linear_combination (b - d) ^ 2 * hs

private lemma col_eq (p q r : ℝ²) (h : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  rw [collinear_iff_of_mem (Set.mem_insert p _)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs⟩ := hv q (by simp)
  obtain ⟨t, ht⟩ := hv r (by simp)
  have hq0 : q 0 = s * v 0 + p 0 := by rw [hs]; simp
  have hq1 : q 1 = s * v 1 + p 1 := by rw [hs]; simp
  have hr0 : r 0 = t * v 0 + p 0 := by rw [ht]; simp
  have hr1 : r 1 = t * v 1 + p 1 := by rw [ht]; simp
  rw [hq0, hq1, hr0, hr1]
  ring

private lemma sph_eq (a b : ℝ) (c : ℝ²) (r : ℝ) (h : dist (pt a b) c = r) :
    (a - c 0) ^ 2 + (b * Real.sqrt 2002 - c 1) ^ 2 = r ^ 2 := by
  rw [← h, EuclideanSpace.dist_eq, Fin.sum_univ_two, pt0, pt1,
    Real.sq_sqrt (by positivity)]
  simp only [Real.dist_eq, sq_abs]

def X : Fin 6 → ℤ := ![0, 49595290, 26127018, 32142553, 17615968, 7344908]
def B : Fin 6 → ℤ := ![0, 0, 932064, 411864, 238464, 411864]
def N : Fin 6 → Fin 6 → ℕ := ![
    ![0, 22270, 22098, 16637, 9248, 8908],
    ![22270, 0, 21488, 11397, 15138, 20698],
    ![22098, 21488, 0, 10795, 14450, 13430],
    ![16637, 11397, 10795, 0, 7395, 11135],
    ![9248, 15138, 14450, 7395, 0, 5780],
    ![8908, 20698, 13430, 11135, 5780, 0]]

def D3 {R : Type*} [CommRing R] (a0 b0 a1 b1 a2 b2 : R) : R :=
  (a1 - a0) * (b2 - b0) - (b1 - b0) * (a2 - a0)

def M3 {R : Type*} [CommRing R] (ap bp aq bq ar br : R) : R :=
  ap * (bq - br) - bp * (aq - ar) + (aq * br - ar * bq)

def D4 {R : Type*} [CommRing R] (k a0 b0 a1 b1 a2 b2 a3 b3 : R) : R :=
  (a0 ^ 2 + k * b0 ^ 2) * M3 a1 b1 a2 b2 a3 b3 - (a1 ^ 2 + k * b1 ^ 2) * M3 a0 b0 a2 b2 a3 b3
    + (a2 ^ 2 + k * b2 ^ 2) * M3 a0 b0 a1 b1 a3 b3 - (a3 ^ 2 + k * b3 ^ 2) * M3 a0 b0 a1 b1 a2 b2

private lemma hXinj : ∀ i j : Fin 6, X i = X j → i = j := by decide +kernel

private def pairs6 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

private def triples6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

private def quads6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),
   (0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),
   (1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]

private lemma pairs6_all :
    pairs6.all (fun p => decide ((X p.1 - X p.2) ^ 2 + 2002 * (B p.1 - B p.2) ^ 2 =
      (2227 * (N p.1 p.2 : ℤ)) ^ 2)) = true := by decide +kernel

private lemma mem_pairs6 : ∀ i j : Fin 6, i < j → (i, j) ∈ pairs6 := by decide +kernel

private lemma hN_symm : ∀ i j : Fin 6, N i j = N j i := by decide +kernel

private lemma hN_diag : ∀ i : Fin 6, N i i = 0 := by decide +kernel

private lemma hN : ∀ i j : Fin 6,
    (X i - X j) ^ 2 + 2002 * (B i - B j) ^ 2 = (2227 * (N i j : ℤ)) ^ 2 := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hmem := mem_pairs6 i j hij
    have ok := List.all_eq_true.mp pairs6_all (i, j) hmem
    exact of_decide_eq_true ok
  · simp [hN_diag i]
  · have hmem := mem_pairs6 j i hij
    have ok := of_decide_eq_true (List.all_eq_true.mp pairs6_all (j, i) hmem)
    rw [hN_symm i j]
    linarith [show (X i - X j) ^ 2 = (X j - X i) ^ 2 by ring,
      show (B i - B j) ^ 2 = (B j - B i) ^ 2 by ring, ok]

private lemma triples6_all :
    triples6.all (fun t => decide (D3 (X t.1) (B t.1) (X t.2.1) (B t.2.1)
      (X t.2.2) (B t.2.2) ≠ 0)) = true := by decide +kernel

private lemma mem_triples6 : ∀ i j k : Fin 6, i < j → j < k → (i, j, k) ∈ triples6 := by
  decide +kernel

private lemma h3 : ∀ i j k : Fin 6, i < j → j < k →
    D3 (X i) (B i) (X j) (B j) (X k) (B k) ≠ 0 := by
  intro i j k hij hjk
  exact of_decide_eq_true (List.all_eq_true.mp triples6_all (i, j, k) (mem_triples6 i j k hij hjk))

private lemma quads6_all :
    quads6.all (fun q => decide (D4 2002 (X q.1) (B q.1) (X q.2.1) (B q.2.1)
      (X q.2.2.1) (B q.2.2.1) (X q.2.2.2) (B q.2.2.2) ≠ 0)) = true := by decide +kernel

private lemma mem_quads6 :
    ∀ i j k l : Fin 6, i < j → j < k → k < l → (i, j, k, l) ∈ quads6 := by decide +kernel

private lemma h4 : ∀ i j k l : Fin 6, i < j → j < k → k < l →
    D4 2002 (X i) (B i) (X j) (B j) (X k) (B k) (X l) (B l) ≠ 0 := by
  intro i j k l hij hjk hkl
  exact of_decide_eq_true (List.all_eq_true.mp quads6_all (i, j, k, l)
    (mem_quads6 i j k l hij hjk hkl))

private lemma sqrt2002_ne : Real.sqrt 2002 ≠ 0 := by positivity

private lemma col_pt (a0 b0 a1 b1 a2 b2 : ℝ)
    (h : Collinear ℝ ({pt a0 b0, pt a1 b1, pt a2 b2} : Set ℝ²)) :
    D3 a0 b0 a1 b1 a2 b2 = 0 := by
  have h1 := col_eq _ _ _ h
  rw [pt0, pt0, pt0, pt1, pt1, pt1] at h1
  have h2 : Real.sqrt 2002 * D3 a0 b0 a1 b1 a2 b2 = 0 := by
    unfold D3
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3' | h3'
  · exact absurd h3' sqrt2002_ne
  · exact h3'

private lemma sph_pt (a0 b0 a1 b1 a2 b2 a3 b3 : ℝ)
    (h : Cospherical ({pt a0 b0, pt a1 b1, pt a2 b2, pt a3 b3} : Set ℝ²)) :
    D4 2002 a0 b0 a1 b1 a2 b2 a3 b3 = 0 := by
  obtain ⟨c, r, hc⟩ := h
  have e0 := sph_eq a0 b0 c r (hc _ (by simp))
  have e1 := sph_eq a1 b1 c r (hc _ (by simp))
  have e2 := sph_eq a2 b2 c r (hc _ (by simp))
  have e3 := sph_eq a3 b3 c r (hc _ (by simp))
  have hs : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)
  linear_combination (norm := skip) M3 a1 b1 a2 b2 a3 b3 * e0 - M3 a0 b0 a2 b2 a3 b3 * e1
    + M3 a0 b0 a1 b1 a3 b3 * e2 - M3 a0 b0 a1 b1 a2 b2 * e3
    - (M3 a1 b1 a2 b2 a3 b3 * b0 ^ 2 - M3 a0 b0 a2 b2 a3 b3 * b1 ^ 2
      + M3 a0 b0 a1 b1 a3 b3 * b2 ^ 2 - M3 a0 b0 a1 b1 a2 b2 * b3 ^ 2) * hs
  simp only [D4, M3]
  ring

noncomputable def P (i : Fin 6) : ℝ² := pt ((X i : ℝ) / 2227) ((B i : ℝ) / 2227)

private lemma P_inj : Function.Injective P := by
  intro i j h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  simp only [P, pt0] at h0
  have : (X i : ℝ) = X j := by
    field_simp at h0
    exact h0
  exact hXinj i j (by exact_mod_cast this)

private lemma erdos213_le_six {n : ℕ} (hn6 : n ≤ 6) : Erdos213.Erdos213For n := by
  let Pn : Fin n → ℝ² := fun i => P (i.castLE hn6)
  have Pn_inj : Function.Injective Pn := fun i j h =>
    Fin.castLE_injective hn6 (P_inj h)
  refine ⟨Set.range Pn, Set.finite_range Pn, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective Pn_inj]
    simp
  · intro x hx y hy z hz hxy hyz hxz hcol
    obtain ⟨i0, rfl⟩ := hx
    obtain ⟨j0, rfl⟩ := hy
    obtain ⟨k0, rfl⟩ := hz
    let i := i0.castLE hn6
    let j := j0.castLE hn6
    let k := k0.castLE hn6
    have hij : i ≠ j := fun h => hxy (congrArg P h)
    have hjk : j ≠ k := fun h => hyz (congrArg P h)
    have hik : i ≠ k := fun h => hxz (congrArg P h)
    let T : Finset (Fin 6) := {i, j, k}
    have hT : T.card = 3 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    let e := T.orderEmbOfFin hT
    have he01 : e 0 < e 1 := e.strictMono (by decide)
    have he12 : e 1 < e 2 := e.strictMono (by decide)
    have hsub : ({P (e 0), P (e 1), P (e 2)} : Set ℝ²) ⊆ ({Pn i0, Pn j0, Pn k0} : Set ℝ²) := by
      intro w hw
      have hmem : ∀ r : Fin 3, e r ∈ T := fun r => Finset.orderEmbOfFin_mem T hT r
      rcases hw with rfl | rfl | rfl
      · rcases Finset.mem_insert.mp (hmem 0) with h | h
        · left; simp [Pn, i, h]
        · rcases Finset.mem_insert.mp h with h | h
          · right; left; simp [Pn, j, h]
          · right; right; simp only [Finset.mem_singleton] at h; simp [Pn, k, h]
      · rcases Finset.mem_insert.mp (hmem 1) with h | h
        · left; simp [Pn, i, h]
        · rcases Finset.mem_insert.mp h with h | h
          · right; left; simp [Pn, j, h]
          · right; right; simp only [Finset.mem_singleton] at h; simp [Pn, k, h]
      · rcases Finset.mem_insert.mp (hmem 2) with h | h
        · left; simp [Pn, i, h]
        · rcases Finset.mem_insert.mp h with h | h
          · right; left; simp [Pn, j, h]
          · right; right; simp only [Finset.mem_singleton] at h; simp [Pn, k, h]
    have hcol_ord : Collinear ℝ ({P (e 0), P (e 1), P (e 2)} : Set ℝ²) :=
      hcol.subset hsub
    have hr := col_pt _ _ _ _ _ _ hcol_ord
    apply h3 (e 0) (e 1) (e 2) he01 he12
    have e3 : ((D3 (X (e 0)) (B (e 0)) (X (e 1)) (B (e 1)) (X (e 2)) (B (e 2)) : ℤ) : ℝ) =
        2227 ^ 2 * D3 ((X (e 0) : ℝ) / 2227) ((B (e 0) : ℝ) / 2227) ((X (e 1) : ℝ) / 2227)
          ((B (e 1) : ℝ) / 2227) ((X (e 2) : ℝ) / 2227) ((B (e 2) : ℝ) / 2227) := by
      simp only [D3]
      push_cast
      field_simp
    have : ((D3 (X (e 0)) (B (e 0)) (X (e 1)) (B (e 1)) (X (e 2)) (B (e 2)) : ℤ) : ℝ) = 0 := by
      rw [e3, hr, mul_zero]
    exact_mod_cast this
  · rintro Q ⟨hQS, hQ4⟩ hcos
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Set.ncard_eq_four.mp hQ4
    have ha : a ∈ Set.range Pn := hQS (by simp)
    have hb : b ∈ Set.range Pn := hQS (by simp)
    have hc : c ∈ Set.range Pn := hQS (by simp)
    have hd : d ∈ Set.range Pn := hQS (by simp)
    obtain ⟨i0, rfl⟩ := ha
    obtain ⟨j0, rfl⟩ := hb
    obtain ⟨k0, rfl⟩ := hc
    obtain ⟨l0, rfl⟩ := hd
    let i := i0.castLE hn6
    let j := j0.castLE hn6
    let k := k0.castLE hn6
    let l := l0.castLE hn6
    have hij : i ≠ j := fun h => hab (congrArg P h)
    have hik : i ≠ k := fun h => hac (congrArg P h)
    have hil : i ≠ l := fun h => had (congrArg P h)
    have hjk : j ≠ k := fun h => hbc (congrArg P h)
    have hjl : j ≠ l := fun h => hbd (congrArg P h)
    have hkl : k ≠ l := fun h => hcd (congrArg P h)
    let T : Finset (Fin 6) := {i, j, k, l}
    have hT : T.card = 4 := by
      dsimp only [T]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hkl]
      · simp [hjk, hjl]
      · simp [hij, hik, hil]
    let e := T.orderEmbOfFin hT
    have he01 : e 0 < e 1 := e.strictMono (by decide)
    have he12 : e 1 < e 2 := e.strictMono (by decide)
    have he23 : e 2 < e 3 := e.strictMono (by decide)
    have hcos_ord : Cospherical ({P (e 0), P (e 1), P (e 2), P (e 3)} : Set ℝ²) := by
      rcases hcos with ⟨ctr, rad, hcr⟩
      refine ⟨ctr, rad, fun w hw => hcr w ?_⟩
      have hmem : ∀ r : Fin 4, e r ∈ T := fun r => Finset.orderEmbOfFin_mem T hT r
      have hit : ∀ m ∈ T, P m ∈ ({Pn i0, Pn j0, Pn k0, Pn l0} : Set ℝ²) := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · left; rfl
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · right; left; rfl
          · rcases Finset.mem_insert.mp hm with rfl | hm
            · right; right; left; rfl
            · simp only [Finset.mem_singleton] at hm
              subst hm
              right; right; right; rfl
      rcases hw with rfl | rfl | rfl | rfl
      · exact hit _ (hmem 0)
      · exact hit _ (hmem 1)
      · exact hit _ (hmem 2)
      · exact hit _ (hmem 3)
    have hr := sph_pt _ _ _ _ _ _ _ _ hcos_ord
    apply h4 (e 0) (e 1) (e 2) (e 3) he01 he12 he23
    have e4 : ((D4 2002 (X (e 0)) (B (e 0)) (X (e 1)) (B (e 1))
          (X (e 2)) (B (e 2)) (X (e 3)) (B (e 3)) : ℤ) : ℝ) =
        2227 ^ 4 * D4 2002 ((X (e 0) : ℝ) / 2227) ((B (e 0) : ℝ) / 2227)
          ((X (e 1) : ℝ) / 2227) ((B (e 1) : ℝ) / 2227)
          ((X (e 2) : ℝ) / 2227) ((B (e 2) : ℝ) / 2227)
          ((X (e 3) : ℝ) / 2227) ((B (e 3) : ℝ) / 2227) := by
      simp only [D4, M3]
      push_cast
      field_simp
    have : ((D4 2002 (X (e 0)) (B (e 0)) (X (e 1)) (B (e 1))
          (X (e 2)) (B (e 2)) (X (e 3)) (B (e 3)) : ℤ) : ℝ) = 0 := by
      rw [e4, hr, mul_zero]
    exact_mod_cast this
  · rintro x ⟨i0, rfl⟩ y ⟨j0, rfl⟩ -
    let i := i0.castLE hn6
    let j := j0.castLE hn6
    refine ⟨(N i j : ℤ), ?_⟩
    have h1 : (((X i - X j) ^ 2 + 2002 * (B i - B j) ^ 2 : ℤ) : ℝ) =
        ((2227 * (N i j : ℤ)) ^ 2 : ℤ) := by exact_mod_cast hN i j
    push_cast at h1
    have e : ((X i : ℝ) / 2227 - (X j : ℝ) / 2227) ^ 2 +
        2002 * ((B i : ℝ) / 2227 - (B j : ℝ) / 2227) ^ 2 = ((N i j : ℝ)) ^ 2 := by
      field_simp
      linear_combination h1
    change ((N i j : ℤ) : ℝ) = dist (P i) (P j)
    symm
    simp only [P]
    rw [dist_pt, e, Real.sqrt_sq (by positivity)]
    push_cast
    rfl

theorem main_proof : OMA.R_Erdos213_erdos_213_R1_H2_R1.H1 := by
  intro n _ hn6
  exact erdos213_le_six hn6

end OMA.E213_small

theorem OMA.solution : OMA.R_Erdos213_erdos_213_R1_H2_R1.H1 :=
  OMA.E213_small.main_proof
