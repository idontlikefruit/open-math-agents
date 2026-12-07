import OMAReductions.R_oeis_a342843_R1

/-!
# Attainment of the packing optimum in a triangle or hexagon

Allowing radius zero makes the space of admissible radii and centers compact.
An explicit positive-radius packing inside a square shared by both containers
ensures that a maximum of the radius on this space is a genuine packing.
-/

open OMA.S_oeis_a342843
open scoped Topology

namespace OMA.OeisA342843Compactness

private noncomputable def triangle : Fin 3 → Point :=
  ![(1, 0), (-(1 / 2), Real.sqrt 3 / 2), (-(1 / 2), -(Real.sqrt 3 / 2))]

private theorem triangle_in_vertices {m : ℕ} (hm : m = 3 ∨ m = 6) (j : Fin 3) :
    triangle j ∈ Set.range (vertex m) := by
  let k : Fin m := ⟨j.val * (m / 3), by
    have hj := j.isLt
    rcases hm with rfl | rfl <;> norm_num at * <;> omega⟩
  have he : 2 * Real.pi * (k.val : ℝ) / (m : ℝ) =
      2 * Real.pi * (j.val : ℝ) / 3 := by
    rcases hm with rfl | rfl <;> dsimp [k] <;> push_cast <;> ring
  refine ⟨k, ?_⟩
  simp only [vertex, he]
  fin_cases j
  · norm_num [triangle]
  · change (Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 3),
      Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 3)) = _
    rw [Nat.cast_one, show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    rfl
  · change (Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 3),
      Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 3)) = _
    rw [Nat.cast_ofNat, show 2 * Real.pi * 2 / 3 = 2 * Real.pi - (Real.pi - Real.pi / 3) by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    rfl

/-- Both containers contain the same equilateral triangle, hence a fixed small square. -/
private theorem small_square_mem {m : ℕ} (hm : m = 3 ∨ m = 6)
    (p : Point) (hx : |p.1| ≤ 1 / 4) (hy : |p.2| ≤ 1 / 4) :
    p ∈ container m := by
  rcases p with ⟨x, y⟩
  change |x| ≤ 1 / 4 at hx
  change |y| ≤ 1 / 4 at hy
  have hroot : 1 ≤ Real.sqrt 3 := by norm_num
  have hrootpos : 0 < Real.sqrt 3 := by positivity
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  have hynorm : |y / Real.sqrt 3| ≤ 1 / 4 := by
    rw [abs_div, abs_of_nonneg hrootpos.le, div_le_iff₀ hrootpos]
    linarith
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hynorm
  let w : Fin 3 → ℝ :=
    ![(2 * x + 1) / 3, (1 - x) / 3 + y / Real.sqrt 3, (1 - x) / 3 - y / Real.sqrt 3]
  have hw (i : Fin 3) : 0 ≤ w i := by
    fin_cases i <;> dsimp [w] <;> linarith
  have hsum : ∑ i : Fin 3, w i = 1 := by
    simp [Fin.sum_univ_three, w]
    ring
  have hm0 : m ≠ 0 := by omega
  rw [container, if_neg hm0]
  refine mem_convexHull_of_exists_fintype w triangle hw hsum (triangle_in_vertices hm) ?_
  ext <;> simp [Fin.sum_univ_three, triangle, w] <;> field_simp <;> ring

private theorem positive_packing {n m : ℕ} (hm : m = 3 ∨ m = 6) :
    ∃ (r : ℝ) (c : Fin n → Point), IsPacking m r c := by
  let r : ℝ := 1 / (8 * ((n : ℝ) + 1))
  let c (i : Fin n) : Point := (2 * r * (i.val : ℝ), 0)
  have hr : 0 < r := by dsimp [r]; positivity
  have hnorm : 8 * r * ((n : ℝ) + 1) = 1 := by dsimp [r]; field_simp
  refine ⟨r, c, hr, ?_, ?_⟩
  · intro i p hp
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    have hc₀ : 0 ≤ (c i).1 := by dsimp [c]; positivity
    have hcr : (c i).1 + r ≤ 1 / 4 := by
      change 2 * r * (i.val : ℝ) + r ≤ 1 / 4
      nlinarith only [hnorm, hr, mul_le_mul_of_nonneg_left hi hr.le]
    change (p.1 - (c i).1) ^ 2 + (p.2 - 0) ^ 2 ≤ r ^ 2 at hp
    have hdx : (p.1 - (c i).1) ^ 2 ≤ r ^ 2 := by
      nlinarith only [hp, sq_nonneg (p.2 - 0)]
    have hdy : p.2 ^ 2 ≤ r ^ 2 := by
      nlinarith only [hp, sq_nonneg (p.1 - (c i).1)]
    rw [← sq_abs] at hdx hdy
    have hx := (sq_le_sq₀ (abs_nonneg _) hr.le).mp hdx
    have hy := (sq_le_sq₀ (abs_nonneg _) hr.le).mp hdy
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
    refine small_square_mem hm p (abs_le.mpr ⟨?_, ?_⟩) ?_
    · linarith
    · linarith
    · exact hy.trans (by linarith)
  · intro i j hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hsep : 1 ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hn with h | h
      · have hc : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hc : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hsq : 1 ≤ ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := by
      rw [← sq_abs]
      nlinarith only [hsep, sq_nonneg (|(i.val : ℝ) - (j.val : ℝ)| - 1)]
    calc
      4 * r ^ 2 ≤ (4 * r ^ 2) * ((i.val : ℝ) - (j.val : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) hsq
      _ = distSq (c i) (c j) := by unfold distSq; dsimp [c]; ring

/-- Parametrize each disk by a fixed unit disk, so the containment
conditions are closed even at radius zero. -/
private def configurations (K : Set Point) (n : ℕ) : Set (ℝ × (Fin n → Point)) :=
  (⋂ i : Fin n, ⋂ u : {u : Point // distSq u 0 ≤ 1},
    (fun x : ℝ × (Fin n → Point) => x.2 i + x.1 • (u : Point)) ⁻¹' K) ∩
  (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j),
    {x : ℝ × (Fin n → Point) | 4 * x.1 ^ 2 ≤ distSq (x.2 i) (x.2 j)})

private theorem isClosed_configurations {K : Set Point} (hK : IsClosed K) (n : ℕ) :
    IsClosed (configurations K n) := by
  apply IsClosed.inter
  · refine isClosed_iInter fun i => isClosed_iInter fun u => hK.preimage ?_
    fun_prop
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    unfold distSq
    exact isClosed_le (by fun_prop) (by fun_prop)

private theorem mem_configurations {K : Set Point} {n : ℕ} {r : ℝ} {c : Fin n → Point} :
    (r, c) ∈ configurations K n ↔
      (∀ (i : Fin n) (u : Point), distSq u 0 ≤ 1 → c i + r • u ∈ K) ∧
      (∀ i j : Fin n, i ≠ j → 4 * r ^ 2 ≤ distSq (c i) (c j)) := by
  simp [configurations, Subtype.forall]

private theorem scaled_distSq (c u : Point) (r : ℝ) :
    distSq (c + r • u) c = r ^ 2 * distSq u 0 := by
  rcases c with ⟨a, b⟩
  rcases u with ⟨x, y⟩
  change (a + r*x - a)^2 + (b + r*y - b)^2 = r^2 * ((x - 0)^2 + (y - 0)^2)
  ring

private theorem packing_iff {n m : ℕ} {r : ℝ} {c : Fin n → Point} (hr : 0 < r) :
    IsPacking m r c ↔ (r, c) ∈ configurations (container m) n := by
  rw [mem_configurations]
  constructor
  · rintro ⟨_, hK, hsep⟩
    refine ⟨fun i u hu => hK i _ ?_, hsep⟩
    rw [scaled_distSq]
    exact mul_le_of_le_one_right (by positivity) hu
  · rintro ⟨hK, hsep⟩
    refine ⟨hr, fun i p hp => ?_, hsep⟩
    let u : Point := r⁻¹ • (p - c i)
    have he : c i + r • u = p := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hs := scaled_distSq (c i) u r
    rw [he] at hs
    have hu : distSq u 0 ≤ 1 := by
      apply le_of_mul_le_mul_left (a := r^2) _ (by positivity)
      rw [← hs, mul_one]
      exact hp
    rw [← he]
    exact hK i u hu

private theorem compact_container {m : ℕ} (hm : m ≠ 0) : IsCompact (container m) := by
  rw [container, if_neg hm]
  exact (Set.finite_range _).isCompact_convexHull ℝ

private theorem container_in_box {m : ℕ} (hm : m ≠ 0) :
    container m ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rw [container, if_neg hm]
  apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩⟩

private theorem pack_radius_le_one {n m : ℕ} (hn : 0 < n) (hm : m ≠ 0)
    {r : ℝ} {c : Fin n → Point} (h : IsPacking m r c) : r ≤ 1 := by
  let i : Fin n := ⟨0, hn⟩
  have hplus := h.2.1 i ((c i).1 + r, (c i).2) (by unfold distSq; dsimp; nlinarith)
  have hminus := h.2.1 i ((c i).1 - r, (c i).2) (by unfold distSq; dsimp; nlinarith)
  have hp : (c i).1 + r ≤ 1 := (container_in_box hm hplus).1.2
  have hl : -1 ≤ (c i).1 - r := (container_in_box hm hminus).1.1
  linarith

private theorem area_pos {m : ℕ} (hm : m = 3 ∨ m = 6) : 0 < containerArea m := by
  have hm0 : m ≠ 0 := by omega
  rw [containerArea, if_neg hm0]
  have hs : 0 < Real.sin (2 * Real.pi / (m : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rcases hm with rfl | rfl <;> push_cast <;> linarith [Real.pi_pos]
  exact mul_pos (by positivity) hs

private theorem maximal_packing : OMA.R_oeis_a342843_R1.H1 := by
  intro n hn m hm
  have hm0 : m ≠ 0 := by omega
  let window : Set (ℝ × (Fin n → Point)) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.pi Set.univ (fun _ : Fin n => container m)) ∩
      configurations (container m) n
  have hcpt := compact_container hm0
  have hw : IsCompact window :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => hcpt)).inter_right
      (isClosed_configurations hcpt.isClosed n)
  have hmem {r : ℝ} {c : Fin n → Point} (h : IsPacking m r c) : (r, c) ∈ window :=
    ⟨⟨⟨h.1.le, pack_radius_le_one hn hm0 h⟩,
      fun i _ => h.2.1 i (c i) (by simpa [distSq] using (sq_nonneg r))⟩, (packing_iff h.1).mp h⟩
  obtain ⟨s, b, hb⟩ := positive_packing (n := n) hm
  obtain ⟨⟨r, c⟩, hc, hmax⟩ :=
    hw.exists_isMaxOn ⟨(s,b), hmem hb⟩ (continuous_fst.continuousOn)
  have hr : 0 < r := hb.1.trans_le (hmax (hmem hb))
  refine ⟨r, c, (packing_iff hr).mpr hc.2, fun t a ha => ?_⟩
  have htr : t ≤ r := hmax (hmem ha)
  unfold density
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le htr 2) (by positivity))
    (area_pos hm).le

end OMA.OeisA342843Compactness

theorem OMA.solution : OMA.R_oeis_a342843_R1.H1 := by
  exact OMA.OeisA342843Compactness.maximal_packing
