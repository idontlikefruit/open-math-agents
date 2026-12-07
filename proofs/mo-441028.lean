import OMAStatements.S_mo_441028

open MvPolynomial Finset

namespace OMA.S_mo_441028_Proof

private abbrev Poly (m : ℕ) := OMA.S_mo_441028.Poly m

private lemma hom_comp_self {m n : ℕ} {f : Poly m} (hf : f.IsHomogeneous n) :
    homogeneousComponent n f = f := by
  ext d
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · by_contra hne
    have hw : (Finsupp.weight 1) d = n := hf (Ne.symm hne)
    exact h (by rw [Finsupp.degree_eq_weight_one]; exact hw)

private lemma hom_comp_zero {m n k : ℕ} {f : Poly m} (hf : f.IsHomogeneous n) (hk : k ≠ n) :
    homogeneousComponent k f = 0 := by
  ext d
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    have hw : (Finsupp.weight 1) d = n := hf hne
    have hd : Finsupp.degree d = n := by rw [Finsupp.degree_eq_weight_one]; exact hw
    exact hk (h.symm.trans hd)
  · rfl

private lemma homogeneousComponent_eq_zero_of_gt {m : ℕ} (f : Poly m) {k : ℕ}
    (hk : f.totalDegree < k) : homogeneousComponent k f = 0 := by
  ext d
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · rw [coeff_eq_zero_of_totalDegree_lt]
    change f.totalDegree < Finsupp.degree d
    omega
  · rfl

private lemma homogeneousComponent_top_ne_zero {m : ℕ} {f : Poly m} (hf : f ≠ 0) :
    homogeneousComponent f.totalDegree f ≠ 0 := by
  intro h0
  have hex : ∃ d ∈ f.support, d.sum (fun _ e => e) = f.totalDegree := by
    have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
    obtain ⟨d, hd, hmax⟩ := f.support.exists_max_image (fun d => d.sum fun _ e => e) hne
    refine ⟨d, hd, le_antisymm (le_totalDegree hd) ?_⟩
    rw [totalDegree]
    exact Finset.sup_le fun d' hd' => hmax d' hd'
  obtain ⟨d, hd, hdeg⟩ := hex
  have hdeg' : Finsupp.degree d = f.totalDegree := hdeg
  have hc : coeff d (homogeneousComponent f.totalDegree f) = coeff d f := by
    rw [coeff_homogeneousComponent, if_pos hdeg']
  rw [h0, coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc.symm

private lemma homogeneousComponent_mul_top {m : ℕ} (f g : Poly m) :
    homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) =
      homogeneousComponent f.totalDegree f * homogeneousComponent g.totalDegree g := by
  have hfg : f * g =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (g.totalDegree + 1),
          homogeneousComponent i f * homogeneousComponent j g := by
    conv_lhs => rw [← sum_homogeneousComponent f, ← sum_homogeneousComponent g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hfg]
  simp_rw [map_sum]
  rw [Finset.sum_eq_single f.totalDegree]
  · rw [Finset.sum_eq_single g.totalDegree]
    · exact hom_comp_self ((homogeneousComponent_isHomogeneous f.totalDegree f).mul
        (homogeneousComponent_isHomogeneous g.totalDegree g))
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have hhom := (homogeneousComponent_isHomogeneous f.totalDegree f).mul
        (homogeneousComponent_isHomogeneous j g)
      exact hom_comp_zero hhom (by omega)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · intro i hi hne
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hhom := (homogeneousComponent_isHomogeneous i f).mul
      (homogeneousComponent_isHomogeneous j g)
    exact hom_comp_zero hhom (by omega)
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private lemma totalDegree_mul_eq {m : ℕ} {f g : Poly m} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  refine le_antisymm (totalDegree_mul f g) ?_
  by_contra hlt
  push Not at hlt
  have h0 : homogeneousComponent (f.totalDegree + g.totalDegree) (f * g) = 0 :=
    homogeneousComponent_eq_zero_of_gt (f * g) hlt
  rw [homogeneousComponent_mul_top] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact homogeneousComponent_top_ne_zero hf h1
  · exact homogeneousComponent_top_ne_zero hg h2

private lemma homogeneousComponent_mul_of_isHomogeneous {m D : ℕ} {p : Poly m}
    (hp : p.IsHomogeneous D) (t : Poly m) (k : ℕ) :
    homogeneousComponent k (p * t) =
      if D ≤ k then p * homogeneousComponent (k - D) t else 0 := by
  have ht := (sum_homogeneousComponent t).symm
  conv_lhs => rw [ht, Finset.mul_sum, map_sum]
  split_ifs with hDk
  · by_cases hmem : k - D ∈ Finset.range (t.totalDegree + 1)
    · rw [Finset.sum_eq_single (k - D)]
      · have hhom : (p * homogeneousComponent (k - D) t).IsHomogeneous k := by
          have := hp.mul (homogeneousComponent_isHomogeneous (k - D) t)
          rwa [Nat.add_sub_of_le hDk] at this
        exact hom_comp_self hhom
      · intro j _ hne
        have hhom := hp.mul (homogeneousComponent_isHomogeneous j t)
        exact hom_comp_zero hhom (by omega)
      · intro hnot
        exact absurd hmem hnot
    · rw [Finset.mem_range] at hmem
      have h0 : homogeneousComponent (k - D) t = 0 :=
        homogeneousComponent_eq_zero_of_gt t (by omega)
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hhom := hp.mul (homogeneousComponent_isHomogeneous j t)
      exact hom_comp_zero hhom (by omega)
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hhom := hp.mul (homogeneousComponent_isHomogeneous j t)
    exact hom_comp_zero hhom (by omega)

private lemma dvd_homogeneousComponent_of_dvd {m D : ℕ} {p f : Poly m}
    (hp : p.IsHomogeneous D) (hdvd : p ∣ f) (k : ℕ) :
    p ∣ homogeneousComponent k f := by
  rcases hdvd with ⟨t, rfl⟩
  rw [homogeneousComponent_mul_of_isHomogeneous hp t k]
  split_ifs
  · exact dvd_mul_right p _
  · exact dvd_zero p

private lemma mk_eq_iff_dvd {m : ℕ} (p f g : Poly m) :
    Ideal.Quotient.mk (Ideal.span {p}) f = Ideal.Quotient.mk (Ideal.span {p}) g ↔
      p ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

private lemma scalarMod_iff {m : ℕ} (p a : Poly m) :
    OMA.S_mo_441028.scalarMod p a ↔ ∃ (c : ℂ) (t : Poly m), a - C c = p * t := by
  unfold OMA.S_mo_441028.scalarMod
  simp_rw [mk_eq_iff_dvd, dvd_iff_exists_eq_mul_right]

private lemma part1 {m : ℕ} (p : Poly m) :
    OMA.S_mo_441028.passes p ↔ ∀ D, ¬ OMA.S_mo_441028.failsAt D p := by
  constructor
  · intro hpass D ⟨a, b, t, haD, hbD, _, hrel, hna, hnb⟩
    have hmk : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) =
        Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
      rw [← map_mul, mk_eq_iff_dvd]
      exact ⟨t, hrel⟩
    have hdeg_check : ∀ u : Poly m, u.totalDegree ≤ D →
        OMA.S_mo_441028.scalarMod p u → OMA.S_mo_441028.scalarAt D p u := by
      intro u huD hsc
      rcases (scalarMod_iff p u).mp hsc with ⟨c, s, hs⟩
      by_cases hp0 : p = 0
      · refine ⟨c, 0, by simp, ?_⟩
        rw [hs, hp0, zero_mul, zero_mul]
      · by_cases hs0 : s = 0
        · exact ⟨c, 0, by simp, by simpa [hs0] using hs⟩
        · have hdeg_s : s.totalDegree ≤ D := by
            have h1 : (p * s).totalDegree = p.totalDegree + s.totalDegree :=
              totalDegree_mul_eq hp0 hs0
            have h2 : (u - C c).totalDegree ≤ max u.totalDegree (C c : Poly m).totalDegree :=
              totalDegree_sub u (C c)
            rw [totalDegree_C] at h2
            rw [← hs] at h1
            omega
          exact ⟨c, s, hdeg_s, hs⟩
    rcases hpass a b hmk with hsa | hsb
    · exact hna (hdeg_check a haD hsa)
    · exact hnb (hdeg_check b hbD hsb)
  · intro hnf a b hmk
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hna, hnb⟩
    rw [← map_mul, mk_eq_iff_dvd] at hmk
    rcases hmk with ⟨t, ht⟩
    let D := max (max a.totalDegree b.totalDegree) t.totalDegree
    refine hnf D ⟨a, b, t, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _, ht, ?_, ?_⟩
    · rintro ⟨c, s, _, hs⟩
      exact hna ((scalarMod_iff p a).mpr ⟨c, s, hs⟩)
    · rintro ⟨c, s, _, hs⟩
      exact hnb ((scalarMod_iff p b).mpr ⟨c, s, hs⟩)

private lemma q_isHomogeneous (m : ℕ) : (OMA.S_mo_441028.q m).IsHomogeneous 2 := by
  unfold OMA.S_mo_441028.q
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℂ (Sum.inl i)).mul (isHomogeneous_X ℂ (Sum.inr i))

private lemma support_single_of_isHomogeneous_one {m : ℕ} {f : Poly m} (hf : f.IsHomogeneous 1) :
    ∀ d ∈ f.support, ∃ i, d = Finsupp.single i 1 := by
  intro d hd
  have hcoeff : coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hw : (Finsupp.weight 1) d = 1 := hf hcoeff
  have hd1 : d.sum (fun _ e => e) = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hne : d.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [Finsupp.sum, hempty] at hd1
  obtain ⟨i, hi⟩ := hne
  have hi_pos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hi_le : d i ≤ d.sum (fun _ e => e) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have hi1 : d i = 1 := by omega
  refine ⟨i, ?_⟩
  ext z
  by_cases hzi : z = i
  · subst hzi; simp [hi1]
  · rw [Finsupp.single_eq_of_ne hzi]
    by_contra hz0
    have hz_mem : z ∈ d.support := Finsupp.mem_support_iff.mpr hz0
    have hpair : d i + d z ≤ d.sum (fun _ e => e) := by
      have hsub : ({i, z} : Finset _) ⊆ d.support := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => d k) hsub
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hzi)] at hsum_pair
      exact hsum_pair
    have hz_pos : 0 < d z := Nat.pos_of_ne_zero hz0
    omega

private lemma eval_add_of_isHomogeneous_one {m : ℕ} {f : Poly m} (hf : f.IsHomogeneous 1)
    (v w : Fin m ⊕ Fin m → ℂ) :
    eval (v + w) f = eval v f + eval w f := by
  rw [eval_eq', eval_eq', eval_eq', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨i, rfl⟩ := support_single_of_isHomogeneous_one hf d hd
  have hp : ∀ u : Fin m ⊕ Fin m → ℂ, ∏ x, u x ^ (Finsupp.single i 1) x = u i := fun u => by
    rw [Fintype.prod_eq_single i]
    · simp
    · intro x hx; simp [Finsupp.single_eq_of_ne hx]
  rw [hp (v + w), hp v, hp w]
  simp [mul_add]

private lemma eval_smul_of_isHomogeneous_one {m : ℕ} {f : Poly m} (hf : f.IsHomogeneous 1)
    (c : ℂ) (v : Fin m ⊕ Fin m → ℂ) :
    eval (c • v) f = c * eval v f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨i, rfl⟩ := support_single_of_isHomogeneous_one hf d hd
  have hp : ∀ u : Fin m ⊕ Fin m → ℂ, ∏ x, u x ^ (Finsupp.single i 1) x = u i := fun u => by
    rw [Fintype.prod_eq_single i]
    · simp
    · intro x hx; simp [Finsupp.single_eq_of_ne hx]
  rw [hp (c • v), hp v]
  simp [mul_left_comm]

private lemma q_ne_mul_linear {m : ℕ} (hm : 2 ≤ m) {a b : Poly m}
    (ha : a.IsHomogeneous 1) (hb : b.IsHomogeneous 1) :
    OMA.S_mo_441028.q m ≠ a * b := by
  intro heq
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e : Fin m ⊕ Fin m → (Fin m ⊕ Fin m → ℂ) := fun u z => if z = u then 1 else 0
  have heval_q : ∀ v : Fin m ⊕ Fin m → ℂ,
      eval v (OMA.S_mo_441028.q m) = ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr i) := by
    intro v
    unfold OMA.S_mo_441028.q
    simp [map_sum]
  have heval_eq : ∀ v : Fin m ⊕ Fin m → ℂ,
      ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr i) = eval v a * eval v b := fun v => by
    rw [← heval_q v, heq, map_mul]
  set α0 := eval (e (Sum.inl i0)) a
  set β0 := eval (e (Sum.inr i0)) a
  set γ0 := eval (e (Sum.inl i0)) b
  set δ0 := eval (e (Sum.inr i0)) b
  set α1 := eval (e (Sum.inl i1)) a
  set β1 := eval (e (Sum.inr i1)) a
  set γ1 := eval (e (Sum.inl i1)) b
  set δ1 := eval (e (Sum.inr i1)) b
  have hxx0 : α0 * γ0 = 0 := by
    have h := heval_eq (e (Sum.inl i0))
    simp [e] at h
    exact mul_eq_zero.mpr h
  have hyy0 : β0 * δ0 = 0 := by
    have h := heval_eq (e (Sum.inr i0))
    simp [e] at h
    exact mul_eq_zero.mpr h
  have hxy0 : (α0 + β0) * (γ0 + δ0) = 1 := by
    have h := heval_eq (e (Sum.inl i0) + e (Sum.inr i0))
    rw [eval_add_of_isHomogeneous_one ha, eval_add_of_isHomogeneous_one hb] at h
    have hsum : ∑ i : Fin m, (e (Sum.inl i0) + e (Sum.inr i0)) (Sum.inl i) *
        (e (Sum.inl i0) + e (Sum.inr i0)) (Sum.inr i) = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [e]
      · intro k _ hki
        simp [e, hki]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    rw [hsum] at h
    exact h.symm
  have hxy1 : (α1 + β1) * (γ1 + δ1) = 1 := by
    have h := heval_eq (e (Sum.inl i1) + e (Sum.inr i1))
    rw [eval_add_of_isHomogeneous_one ha, eval_add_of_isHomogeneous_one hb] at h
    have hsum : ∑ i : Fin m, (e (Sum.inl i1) + e (Sum.inr i1)) (Sum.inl i) *
        (e (Sum.inl i1) + e (Sum.inr i1)) (Sum.inr i) = 1 := by
      rw [Finset.sum_eq_single i1]
      · simp [e]
      · intro k _ hki
        simp [e, hki]
      · intro hnot; exact absurd (Finset.mem_univ i1) hnot
    rw [hsum] at h
    exact h.symm
  have hpair_zero : ∀ (u v : Fin m ⊕ Fin m) (c : ℂ),
      (∀ i : Fin m, (c • e u + e v) (Sum.inl i) * (c • e u + e v) (Sum.inr i) = 0) →
      (c * eval (e u) a + eval (e v) a) * (c * eval (e u) b + eval (e v) b) = 0 := by
    intro u v c hterm
    have h := heval_eq (c • e u + e v)
    rw [eval_add_of_isHomogeneous_one ha, eval_add_of_isHomogeneous_one hb,
        eval_smul_of_isHomogeneous_one ha, eval_smul_of_isHomogeneous_one hb] at h
    rw [Finset.sum_eq_zero fun i _ => hterm i] at h
    exact h.symm
  have h01_ll : ∀ c : ℂ, (c * α0 + α1) * (c * γ0 + γ1) = 0 := fun c =>
    hpair_zero (Sum.inl i0) (Sum.inl i1) c (fun i => by simp [e])
  have h01_lr : ∀ c : ℂ, (c * α0 + β1) * (c * γ0 + δ1) = 0 := fun c =>
    hpair_zero (Sum.inl i0) (Sum.inr i1) c (fun i => by
      by_cases hi : i = i0
      · subst hi; simp [e, hi01]
      · simp [e, hi])
  have h01_rl : ∀ c : ℂ, (c * β0 + α1) * (c * δ0 + γ1) = 0 := fun c =>
    hpair_zero (Sum.inr i0) (Sum.inl i1) c (fun i => by
      by_cases hi : i = i1
      · subst hi; simp [e, hi01.symm]
      · simp [e, hi])
  have h01_rr : ∀ c : ℂ, (c * β0 + β1) * (c * δ0 + δ1) = 0 := fun c =>
    hpair_zero (Sum.inr i0) (Sum.inr i1) c (fun i => by simp [e])
  rcases mul_eq_zero.mp hxx0 with hα0 | hγ0
  · rw [hα0, zero_add] at hxy0
    have hβγ : β0 * γ0 = 1 := by linear_combination hxy0 - hyy0
    have hβ0_ne : β0 ≠ 0 := left_ne_zero_of_mul_eq_one hβγ
    have hγ0_ne : γ0 ≠ 0 := right_ne_zero_of_mul_eq_one hβγ
    have hα1 : α1 = 0 := by
      have h1 := h01_ll 1
      have h2 := h01_ll 2
      rw [hα0, mul_zero, zero_add] at h1 h2
      have hsub : α1 * γ0 = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hsub).resolve_right hγ0_ne
    have hβ1 : β1 = 0 := by
      have h1 := h01_lr 1
      have h2 := h01_lr 2
      rw [hα0, mul_zero, zero_add] at h1 h2
      have hsub : β1 * γ0 = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hsub).resolve_right hγ0_ne
    rw [hα1, hβ1, zero_add, zero_mul] at hxy1
    exact zero_ne_one hxy1
  · rw [hγ0, zero_add] at hxy0
    have hαδ : α0 * δ0 = 1 := by linear_combination hxy0 - hyy0
    have hα0_ne : α0 ≠ 0 := left_ne_zero_of_mul_eq_one hαδ
    have hγ1 : γ1 = 0 := by
      have h1 := h01_ll 1
      have h2 := h01_ll 2
      rw [hγ0, mul_zero, zero_add] at h1 h2
      have hsub : α0 * γ1 = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hsub).resolve_left hα0_ne
    have hδ1 : δ1 = 0 := by
      have h1 := h01_lr 1
      have h2 := h01_lr 2
      rw [hγ0, mul_zero, zero_add] at h1 h2
      have hsub : α0 * δ1 = 0 := by linear_combination h2 - h1
      exact (mul_eq_zero.mp hsub).resolve_left hα0_ne
    rw [hγ1, hδ1, zero_add, mul_zero] at hxy1
    exact zero_ne_one hxy1

private noncomputable def red {m : ℕ} (p f : Poly m) : Poly m := by
  classical
  exact ∑ k ∈ (Finset.range (f.totalDegree + 1)).filter (fun k => ¬ p ∣ homogeneousComponent k f),
    homogeneousComponent k f

private lemma dvd_sub_red {m : ℕ} (p f : Poly m) : p ∣ f - red p f := by
  classical
  have h1 : f - red p f =
      ∑ k ∈ (Finset.range (f.totalDegree + 1)).filter (fun k => p ∣ homogeneousComponent k f),
        homogeneousComponent k f := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range (f.totalDegree + 1))
      (fun k => p ∣ homogeneousComponent k f) (fun k => homogeneousComponent k f)
    rw [sum_homogeneousComponent f] at hsum
    unfold red
    exact (eq_sub_of_add_eq hsum).symm
  rw [h1]
  exact Finset.dvd_sum fun k hk => (Finset.mem_filter.mp hk).2

private lemma homogeneousComponent_red_of_dvd {m : ℕ} (p f : Poly m) (k : ℕ)
    (hd : p ∣ homogeneousComponent k f) :
    homogeneousComponent k (red p f) = 0 := by
  classical
  unfold red
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_nd : ¬ p ∣ homogeneousComponent j f := (Finset.mem_filter.mp hj).2
  have hjk : j ≠ k := by
    rintro rfl
    exact hj_nd hd
  exact hom_comp_zero (homogeneousComponent_isHomogeneous j f) (Ne.symm hjk)

private lemma homogeneousComponent_red_of_not_dvd {m : ℕ} (p f : Poly m) (k : ℕ)
    (hnd : ¬ p ∣ homogeneousComponent k f) :
    homogeneousComponent k (red p f) = homogeneousComponent k f := by
  classical
  unfold red
  rw [map_sum]
  by_cases hk : k ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single k]
    · exact hom_comp_self (homogeneousComponent_isHomogeneous k f)
    · intro j _ hjk
      exact hom_comp_zero (homogeneousComponent_isHomogeneous j f) (Ne.symm hjk)
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hk, hnd⟩) hnot
  · rw [Finset.mem_range] at hk
    have h0 : homogeneousComponent k f = 0 := homogeneousComponent_eq_zero_of_gt f (by omega)
    exfalso
    exact hnd (h0 ▸ dvd_zero p)

private lemma not_dvd_top_red {m : ℕ} {p f : Poly m} (hred : red p f ≠ 0) :
    ¬ p ∣ homogeneousComponent (red p f).totalDegree (red p f) := by
  have htop := homogeneousComponent_top_ne_zero hred
  by_cases hd : p ∣ homogeneousComponent (red p f).totalDegree f
  · rw [homogeneousComponent_red_of_dvd p f _ hd] at htop
    exact absurd rfl htop
  · rw [homogeneousComponent_red_of_not_dvd p f _ hd]
    exact hd

private lemma degree_sum_eq_two {m D : ℕ} {p a b : Poly m}
    (hp_hom : p.IsHomogeneous D) (hp_irr : Irreducible p)
    (hq_ne : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) ≠ 0)
    (hmk : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) =
      Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b) :
    (red p a).totalDegree + (red p b).totalDegree = 2 := by
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hmka : Ideal.Quotient.mk (Ideal.span {p}) (red p a) =
      Ideal.Quotient.mk (Ideal.span {p}) a :=
    ((mk_eq_iff_dvd p a (red p a)).mpr (dvd_sub_red p a)).symm
  have hmkb : Ideal.Quotient.mk (Ideal.span {p}) (red p b) =
      Ideal.Quotient.mk (Ideal.span {p}) b :=
    ((mk_eq_iff_dvd p b (red p b)).mpr (dvd_sub_red p b)).symm
  rw [← hmka, ← hmkb] at hmk
  have ha_ne : red p a ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hmk
    exact hq_ne hmk
  have hb_ne : red p b ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hmk
    exact hq_ne hmk
  rw [← map_mul, mk_eq_iff_dvd] at hmk
  have htop_nd : ¬ p ∣ homogeneousComponent ((red p a).totalDegree + (red p b).totalDegree)
      (red p a * red p b) := by
    rw [homogeneousComponent_mul_top]
    intro hdvd
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · exact not_dvd_top_red ha_ne h1
    · exact not_dvd_top_red hb_ne h2
  by_contra hne2
  have hcomp := dvd_homogeneousComponent_of_dvd hp_hom hmk
    ((red p a).totalDegree + (red p b).totalDegree)
  rw [map_sub, hom_comp_zero (q_isHomogeneous m) hne2, zero_sub, dvd_neg] at hcomp
  exact htop_nd hcomp

private lemma scalarMod_of_totalDegree_zero {m : ℕ} {p f : Poly m}
    (h0 : (red p f).totalDegree = 0) : OMA.S_mo_441028.scalarMod p f := by
  have hmk : Ideal.Quotient.mk (Ideal.span {p}) f =
      Ideal.Quotient.mk (Ideal.span {p}) (red p f) :=
    (mk_eq_iff_dvd p f (red p f)).mpr (dvd_sub_red p f)
  have hC : red p f = C (coeff 0 (red p f)) := totalDegree_eq_zero_iff_eq_C.mp h0
  exact ⟨coeff 0 (red p f), hmk.trans (congrArg _ hC)⟩

private lemma part2 {m D : ℕ} {p : Poly m} (hm : 2 ≤ m) (hD : 3 ≤ D)
    (hp_hom : p.IsHomogeneous D) (hp_irr : Irreducible p) :
    OMA.S_mo_441028.passes p := by
  intro a b hmk
  have hq_ne : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) ≠ 0 := by
    intro h0
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span {p})), mk_eq_iff_dvd, sub_zero] at h0
    have hcomp := dvd_homogeneousComponent_of_dvd hp_hom h0 2
    rw [hom_comp_self (q_isHomogeneous m)] at hcomp
    rcases hcomp with ⟨t, ht⟩
    have hq_nz : OMA.S_mo_441028.q m ≠ 0 := by
      intro hqz
      have h1 := congrArg (coeff (Finsupp.single (Sum.inl ⟨0, by omega⟩) 1 +
        Finsupp.single (Sum.inr ⟨0, by omega⟩) 1)) hqz
      unfold OMA.S_mo_441028.q at h1
      rw [coeff_sum, coeff_zero] at h1
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin m)] at h1
      · rw [X, X, monomial_mul, one_mul, coeff_monomial, if_pos rfl] at h1
        exact one_ne_zero h1
      · intro k _ hkne
        rw [X, X, monomial_mul, one_mul, coeff_monomial, if_neg]
        intro heq
        have hval := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ => f (Sum.inl k)) heq
        simp [Finsupp.single_eq_of_ne (fun h' => hkne (Sum.inl.inj h'))] at hval
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have ht_nz : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact hq_nz ht
    have hp_nz : p ≠ 0 := hp_irr.ne_zero
    have hdeg_p : p.totalDegree = D := hp_hom.totalDegree hp_nz
    have hdeg_q : (OMA.S_mo_441028.q m).totalDegree = 2 := (q_isHomogeneous m).totalDegree hq_nz
    have hmul := totalDegree_mul_eq hp_nz ht_nz
    rw [← ht, hdeg_q, hdeg_p] at hmul
    omega
  have hsum := degree_sum_eq_two hp_hom hp_irr hq_ne hmk
  by_cases ha0 : (red p a).totalDegree = 0
  · exact Or.inl (scalarMod_of_totalDegree_zero ha0)
  · by_cases hb0 : (red p b).totalDegree = 0
    · exact Or.inr (scalarMod_of_totalDegree_zero hb0)
    · exfalso
      have ha1 : (red p a).totalDegree = 1 := by omega
      have hb1 : (red p b).totalDegree = 1 := by omega
      have hmka : Ideal.Quotient.mk (Ideal.span {p}) (red p a) =
          Ideal.Quotient.mk (Ideal.span {p}) a :=
        ((mk_eq_iff_dvd p a (red p a)).mpr (dvd_sub_red p a)).symm
      have hmkb : Ideal.Quotient.mk (Ideal.span {p}) (red p b) =
          Ideal.Quotient.mk (Ideal.span {p}) b :=
        ((mk_eq_iff_dvd p b (red p b)).mpr (dvd_sub_red p b)).symm
      rw [← hmka, ← hmkb, ← map_mul, mk_eq_iff_dvd] at hmk
      rcases hmk with ⟨t, ht⟩
      have h2 := congrArg (homogeneousComponent 2) ht
      rw [map_sub, hom_comp_self (q_isHomogeneous m),
          homogeneousComponent_mul_of_isHomogeneous hp_hom t 2, if_neg (by omega)] at h2
      have hmul2 : homogeneousComponent 2 (red p a * red p b) =
          homogeneousComponent 1 (red p a) * homogeneousComponent 1 (red p b) := by
        simpa [ha1, hb1] using homogeneousComponent_mul_top (red p a) (red p b)
      rw [hmul2] at h2
      have hq_eq : OMA.S_mo_441028.q m =
          homogeneousComponent 1 (red p a) * homogeneousComponent 1 (red p b) :=
        sub_eq_zero.mp h2
      exact q_ne_mul_linear hm (homogeneousComponent_isHomogeneous 1 (red p a))
        (homogeneousComponent_isHomogeneous 1 (red p b)) hq_eq

private lemma part3 {m : ℕ} {p : Poly m} (hp_hom : p.IsHomogeneous 2) (hp_irr : Irreducible p)
    (hq_ne : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) ≠ 0) :
    (¬ OMA.S_mo_441028.passes p ↔ ∃ (a b : Poly m) (c : ℂ),
      a.totalDegree = 1 ∧ b.totalDegree = 1 ∧ OMA.S_mo_441028.q m - C c * p = a * b) := by
  have hp_nz : p ≠ 0 := hp_irr.ne_zero
  have hdeg_p : p.totalDegree = 2 := hp_hom.totalDegree hp_nz
  constructor
  · intro hnp
    unfold OMA.S_mo_441028.passes at hnp
    push Not at hnp
    rcases hnp with ⟨a, b, hmk, hna, hnb⟩
    have hsum := degree_sum_eq_two hp_hom hp_irr hq_ne hmk
    have ha0 : (red p a).totalDegree ≠ 0 := fun h0 => hna (scalarMod_of_totalDegree_zero h0)
    have hb0 : (red p b).totalDegree ≠ 0 := fun h0 => hnb (scalarMod_of_totalDegree_zero h0)
    have ha1 : (red p a).totalDegree = 1 := by omega
    have hb1 : (red p b).totalDegree = 1 := by omega
    have hmka : Ideal.Quotient.mk (Ideal.span {p}) (red p a) =
        Ideal.Quotient.mk (Ideal.span {p}) a :=
      ((mk_eq_iff_dvd p a (red p a)).mpr (dvd_sub_red p a)).symm
    have hmkb : Ideal.Quotient.mk (Ideal.span {p}) (red p b) =
        Ideal.Quotient.mk (Ideal.span {p}) b :=
      ((mk_eq_iff_dvd p b (red p b)).mpr (dvd_sub_red p b)).symm
    rw [← hmka, ← hmkb, ← map_mul, mk_eq_iff_dvd] at hmk
    rcases hmk with ⟨t, ht⟩
    have hdeg_t : t.totalDegree = 0 := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hmul := totalDegree_mul_eq hp_nz ht0
        have hle_lhs : (OMA.S_mo_441028.q m - red p a * red p b).totalDegree ≤ 2 := by
          refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
          · by_cases hq0 : OMA.S_mo_441028.q m = 0
            · simp [hq0]
            · rw [(q_isHomogeneous m).totalDegree hq0]
          · refine le_trans (totalDegree_mul _ _) ?_
            omega
        rw [← ht, hdeg_p] at hmul
        omega
    have htC : t = C (coeff 0 t) := totalDegree_eq_zero_iff_eq_C.mp hdeg_t
    let a1 := homogeneousComponent 1 (red p a)
    let b1 := homogeneousComponent 1 (red p b)
    have ha1_nz : a1 ≠ 0 := by
      have ha_nz : red p a ≠ 0 := by
        intro h0; rw [h0, totalDegree_zero] at ha1; omega
      simpa [a1, ha1] using homogeneousComponent_top_ne_zero ha_nz
    have hb1_nz : b1 ≠ 0 := by
      have hb_nz : red p b ≠ 0 := by
        intro h0; rw [h0, totalDegree_zero] at hb1; omega
      simpa [b1, hb1] using homogeneousComponent_top_ne_zero hb_nz
    have ha1_deg : a1.totalDegree = 1 := (homogeneousComponent_isHomogeneous 1 (red p a)).totalDegree ha1_nz
    have hb1_deg : b1.totalDegree = 1 := (homogeneousComponent_isHomogeneous 1 (red p b)).totalDegree hb1_nz
    have h2 := congrArg (homogeneousComponent 2) ht
    rw [map_sub, hom_comp_self (q_isHomogeneous m),
        homogeneousComponent_mul_of_isHomogeneous hp_hom t 2, if_pos le_rfl] at h2
    have hmul2 : homogeneousComponent 2 (red p a * red p b) = a1 * b1 := by
      simpa [a1, b1, ha1, hb1] using homogeneousComponent_mul_top (red p a) (red p b)
    have ht0_comp : homogeneousComponent 0 t = C (coeff 0 t) := by
      conv_lhs => rw [htC]
      exact hom_comp_self (isHomogeneous_C _ _)
    rw [hmul2, Nat.sub_self, ht0_comp, mul_comm p] at h2
    refine ⟨a1, b1, coeff 0 t, ha1_deg, hb1_deg, ?_⟩
    linear_combination h2
  · rintro ⟨a, b, c, ha1, hb1, hrel⟩ hpass
    have hmk : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) =
        Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
      rw [← map_mul, mk_eq_iff_dvd]
      refine ⟨C c, ?_⟩
      linear_combination hrel
    have hnot_sc : ∀ u : Poly m, u.totalDegree = 1 → ¬ OMA.S_mo_441028.scalarMod p u := by
      intro u hu1 hsc
      rcases (scalarMod_iff p u).mp hsc with ⟨r, t, ht⟩
      have ht0 : t = 0 := by
        by_contra ht_nz
        have hmul := totalDegree_mul_eq hp_nz ht_nz
        have hle : (u - C r).totalDegree ≤ 1 := by
          refine le_trans (totalDegree_sub _ _) ?_
          rw [totalDegree_C, hu1]
          omega
        rw [← ht, hdeg_p] at hmul
        omega
      rw [ht0, mul_zero, sub_eq_zero] at ht
      rw [ht, totalDegree_C] at hu1
      omega
    rcases hpass a b hmk with hsa | hsb
    · exact hnot_sc a ha1 hsa
    · exact hnot_sc b hb1 hsb

private lemma main_proof : ∀ (m : ℕ) (p : Poly m),
    (OMA.S_mo_441028.passes p ↔ ∀ D, ¬ OMA.S_mo_441028.failsAt D p) ∧
    ((2 ≤ m) → ∀ D, 3 ≤ D → p.IsHomogeneous D → Irreducible p → OMA.S_mo_441028.passes p) ∧
    (p.IsHomogeneous 2 → Irreducible p →
      Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) ≠ 0 →
      (¬ OMA.S_mo_441028.passes p ↔ ∃ (a b : Poly m) (c : ℂ),
        a.totalDegree = 1 ∧ b.totalDegree = 1 ∧ OMA.S_mo_441028.q m - C c * p = a * b)) := by
  intro m p
  exact ⟨part1 p, fun hm _ hD hhom hirr => part2 hm hD hhom hirr, part3⟩

end OMA.S_mo_441028_Proof

theorem OMA.solution : type_of% @OMA.S_mo_441028.main :=
  OMA.S_mo_441028_Proof.main_proof
