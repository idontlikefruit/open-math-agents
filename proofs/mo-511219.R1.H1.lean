import OMAReductions.R_mo_511219_R1

-- Proof of mo-511219.R1.H1
-- Proves the exact flip-distance formulas from the fan triangulation and each of its
-- one-flip neighbors in the associahedron graph via the cardinality characterization
-- of triangulations of a convex n-gon.

open Finset SimpleGraph
open OMA.S_mo_511219
open scoped Classical

namespace OMA_MO511219_H1

/-! ### Part 1: Cardinality characterization of triangulations -/

private lemma crosses_symm {n : ℕ} {d e : Fin n × Fin n} :
    Crosses d e ↔ Crosses e d := by
  unfold Crosses
  tauto

private lemma not_crosses_self {n : ℕ} (d : Fin n × Fin n) : ¬ Crosses d d := by
  unfold Crosses
  intro h
  rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact lt_irrefl _ h1

private lemma isDiag_lt {n : ℕ} {d : Fin n × Fin n} (hd : IsDiag n d) : d.1.val < d.2.val := by
  have := hd.1
  omega

private lemma isDiag_three_false (d : Fin 3 × Fin 3) : ¬ IsDiag 3 d := by
  intro hd
  have h1 := hd.1
  have h2 := hd.2
  have hb := d.2.isLt
  omega

private lemma noncrossing_card_le_and_iff :
    ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Fin n × Fin n),
        (∀ d ∈ S, IsDiag n d) →
        (∀ d ∈ S, ∀ e ∈ S, ¬ Crosses d e) →
        S.card ≤ n - 3 ∧ (S.card = n - 3 ↔ IsTriangulation n S) := by
  intro n
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn S hdiag hnc
    by_cases hn3 : n = 3
    · subst hn3
      have hS0 : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        exact isDiag_three_false d (hdiag d hd)
      subst hS0
      refine ⟨by simp, ⟨fun _ => ?_, fun _ => by simp⟩⟩
      refine ⟨fun d hd => (Finset.notMem_empty d hd).elim,
        fun d hd => (Finset.notMem_empty d hd).elim,
        fun d hd _ => (isDiag_three_false d hd).elim⟩
    · have hn4 : 4 ≤ n := by omega
      by_cases hSne : S.Nonempty
      · obtain ⟨d, hdS⟩ := hSne
        rcases d with ⟨a, b⟩
        have hab : IsDiag n (a, b) := hdiag (a, b) hdS
        have hab_le : a.val + 2 ≤ b.val := hab.1
        have hab_not_edge : ¬ (a.val = 0 ∧ b.val + 1 = n) := hab.2
        have hb_lt : b.val < n := b.isLt
        let n1 : ℕ := b.val - a.val + 1
        let n2 : ℕ := n - (b.val - a.val) + 1
        have hn1_ge : 3 ≤ n1 := by omega
        have hn1_lt : n1 < n := by omega
        have hn2_ge : 3 ≤ n2 := by omega
        have hn2_lt : n2 < n := by omega
        have hsum_n : (n1 - 3) + (n2 - 3) + 1 = n - 3 := by omega
        let f1 : Fin n1 → Fin n := fun x => ⟨a.val + x.val, by omega⟩
        let f2 : Fin n2 → Fin n := fun x =>
          if h : x.val ≤ a.val then ⟨x.val, by omega⟩ else ⟨x.val + (b.val - a.val - 1), by omega⟩
        have hf1_strict : StrictMono f1 := by
          intro x y hxy
          change a.val + x.val < a.val + y.val
          have : x.val < y.val := hxy
          omega
        have hf2_strict : StrictMono f2 := by
          intro x y hxy
          have hlt : x.val < y.val := hxy
          change (f2 x).val < (f2 y).val
          dsimp only [f2]
          split_ifs with hx hy <;> simp only <;> omega
        let g1 : Fin n1 × Fin n1 → Fin n × Fin n := fun p => (f1 p.1, f1 p.2)
        let g2 : Fin n2 × Fin n2 → Fin n × Fin n := fun p => (f2 p.1, f2 p.2)
        have hg1_inj : Function.Injective g1 := fun p q h => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          simp only [g1, Prod.mk.injEq] at h
          exact Prod.ext (hf1_strict.injective h.1) (hf1_strict.injective h.2)
        have hg2_inj : Function.Injective g2 := fun p q h => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          simp only [g2, Prod.mk.injEq] at h
          exact Prod.ext (hf2_strict.injective h.1) (hf2_strict.injective h.2)
        have hg1_cross : ∀ p q : Fin n1 × Fin n1, Crosses (g1 p) (g1 q) ↔ Crosses p q := by
          intro p q
          simp only [Crosses, g1, hf1_strict.lt_iff_lt]
        have hg2_cross : ∀ p q : Fin n2 × Fin n2, Crosses (g2 p) (g2 q) ↔ Crosses p q := by
          intro p q
          simp only [Crosses, g2, hf2_strict.lt_iff_lt]
        have hg1_diag : ∀ p : Fin n1 × Fin n1, IsDiag n1 p →
            IsDiag n (g1 p) ∧ g1 p ≠ (a, b) ∧ ¬ Crosses (a, b) (g1 p) := by
          intro p hp
          rcases p with ⟨x, y⟩
          have hxy : x.val + 2 ≤ y.val := hp.1
          have hne : ¬ (x.val = 0 ∧ y.val + 1 = n1) := hp.2
          have hy : y.val < n1 := y.isLt
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · change (a.val + x.val) + 2 ≤ a.val + y.val; omega
          · change ¬ (a.val + x.val = 0 ∧ a.val + y.val + 1 = n); omega
          · intro heq
            have h1 := congrArg (fun z : Fin n × Fin n => z.1.val) heq
            have h2 := congrArg (fun z : Fin n × Fin n => z.2.val) heq
            change a.val + x.val = a.val at h1
            change a.val + y.val = b.val at h2
            omega
          · unfold Crosses
            change ¬ ((a.val < a.val + x.val ∧ a.val + x.val < b.val ∧ b.val < a.val + y.val) ∨
              (a.val + x.val < a.val ∧ a.val < a.val + y.val ∧ a.val + y.val < b.val))
            omega
        have hg2_diag : ∀ p : Fin n2 × Fin n2, IsDiag n2 p →
            IsDiag n (g2 p) ∧ g2 p ≠ (a, b) ∧ ¬ Crosses (a, b) (g2 p) := by
          intro p hp
          rcases p with ⟨x, y⟩
          have hxy : x.val + 2 ≤ y.val := hp.1
          have hne : ¬ (x.val = 0 ∧ y.val + 1 = n2) := hp.2
          have hy : y.val < n2 := y.isLt
          have hfx_eq : (f2 x).val = if x.val ≤ a.val then x.val else x.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          have hfy_eq : (f2 y).val = if y.val ≤ a.val then y.val else y.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
          · change (f2 x).val + 2 ≤ (f2 y).val
            rw [hfx_eq, hfy_eq]
            split_ifs <;> omega
          · change ¬ ((f2 x).val = 0 ∧ (f2 y).val + 1 = n)
            rw [hfx_eq, hfy_eq]
            split_ifs <;> omega
          · intro heq
            have h1 := congrArg (fun z : Fin n × Fin n => z.1.val) heq
            have h2 := congrArg (fun z : Fin n × Fin n => z.2.val) heq
            change (f2 x).val = a.val at h1
            change (f2 y).val = b.val at h2
            rw [hfx_eq] at h1; rw [hfy_eq] at h2
            split_ifs at h1 h2 <;> omega
          · unfold Crosses
            change ¬ ((a.val < (f2 x).val ∧ (f2 x).val < b.val ∧ b.val < (f2 y).val) ∨
              ((f2 x).val < a.val ∧ a.val < (f2 y).val ∧ (f2 y).val < b.val))
            rw [hfx_eq, hfy_eq]
            split_ifs <;> omega
        have hdisj_g : ∀ p1 : Fin n1 × Fin n1, IsDiag n1 p1 →
            ∀ p2 : Fin n2 × Fin n2, IsDiag n2 p2 → g1 p1 ≠ g2 p2 := by
          intro p1 hp1 p2 hp2 heq
          rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
          have h1 := congrArg (fun z : Fin n × Fin n => z.1.val) heq
          have h2 := congrArg (fun z : Fin n × Fin n => z.2.val) heq
          change a.val + x1.val = (f2 x2).val at h1
          change a.val + y1.val = (f2 y2).val at h2
          have hfx2 : (f2 x2).val = if x2.val ≤ a.val then x2.val else x2.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          have hfy2 : (f2 y2).val = if y2.val ≤ a.val then y2.val else y2.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          rw [hfx2] at h1; rw [hfy2] at h2
          have h1d : x1.val + 2 ≤ y1.val := hp1.1
          have h1e : ¬ (x1.val = 0 ∧ y1.val + 1 = n1) := hp1.2
          have hy1 := y1.isLt
          have h2d : x2.val + 2 ≤ y2.val := hp2.1
          have hy2 := y2.isLt
          split_ifs at h1 h2 <;> omega
        have hcover : ∀ e : Fin n × Fin n, IsDiag n e → e ≠ (a, b) → ¬ Crosses (a, b) e →
            (∃ p1 : Fin n1 × Fin n1, IsDiag n1 p1 ∧ g1 p1 = e) ∨
            (∃ p2 : Fin n2 × Fin n2, IsDiag n2 p2 ∧ g2 p2 = e) := by
          intro e he hne hnc_e
          rcases e with ⟨u, v⟩
          have huv : u.val + 2 ≤ v.val := he.1
          have huv_edge : ¬ (u.val = 0 ∧ v.val + 1 = n) := he.2
          have hv_lt : v.val < n := v.isLt
          have hne_val : u.val ≠ a.val ∨ v.val ≠ b.val := by
            by_contra hall
            push Not at hall
            exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
          have hnc_val : ¬ (a.val < u.val ∧ u.val < b.val ∧ b.val < v.val) ∧
              ¬ (u.val < a.val ∧ a.val < v.val ∧ v.val < b.val) := by
            unfold Crosses at hnc_e
            push Not at hnc_e
            exact ⟨fun ⟨h1, h2, h3⟩ => (hnc_e.1 h1 h2).not_gt h3,
              fun ⟨h1, h2, h3⟩ => (hnc_e.2 h1 h2).not_gt h3⟩
          by_cases hin : a.val ≤ u.val ∧ v.val ≤ b.val
          · left
            refine ⟨(⟨u.val - a.val, by omega⟩, ⟨v.val - a.val, by omega⟩), ⟨?_, ?_⟩, ?_⟩
            · simp only; omega
            · simp only; omega
            · apply Prod.ext <;> apply Fin.ext <;> simp only [g1, f1] <;> omega
          · right
            have hout : (u.val ≤ a.val ∨ b.val ≤ u.val) ∧ (v.val ≤ a.val ∨ b.val ≤ v.val) := by
              omega
            let x2 : Fin n2 := if h : u.val ≤ a.val then ⟨u.val, by omega⟩
              else ⟨u.val - (b.val - a.val - 1), by omega⟩
            let y2 : Fin n2 := if h : v.val ≤ a.val then ⟨v.val, by omega⟩
              else ⟨v.val - (b.val - a.val - 1), by omega⟩
            have hfx2 : f2 x2 = u := by
              apply Fin.ext
              by_cases hu : u.val ≤ a.val
              · have hx2_val : x2.val = u.val := by simp [x2, hu]
                dsimp only [f2]
                rw [dif_pos (by omega)]
                exact hx2_val
              · have hx2_val : x2.val = u.val - (b.val - a.val - 1) := by simp [x2, hu]
                dsimp only [f2]
                rw [dif_neg (by omega)]
                simp only [hx2_val]
                omega
            have hfy2 : f2 y2 = v := by
              apply Fin.ext
              by_cases hv : v.val ≤ a.val
              · have hy2_val : y2.val = v.val := by simp [y2, hv]
                dsimp only [f2]
                rw [dif_pos (by omega)]
                exact hy2_val
              · have hy2_val : y2.val = v.val - (b.val - a.val - 1) := by simp [y2, hv]
                dsimp only [f2]
                rw [dif_neg (by omega)]
                simp only [hy2_val]
                omega
            refine ⟨(x2, y2), ⟨?_, ?_⟩, Prod.ext hfx2 hfy2⟩
            · dsimp only [x2, y2]
              split_ifs <;> simp only <;> omega
            · dsimp only [x2, y2]
              split_ifs <;> simp only <;> omega
        have hcross_between : ∀ p1 : Fin n1 × Fin n1, IsDiag n1 p1 →
            ∀ p2 : Fin n2 × Fin n2, IsDiag n2 p2 → ¬ Crosses (g1 p1) (g2 p2) := by
          intro p1 hp1 p2 hp2 hc
          rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
          have hy1 := y1.isLt
          have hfx2 : (f2 x2).val = if x2.val ≤ a.val then x2.val else x2.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          have hfy2 : (f2 y2).val = if y2.val ≤ a.val then y2.val else y2.val + (b.val - a.val - 1) := by
            dsimp only [f2]; split_ifs <;> rfl
          unfold Crosses at hc
          change (a.val + x1.val < (f2 x2).val ∧ (f2 x2).val < a.val + y1.val ∧ a.val + y1.val < (f2 y2).val) ∨
            ((f2 x2).val < a.val + x1.val ∧ a.val + x1.val < (f2 y2).val ∧ (f2 y2).val < a.val + y1.val) at hc
          rw [hfx2, hfy2] at hc
          split_ifs at hc <;> omega
        let S1 : Finset (Fin n1 × Fin n1) := Finset.univ.filter (fun p => IsDiag n1 p ∧ g1 p ∈ S)
        let S2 : Finset (Fin n2 × Fin n2) := Finset.univ.filter (fun p => IsDiag n2 p ∧ g2 p ∈ S)
        have hS1_diag : ∀ p ∈ S1, IsDiag n1 p := fun p hp => (Finset.mem_filter.mp hp).2.1
        have hS2_diag : ∀ p ∈ S2, IsDiag n2 p := fun p hp => (Finset.mem_filter.mp hp).2.1
        have hS1_nc : ∀ p ∈ S1, ∀ q ∈ S1, ¬ Crosses p q := by
          intro p hp q hq hc
          exact hnc (g1 p) (Finset.mem_filter.mp hp).2.2 (g1 q) (Finset.mem_filter.mp hq).2.2
            ((hg1_cross p q).mpr hc)
        have hS2_nc : ∀ p ∈ S2, ∀ q ∈ S2, ¬ Crosses p q := by
          intro p hp q hq hc
          exact hnc (g2 p) (Finset.mem_filter.mp hp).2.2 (g2 q) (Finset.mem_filter.mp hq).2.2
            ((hg2_cross p q).mpr hc)
        have hdecomp : S.erase (a, b) = S1.image g1 ∪ S2.image g2 := by
          ext e
          simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, S1, S2,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, heS⟩
            rcases hcover e (hdiag e heS) hne (hnc (a, b) hdS e heS) with ⟨p1, hp1, rfl⟩ | ⟨p2, hp2, rfl⟩
            · exact Or.inl ⟨p1, ⟨hp1, heS⟩, rfl⟩
            · exact Or.inr ⟨p2, ⟨hp2, heS⟩, rfl⟩
          · rintro (⟨p1, ⟨hp1, hmem⟩, rfl⟩ | ⟨p2, ⟨hp2, hmem⟩, rfl⟩)
            · exact ⟨(hg1_diag p1 hp1).2.1, hmem⟩
            · exact ⟨(hg2_diag p2 hp2).2.1, hmem⟩
        have hdisj_img : Disjoint (S1.image g1) (S2.image g2) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp he1
          obtain ⟨p2, hp2, heq⟩ := Finset.mem_image.mp he2
          exact hdisj_g p1 (hS1_diag p1 hp1) p2 (hS2_diag p2 hp2) heq.symm
        have hcard_eq : S.card = S1.card + S2.card + 1 := by
          have h1 := Finset.card_erase_add_one hdS
          rw [hdecomp, Finset.card_union_of_disjoint hdisj_img,
            Finset.card_image_of_injective S1 hg1_inj,
            Finset.card_image_of_injective S2 hg2_inj] at h1
          omega
        obtain ⟨h1_le, h1_iff⟩ := ih n1 hn1_lt hn1_ge S1 hS1_diag hS1_nc
        obtain ⟨h2_le, h2_iff⟩ := ih n2 hn2_lt hn2_ge S2 hS2_diag hS2_nc
        have htri_iff : IsTriangulation n S ↔ IsTriangulation n1 S1 ∧ IsTriangulation n2 S2 := by
          constructor
          · intro hT
            refine ⟨⟨hS1_diag, hS1_nc, ?_⟩, ⟨hS2_diag, hS2_nc, ?_⟩⟩
            · intro p1 hp1 hp1_not
              have hnotS : g1 p1 ∉ S := fun hmem =>
                hp1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hmem⟩)
              obtain ⟨e, heS, hce⟩ := hT.2.2 (g1 p1) (hg1_diag p1 hp1).1 hnotS
              have he_ne : e ≠ (a, b) := fun h => by
                subst h
                exact (hg1_diag p1 hp1).2.2 (crosses_symm.mp hce)
              have he_er : e ∈ S.erase (a, b) := Finset.mem_erase.mpr ⟨he_ne, heS⟩
              rw [hdecomp, Finset.mem_union] at he_er
              rcases he_er with he1 | he2
              · obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp he1
                exact ⟨q1, hq1, (hg1_cross p1 q1).mp hce⟩
              · obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp he2
                exact (hcross_between p1 hp1 q2 (hS2_diag q2 hq2) hce).elim
            · intro p2 hp2 hp2_not
              have hnotS : g2 p2 ∉ S := fun hmem =>
                hp2_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2, hmem⟩)
              obtain ⟨e, heS, hce⟩ := hT.2.2 (g2 p2) (hg2_diag p2 hp2).1 hnotS
              have he_ne : e ≠ (a, b) := fun h => by
                subst h
                exact (hg2_diag p2 hp2).2.2 (crosses_symm.mp hce)
              have he_er : e ∈ S.erase (a, b) := Finset.mem_erase.mpr ⟨he_ne, heS⟩
              rw [hdecomp, Finset.mem_union] at he_er
              rcases he_er with he1 | he2
              · obtain ⟨q1, hq1, rfl⟩ := Finset.mem_image.mp he1
                exact (hcross_between q1 (hS1_diag q1 hq1) p2 hp2 (crosses_symm.mp hce)).elim
              · obtain ⟨q2, hq2, rfl⟩ := Finset.mem_image.mp he2
                exact ⟨q2, hq2, (hg2_cross p2 q2).mp hce⟩
          · rintro ⟨hT1, hT2⟩
            refine ⟨hdiag, hnc, ?_⟩
            intro e he he_not
            by_cases hce : Crosses (a, b) e
            · exact ⟨(a, b), hdS, crosses_symm.mp hce⟩
            · have hne : e ≠ (a, b) := fun h => he_not (h ▸ hdS)
              rcases hcover e he hne hce with ⟨p1, hp1, rfl⟩ | ⟨p2, hp2, rfl⟩
              · have hp1_not : p1 ∉ S1 := fun hm => he_not (Finset.mem_filter.mp hm).2.2
                obtain ⟨q1, hq1, hcq⟩ := hT1.2.2 p1 hp1 hp1_not
                exact ⟨g1 q1, (Finset.mem_filter.mp hq1).2.2, (hg1_cross p1 q1).mpr hcq⟩
              · have hp2_not : p2 ∉ S2 := fun hm => he_not (Finset.mem_filter.mp hm).2.2
                obtain ⟨q2, hq2, hcq⟩ := hT2.2.2 p2 hp2 hp2_not
                exact ⟨g2 q2, (Finset.mem_filter.mp hq2).2.2, (hg2_cross p2 q2).mpr hcq⟩
        refine ⟨by omega, ?_⟩
        rw [htri_iff, ← h1_iff, ← h2_iff]
        omega
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hS0
        refine ⟨by simp, ?_⟩
        constructor
        · intro h; simp at h; omega
        · intro hT
          have h02 : IsDiag n (⟨0, by omega⟩, ⟨2, by omega⟩) := by
            constructor <;> simp only <;> omega
          obtain ⟨e, he, _⟩ := hT.2.2 _ h02 (by simp)
          exact (Finset.notMem_empty e he).elim

private lemma tri_card {n : ℕ} (hn : 3 ≤ n) (U : Tri n) : U.val.card = n - 3 :=
  ((noncrossing_card_le_and_iff n hn U.val U.property.1 U.property.2.1).2).mpr U.property

private lemma isTriangulation_of_card {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hdiag : ∀ d ∈ S, IsDiag n d) (hnc : ∀ d ∈ S, ∀ e ∈ S, ¬ Crosses d e)
    (hcard : S.card = n - 3) : IsTriangulation n S :=
  ((noncrossing_card_le_and_iff n hn S hdiag hnc).2).mp hcard

private lemma tri_flip_valid {n : ℕ} (hn : 3 ≤ n) (U : Tri n)
    {d_out d_in : Fin n × Fin n}
    (hout : d_out ∈ U.val) (hin_diag : IsDiag n d_in) (hin_not : d_in ∉ U.val)
    (hnc : ∀ e ∈ U.val.erase d_out, ¬ Crosses d_in e) :
    IsTriangulation n (insert d_in (U.val.erase d_out)) := by
  apply isTriangulation_of_card hn
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hin_diag
    · exact U.property.1 e (Finset.mem_of_mem_erase he')
  · intro e1 he1 e2 he2
    rcases Finset.mem_insert.mp he1 with rfl | he1'
    · rcases Finset.mem_insert.mp he2 with rfl | he2'
      · exact not_crosses_self _
      · exact hnc e2 he2'
    · rcases Finset.mem_insert.mp he2 with rfl | he2'
      · exact fun hc => hnc e1 he1' (crosses_symm.mp hc)
      · exact U.property.2.1 e1 (Finset.mem_of_mem_erase he1') e2 (Finset.mem_of_mem_erase he2')
  · have hnot : d_in ∉ U.val.erase d_out := fun h => hin_not (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hout, tri_card hn U]
    have hpos : 0 < U.val.card := Finset.card_pos.mpr ⟨d_out, hout⟩
    rw [tri_card hn U] at hpos
    omega

private lemma assoc_adj_iff {n : ℕ} (hn : 3 ≤ n) {X Y : Tri n} :
    (assoc n).Adj X Y ↔ (X.val \ Y.val).card = 1 := by
  have hsymm : (X.val \ Y.val).card = (Y.val \ X.val).card := by
    have h1 := Finset.card_sdiff_add_card_inter X.val Y.val
    have h2 := Finset.card_sdiff_add_card_inter Y.val X.val
    rw [Finset.inter_comm] at h2
    have hcX := tri_card hn X
    have hcY := tri_card hn Y
    omega
  unfold assoc
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · omega
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    simp at h

private lemma assoc_adj_exists_flip {n : ℕ} (hn : 3 ≤ n) {X Y : Tri n}
    (hadj : (assoc n).Adj X Y) :
    ∃ d_out d_in : Fin n × Fin n,
      d_out ∈ X.val ∧ d_out ∉ Y.val ∧
      d_in ∈ Y.val ∧ d_in ∉ X.val ∧
      Y.val = insert d_in (X.val.erase d_out) ∧
      Crosses d_out d_in := by
  have h1 : (X.val \ Y.val).card = 1 := (assoc_adj_iff hn).mp hadj
  have h2 : (Y.val \ X.val).card = 1 := (assoc_adj_iff hn).mp hadj.symm
  obtain ⟨d_out, hd_out⟩ := Finset.card_eq_one.mp h1
  obtain ⟨d_in, hd_in⟩ := Finset.card_eq_one.mp h2
  have hout_mem : d_out ∈ X.val \ Y.val := by rw [hd_out]; simp
  have hin_mem : d_in ∈ Y.val \ X.val := by rw [hd_in]; simp
  obtain ⟨houtX, houtY⟩ := Finset.mem_sdiff.mp hout_mem
  obtain ⟨hinY, hinX⟩ := Finset.mem_sdiff.mp hin_mem
  have hY_eq : Y.val = insert d_in (X.val.erase d_out) := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases heY : e ∈ Y.val
    · by_cases heX : e ∈ X.val
      · have hne : e ≠ d_out := fun h => houtY (h ▸ heY)
        simp [heY, heX, hne]
      · have he_in : e ∈ Y.val \ X.val := Finset.mem_sdiff.mpr ⟨heY, heX⟩
        rw [hd_in, Finset.mem_singleton] at he_in
        subst he_in
        simp [hinY]
    · constructor
      · intro h; exact (heY h).elim
      · rintro (rfl | ⟨hne, heX⟩)
        · exact hinY
        · have he_out : e ∈ X.val \ Y.val := Finset.mem_sdiff.mpr ⟨heX, heY⟩
          rw [hd_out, Finset.mem_singleton] at he_out
          exact (hne he_out).elim
  have hcross : Crosses d_out d_in := by
    obtain ⟨e, heX, hce⟩ := X.property.2.2 d_in (Y.property.1 d_in hinY) hinX
    by_cases hed : e = d_out
    · subst hed; exact crosses_symm.mp hce
    · have heY : e ∈ Y.val := by
        rw [hY_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hed, heX⟩)
      exact (Y.property.2.1 d_in hinY e heY hce).elim
  exact ⟨d_out, d_in, houtX, houtY, hinY, hinX, hY_eq, hcross⟩

private lemma assoc_adj_flip {n : ℕ} (hn : 3 ≤ n) (U V : Tri n)
    {d_out d_in : Fin n × Fin n}
    (hout : d_out ∈ U.val) (hin_not : d_in ∉ U.val)
    (hV : V.val = insert d_in (U.val.erase d_out)) :
    (assoc n).Adj U V := by
  rw [assoc_adj_iff hn]
  have hsdiff : U.val \ V.val = {d_out} := by
    ext e
    rw [hV, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨heU, hnot⟩
      push Not at hnot
      by_contra hne
      exact hnot.2 hne heU
    · rintro rfl
      refine ⟨hout, ?_⟩
      rintro (heq | ⟨hne, _⟩)
      · exact hin_not (heq ▸ hout)
      · exact hne rfl
  rw [hsdiff, Finset.card_singleton]

/-! ### Part 2: Fan triangulation and raw distance formula -/

private lemma dist_triangle_le {n : ℕ} {u v w : Tri n}
    (h1 : (assoc n).Reachable u v) (h2 : (assoc n).Reachable v w) :
    (assoc n).dist u w ≤ (assoc n).dist u v + (assoc n).dist v w := by
  obtain ⟨p, hp⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := h2.exists_walk_length_eq_dist
  have hle := (assoc n).dist_le (p.append q)
  simp only [SimpleGraph.Walk.length_append, hp, hq] at hle
  exact hle

private noncomputable def Fset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)

private def raw {n : ℕ} (U : Tri n) : ℕ :=
  (U.val.filter (fun d => d.1.val ≠ 0)).card

private lemma Fset_card {n : ℕ} (hn : 3 ≤ n) : (Fset n).card = n - 3 := by
  let f : ℕ → Fin n × Fin n := fun k =>
    if h : k < n then (⟨0, by omega⟩, ⟨k, h⟩) else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hbij : Fset n = (Finset.Icc 2 (n - 2)).image f := by
    ext d
    rcases d with ⟨a, b⟩
    simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hab, hnot⟩, ha0⟩
      simp only at hab hnot ha0
      have hblt : b.val < n := b.isLt
      refine ⟨b.val, ⟨by omega, by omega⟩, ?_⟩
      simp only [f, dif_pos hblt]
      exact Prod.ext (Fin.ext ha0.symm) rfl
    · rintro ⟨k, ⟨hk1, hk2⟩, heq⟩
      have hklt : k < n := by omega
      simp only [f, dif_pos hklt] at heq
      have h1 := congrArg (fun z : Fin n × Fin n => z.1.val) heq
      have h2 := congrArg (fun z : Fin n × Fin n => z.2.val) heq
      simp only at h1 h2
      refine ⟨⟨by simp only; omega, by simp only; omega⟩, by omega⟩
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]; omega
  · intro k1 hk1 k2 hk2 heq
    have h1 : k1 < n := by have := (Finset.mem_Icc.mp hk1).2; omega
    have h2 : k2 < n := by have := (Finset.mem_Icc.mp hk2).2; omega
    simp only [f, dif_pos h1, dif_pos h2] at heq
    have := congrArg (fun z : Fin n × Fin n => z.2.val) heq
    simpa using this

private lemma Fset_isTriangulation {n : ℕ} (hn : 3 ≤ n) : IsTriangulation n (Fset n) := by
  apply isTriangulation_of_card hn
  · intro d hd; exact (Finset.mem_filter.mp hd).2.1
  · intro d hd e he hc
    have hd0 : d.1.val = 0 := (Finset.mem_filter.mp hd).2.2
    have he0 : e.1.val = 0 := (Finset.mem_filter.mp he).2.2
    unfold Crosses at hc
    rcases hc with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact absurd h1 (by change ¬ (d.1.val < e.1.val); omega)
    · exact absurd h1 (by change ¬ (e.1.val < d.1.val); omega)
  · exact Fset_card hn

private lemma raw_eq_card_sdiff_Fset {n : ℕ} (U : Tri n) :
    raw U = (U.val \ Fset n).card := by
  unfold raw
  congr 1
  ext d
  simp only [Finset.mem_filter, Finset.mem_sdiff, Fset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hdU, hd0⟩
    exact ⟨hdU, fun h => hd0 h.2⟩
  · rintro ⟨hdU, hnot⟩
    exact ⟨hdU, fun h0 => hnot ⟨U.property.1 d hdU, h0⟩⟩

private lemma raw_zero_iff {n : ℕ} (hn : 3 ≤ n) (U : Tri n) :
    raw U = 0 ↔ U.val = Fset n := by
  rw [raw_eq_card_sdiff_Fset, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro hsub
    exact Finset.eq_of_subset_of_card_le hsub (by rw [tri_card hn U, Fset_card hn])
  · intro heq; rw [heq]

private lemma raw_step_le {n : ℕ} (hn : 3 ≤ n) {X Y : Tri n} (hadj : (assoc n).Adj X Y) :
    raw Y ≤ raw X + 1 := by
  obtain ⟨d_out, d_in, _, _, _, _, hY, _⟩ := assoc_adj_exists_flip hn hadj
  rw [raw_eq_card_sdiff_Fset, raw_eq_card_sdiff_Fset, hY]
  have hsub : insert d_in (X.val.erase d_out) \ Fset n ⊆ insert d_in (X.val \ Fset n) := by
    intro e he
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at he ⊢
    rcases he.1 with rfl | ⟨_, heX⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨heX, he.2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma raw_le_walk_length {n : ℕ} (hn : 3 ≤ n) {X Y : Tri n}
    (p : (assoc n).Walk X Y) : raw Y ≤ raw X + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := raw_step_le hn hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma raw_le_dist_fan {n : ℕ} (hn : 3 ≤ n) {T U : Tri n} (hT : T.val = Fset n)
    (hreach : (assoc n).Reachable T U) : raw U ≤ (assoc n).dist T U := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hrawT : raw T = 0 := (raw_zero_iff hn T).mpr hT
  have hle := raw_le_walk_length hn p
  omega

/-- Key flip lemma: given any diagonal `(0, k) ∉ U.val`, we can flip a single non-spoke diagonal
`d = (a, b) ∈ U.val` crossing `(0, k)` to a spoke `(0, w)` (decreasing `raw` by 1). -/
private lemma exists_flip_to_spoke {n : ℕ} (hn : 3 ≤ n) (U : Tri n)
    {k : Fin n} (hk_diag : IsDiag n (⟨0, by omega⟩, k))
    (hk_not : (⟨0, by omega⟩, k) ∉ U.val) :
    ∃ (d_out : Fin n × Fin n) (w : Fin n) (V : Tri n),
      d_out ∈ U.val ∧ Crosses (⟨0, by omega⟩, k) d_out ∧
      IsDiag n (⟨0, by omega⟩, w) ∧
      (⟨0, by omega⟩, w) ∉ U.val ∧
      V.val = insert (⟨0, by omega⟩, w) (U.val.erase d_out) ∧
      (assoc n).Adj U V ∧
      raw V + 1 = raw U := by
  classical
  let zero : Fin n := ⟨0, by omega⟩
  let C : Finset (Fin n × Fin n) := U.val.filter (fun d => Crosses (zero, k) d)
  have hC_ne : C.Nonempty := by
    obtain ⟨e, heU, hce⟩ := U.property.2.2 (zero, k) hk_diag hk_not
    exact ⟨e, Finset.mem_filter.mpr ⟨heU, hce⟩⟩
  obtain ⟨d, hdC, hd_max⟩ := C.exists_max_image (fun e => e.2.val - e.1.val) hC_ne
  have hdU : d ∈ U.val := (Finset.mem_filter.mp hdC).1
  have hd_cross : Crosses (zero, k) d := (Finset.mem_filter.mp hdC).2
  rcases d with ⟨a, b⟩
  have hab_cross : 0 < a.val ∧ a.val < k.val ∧ k.val < b.val := by
    unfold Crosses at hd_cross
    rcases hd_cross with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩
    · exact ⟨h1, h2, h3⟩
    · exact absurd h1 (by change ¬ (a.val < 0); omega)
  have hab_diag : IsDiag n (a, b) := U.property.1 (a, b) hdU
  -- Choose w strictly between a and b maximal with (a, w) ∈ U.val, or a + 1 if none
  let W : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => a < x ∧ x < b ∧ (a, x) ∈ U.val)
  let w : Fin n :=
    if hW : W.Nonempty then
      (W.exists_max_image (fun x : Fin n => x.val) hW).choose
    else
      ⟨a.val + 1, by omega⟩
  have hw_bounds : a.val < w.val ∧ w.val < b.val := by
    dsimp only [w]
    split_ifs with hW
    · have hmem := (W.exists_max_image (fun x : Fin n => x.val) hW).choose_spec.1
      have := (Finset.mem_filter.mp hmem).2
      exact ⟨this.1, this.2.1⟩
    · simp only; omega
  have hw_max : ∀ x : Fin n, a < x → x < b → (a, x) ∈ U.val → x.val ≤ w.val := by
    intro x hax hxb hxU
    have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hxb, hxU⟩
    have hW : W.Nonempty := ⟨x, hxW⟩
    dsimp only [w]
    rw [dif_pos hW]
    exact (W.exists_max_image (fun y : Fin n => y.val) hW).choose_spec.2 x hxW
  have hw_edge_or_mem : w.val = a.val + 1 ∨ (a, w) ∈ U.val := by
    dsimp only [w]
    split_ifs with hW
    · right
      have hmem := (W.exists_max_image (fun x : Fin n => x.val) hW).choose_spec.1
      exact (Finset.mem_filter.mp hmem).2.2.2
    · left; rfl
  have hw_diag : IsDiag n (zero, w) := by
    refine ⟨?_, ?_⟩
    · change 0 + 2 ≤ w.val; omega
    · change ¬ (0 = 0 ∧ w.val + 1 = n); have := b.isLt; omega
  have hw_not_mem : (zero, w) ∉ U.val := by
    intro hmem
    have hc : Crosses (zero, w) (a, b) := Or.inl ⟨hab_cross.1, hw_bounds.1, hw_bounds.2⟩
    exact U.property.2.1 (zero, w) hmem (a, b) hdU hc
  have hw_nc : ∀ e ∈ U.val.erase (a, b), ¬ Crosses (zero, w) e := by
    intro e he hc
    obtain ⟨he_ne, heU⟩ := Finset.mem_erase.mp he
    rcases e with ⟨u, v⟩
    have huv_cross : 0 < u.val ∧ u.val < w.val ∧ w.val < v.val := by
      unfold Crosses at hc
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩
      · exact ⟨h1, h2, h3⟩
      · exact absurd h1 (by change ¬ (u.val < 0); omega)
    have hnc_ab : ¬ Crosses (a, b) (u, v) := U.property.2.1 (a, b) hdU (u, v) heU
    by_cases hua : u.val < a.val
    · have hvb : b.val ≤ v.val := by
        by_contra hlt
        push Not at hlt
        exact hnc_ab (Or.inr ⟨hua, by change a.val < v.val; omega, hlt⟩)
      have heC : (u, v) ∈ C := Finset.mem_filter.mpr
        ⟨heU, Or.inl ⟨huv_cross.1, by change u.val < k.val; omega, by change k.val < v.val; omega⟩⟩
      have hle := hd_max (u, v) heC
      simp only at hle
      omega
    · by_cases hueq : u.val = a.val
      · have hu_fin : u = a := Fin.ext hueq
        subst hu_fin
        by_cases hvb : b.val < v.val
        · have heC : (u, v) ∈ C := Finset.mem_filter.mpr
            ⟨heU, Or.inl ⟨hab_cross.1, hab_cross.2.1, by change k.val < v.val; omega⟩⟩
          have hle := hd_max (u, v) heC
          simp only at hle
          omega
        · by_cases hveq : v.val = b.val
          · exact he_ne (Prod.ext rfl (Fin.ext hveq))
          · have hv_lt_b : v < b := by change v.val < b.val; omega
            have hle := hw_max v (by change u.val < v.val; omega) hv_lt_b heU
            omega
      · have hau : a.val < u.val := by omega
        have hvb : v.val ≤ b.val := by
          by_contra hgt
          push Not at hgt
          exact hnc_ab (Or.inl ⟨hau, by change u.val < b.val; omega, hgt⟩)
        rcases hw_edge_or_mem with hw1 | hwU
        · omega
        · exact U.property.2.1 (a, w) hwU (u, v) heU (Or.inl ⟨hau, huv_cross.2.1, huv_cross.2.2⟩)
  let V : Tri n := ⟨insert (zero, w) (U.val.erase (a, b)),
    tri_flip_valid hn U hdU hw_diag hw_not_mem hw_nc⟩
  have hadj : (assoc n).Adj U V := assoc_adj_flip hn U V hdU hw_not_mem rfl
  have hraw : raw V + 1 = raw U := by
    rw [raw_eq_card_sdiff_Fset, raw_eq_card_sdiff_Fset]
    have hzwF : (zero, w) ∈ Fset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_diag, rfl⟩
    have hab_notF : (a, b) ∉ Fset n := by
      intro hm
      have := (Finset.mem_filter.mp hm).2.2
      simp only at this
      omega
    have hsdiff : V.val \ Fset n = (U.val \ Fset n).erase (a, b) := by
      ext e
      simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, heU⟩, heF⟩
        · exact (heF hzwF).elim
        · exact ⟨hne, heU, heF⟩
      · rintro ⟨hne, heU, heF⟩
        exact ⟨Or.inr ⟨hne, heU⟩, heF⟩
    rw [hsdiff]
    exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hdU, hab_notF⟩)
  exact ⟨(a, b), w, V, hdU, hd_cross, hw_diag, hw_not_mem, rfl, hadj, hraw⟩

private lemma fan_reachable_and_dist {n : ℕ} (hn : 3 ≤ n) (T : Tri n) (hT : T.val = Fset n) :
    ∀ U : Tri n, (assoc n).Reachable T U ∧ (assoc n).dist T U = raw U := by
  have hup : ∀ r : ℕ, ∀ U : Tri n, raw U = r →
      (assoc n).Reachable T U ∧ (assoc n).dist T U ≤ r := by
    intro r
    induction r with
    | zero =>
      intro U hU
      have hUT : U = T := Subtype.ext (((raw_zero_iff hn U).mp hU).trans hT.symm)
      subst hUT
      exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    | succ r ih =>
      intro U hU
      have hneF : U.val ≠ Fset n := by
        intro heq
        have := (raw_zero_iff hn U).mpr heq
        omega
      have hex_k : ∃ d ∈ Fset n, d ∉ U.val := by
        by_contra hall
        push Not at hall
        exact hneF (Finset.eq_of_subset_of_card_le hall (by rw [Fset_card hn, tri_card hn U])).symm
      obtain ⟨d0, hd0F, hd0_not⟩ := hex_k
      rcases d0 with ⟨z0, k⟩
      have hz0 : z0.val = 0 := (Finset.mem_filter.mp hd0F).2.2
      have hk_diag : IsDiag n (⟨0, by omega⟩, k) := by
        have h := (Finset.mem_filter.mp hd0F).2.1
        rwa [show z0 = ⟨0, by omega⟩ from Fin.ext hz0] at h
      have hk_not : (⟨0, by omega⟩, k) ∉ U.val := by
        rwa [show z0 = ⟨0, by omega⟩ from Fin.ext hz0] at hd0_not
      obtain ⟨_, _, V, _, _, _, _, _, hadj, hrawV⟩ := exists_flip_to_spoke hn U hk_diag hk_not
      obtain ⟨hreachV, hdistV⟩ := ih V (by omega)
      have hreachU : (assoc n).Reachable T U := hreachV.trans hadj.symm.reachable
      have hdistU : (assoc n).dist T U ≤ r + 1 := by
        have htri := dist_triangle_le hreachV hadj.symm.reachable
        have h1 : (assoc n).dist V U = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      exact ⟨hreachU, hdistU⟩
  intro U
  obtain ⟨hreach, hle⟩ := hup (raw U) U rfl
  exact ⟨hreach, le_antisymm hle (raw_le_dist_fan hn hT hreach)⟩

/-! ### Part 3: Near-fan distance formula -/

private def degV {n : ℕ} (j : Fin n) (U : Tri n) : ℕ :=
  (U.val.filter (fun d => d.1 = j ∨ d.2 = j)).card

private def phiV {n : ℕ} (j : Fin n) (U : Tri n) : ℕ :=
  if (⟨0, by have := j.isLt; omega⟩, j) ∈ U.val then 0 else 2 - degV j U

private def Lval {n : ℕ} [NeZero n] (j : Fin n) (U : Tri n) : ℤ :=
  (raw U : ℤ) + 1 - ((if ((0 : Fin n), j) ∈ U.val then 0 else
    2 - (U.val.filter (fun d => d.1 = j ∨ d.2 = j)).card : ℕ) : ℤ)

private lemma crosses_ear_iff {n : ℕ} {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val)
    {d : Fin n × Fin n} (hd : IsDiag n d) :
    Crosses (l, r) d ↔ d.1 = j ∨ d.2 = j := by
  rcases d with ⟨u, v⟩
  have huv : u.val + 2 ≤ v.val := hd.1
  simp only [Crosses, Fin.lt_def]
  constructor
  · rintro (⟨h1, h2, _⟩ | ⟨_, h2, h3⟩)
    · left; exact Fin.ext (by omega)
    · right; exact Fin.ext (by omega)
  · rintro (rfl | rfl)
    · left; omega
    · right; omega

private lemma degV_zero_iff_ear_mem {n : ℕ} {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val) (hj : IsDiag n (⟨0, by omega⟩, j))
    (U : Tri n) :
    degV j U = 0 ↔ (l, r) ∈ U.val := by
  have hlr_diag : IsDiag n (l, r) := by
    have h0j : 2 ≤ j.val := hj.1
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  constructor
  · intro h0
    by_contra hnot
    obtain ⟨e, heU, hce⟩ := U.property.2.2 (l, r) hlr_diag hnot
    have htouch := (crosses_ear_iff hl hr (U.property.1 e heU)).mp hce
    have hmem : e ∈ U.val.filter (fun d => d.1 = j ∨ d.2 = j) :=
      Finset.mem_filter.mpr ⟨heU, htouch⟩
    have hpos : 0 < degV j U := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  · intro hmem
    rw [degV, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e heU htouch
    have hce := (crosses_ear_iff hl hr (U.property.1 e heU)).mpr htouch
    exact U.property.2.1 (l, r) hmem e heU hce

private lemma Lval_step_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val) (hj : IsDiag n ((0 : Fin n), j))
    {X Y : Tri n} (hadj : (assoc n).Adj X Y) :
    Lval j Y ≤ Lval j X + 1 := by
  have hj2 : 2 ≤ j.val := by
    have := hj.1
    simp only [Fin.val_zero, zero_add] at this
    exact this
  have hzero_eq : ((0 : Fin n), j) = (⟨0, by omega⟩, j) := rfl
  obtain ⟨d_out, d_in, houtX, houtY, hinY, hinX, hY_eq, hcross⟩ := assoc_adj_exists_flip hn hadj
  have hraw_diff : (raw Y : ℤ) - (raw X : ℤ) =
      (if d_in.1.val ≠ 0 then (1 : ℤ) else 0) - (if d_out.1.val ≠ 0 then (1 : ℤ) else 0) := by
    have hX_er : raw X = ((X.val.erase d_out).filter (fun d => d.1.val ≠ 0)).card +
        (if d_out.1.val ≠ 0 then 1 else 0) := by
      unfold raw
      have hsp := Finset.filter_erase (fun d : Fin n × Fin n => d.1.val ≠ 0) d_out X.val
      rw [hsp]
      split_ifs with h0
      · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨houtX, h0⟩)).symm
      · have hnot : d_out ∉ X.val.filter (fun d => d.1.val ≠ 0) :=
          fun hm => h0 (Finset.mem_filter.mp hm).2
        rw [Finset.erase_eq_of_notMem hnot, add_zero]
    have hY_ins : raw Y = ((X.val.erase d_out).filter (fun d => d.1.val ≠ 0)).card +
        (if d_in.1.val ≠ 0 then 1 else 0) := by
      unfold raw
      rw [hY_eq, Finset.filter_insert]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (fun hm => hinX (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))]
      · omega
    split_ifs at hX_er hY_ins ⊢ <;> omega
  have hdeg_diff : (degV j Y : ℤ) - (degV j X : ℤ) =
      (if d_in.1 = j ∨ d_in.2 = j then (1 : ℤ) else 0) -
      (if d_out.1 = j ∨ d_out.2 = j then (1 : ℤ) else 0) := by
    have hX_er : degV j X = ((X.val.erase d_out).filter (fun d => d.1 = j ∨ d.2 = j)).card +
        (if d_out.1 = j ∨ d_out.2 = j then 1 else 0) := by
      unfold degV
      have hsp := Finset.filter_erase (fun d : Fin n × Fin n => d.1 = j ∨ d.2 = j) d_out X.val
      rw [hsp]
      split_ifs with h0
      · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨houtX, h0⟩)).symm
      · have hnot : d_out ∉ X.val.filter (fun d => d.1 = j ∨ d.2 = j) :=
          fun hm => h0 (Finset.mem_filter.mp hm).2
        rw [Finset.erase_eq_of_notMem hnot, add_zero]
    have hY_ins : degV j Y = ((X.val.erase d_out).filter (fun d => d.1 = j ∨ d.2 = j)).card +
        (if d_in.1 = j ∨ d_in.2 = j then 1 else 0) := by
      unfold degV
      rw [hY_eq, Finset.filter_insert]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (fun hm => hinX (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))]
      · omega
    split_ifs at hX_er hY_ins ⊢ <;> omega
  -- Split by whether (0, j) ∈ X and degV j X
  unfold Lval
  change (raw Y : ℤ) + 1 - ((if ((0 : Fin n), j) ∈ Y.val then 0 else 2 - degV j Y : ℕ) : ℤ) ≤
    (raw X : ℤ) + 1 - ((if ((0 : Fin n), j) ∈ X.val then 0 else 2 - degV j X : ℕ) : ℤ) + 1
  by_cases h0X : ((0 : Fin n), j) ∈ X.val
  · rw [if_pos h0X]
    split_ifs at hraw_diff ⊢ <;> omega
  · rw [if_neg h0X]
    by_cases hdeg0 : degV j X = 0
    · have hlrX : (l, r) ∈ X.val := (degV_zero_iff_ear_mem hl hr hj X).mp hdeg0
      have hout_not_j : ¬ (d_out.1 = j ∨ d_out.2 = j) := by
        intro ht
        have : 0 < degV j X := Finset.card_pos.mpr ⟨d_out, Finset.mem_filter.mpr ⟨houtX, ht⟩⟩
        omega
      by_cases h0Y : ((0 : Fin n), j) ∈ Y.val
      · rw [if_pos h0Y]
        have hdin_eq : d_in = ((0 : Fin n), j) := by
          rw [hY_eq, Finset.mem_insert] at h0Y
          rcases h0Y with h | h
          · exact h.symm
          · exact (h0X (Finset.mem_of_mem_erase h)).elim
        have hdout_eq : d_out = (l, r) := by
          by_contra hne
          have hlrY : (l, r) ∈ Y.val := by
            rw [hY_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hlrX⟩)
          have hc := (crosses_ear_iff hl hr hj).mpr (Or.inr rfl)
          exact Y.property.2.1 (l, r) hlrY ((0 : Fin n), j) h0Y hc
        have hdout_ne0 : d_out.1.val ≠ 0 := by rw [hdout_eq]; simp only; omega
        have hdin_eq0 : d_in.1.val = 0 := by rw [hdin_eq]; simp
        simp only [hdout_ne0, hdin_eq0, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hraw_diff
        omega
      · rw [if_neg h0Y]
        by_cases hdin_j : d_in.1 = j ∨ d_in.2 = j
        · have hdout_eq : d_out = (l, r) := by
            by_contra hne
            have hlrY : (l, r) ∈ Y.val := by
              rw [hY_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hlrX⟩)
            have hc := (crosses_ear_iff hl hr (Y.property.1 d_in hinY)).mpr hdin_j
            exact Y.property.2.1 (l, r) hlrY d_in hinY hc
          have hdout_ne0 : d_out.1.val ≠ 0 := by rw [hdout_eq]; simp only; omega
          simp only [hdout_ne0, ne_eq, not_false_eq_true, ↓reduceIte] at hraw_diff
          simp only [hout_not_j, hdin_j, ↓reduceIte] at hdeg_diff
          split_ifs at hraw_diff <;> omega
        · simp only [hout_not_j, hdin_j, ↓reduceIte] at hdeg_diff
          split_ifs at hraw_diff <;> omega
    · by_cases hdeg1 : degV j X = 1
      · by_cases h0Y : ((0 : Fin n), j) ∈ Y.val
        · rw [if_pos h0Y]
          have hdin_eq : d_in = ((0 : Fin n), j) := by
            rw [hY_eq, Finset.mem_insert] at h0Y
            rcases h0Y with h | h
            · exact h.symm
            · exact (h0X (Finset.mem_of_mem_erase h)).elim
          have hdin_eq0 : d_in.1.val = 0 := by rw [hdin_eq]; simp
          simp only [hdin_eq0, ne_eq, not_true_eq_false, ↓reduceIte] at hraw_diff
          split_ifs at hraw_diff <;> omega
        · rw [if_neg h0Y]
          -- Only dangerous case: raw Y = raw X + 1 (so d_out.1 = 0, d_in.1 ≠ 0) AND degV j Y = 2 (so d_in touches j)
          by_cases hbad : d_out.1.val = 0 ∧ d_in.1.val ≠ 0 ∧ (d_in.1 = j ∨ d_in.2 = j)
          · exfalso
            obtain ⟨hdout0, hdin_ne0, hdin_j⟩ := hbad
            obtain ⟨e, heX, hce⟩ := X.property.2.2 ((0 : Fin n), j) hj h0X
            rcases e with ⟨a, b⟩
            have hab : 0 < a.val ∧ a.val < j.val ∧ j.val < b.val := by
              unfold Crosses at hce
              rcases hce with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩
              · exact ⟨by simpa using h1, h2, h3⟩
              · exact absurd h1 (by change ¬ (a.val < 0); omega)
            have he_ne_out : (a, b) ≠ d_out := by
              intro heq
              have := congrArg (fun z : Fin n × Fin n => z.1.val) heq
              simp only at this
              omega
            have heY : (a, b) ∈ Y.val := by
              rw [hY_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he_ne_out, heX⟩)
            rcases d_out with ⟨z0, w⟩
            simp only at hdout0
            rcases d_in with ⟨u, v⟩
            simp only at hdin_ne0 hdin_j
            have hcw : Crosses (z0, w) (u, v) := hcross
            have hnc_ew : ¬ Crosses (z0, w) (a, b) := X.property.2.1 (z0, w) houtX (a, b) heX
            have huv_cross : u.val < w.val ∧ w.val < v.val := by
              unfold Crosses at hcw
              rcases hcw with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩
              · exact ⟨h2, h3⟩
              · exact absurd h1 (by change ¬ (u.val < z0.val); omega)
            rcases hdin_j with rfl | rfl
            · -- d_in = (u, v) with u = j, so j < w < v
              have hbw : b.val ≤ w.val := by
                by_contra hgt
                push Not at hgt
                exact hnc_ew (Or.inl ⟨by change z0.val < a.val; omega, by change a.val < w.val; omega, hgt⟩)
              exact Y.property.2.1 (a, b) heY (u, v) hinY
                (Or.inl ⟨hab.2.1, hab.2.2, by change b.val < v.val; omega⟩)
            · -- d_in = (u, v) with v = j, so 0 < u < w < j
              have hwa : w.val ≤ a.val := by
                by_contra hlt
                push Not at hlt
                exact hnc_ew (Or.inl ⟨by change z0.val < a.val; omega, hlt, by change w.val < b.val; omega⟩)
              exact Y.property.2.1 (u, v) hinY (a, b) heY
                (Or.inl ⟨by change u.val < a.val; omega, hab.2.1, hab.2.2⟩)
          · split_ifs at hraw_diff hdeg_diff <;> omega
      · -- degV j X ≥ 2, so 2 - degV j X = 0
        have hge2 : 2 ≤ degV j X := by omega
        have hsub0 : 2 - degV j X = 0 := by omega
        rw [hsub0]
        split_ifs at hraw_diff ⊢ <;> omega

private lemma Lval_le_walk_length {n : ℕ} [NeZero n] (hn : 3 ≤ n) {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val) (hj : IsDiag n ((0 : Fin n), j))
    {X Y : Tri n} (p : (assoc n).Walk X Y) :
    Lval j Y ≤ Lval j X + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have hstep := Lval_step_le hn hl hr hj hadj
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma Lval_near_fan_zero {n : ℕ} [NeZero n] (_hn : 3 ≤ n) {T : Tri n} {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val) (hj : IsDiag n ((0 : Fin n), j))
    (hT : T.val = insert (l, r) ((Fset n).erase ((0 : Fin n), j))) :
    Lval j T = 0 := by
  have hj2 : 2 ≤ j.val := by
    have := hj.1; simp only [Fin.val_zero, zero_add] at this; exact this
  have hlr_ne0 : l.val ≠ 0 := by omega
  have h0j_not : ((0 : Fin n), j) ∉ T.val := by
    rw [hT, Finset.mem_insert, Finset.mem_erase]
    rintro (heq | ⟨hne, _⟩)
    · have := congrArg (fun z : Fin n × Fin n => z.1.val) heq
      simp only [Fin.val_zero] at this
      omega
    · exact hne rfl
  have hlr_mem : (l, r) ∈ T.val := by rw [hT]; exact Finset.mem_insert_self _ _
  have hdeg0 : degV j T = 0 := (degV_zero_iff_ear_mem hl hr hj T).mpr hlr_mem
  have hraw1 : raw T = 1 := by
    rw [raw_eq_card_sdiff_Fset]
    have hsdiff : T.val \ Fset n = {(l, r)} := by
      ext e
      rw [hT, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨_, heF⟩, he_notF⟩
        · rfl
        · exact (he_notF heF).elim
      · rintro rfl
        refine ⟨Or.inl rfl, ?_⟩
        intro hm
        have := (Finset.mem_filter.mp hm).2.2
        simp only at this
        omega
    rw [hsdiff, Finset.card_singleton]
  unfold Lval
  rw [if_neg h0j_not]
  change (raw T : ℤ) + 1 - ((2 - degV j T : ℕ) : ℤ) = 0
  rw [hraw1, hdeg0]
  norm_num

private lemma near_fan_reachable_and_dist {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (T : Tri n) {l j r : Fin n}
    (hl : l.val + 1 = j.val) (hr : j.val + 1 = r.val) (hj : IsDiag n ((0 : Fin n), j))
    (hT : T.val = insert (l, r) ((Fset n).erase ((0 : Fin n), j))) :
    ∀ U : Tri n, (assoc n).Reachable T U ∧ ((assoc n).dist T U : ℤ) = Lval j U := by
  have hj2 : 2 ≤ j.val := by
    have := hj.1; simp only [Fin.val_zero, zero_add] at this; exact this
  have hlr_diag : IsDiag n (l, r) := by refine ⟨?_, ?_⟩ <;> simp only <;> omega
  let Tfan : Tri n := ⟨Fset n, Fset_isTriangulation hn⟩
  have h0j_F : ((0 : Fin n), j) ∈ Fset n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, rfl⟩
  have hlr_notF : (l, r) ∉ Fset n := by
    intro hm; have := (Finset.mem_filter.mp hm).2.2; simp only at this; omega
  have hadj_fan : (assoc n).Adj Tfan T := assoc_adj_flip hn Tfan T h0j_F hlr_notF hT
  have hreach_all : ∀ U : Tri n, (assoc n).Reachable T U := fun U =>
    hadj_fan.symm.reachable.trans (fan_reachable_and_dist hn Tfan rfl U).1
  -- Case (b): degV j U = 0 (equivalently (l, r) ∈ U.val) => dist T U ≤ raw U - 1
  have hcase_ear : ∀ m : ℕ, ∀ U : Tri n, raw U = m → (l, r) ∈ U.val →
      ((assoc n).dist T U : ℤ) ≤ (m : ℤ) - 1 := by
    intro m
    induction m with
    | zero =>
      intro U hraw hlrU
      have hUF : U.val = Fset n := (raw_zero_iff hn U).mp hraw
      rw [hUF] at hlrU
      exact (hlr_notF hlrU).elim
    | succ m ih =>
      intro U hraw hlrU
      by_cases hm0 : m = 0
      · subst hm0
        have hraw1 : raw U = 1 := hraw
        have hsdiff : U.val \ Fset n = {(l, r)} := by
          rw [raw_eq_card_sdiff_Fset] at hraw1
          obtain ⟨e, he⟩ := Finset.card_eq_one.mp hraw1
          have hlr_in : (l, r) ∈ U.val \ Fset n := Finset.mem_sdiff.mpr ⟨hlrU, hlr_notF⟩
          rw [he, Finset.mem_singleton] at hlr_in
          rw [he, hlr_in]
        have h0j_notU : ((0 : Fin n), j) ∉ U.val := by
          intro h0jU
          exact U.property.2.1 (l, r) hlrU ((0 : Fin n), j) h0jU
            ((crosses_ear_iff hl hr hj).mpr (Or.inr rfl))
        have hUT_val : U.val = T.val := by
          rw [hT]
          apply Finset.eq_of_subset_of_card_le
          · intro e heU
            by_cases heF : e ∈ Fset n
            · have hne : e ≠ ((0 : Fin n), j) := fun h => h0j_notU (h ▸ heU)
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, heF⟩)
            · have hm : e ∈ U.val \ Fset n := Finset.mem_sdiff.mpr ⟨heU, heF⟩
              rw [hsdiff, Finset.mem_singleton] at hm
              exact Finset.mem_insert.mpr (Or.inl hm)
          · rw [← hT, tri_card hn T, tri_card hn U]
        have hUT : U = T := Subtype.ext hUT_val
        subst hUT
        simp
      · -- m ≥ 1, so raw U ≥ 2; find k ≠ j with (0, k) ∉ U.val
        have hcard_er : ((Fset n).erase ((0 : Fin n), j)).card = n - 4 := by
          rw [Finset.card_erase_of_mem h0j_F, Fset_card hn]
          omega
        have hsum_inter : (m + 1) + (U.val ∩ Fset n).card = n - 3 := by
          have h1 := Finset.card_sdiff_add_card_inter U.val (Fset n)
          rw [← raw_eq_card_sdiff_Fset, hraw, tri_card hn U] at h1
          exact h1
        have hex_k : ∃ d ∈ (Fset n).erase ((0 : Fin n), j), d ∉ U.val := by
          by_contra hall
          push Not at hall
          have hsub : (Fset n).erase ((0 : Fin n), j) ⊆ U.val ∩ Fset n := by
            intro d hd
            exact Finset.mem_inter.mpr ⟨hall d hd, Finset.mem_of_mem_erase hd⟩
          have hle := Finset.card_le_card hsub
          omega
        obtain ⟨d0, hd0_er, hd0_notU⟩ := hex_k
        obtain ⟨hd0_nej, hd0F⟩ := Finset.mem_erase.mp hd0_er
        rcases d0 with ⟨z0, k⟩
        have hz0 : z0.val = 0 := (Finset.mem_filter.mp hd0F).2.2
        have hk_nej : k ≠ j := fun h => hd0_nej (Prod.ext (Fin.ext hz0) h)
        have hk_diag : IsDiag n (⟨0, by omega⟩, k) := by
          have h := (Finset.mem_filter.mp hd0F).2.1
          rwa [show z0 = ⟨0, by omega⟩ from Fin.ext hz0] at h
        have hk_not : (⟨0, by omega⟩, k) ∉ U.val := by
          rwa [show z0 = ⟨0, by omega⟩ from Fin.ext hz0] at hd0_notU
        obtain ⟨d_out, w, V, _, hcross_k, _, _, hV_eq, hadj, hrawV⟩ :=
          exists_flip_to_spoke hn U hk_diag hk_not
        have hdout_ne_lr : d_out ≠ (l, r) := by
          intro heq
          subst heq
          have ht := (crosses_ear_iff hl hr hk_diag).mp (crosses_symm.mp hcross_k)
          rcases ht with h0 | hk
          · have := congrArg Fin.val h0; simp only at this; omega
          · exact hk_nej hk
        have hlrV : (l, r) ∈ V.val := by
          rw [hV_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdout_ne_lr.symm, hlrU⟩)
        have hdistV := ih V (by omega) hlrV
        have htri := dist_triangle_le (hreach_all V) hadj.symm.reachable
        have h1 : (assoc n).dist V U = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
  -- Now prove both lower and upper bounds for arbitrary U : Tri n
  intro U
  refine ⟨hreach_all U, le_antisymm ?_ ?_⟩
  · -- Upper bound: dist T U ≤ Lval j U
    unfold Lval
    change ((assoc n).dist T U : ℤ) ≤
      (raw U : ℤ) + 1 - ((if ((0 : Fin n), j) ∈ U.val then 0 else 2 - degV j U : ℕ) : ℤ)
    by_cases h0U : ((0 : Fin n), j) ∈ U.val
    · rw [if_pos h0U]
      have htri := dist_triangle_le hadj_fan.symm.reachable
        (fan_reachable_and_dist hn Tfan rfl U).1
      have h1 : (assoc n).dist T Tfan = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_fan.symm
      have hfan := (fan_reachable_and_dist hn Tfan rfl U).2
      omega
    · rw [if_neg h0U]
      by_cases hdeg0 : degV j U = 0
      · have hlrU : (l, r) ∈ U.val := (degV_zero_iff_ear_mem hl hr hj U).mp hdeg0
        have hle := hcase_ear (raw U) U rfl hlrU
        rw [hdeg0]
        omega
      · by_cases hdeg1 : degV j U = 1
        · obtain ⟨d_j, hd_j⟩ := Finset.card_eq_one.mp hdeg1
          have hdj_mem : d_j ∈ U.val.filter (fun d => d.1 = j ∨ d.2 = j) := by rw [hd_j]; simp
          obtain ⟨hdjU, hdj_touch⟩ := Finset.mem_filter.mp hdj_mem
          have hdj_ne0 : d_j.1.val ≠ 0 := by
            intro h0
            have hdj_eq : d_j = ((0 : Fin n), j) := by
              rcases hdj_touch with h1 | h2
              · exfalso; have := congrArg Fin.val h1; omega
              · exact Prod.ext (Fin.ext h0) h2
            exact h0U (hdj_eq ▸ hdjU)
          have hlr_notU : (l, r) ∉ U.val := fun h => hdeg0 ((degV_zero_iff_ear_mem hl hr hj U).mpr h)
          have hlr_nc : ∀ e ∈ U.val.erase d_j, ¬ Crosses (l, r) e := by
            intro e he hc
            obtain ⟨he_ne, heU⟩ := Finset.mem_erase.mp he
            have ht := (crosses_ear_iff hl hr (U.property.1 e heU)).mp hc
            have hm : e ∈ U.val.filter (fun d => d.1 = j ∨ d.2 = j) :=
              Finset.mem_filter.mpr ⟨heU, ht⟩
            rw [hd_j, Finset.mem_singleton] at hm
            exact he_ne hm
          let V : Tri n := ⟨insert (l, r) (U.val.erase d_j),
            tri_flip_valid hn U hdjU hlr_diag hlr_notU hlr_nc⟩
          have hadj : (assoc n).Adj U V := assoc_adj_flip hn U V hdjU hlr_notU rfl
          have hlrV : (l, r) ∈ V.val := Finset.mem_insert_self _ _
          have hrawV : raw V = raw U := by
            rw [raw_eq_card_sdiff_Fset, raw_eq_card_sdiff_Fset]
            have hdj_notF : d_j ∉ Fset n := fun hm => hdj_ne0 (Finset.mem_filter.mp hm).2.2
            have hsdiff : V.val \ Fset n = insert (l, r) ((U.val \ Fset n).erase d_j) := by
              ext e
              simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨hne, heU⟩, heF⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hne, heU, heF⟩
              · rintro (rfl | ⟨hne, heU, heF⟩)
                · exact ⟨Or.inl rfl, hlr_notF⟩
                · exact ⟨Or.inr ⟨hne, heU⟩, heF⟩
            rw [hsdiff, Finset.card_insert_of_notMem (fun hm => hlr_notU (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hm)).1)]
            exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hdjU, hdj_notF⟩)
          have hdistV := hcase_ear (raw V) V rfl hlrV
          have htri := dist_triangle_le (hreach_all V) hadj.symm.reachable
          have h1 : (assoc n).dist V U = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
          rw [hdeg1]
          omega
        · -- degV j U ≥ 2: triangle inequality via Tfan
          have hge2 : 2 ≤ degV j U := by omega
          have hsub0 : 2 - degV j U = 0 := by omega
          rw [hsub0]
          have htri := dist_triangle_le hadj_fan.symm.reachable
            (fan_reachable_and_dist hn Tfan rfl U).1
          have h1 : (assoc n).dist T Tfan = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_fan.symm
          have hfan := (fan_reachable_and_dist hn Tfan rfl U).2
          omega
  · -- Lower bound: Lval j U ≤ dist T U
    obtain ⟨p, hp⟩ := (hreach_all U).exists_walk_length_eq_dist
    have hle := Lval_le_walk_length hn hl hr hj p
    rw [Lval_near_fan_zero hn hl hr hj hT, hp] at hle
    omega

end OMA_MO511219_H1

theorem OMA.solution : OMA.R_mo_511219_R1.H1 := by
  intro n _ hn
  dsimp only
  have hFset_eq : (Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)) =
      OMA_MO511219_H1.Fset n := rfl
  constructor
  · intro T hT k
    rw [hFset_eq] at hT
    have hdist := OMA_MO511219_H1.fan_reachable_and_dist hn T hT
    unfold OMA.S_mo_511219.s
    congr 1
    ext U
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => (hdist U).2.symm.trans h.2,
      fun h => ⟨(hdist U).1, (hdist U).2.trans h⟩⟩
  · intro T j l r hl hr hj hT k
    rw [hFset_eq] at hT
    have hdist := OMA_MO511219_H1.near_fan_reachable_and_dist hn T hl hr hj hT
    unfold OMA.S_mo_511219.s
    congr 1
    ext U
    simp only [Set.mem_ofPred_eq]
    have hU : ((OMA.S_mo_511219.assoc n).dist T U : ℤ) =
        ((U.val.filter (fun d => d.1.val ≠ 0)).card : ℤ) + 1 -
        ((if ((0 : Fin n), j) ∈ U.val then 0 else
          2 - (U.val.filter (fun d => d.1 = j ∨ d.2 = j)).card : ℕ) : ℤ) :=
      (hdist U).2
    constructor
    · rintro ⟨_, hd⟩
      rw [← hU, hd]
    · intro hL
      refine ⟨(hdist U).1, ?_⟩
      have heq : ((OMA.S_mo_511219.assoc n).dist T U : ℤ) = (k : ℤ) := hU.trans hL
      exact_mod_cast heq
