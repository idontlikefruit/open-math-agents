import OMAStatements.S_mo_351519

/-! Directed vertex cuts in ordered layered graphs, from MathOverflow 351519. -/

open OMA.S_mo_351519

private lemma comparable {xs : List Edge} (ho : xs.Pairwise Precedes)
    {a b : Edge} (ha : a ∈ xs) (hb : b ∈ xs) : Precedes a b ∨ Precedes b a := by
  induction xs with
  | nil => simp at ha
  | cons e es ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ho
    by_cases h₁ : a = e
    · subst a
      rcases List.mem_cons.mp hb with h | h
      · subst b
        exact Or.inl ⟨le_rfl,le_rfl⟩
      · exact Or.inl (head b h)
    · have ha' := (List.mem_cons.mp ha).resolve_left h₁
      by_cases h₂ : b = e
      · subst b
        exact Or.inr (head a ha')
      · exact ih tail ha' ((List.mem_cons.mp hb).resolve_left h₂)

private lemma choice_covers {e : Edge} {es : List Edge} (ho : (e :: es).Pairwise Precedes)
    {f : Edge} (hf : f ∈ e :: es) (hr : f ∉ remainder e es) :
    Sum.inl f.1 = chosen e es ∨ Sum.inr f.2 = chosen e es := by
  by_cases hex : ∃ g ∈ es, g.1 = e.1 ∧ g.2 ≠ e.2
  · have hx : chosen e es = Sum.inl e.1 := by simp [chosen, List.any_eq_true, hex]
    rw [hx]
    left
    congr 1
    by_contra hn
    obtain ⟨g,hg,hx,hy⟩ := hex
    have hft : f ∈ es := (List.mem_cons.mp hf).resolve_left (fun eq => hn (congrArg Prod.fst eq))
    have hfy : f.2 = e.2 := by
      by_contra h
      exact hr (by simp [remainder,hft,hn,h])
    obtain ⟨h1,h2⟩ := (List.pairwise_cons.mp ho).1 _ hg
    obtain ⟨h3,h4⟩ := (List.pairwise_cons.mp ho).1 _ hft
    rcases comparable (List.pairwise_cons.mp ho).2 hg hft with h | h <;>
      rcases h with ⟨h5,h6⟩ <;> omega
  · have hx : chosen e es = Sum.inr e.2 := by simp [chosen, List.any_eq_true, hex]
    rw [hx]
    right
    congr 1
    rcases List.mem_cons.mp hf with rfl | hf
    · rfl
    by_contra hn
    by_cases he : f.1 = e.1
    · exact hex ⟨f,hf,he,hn⟩
    · exact hr (by simp [remainder,hf,he,hn])

/- Removing the first edge from an arbitrary cover frees one endpoint for the
induction. Orderedness ensures the chosen endpoint covers all discarded edges. -/
private lemma greedy (xs : List Edge) (ho : xs.Pairwise Precedes) :
    Covers (solve xs).1 xs ∧ ∀ c, Covers c xs → (solve xs).1.card ≤ c.card := by
  classical
  cases hxs : xs with
  | nil => simp [solve,Covers]
  | cons e es =>
    have ho : (e :: es).Pairwise Precedes := hxs ▸ ho
    let r := remainder e es
    have hr : r.Pairwise Precedes := (List.pairwise_cons.mp ho).2.filter _
    obtain ⟨covers, minimal⟩ := greedy r hr
    rw [solve]
    constructor
    · intro f hf
      by_cases hf' : f ∈ r
      · rcases covers f hf' with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr (Finset.mem_insert_of_mem h)
      · rcases choice_covers ho hf hf' with h | h <;> simp [h]
    · intro c hc
      have erase_bound (v : Cut) (hv : v ∈ c) (he : v = Sum.inl e.1 ∨ v = Sum.inr e.2) :
          (insert (chosen e es) (solve r).1).card ≤ c.card := by
        have small : Covers (c.erase v) r := by
          intro f hf
          obtain ⟨hf,hx,hy⟩ : f ∈ es ∧ f.1 ≠ e.1 ∧ f.2 ≠ e.2 := by
            simpa [r,remainder] using hf
          rcases hc f (List.mem_cons_of_mem _ hf) with h | h
          · left
            rcases he with rfl | rfl <;> simp [h,hx]
          · right
            rcases he with rfl | rfl <;> simp [h,hy]
        have h := minimal (c.erase v) small
        have h' := Finset.card_insert_le (chosen e es) (solve r).1
        have h'' := Finset.card_erase_add_one hv
        omega
      rcases hc e (by simp) with h | h
      · exact erase_bound _ h (Or.inl rfl)
      · exact erase_bound _ h (Or.inr rfl)
termination_by xs.length
decreasing_by rw [hxs]; exact Nat.lt_succ_of_le (List.length_filter_le ..)

private lemma strip_bound {xs : List Edge} {a b : ℕ} (ho : xs.Pairwise Precedes)
    (hw : ∀ e ∈ xs, e.1 < a ∧ e.2 < b) : (solve xs).1.card ≤ min a b := by
  apply le_min
  · let c : Finset Cut := (Finset.range a).image Sum.inl
    have hc : Covers c xs := by
      intro f hf
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hw _ hf).1))
    exact ((greedy xs ho).2 c hc).trans ((Finset.card_image_le).trans_eq (Finset.card_range a))
  · let c : Finset Cut := (Finset.range b).image Sum.inr
    have hc : Covers c xs := by
      intro f hf
      exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hw _ hf).2))
    exact ((greedy xs ho).2 c hc).trans ((Finset.card_image_le).trans_eq (Finset.card_range b))

private lemma plan_opt {p ps} (g : Diagram p ps) :
    successful g (plan g) ∧ ∀ cs, successful g cs → count (plan g) ≤ count cs := by
  induction g with
  | nil p =>
    constructor
    · rfl
    · intro cs h
      change cs = [] at h
      subst cs
      rfl
  | cons es ho hw tail ih =>
    obtain ⟨covers,minimal⟩ := greedy es ho
    refine ⟨⟨covers,ih.1⟩, ?_⟩
    rintro (_ | ⟨c,cs⟩) h
    · exact False.elim h
    · exact Nat.add_le_add (minimal c h.1) (ih.2 cs h.2)

private lemma score_lipschitz (ns : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    score a ns ≤ score b ns ∧ score b ns ≤ score a ns + (b-a) := by
  induction ns generalizing a b with
  | nil => simp [score]
  | cons n ns ih =>
    simp only [score]
    have h₁ : min a n ≤ min b n := min_le_min_right n hab
    obtain ⟨h₂,h₃⟩ := ih (Nat.sub_le_sub_left h₁ n)
    omega

private lemma total_bound {p ps} (g : Diagram p ps) :
    count (plan g) ≤ score p.1 (ps.map fun q => q.1 + q.2) := by
  induction g with
  | nil => simp [count,plan,score]
  | @cons p q ps es ho hw tail ih =>
    let z := (solve es).1.card
    have hz : z ≤ min p.1 q.2 := strip_bound ho hw
    let m := min p.1 (q.1+q.2)
    let ns := ps.map fun (v : Population) => v.1+v.2
    have hm : z ≤ m := by dsimp [m]; omega
    have hq : q.1 ≤ q.1+q.2-z := by omega
    have ha : q.1+q.2-m ≤ q.1+q.2-z := by omega
    have hb := (score_lipschitz ns hq).1
    have hd := (score_lipschitz ns ha).2
    change z + count (plan tail) ≤ m + score (q.1+q.2-m) ns
    change count (plan tail) ≤ score q.1 ns at ih
    dsimp only [m] at *
    omega

private def diagonal (k : ℕ) : List Edge := (List.range k).map fun i => (i,i)

private lemma diagonal_order (k : ℕ) : (diagonal k).Pairwise Precedes := by
  simp only [diagonal,List.pairwise_map]
  exact (List.pairwise_lt_range).imp (fun h => ⟨h.le,h.le⟩)

private lemma diagonal_within {k a b : ℕ} (ha : k ≤ a) (hb : k ≤ b) :
    ∀ e ∈ diagonal k, e.1 < a ∧ e.2 < b := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact ⟨lt_of_lt_of_le (List.mem_range.mp hi) ha,lt_of_lt_of_le (List.mem_range.mp hi) hb⟩

private lemma diagonal_card (k : ℕ) : (solve (diagonal k)).1.card = k := by
  apply le_antisymm
  · simpa using strip_bound (diagonal_order k) (diagonal_within (le_refl k) (le_refl k))
  · let c := (solve (diagonal k)).1
    have h := (greedy _ (diagonal_order k)).1
    have subset : Finset.range k ⊆ c.image (Sum.elim id id) := by
      intro i hi
      have he : (i,i) ∈ diagonal k := List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩
      rcases h _ he with h | h
      · exact Finset.mem_image.mpr ⟨Sum.inl i,h,rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr i,h,rfl⟩
    simpa using (Finset.card_le_card subset).trans Finset.card_image_le

/- Diagonal matchings attain the bound in every strip with exactly the
remaining vertices available for the next strip. -/
private lemma attain (p : Population) (ns : List ℕ) :
    ∃ ps, ps.map (fun q : Population => q.1+q.2) = ns ∧
      ∃ g : Diagram p ps, count (plan g) = score p.1 ns := by
  induction ns generalizing p with
  | nil => exact ⟨[], rfl, .nil p, rfl⟩
  | cons b ns ih =>
    let k := min p.1 b
    let q : Population := (b-k,k)
    obtain ⟨ps,hps,tail,ht⟩ := ih q
    have eq : q.1+q.2 = b := Nat.sub_add_cancel (min_le_right _ _)
    let g := Diagram.cons (diagonal k) (diagonal_order k)
          (diagonal_within (min_le_left p.1 b) (le_refl k)) tail (p := p)
    refine ⟨q::ps, by simp [eq,hps], g, ?_⟩
    change (solve (diagonal k)).1.card + count (plan tail) = k + score q.1 ns
    rw [diagonal_card, ht]

private lemma budget_bound (xs : List Edge) : scanBudget xs ≤ xs.length*(xs.length+1) := by
  cases xs with
  | nil => simp [scanBudget]
  | cons e es =>
    rw [scanBudget]
    have hi := budget_bound (remainder e es)
    have hl : (remainder e es).length ≤ es.length := List.length_filter_le ..
    have hm := Nat.mul_le_mul hl (Nat.add_le_add_right hl 1)
    simp only [List.length_cons]
    nlinarith
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private lemma minimum_plan {p ps} (g : Diagram p ps) : Minimum g (count (plan g)) :=
  ⟨⟨_,(plan_opt g).1,rfl⟩,by rintro _ ⟨cs,h,rfl⟩; exact (plan_opt g).2 _ h⟩

theorem OMA.solution : type_of% @OMA.S_mo_351519.main := by
  refine ⟨?_, fun g => ⟨(plan_opt g).1, minimum_plan g⟩, budget_bound⟩
  intro n ns
  constructor
  · obtain ⟨ps,hs,g,hg⟩ := attain (n,0) ns
    exact ⟨(n,0),ps,Nat.add_zero _,hs,g,hg ▸ minimum_plan g⟩
  · rintro y ⟨p,ps,hp,hs,g,hg⟩
    have h := hg.unique (minimum_plan g)
    have hb := total_bound g
    rw [hs] at hb
    exact h ▸ hb.trans ((score_lipschitz ns (show p.1 ≤ n by omega)).1)
