import OMAReductions.R_oeis_a393029_R1_H2_R1

open Set

open OMA.S_oeis_a393029


lemma finite_lists_bounded (F : Set (ℕ × ℕ)) (hF : F.Finite) :
    ∀ k : ℕ, {L : List (ℕ × ℕ) | L.length ≤ k ∧ ∀ a ∈ L, a ∈ F}.Finite := by
  intro k
  induction k with
  | zero =>
      have hsub : {L : List (ℕ × ℕ) | L.length ≤ 0 ∧ ∀ a ∈ L, a ∈ F} ⊆ {[]} := by
        intro L hL
        simp only [Set.mem_ofPred_eq] at hL
        obtain ⟨h1, h2⟩ := hL
        cases L with
        | nil => simp
        | cons a t => simp at h1
      exact (Set.finite_singleton []).subset hsub
  | succ k ih =>
      have hsub : {L : List (ℕ × ℕ) | L.length ≤ k + 1 ∧ ∀ a ∈ L, a ∈ F} ⊆
          ({[]} : Set (List (ℕ × ℕ))) ∪ ⋃ a ∈ F, (List.cons a) '' {t : List (ℕ × ℕ) | t.length ≤ k ∧ ∀ b ∈ t, b ∈ F} := by
        intro L hL
        simp only [Set.mem_ofPred_eq] at hL
        obtain ⟨h1, h2⟩ := hL
        cases L with
        | nil => simp
        | cons a t =>
            simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image]
            right
            refine ⟨a, h2 a (by simp), t, ⟨by simp at h1; omega, fun b hb => h2 b (by simp [hb])⟩, rfl⟩
      have hfin : (({[]} : Set (List (ℕ × ℕ))) ∪ ⋃ a ∈ F, (List.cons a) '' {t : List (ℕ × ℕ) | t.length ≤ k ∧ ∀ b ∈ t, b ∈ F}).Finite := by
        refine (Set.finite_singleton []).union ?_
        exact hF.biUnion (fun a _ => ih.image _)
      exact hfin.subset hsub

lemma mem_le_sum : ∀ (L : List (ℕ × ℕ)) (a : ℕ × ℕ), a ∈ L →
    a.1 ^ a.2 ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  intro L
  induction L with
  | nil => intro a ha; simp at ha
  | cons b t ih =>
      intro a ha
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp ha with h | h
      · subst h; omega
      · have := ih a h; omega

lemma head_of_base_one {L : List (ℕ × ℕ)}
    (hpw : L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (hpos : ∀ b ∈ L, 0 < b.1) {a : ℕ × ℕ} (ha : a ∈ L) (ha1 : a.1 = 1) :
    L.head? = some a := by
  induction L with
  | nil => simp at ha
  | cons b t ih =>
      simp only [List.head?_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
      · exfalso
        rw [List.pairwise_cons] at hpw
        obtain ⟨hhead, -⟩ := hpw
        have h1 := hhead a h
        obtain ⟨h1a, h1b⟩ := h1
        have h2 := hpos b (by simp)
        omega

lemma length_le_sum (L : List (ℕ × ℕ)) (h : ∀ a ∈ L, 1 ≤ a.1 ^ a.2) :
    L.length ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h a (by simp)
      have h2 := ih (fun b hb => h b (by simp [hb]))
      omega

lemma one_le_sum {n : ℕ} {L : List (ℕ × ℕ)} (hL : Rep n L) : 1 ≤ n := by
  obtain ⟨hne, -, hpos, hsum, -, -⟩ := hL
  have h1 : 1 ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
    cases L with
    | nil => contradiction
    | cons a t =>
        simp only [List.map_cons, List.sum_cons]
        have hp := hpos a (by simp)
        have : 1 ≤ a.1 ^ a.2 := Nat.one_le_pow a.2 a.1 (by omega)
        omega
  omega

lemma base_le {n : ℕ} {L : List (ℕ × ℕ)} (hL : Rep n L) {a : ℕ × ℕ} (ha : a ∈ L) : a.1 ≤ n := by
  obtain ⟨hne, hpw, hpos, hsum, ha1, hb⟩ := hL
  have hs : 0 < a.1 := (hpos a ha).1
  have hx : 1 < a.2 := (hpos a ha).2
  by_cases hbase : a.1 = 1
  · have := one_le_sum ⟨hne, hpw, hpos, hsum, ha1, hb⟩
    omega
  · have h1 : a.1 ^ a.2 ≤ n := by
      have := mem_le_sum L a ha
      omega
    have h2 : a.1 ^ 2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_right hs hx
    have h3 : a.1 ≤ a.1 ^ 2 := Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) a.1
    omega

lemma exp_le {n : ℕ} {L : List (ℕ × ℕ)} (hL : Rep n L) {a : ℕ × ℕ} (ha : a ∈ L) : a.2 ≤ n + 1 := by
  obtain ⟨hne, hpw, hpos, hsum, ha1, hb⟩ := hL
  have hn : 1 ≤ n := one_le_sum ⟨hne, hpw, hpos, hsum, ha1, hb⟩
  have hs : 0 < a.1 := (hpos a ha).1
  have hx : 1 < a.2 := (hpos a ha).2
  by_cases hbase : a.1 = 1
  · have hhead := head_of_base_one hpw (fun b hb' => (hpos b hb').1) ha hbase
    have hL' : L = a :: L.tail := by
      cases L with
      | nil => simp at ha
      | cons c t =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp [hhead]
    have haeq : a = (1, a.2) := by ext <;> simp [hbase]
    cases ht : L.tail with
    | nil =>
        have hLa : L = [(1, a.2)] := by rw [hL', ht, haeq]
        have hx2 := ha1 a.2 hLa
        omega
    | cons b M =>
        have hLb : L = (1, a.2) :: b :: M := by rw [hL', ht, haeq]
        have hx2 := hb a.2 b M hLb
        have hb1 : 2 ≤ b.1 := by
          have hpw2 : ((1, a.2) :: b :: M).Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
            rw [← hLb]; exact hpw
          rw [List.pairwise_cons] at hpw2
          obtain ⟨hhead', -⟩ := hpw2
          have h1 := hhead' b (by simp)
          simp only at h1
          omega
        have hbsum : b.1 ^ b.2 ≤ n := by
          have := mem_le_sum L b (by rw [hLb]; simp)
          omega
        have hb2 : b.2 ≤ n := by
          have h1 : 2 ^ b.2 ≤ b.1 ^ b.2 := Nat.pow_le_pow_left hb1 b.2
          have h2 : b.2 < 2 ^ b.2 := Nat.lt_two_pow_self
          omega
        omega
  · have h2 : a.1 ^ a.2 ≤ n := by
      have := mem_le_sum L a ha
      omega
    have h3 : 2 ^ a.2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_left (by omega : 2 ≤ a.1) a.2
    have h4 : a.2 < 2 ^ a.2 := Nat.lt_two_pow_self
    omega

lemma finite_rep (n : ℕ) : {L : List (ℕ × ℕ) | Rep n L}.Finite := by
  have hF : ({a : ℕ × ℕ | a.1 ≤ n ∧ a.2 ≤ n + 1} : Set (ℕ × ℕ)).Finite :=
    (finite_Iic n).prod (finite_Iic (n + 1))
  refine (finite_lists_bounded _ hF n).subset ?_
  intro L hL
  simp only [Set.mem_ofPred_eq] at hL ⊢
  obtain ⟨hne, hpw, hpos, hsum, ha1, hb⟩ := hL
  refine ⟨?_, ?_⟩
  · have h1 : L.length ≤ (L.map (fun a => a.1 ^ a.2)).sum :=
      length_le_sum L (fun a ha => Nat.one_le_pow a.2 a.1 (by have := hpos a ha; omega))
    omega
  · intro a ha
    exact ⟨base_le ⟨hne, hpw, hpos, hsum, ha1, hb⟩ ha, exp_le ⟨hne, hpw, hpos, hsum, ha1, hb⟩ ha⟩


def RepB (m : ℕ) (t : List (ℕ × ℕ)) : Prop :=
  t ≠ [] ∧ t.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
    (∀ a ∈ t, 2 ≤ a.1 ∧ 1 < a.2) ∧ (t.map (fun a => a.1 ^ a.2)).sum = m

noncomputable def waysB (m : ℕ) : ℕ := Set.ncard {t : List (ℕ × ℕ) | RepB m t}

lemma finite_repB (m : ℕ) : {t : List (ℕ × ℕ) | RepB m t}.Finite := by
  have hF : ({a : ℕ × ℕ | a.1 ≤ m ∧ a.2 ≤ m + 1} : Set (ℕ × ℕ)).Finite :=
    (finite_Iic m).prod (finite_Iic (m + 1))
  refine (finite_lists_bounded _ hF m).subset ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  obtain ⟨hne, hpw, hpos, hsum⟩ := ht
  refine ⟨?_, ?_⟩
  · have h1 : t.length ≤ (t.map (fun a => a.1 ^ a.2)).sum :=
      length_le_sum t (fun a ha => Nat.one_le_pow a.2 a.1 (by have := hpos a ha; omega))
    omega
  · intro a ha
    have hb : 2 ≤ a.1 := (hpos a ha).1
    have hx : 1 < a.2 := (hpos a ha).2
    have h2 : a.1 ^ a.2 ≤ m := by
      have := mem_le_sum t a ha
      omega
    have h3 : a.1 ^ 2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_right (by omega) hx
    have h4 : a.1 ≤ a.1 ^ 2 := Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) a.1
    have h5 : a.2 < 2 ^ a.2 := Nat.lt_two_pow_self
    have h6 : 2 ^ a.2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_left hb a.2
    omega

def StartsOne (L : List (ℕ × ℕ)) : Prop := ∃ x t, L = (1, x) :: t

lemma all_bases_ge_two {L : List (ℕ × ℕ)}
    (hpw : L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    {a : ℕ × ℕ} (hhead : L.head? = some a) (ha : 2 ≤ a.1) :
    ∀ b ∈ L, 2 ≤ b.1 := by
  intro b hb
  cases L with
  | nil => simp at hb
  | cons c t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rcases List.mem_cons.mp hb with h | h
      · rw [h]; exact ha
      · rw [List.pairwise_cons] at hpw
        obtain ⟨hhead', -⟩ := hpw
        have h1 := hhead' b h
        obtain ⟨h1a, -⟩ := h1
        omega

lemma not_starts_one_base {L : List (ℕ × ℕ)}
    (hpw : L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (hpos : ∀ a ∈ L, 0 < a.1)
    (h : ¬ StartsOne L) {a : ℕ × ℕ} (ha : a ∈ L) : a.1 ≠ 1 := by
  intro h1
  have hhead := head_of_base_one hpw hpos ha h1
  obtain ⟨t, ht⟩ : ∃ t, L = a :: t := by
    cases L with
    | nil => simp at ha
    | cons c t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨t, by rw [hhead]⟩
  have haeq : a = (1, a.2) := by ext <;> simp [h1]
  exact h ⟨a.2, t, by rw [ht, haeq]⟩

lemma B_eq_repB {n : ℕ} :
    {L : List (ℕ × ℕ) | Rep n L ∧ ¬ StartsOne L} = {t : List (ℕ × ℕ) | RepB n t} := by
  ext L
  constructor
  · rintro ⟨hRep, hnot⟩
    obtain ⟨hne, hpw, hpos, hsum, ha1, hb⟩ := hRep
    have hne' : L ≠ [] := hne
    obtain ⟨a, ha⟩ : ∃ a, L.head? = some a := by
      cases L with
      | nil => contradiction
      | cons c t => exact ⟨c, rfl⟩
    have hmem : a ∈ L := by
      cases L with
      | nil => simp at ha
      | cons c t =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          subst ha; simp
    have ha1' : a.1 ≠ 1 := not_starts_one_base hpw (fun b hb' => (hpos b hb').1) hnot hmem
    have ha2 : 2 ≤ a.1 := by have := (hpos a hmem).1; omega
    exact ⟨hne, hpw, fun a ha' => ⟨all_bases_ge_two hpw ha ha2 a ha', (hpos a ha').2⟩, hsum⟩
  · rintro ⟨hne, hpw, hpos, hsum⟩
    have hRep : Rep n L := by
      refine ⟨hne, hpw, fun a ha => ⟨by have := hpos a ha; omega, (hpos a ha).2⟩, hsum, ?_, ?_⟩
      · intro x hx
        have : (1, x) ∈ L := by rw [hx]; simp
        have := hpos (1, x) this
        omega
      · intro x b M hx
        have : (1, x) ∈ L := by rw [hx]; simp
        have := hpos (1, x) this
        omega
    refine ⟨hRep, ?_⟩
    rintro ⟨x, t, ht⟩
    have : (1, x) ∈ L := by rw [ht]; simp
    have := hpos (1, x) this
    omega

lemma tail_repB {n : ℕ} {L : List (ℕ × ℕ)} (hRep : Rep n L) (hn : 2 ≤ n) {x : ℕ} {t : List (ℕ × ℕ)}
    (ht : L = (1, x) :: t) : RepB (n - 1) t := by
  obtain ⟨hne, hpw, hpos, hsum, ha1, hb⟩ := hRep
  have htne : t ≠ [] := by
    intro h
    have hL : L = [(1, x)] := by rw [ht, h]
    have hx := ha1 x hL
    have hs : (L.map (fun a => a.1 ^ a.2)).sum = 1 := by rw [hL]; simp [hx]
    omega
  have hpw' : t.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
    rw [ht] at hpw
    exact (List.pairwise_cons.mp hpw).2
  have hpos' : ∀ a ∈ t, 2 ≤ a.1 ∧ 1 < a.2 := by
    intro a ha
    have hmem : a ∈ L := by rw [ht]; exact List.mem_cons_of_mem _ ha
    have hp := hpos a hmem
    rw [ht] at hpw
    have hhead := (List.pairwise_cons.mp hpw).1
    have hgt := hhead a ha
    obtain ⟨h1, -⟩ := hgt
    exact ⟨by omega, hp.2⟩
  have hsum' : (t.map (fun a => a.1 ^ a.2)).sum = n - 1 := by
    rw [ht] at hsum
    simp only [List.map_cons, List.sum_cons, one_pow] at hsum
    omega
  exact ⟨htne, hpw', hpos', hsum'⟩

lemma cons_one_rep {n : ℕ} {b : ℕ × ℕ} {u : List (ℕ × ℕ)} (ht : RepB (n - 1) (b :: u))
    (hn : 2 ≤ n) : Rep n ((1, b.2 + 1) :: b :: u) := by
  obtain ⟨hne, hpw, hpos, hsum⟩ := ht
  have hb1 : 2 ≤ b.1 := hpos b (by simp) |>.1
  have hb2 : 1 < b.2 := hpos b (by simp) |>.2
  rw [List.pairwise_cons] at hpw
  obtain ⟨hhead, htail⟩ := hpw
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_cons]
    refine ⟨?_, by rw [List.pairwise_cons]; exact ⟨hhead, htail⟩⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact ⟨by omega, by omega⟩
    · have := hhead a h
      obtain ⟨h1, h2⟩ := this
      exact ⟨by omega, by omega⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact ⟨by omega, by omega⟩
    · have := hpos a h
      exact ⟨by omega, this.2⟩
  · simp only [List.map_cons, List.sum_cons, one_pow] at hsum ⊢
    omega
  · intro y hy
    simp at hy
  · intro y b' M hy
    simp only [List.cons.injEq, Prod.mk.injEq] at hy
    obtain ⟨⟨-, rfl⟩, rfl, -⟩ := hy
    rfl

def lift : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | b :: u => (1, b.2 + 1) :: b :: u

lemma lift_tail : ∀ (t : List (ℕ × ℕ)), t ≠ [] → (lift t).tail = t := by
  intro t ht
  cases t with
  | nil => contradiction
  | cons b u => rfl

lemma ncard_A (n : ℕ) (hn : 2 ≤ n) :
    ({L : List (ℕ × ℕ) | Rep n L ∧ StartsOne L}).ncard = waysB (n - 1) := by
  rw [waysB]
  refine (Set.ncard_congr (fun t _ => lift t) ?_ ?_ ?_).symm
  · intro t ht
    obtain ⟨b, u, rfl⟩ : ∃ b u, t = b :: u := by
      cases t with
      | nil => exact absurd rfl ht.1
      | cons c v => exact ⟨c, v, rfl⟩
    exact ⟨cons_one_rep ht hn, ⟨b.2 + 1, b :: u, rfl⟩⟩
  · intro t1 t2 h1 h2 heq
    have e1 : (lift t1).tail = t1 := lift_tail t1 h1.1
    have e2 : (lift t2).tail = t2 := lift_tail t2 h2.1
    rw [← e1, ← e2, heq]
  · intro L hL
    obtain ⟨hRep, x, t, ht⟩ := hL
    have htB : RepB (n - 1) t := tail_repB hRep hn ht
    refine ⟨t, htB, ?_⟩
    cases t with
    | nil =>
        exfalso
        obtain ⟨-, -, -, hsum, ha1, -⟩ := hRep
        have hx := ha1 x ht
        have hs : (L.map (fun a => a.1 ^ a.2)).sum = 1 := by rw [ht]; simp [hx]
        omega
    | cons b u =>
        have hx : x = b.2 + 1 := by
          obtain ⟨-, -, -, -, -, hb⟩ := hRep
          exact hb x b u ht
        rw [ht, hx]
        rfl

theorem ways_eq (n : ℕ) (hn : 2 ≤ n) : ways n = waysB n + waysB (n - 1) := by
  have hAfin : ({L : List (ℕ × ℕ) | Rep n L ∧ StartsOne L}).Finite :=
    (finite_rep n).subset (fun L h => h.1)
  have hBfin : ({L : List (ℕ × ℕ) | Rep n L ∧ ¬ StartsOne L}).Finite :=
    (finite_rep n).subset (fun L h => h.1)
  have hunion : ({L : List (ℕ × ℕ) | Rep n L}) =
      {L : List (ℕ × ℕ) | Rep n L ∧ StartsOne L} ∪ {L : List (ℕ × ℕ) | Rep n L ∧ ¬ StartsOne L} := by
    ext L; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  have hdisj : Disjoint ({L : List (ℕ × ℕ) | Rep n L ∧ StartsOne L})
      {L : List (ℕ × ℕ) | Rep n L ∧ ¬ StartsOne L} := by
    rw [Set.disjoint_left]
    intro L h1 h2
    exact h2.2 h1.2
  rw [ways, hunion, Set.ncard_union_eq hdisj hAfin hBfin]
  have h1 : ({L : List (ℕ × ℕ) | Rep n L ∧ StartsOne L}).ncard = waysB (n - 1) := ncard_A n hn
  have h2 : ({L : List (ℕ × ℕ) | Rep n L ∧ ¬ StartsOne L}).ncard = waysB n := by
    rw [waysB, B_eq_repB]
  rw [h1, h2, Nat.add_comm]


def gen (B : ℕ) : ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, n, _, _ => if n = 0 then [[]] else []
  | f + 1, n, lo, hi =>
    (if n = 0 then [[]] else []) ++
      (List.range' (lo + 1) (B - lo)).flatMap fun s =>
        if s * s ≤ n then
          (List.range' 2 (hi - 2)).flatMap fun x =>
            if s ^ x ≤ n then (gen B f (n - s ^ x) s x).map ((s, x) :: ·) else []
        else []

theorem nil_mem_gen (B f lo hi : ℕ) : [] ∈ gen B f 0 lo hi := by
  cases f <;> simp [gen]

theorem complete (B : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (f n lo hi : ℕ),
      L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
      (∀ a ∈ L, lo < a.1 ∧ a.1 ≤ B ∧ 1 < a.2 ∧ a.2 < hi) →
      (L.map (fun a => a.1 ^ a.2)).sum = n →
      L.length ≤ f → L ∈ gen B f n lo hi := by
  intro L
  induction L with
  | nil =>
      intro f n lo hi _ _ hs _
      simp at hs
      subst hs
      exact nil_mem_gen B f lo hi
  | cons a t ih =>
      intro f n lo hi hpw hb hs hf
      obtain ⟨s, x⟩ := a
      rw [List.pairwise_cons] at hpw
      obtain ⟨hhead, htail⟩ := hpw
      have ha := hb (s, x) (by simp)
      simp only at ha
      obtain ⟨hlo, hB, hx1, hxhi⟩ := ha
      simp only [List.map_cons, List.sum_cons] at hs
      cases f with
      | zero => simp at hf
      | succ f =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
        have hpow : s ^ x ≤ n := by omega
        have hss : s * s ≤ n := by
          calc s * s = s ^ 2 := by ring
            _ ≤ s ^ x := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ n := hpow
        have hrec : t ∈ gen B f (n - s ^ x) s x := by
          apply ih
          · exact htail
          · intro b hbt
            have h1 := hhead b hbt
            have h2 := hb b (by simp [hbt])
            simp only at h1
            omega
          · omega
          · exact hf
        simp only [gen, List.mem_append, List.mem_flatMap, List.mem_range'_1]
        right
        refine ⟨s, ⟨by omega, by omega⟩, ?_⟩
        rw [if_pos hss, List.mem_flatMap]
        refine ⟨x, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [if_pos hpow]
        exact List.mem_map.mpr ⟨t, hrec, rfl⟩

theorem len_le_sum : ∀ (L : List (ℕ × ℕ)), (∀ a ∈ L, 2 ≤ a.1 ∧ 2 ≤ a.2) →
    4 * L.length ≤ (L.map (fun a => a.1 ^ a.2)).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons b t ih =>
      intro hb
      have h1 := hb b (by simp)
      have h2 := ih (fun a ha => hb a (by simp [ha]))
      have h4 : 4 ≤ b.1 ^ b.2 :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ b.1 ^ 2 := Nat.pow_le_pow_left h1.1 2
          _ ≤ b.1 ^ b.2 := Nat.pow_le_pow_right (by omega) h1.2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem in_gen (M : List (ℕ × ℕ)) (n lo : ℕ)
    (hpw : M.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (hb : ∀ a ∈ M, lo < a.1 ∧ 1 < a.2) (hlo : 1 ≤ lo)
    (hs : (M.map (fun a => a.1 ^ a.2)).sum = n) (hn : n ≤ 1600) :
    M ∈ gen 40 400 n lo 12 := by
  apply complete 40 M 400 n lo 12 hpw
  · intro a ha
    obtain ⟨h1, h2⟩ := hb a ha
    have hle := mem_le_sum M a ha
    refine ⟨h1, ?_, h2, ?_⟩
    · by_contra hc
      have : 41 ^ 2 ≤ a.1 ^ a.2 := by
        calc 41 ^ 2 ≤ a.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ a.1 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · by_contra hc
      have : 2 ^ 12 ≤ a.1 ^ a.2 := by
        calc 2 ^ 12 ≤ 2 ^ a.2 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ a.1 ^ a.2 := Nat.pow_le_pow_left (by omega) _
      omega
  · exact hs
  · have := len_le_sum M (fun a ha => by have := hb a ha; omega)
    omega

theorem gen1542 : gen 40 400 1542 1 12 = [] := by decide +kernel
theorem gen1541 : gen 40 400 1541 1 12 = [[(2, 7), (3, 5), (9, 3), (21, 2)]] := by decide +kernel
theorem gen1543 : gen 40 400 1543 1 12 = [[(2, 4), (11, 3), (14, 2)]] := by decide +kernel

theorem waysB_1542 : waysB 1542 = 0 := by
  have hempty : ({t : List (ℕ × ℕ) | RepB 1542 t}) = (∅ : Set (List (ℕ × ℕ))) := by
    ext t
    constructor
    · intro ht
      have hin := in_gen t 1542 1 ht.2.1
        (fun a ha => ⟨by have := ht.2.2.1 a ha; omega, (ht.2.2.1 a ha).2⟩) le_rfl ht.2.2.2 (by norm_num)
      rw [gen1542] at hin
      simp at hin
    · intro ht
      simp at ht
  rw [waysB, hempty, Set.ncard_empty]

theorem waysB_1541 : waysB 1541 = 1 := by
  have hset : ({t : List (ℕ × ℕ) | RepB 1541 t}) =
      ({[(2, 7), (3, 5), (9, 3), (21, 2)]} : Set (List (ℕ × ℕ))) := by
    ext t
    constructor
    · intro ht
      have hin := in_gen t 1541 1 ht.2.1
        (fun a ha => ⟨by have := ht.2.2.1 a ha; omega, (ht.2.2.1 a ha).2⟩) le_rfl ht.2.2.2 (by norm_num)
      rw [gen1541] at hin
      simpa using hin
    · intro ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨by simp, by decide, fun a ha => by
        have h : ([(2, 7), (3, 5), (9, 3), (21, 2)] : List (ℕ × ℕ)).all
            (fun a => decide (2 ≤ a.1 ∧ 1 < a.2)) = true := by decide
        exact decide_eq_true_eq.mp (List.all_eq_true.mp h a ha), by norm_num⟩
  rw [waysB, hset, Set.ncard_singleton]

theorem waysB_1543 : waysB 1543 = 1 := by
  have hset : ({t : List (ℕ × ℕ) | RepB 1543 t}) =
      ({[(2, 4), (11, 3), (14, 2)]} : Set (List (ℕ × ℕ))) := by
    ext t
    constructor
    · intro ht
      have hin := in_gen t 1543 1 ht.2.1
        (fun a ha => ⟨by have := ht.2.2.1 a ha; omega, (ht.2.2.1 a ha).2⟩) le_rfl ht.2.2.2 (by norm_num)
      rw [gen1543] at hin
      simpa using hin
    · intro ht
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      exact ⟨by simp, by decide, fun a ha => by
        have h : ([(2, 4), (11, 3), (14, 2)] : List (ℕ × ℕ)).all
            (fun a => decide (2 ≤ a.1 ∧ 1 < a.2)) = true := by decide
        exact decide_eq_true_eq.mp (List.all_eq_true.mp h a ha), by norm_num⟩
  rw [waysB, hset, Set.ncard_singleton]

theorem ways_1542 : ways 1542 = 1 := by
  have h := ways_eq 1542 (by norm_num)
  rw [waysB_1542, waysB_1541] at h
  omega

theorem ways_1543 : ways 1543 = 1 := by
  have h := ways_eq 1543 (by norm_num)
  rw [waysB_1543, waysB_1542] at h
  omega

def pairOK : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: t => t.all (fun b => decide (a.1 < b.1 ∧ b.2 < a.2)) && pairOK t

def repOK (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L != []) && pairOK L && L.all (fun a => decide (0 < a.1 ∧ 1 < a.2)) &&
  ((L.map (fun a => a.1 ^ a.2)).sum == n) &&
  (match L with
   | [(1, x)] => decide (x = 2)
   | (1, x) :: b :: _ => decide (x = b.2 + 1)
   | _ => true)

lemma pairOK_sound : ∀ (L : List (ℕ × ℕ)), pairOK L = true →
    L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro h
      simp only [pairOK, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      exact List.pairwise_cons.mpr
        ⟨fun a' ha' => decide_eq_true_eq.mp (List.all_eq_true.mp h1 a' ha'), ih h2⟩

lemma repOK_sound {n : ℕ} {L : List (ℕ × ℕ)} (h : repOK n L = true) : Rep n L := by
  simp only [repOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hne, hpair⟩, hall⟩, hsum⟩, hcl⟩ := h
  refine ⟨?_, pairOK_sound L hpair, ?_, ?_, ?_, ?_⟩
  · simpa using hne
  · intro a ha
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall a ha)
  · simpa using hsum
  · intro x hx
    rw [hx] at hcl
    simpa using hcl
  · intro x b M hx
    rw [hx] at hcl
    simpa using hcl

set_option maxHeartbeats 0 in
noncomputable def table : List (ℕ × List (List (ℕ × ℕ))) := [
  (1447, [[(2,6), (4,4), (7,3), (28,2)], [(2,8), (3,6), (4,4), (5,3), (9,2)], [(2,9), (3,4), (5,3), (27,2)]]),
  (1448, [[(2,4), (7,3), (33,2)], [(2,6), (4,5), (6,3), (12,2)], [(2,8), (3,5), (5,4), (18,2)]]),
  (1449, [[(2,4), (4,3), (37,2)], [(2,5), (5,4), (6,3), (24,2)], [(2,5), (6,4), (11,2)]]),
  (1450, [[(2,6), (3,4), (6,3), (33,2)], [(2,6), (3,4), (9,3), (24,2)], [(2,7), (3,4), (8,3), (27,2)]]),
  (1451, [[(2,6), (3,5), (10,3), (12,2)], [(2,7), (3,3), (36,2)], [(2,10), (3,3), (20,2)]]),
  (1452, [[(2,3), (38,2)], [(2,7), (3,4), (7,3), (30,2)], [(2,7), (10,3), (18,2)]]),
  (1453, [[(2,5), (5,3), (36,2)], [(2,7), (5,4), (6,3), (22,2)], [(2,8), (3,4), (6,3), (30,2)]]),
  (1454, [[(2,7), (3,5), (4,4), (7,3), (22,2)], [(2,8), (4,5), (5,3), (7,2)], [(2,9), (3,5), (4,4), (7,3), (10,2)]]),
  (1455, [[(2,6), (3,5), (4,4), (6,3), (26,2)], [(2,8), (3,5), (4,4), (6,3), (22,2)], [(2,9), (3,5), (6,3), (22,2)]]),
  (1456, [[(2,6), (3,5), (5,3), (32,2)], [(2,7), (3,5), (4,4), (9,3), (10,2)], [(2,7), (3,6), (4,4), (7,3)]]),
  (1457, [[(2,4), (6,3), (35,2)], [(2,4), (10,3), (21,2)], [(2,5), (4,4), (10,3), (13,2)]]),
  (1458, [[(2,5), (4,4), (9,3), (21,2)], [(2,5), (5,4), (8,3), (17,2)], [(2,8), (3,4), (10,3), (11,2)]]),
  (1459, [[(2,7), (3,5), (4,3), (32,2)], [(2,7), (3,5), (8,3), (24,2)], [(2,7), (11,3)]]),
  (1460, [[(2,4), (38,2)], [(2,6), (3,3), (37,2)], [(2,6), (3,5), (4,3), (33,2)]]),
  (1461, [[(2,6), (3,5), (4,4), (9,3), (13,2)], [(2,6), (3,5), (5,4), (23,2)], [(2,7), (3,5), (9,3), (19,2)]]),
  (1462, [[(1,7), (2,6), (3,5), (4,4), (9,3), (13,2)], [(1,7), (2,6), (3,5), (5,4), (23,2)], [(1,8), (2,7), (3,5), (9,3), (19,2)]]),
  (1463, [[(2,5), (3,4), (5,3), (35,2)], [(2,6), (3,5), (4,4), (30,2)], [(2,6), (3,5), (34,2)]]),
  (1464, [[(2,5), (7,3), (33,2)], [(2,6), (4,4), (10,3), (12,2)], [(2,6), (10,3), (20,2)]]),
  (1465, [[(2,5), (4,3), (37,2)], [(2,5), (4,4), (6,3), (31,2)], [(2,7), (3,4), (10,3), (16,2)]]),
  (1466, [[(2,5), (3,4), (8,3), (29,2)], [(2,7), (3,6), (5,3), (22,2)], [(2,8), (3,4), (9,3), (20,2)]]),
  (1467, [[(2,5), (3,4), (9,3), (25,2)], [(2,7), (3,4), (9,3), (23,2)], [(2,8), (3,5), (5,4), (7,3)]]),
  (1468, [[(2,7), (3,5), (4,4), (6,3), (25,2)], [(2,7), (3,5), (4,4), (29,2)], [(2,7), (3,5), (5,4), (6,3), (16,2)]]),
  (1469, [[(2,6), (3,4), (10,3), (18,2)], [(2,6), (4,4), (5,3), (32,2)], [(2,6), (4,5), (5,3), (16,2)]]),
  (1470, [[(2,7), (4,4), (5,3), (31,2)], [(2,8), (5,3), (33,2)], [(4,4), (5,3), (33,2)]]),
  (1471, [[(2,6), (3,5), (5,4), (7,3), (14,2)], [(2,8), (3,6), (5,3), (19,2)], [(3,3), (38,2)]]),
  (1472, [[(2,5), (4,4), (7,3), (29,2)], [(2,5), (6,4), (12,2)], [(2,6), (3,5), (4,4), (5,3), (28,2)]]),
  (1473, [[(2,5), (3,4), (4,3), (36,2)], [(2,5), (6,3), (35,2)], [(2,5), (10,3), (21,2)]]),
  (1474, [[(2,4), (9,3), (27,2)], [(2,5), (3,4), (10,3), (19,2)], [(2,7), (3,6), (4,4), (19,2)]]),
  (1475, [[(2,6), (3,5), (4,4), (8,3), (20,2)], [(2,9), (3,5), (4,4), (7,3), (11,2)], [(2,10), (3,5), (4,3), (12,2)]]),
  (1476, [[(2,5), (4,4), (8,3), (26,2)], [(2,5), (38,2)], [(2,6), (3,4), (11,3)]]),
  (1477, [[(2,6), (3,5), (9,3), (21,2)], [(2,7), (3,5), (4,4), (9,3), (11,2)], [(1,6), (2,5), (4,4), (8,3), (26,2)]]),
  (1478, [[(2,7), (5,3), (35,2)], [(2,8), (4,4), (5,3), (29,2)], [(2,9), (5,3), (29,2)]]),
  (1479, [[(3,6), (5,3), (25,2)], [(1,8), (2,7), (5,3), (35,2)], [(1,9), (2,8), (4,4), (5,3), (29,2)]]),
  (1480, [[(2,5), (3,4), (7,3), (32,2)], [(2,7), (3,5), (5,4), (22,2)], [(2,8), (4,4), (7,3), (25,2)]]),
  (1481, [[(2,6), (5,4), (6,3), (24,2)], [(2,6), (6,4), (11,2)], [(2,7), (3,5), (4,4), (5,3), (27,2)]]),
  (1482, [[(2,5), (3,4), (37,2)], [(2,6), (3,5), (4,4), (7,3), (24,2)], [(2,7), (3,6), (5,4)]]),
  (1483, [[(2,7), (3,5), (5,4), (7,3), (12,2)], [(2,9), (3,5), (4,4), (6,3), (16,2)], [(2,10), (3,5), (6,3)]]),
  (1484, [[(2,5), (4,4), (10,3), (14,2)], [(2,5), (5,4), (7,3), (22,2)], [(2,6), (3,5), (6,3), (31,2)]]),
  (1485, [[(2,5), (3,4), (6,3), (34,2)], [(2,6), (5,3), (36,2)], [(2,8), (3,5), (5,4), (19,2)]]),
  (1486, [[(2,5), (5,4), (9,3), (10,2)], [(2,8), (3,4), (5,3), (32,2)], [(2,8), (4,5), (5,3), (9,2)]]),
  (1487, [[(2,4), (3,3), (38,2)], [(2,7), (3,5), (6,3), (30,2)], [(2,8), (3,6), (4,4), (5,3), (11,2)]]),
  (1488, [[(2,6), (3,5), (4,4), (9,3), (14,2)], [(2,6), (4,5), (20,2)], [(2,7), (4,3), (36,2)]]),
  (1489, [[(2,4), (8,3), (31,2)], [(2,6), (4,4), (10,3), (13,2)], [(2,7), (3,6), (7,3), (17,2)]]),
  (1490, [[(2,5), (9,3), (27,2)], [(2,6), (4,4), (9,3), (21,2)], [(2,6), (5,4), (8,3), (17,2)]]),
  (1491, [[(2,4), (11,3), (12,2)], [(2,6), (3,5), (7,3), (29,2)], [(2,9), (3,4), (9,3), (13,2)]]),
  (1492, [[(2,7), (3,5), (10,3), (11,2)], [(2,8), (3,5), (4,4), (8,3), (15,2)], [(2,9), (3,5), (8,3), (15,2)]]),
  (1493, [[(2,5), (5,4), (8,3), (18,2)], [(2,8), (3,4), (34,2)], [(2,8), (5,4), (8,3), (10,2)]]),
  (1494, [[(2,7), (3,6), (4,4), (5,3), (16,2)], [(5,3), (37,2)], [(1,6), (2,5), (5,4), (8,3), (18,2)]]),
  (1495, [[(2,6), (3,4), (5,3), (35,2)], [(2,6), (3,5), (8,3), (26,2)], [(2,6), (4,5), (7,3), (8,2)]]),
  (1496, [[(2,6), (7,3), (33,2)], [(2,7), (5,4), (7,3), (20,2)], [(2,8), (4,5), (6,3)]]),
  (1497, [[(2,5), (6,4), (13,2)], [(2,6), (4,3), (37,2)], [(2,6), (4,4), (6,3), (31,2)]]),
  (1498, [[(2,5), (5,4), (6,3), (25,2)], [(2,5), (5,4), (29,2)], [(2,6), (3,4), (8,3), (29,2)]]),
  (1499, [[(2,6), (3,4), (9,3), (25,2)], [(2,7), (3,5), (4,4), (7,3), (23,2)], [(2,8), (3,5), (6,3), (28,2)]]),
  (1500, [[(2,4), (10,3), (22,2)], [(2,6), (3,5), (5,4), (7,3), (15,2)], [(2,6), (4,5), (6,3), (14,2)]]),
  (1501, [[(2,5), (4,4), (9,3), (22,2)], [(2,7), (3,5), (5,4), (6,3), (17,2)], [(2,9), (3,5), (5,4), (11,2)]]),
  (1502, [[(2,5), (4,4), (5,3), (33,2)], [(2,6), (4,5), (5,3), (17,2)], [(2,7), (4,5), (5,3), (15,2)]]),
  (1503, [[(2,5), (3,3), (38,2)], [(2,6), (3,5), (10,3), (14,2)], [(1,6), (2,5), (4,4), (5,3), (33,2)]]),
  (1504, [[(2,6), (4,4), (7,3), (29,2)], [(2,6), (6,4), (12,2)], [(1,6), (2,5), (3,3), (38,2)]]),
  (1505, [[(2,5), (8,3), (31,2)], [(2,6), (3,4), (4,3), (36,2)], [(2,6), (6,3), (35,2)]]),
  (1506, [[(2,6), (3,4), (10,3), (19,2)], [(2,8), (3,4), (10,3), (13,2)], [(2,8), (3,6), (4,4), (6,3), (7,2)]]),
  (1507, [[(2,5), (5,4), (9,3), (11,2)], [(2,5), (11,3), (12,2)], [(2,8), (3,4), (9,3), (21,2)]]),
  (1508, [[(2,6), (3,5), (4,4), (6,3), (27,2)], [(2,6), (3,5), (5,4), (24,2)], [(2,6), (4,4), (8,3), (26,2)]]),
  (1509, [[(2,6), (3,5), (5,4), (6,3), (19,2)], [(2,8), (3,5), (5,4), (6,3), (13,2)], [(1,7), (2,6), (3,5), (4,4), (6,3), (27,2)]]),
  (1510, [[(2,4), (5,3), (37,2)], [(2,8), (3,6), (4,4), (5,3), (12,2)], [(2,8), (3,6), (5,3), (20,2)]]),
  (1511, [[(2,7), (3,6), (5,3), (23,2)], [(2,7), (4,4), (7,3), (28,2)], [(2,9), (4,4), (7,3), (20,2)]]),
  (1512, [[(2,6), (3,4), (7,3), (32,2)], [(2,6), (4,5), (7,3), (9,2)], [(2,7), (4,5), (6,3), (12,2)]]),
  (1513, [[(2,5), (3,4), (10,3), (20,2)], [(2,5), (4,4), (10,3), (15,2)], [(2,5), (4,4), (35,2)]]),
  (1514, [[(2,6), (3,4), (37,2)], [(2,7), (3,4), (6,3), (33,2)], [(2,7), (3,4), (9,3), (24,2)]]),
  (1515, [[(2,4), (7,3), (34,2)], [(2,7), (3,5), (10,3), (12,2)], [(1,7), (2,6), (3,4), (37,2)]]),
  (1516, [[(2,4), (11,3), (13,2)], [(2,5), (10,3), (22,2)], [(2,6), (3,5), (4,4), (8,3), (21,2)]]),
  (1517, [[(2,6), (3,4), (6,3), (34,2)], [(2,6), (3,5), (4,4), (9,3), (15,2)], [(2,8), (3,5), (9,3), (17,2)]]),
  (1518, [[(2,5), (3,4), (9,3), (26,2)], [(2,6), (5,4), (9,3), (10,2)], [(2,7), (3,6), (5,4), (6,2)]]),
  (1519, [[(2,7), (3,5), (4,4), (6,3), (26,2)], [(2,10), (3,4), (5,3), (17,2)], [(1,6), (2,5), (3,4), (9,3), (26,2)]]),
  (1520, [[(2,6), (3,5), (9,3), (22,2)], [(2,7), (3,5), (5,3), (32,2)], [(2,7), (3,6), (4,4), (7,3), (8,2)]]),
  (1521, [[(2,6), (3,5), (5,3), (33,2)], [(2,7), (4,4), (8,3), (25,2)], [(2,7), (5,4), (8,3), (16,2)]]),
  (1522, [[(2,6), (9,3), (27,2)], [(2,9), (3,6), (4,4), (5,2)], [(2,9), (5,4), (6,3), (13,2)]]),
  (1523, [[(2,8), (3,5), (4,4), (8,3), (16,2)], [(2,8), (3,5), (32,2)], [(2,9), (3,5), (4,4), (7,3), (13,2)]]),
  (1524, [[(2,4), (4,3), (38,2)], [(2,5), (6,4), (14,2)], [(2,6), (3,5), (4,4), (31,2)]]),
  (1525, [[(2,5), (3,4), (8,3), (30,2)], [(2,6), (3,5), (5,4), (8,3), (9,2)], [(2,6), (5,4), (8,3), (18,2)]]),
  (1526, [[(2,5), (5,3), (37,2)], [(2,8), (4,5), (5,3), (11,2)], [(2,10), (4,4), (5,3), (11,2)]]),
  (1527, [[(2,6), (3,5), (4,3), (34,2)], [(2,7), (3,5), (4,4), (30,2)], [(2,7), (3,5), (34,2)]]),
  (1528, [[(2,4), (6,3), (36,2)], [(2,5), (4,4), (6,3), (32,2)], [(2,7), (4,4), (10,3), (12,2)]]),
  (1529, [[(2,3), (39,2)], [(2,4), (9,3), (28,2)], [(2,5), (4,4), (8,3), (27,2)]]),
  (1530, [[(2,5), (5,4), (8,3), (19,2)], [(2,5), (5,4), (9,3), (12,2)], [(2,6), (5,4), (6,3), (25,2)]]),
  (1531, [[(2,5), (4,4), (7,3), (30,2)], [(2,5), (7,3), (34,2)], [(2,6), (3,5), (4,4), (7,3), (25,2)]]),
  (1532, [[(2,5), (11,3), (13,2)], [(2,6), (3,5), (10,3), (15,2)], [(2,6), (3,5), (35,2)]]),
  (1533, [[(2,6), (4,4), (9,3), (22,2)], [(2,7), (3,4), (10,3), (18,2)], [(2,7), (3,6), (26,2)]]),
  (1534, [[(2,5), (3,4), (5,3), (36,2)], [(2,6), (4,4), (5,3), (33,2)], [(1,7), (2,6), (4,4), (9,3), (22,2)]]),
  (1535, [[(2,6), (3,3), (38,2)], [(2,7), (3,5), (5,4), (7,3), (14,2)], [(2,8), (3,6), (4,4), (5,3), (13,2)]]),
  (1536, [[(2,7), (3,5), (4,4), (5,3), (28,2)], [(2,7), (3,5), (5,4), (6,3), (18,2)], [(2,8), (3,5), (5,4), (6,3), (14,2)]]),
  (1537, [[(2,4), (39,2)], [(2,6), (4,5), (5,3), (18,2)], [(2,6), (8,3), (31,2)]]),
  (1538, [[(2,7), (3,6), (8,3), (13,2)], [(2,8), (3,6), (4,4), (6,3), (9,2)], [(2,8), (5,4), (6,3), (21,2)]]),
  (1539, [[(2,6), (5,4), (9,3), (11,2)], [(2,6), (11,3), (12,2)], [(2,7), (3,5), (4,4), (8,3), (20,2)]]),
  (1540, [[(2,5), (4,3), (38,2)], [(2,7), (3,4), (11,3)], [(2,7), (3,5), (10,3), (13,2)]]),
  (1541, [[(2,7), (3,5), (9,3), (21,2)], [(1,6), (2,5), (4,3), (38,2)], [(1,8), (2,7), (3,4), (11,3)]]),
  (1544, [[(2,5), (4,4), (10,3), (16,2)], [(2,5), (6,3), (36,2)], [(2,6), (3,5), (5,4), (8,3), (10,2)]]),
  (1545, [[(2,4), (10,3), (23,2)], [(2,5), (3,4), (7,3), (33,2)], [(2,5), (9,3), (28,2)]]),
  (1546, [[(2,5), (3,4), (4,3), (37,2)], [(2,5), (4,4), (9,3), (23,2)], [(2,7), (3,5), (4,4), (7,3), (24,2)]]),
  (1547, [[(2,6), (3,5), (6,3), (32,2)], [(2,8), (3,5), (4,4), (6,3), (24,2)], [(2,9), (3,4), (9,3), (15,2)]]),
  (1548, [[(2,6), (3,5), (4,4), (9,3), (16,2)], [(2,6), (3,5), (5,4), (6,3), (20,2)], [(2,6), (3,5), (8,3), (27,2)]]),
  (1549, [[(2,5), (5,4), (6,3), (26,2)], [(2,7), (5,3), (36,2)], [(2,8), (4,5), (5,3), (12,2)]]),
  (1550, [[(2,6), (3,4), (9,3), (26,2)], [(2,6), (3,5), (7,3), (30,2)], [(2,8), (3,4), (9,3), (22,2)]]),
  (1551, [[(2,8), (3,4), (5,3), (33,2)], [(2,8), (3,6), (5,3), (21,2)], [(2,9), (3,5), (4,4), (6,3), (18,2)]]),
  (1552, [[(2,4), (8,3), (32,2)], [(2,6), (4,5), (7,3), (11,2)], [(2,7), (3,5), (4,4), (9,3), (14,2)]]),
  (1553, [[(2,5), (6,4), (15,2)], [(2,5), (39,2)], [(2,7), (4,4), (10,3), (13,2)]]),
  (1554, [[(2,5), (3,4), (6,3), (35,2)], [(2,5), (3,4), (10,3), (21,2)], [(2,7), (3,6), (4,4), (6,3), (15,2)]]),
  (1555, [[(2,5), (5,4), (9,3), (13,2)], [(2,7), (3,5), (7,3), (29,2)], [(1,6), (2,5), (3,4), (6,3), (35,2)]]),
  (1556, [[(2,6), (6,4), (14,2)], [(2,7), (3,6), (4,4), (7,3), (10,2)], [(2,8), (3,5), (4,4), (5,3), (26,2)]]),
  (1557, [[(2,5), (3,4), (38,2)], [(2,5), (5,4), (30,2)], [(2,6), (3,4), (8,3), (30,2)]]),
  (1558, [[(2,6), (5,3), (37,2)], [(2,7), (3,6), (5,3), (24,2)], [(3,6), (9,3), (10,2)]]),
  (1559, [[(2,5), (11,3), (14,2)], [(2,6), (3,5), (4,4), (8,3), (22,2)], [(2,7), (3,4), (5,3), (35,2)]]),
  (1560, [[(2,6), (4,4), (6,3), (32,2)], [(2,6), (4,5), (6,3), (16,2)], [(2,7), (7,3), (33,2)]]),
  (1561, [[(2,5), (10,3), (23,2)], [(2,6), (4,4), (8,3), (27,2)], [(2,6), (5,4), (7,3), (23,2)]]),
  (1562, [[(2,6), (5,4), (8,3), (19,2)], [(2,6), (5,4), (9,3), (12,2)], [(2,7), (3,4), (8,3), (29,2)]]),
  (1563, [[(2,6), (3,5), (4,4), (6,3), (28,2)], [(2,6), (3,5), (4,4), (10,3)], [(2,6), (3,5), (10,3), (16,2)]]),
  (1564, [[(2,4), (3,3), (39,2)], [(2,6), (3,5), (5,4), (7,3), (17,2)], [(2,6), (11,3), (13,2)]]),
  (1565, [[(2,6), (3,5), (5,4), (8,3), (11,2)], [(2,6), (3,5), (9,3), (23,2)], [(2,7), (3,6), (8,3), (14,2)]]),
  (1566, [[(2,6), (3,4), (5,3), (36,2)], [(2,7), (4,5), (5,3), (17,2)], [(1,7), (2,6), (3,5), (5,4), (8,3), (11,2)]]),
  (1567, [[(2,7), (3,5), (10,3), (14,2)], [(2,8), (3,5), (5,4), (7,3), (10,2)], [(3,5), (10,3), (18,2)]]),
  (1568, [[(2,5), (8,3), (32,2)], [(2,7), (4,4), (7,3), (29,2)], [(2,7), (6,4), (12,2)]]),
  (1569, [[(2,5), (4,4), (5,3), (34,2)], [(2,5), (5,4), (8,3), (20,2)], [(2,7), (3,4), (4,3), (36,2)]]),
  (1570, [[(2,7), (3,4), (10,3), (19,2)], [(3,6), (5,4), (6,3)], [(3,6), (6,3), (25,2)]]),
  (1571, [[(2,5), (3,4), (9,3), (27,2)], [(2,8), (3,5), (7,3), (27,2)], [(3,5), (4,4), (7,3), (27,2)]]),
  (1572, [[(2,4), (11,3), (15,2)], [(2,6), (4,3), (38,2)], [(2,6), (4,5), (22,2)]]),
  (1573, [[(2,7), (3,5), (5,4), (6,3), (19,2)], [(1,5), (2,4), (11,3), (15,2)], [(1,7), (2,6), (4,3), (38,2)]]),
  (1574, [[(2,6), (4,5), (5,3), (19,2)], [(2,8), (4,5), (5,3), (13,2)], [(2,10), (4,4), (5,3), (13,2)]]),
  (1575, [[(2,6), (4,5), (7,3), (12,2)], [(3,4), (5,3), (37,2)], [(1,7), (2,6), (4,5), (5,3), (19,2)]]),
  (1576, [[(2,5), (5,4), (7,3), (24,2)], [(2,6), (4,4), (10,3), (16,2)], [(2,6), (6,3), (36,2)]]),
  (1577, [[(2,5), (4,4), (10,3), (17,2)], [(2,6), (3,4), (7,3), (33,2)], [(2,6), (9,3), (28,2)]]),
  (1578, [[(2,6), (3,4), (4,3), (37,2)], [(2,6), (4,4), (9,3), (23,2)], [(2,7), (3,4), (37,2)]]),
  (1579, [[(2,8), (3,3), (36,2)], [(2,9), (3,5), (4,4), (7,3), (15,2)], [(3,6), (5,4), (15,2)]]),
  (1580, [[(2,5), (3,3), (39,2)], [(2,7), (3,5), (4,4), (8,3), (21,2)], [(2,7), (4,4), (10,3), (14,2)]]),
  (1581, [[(2,6), (3,5), (4,4), (9,3), (17,2)], [(2,6), (5,4), (6,3), (26,2)], [(2,7), (3,4), (6,3), (34,2)]]),
  (1582, [[(2,5), (5,4), (9,3), (14,2)], [(2,6), (3,5), (4,4), (7,3), (26,2)], [(2,7), (3,6), (5,4), (10,2)]]),
  (1583, [[(2,10), (3,5), (6,3), (10,2)], [(3,6), (5,3), (27,2)], [(1,6), (2,5), (5,4), (9,3), (14,2)]]),
  (1584, [[(2,4), (7,3), (35,2)], [(2,5), (4,4), (8,3), (28,2)], [(2,5), (4,4), (36,2)]]),
  (1585, [[(2,4), (5,3), (38,2)], [(2,6), (6,4), (15,2)], [(2,6), (39,2)]]),
  (1586, [[(2,4), (9,3), (29,2)], [(2,5), (3,4), (8,3), (31,2)], [(2,6), (3,4), (6,3), (35,2)]]),
  (1587, [[(2,6), (3,5), (4,4), (32,2)], [(2,6), (5,4), (9,3), (13,2)], [(2,8), (3,5), (4,3), (32,2)]]),
  (1588, [[(2,5), (3,4), (11,3), (12,2)], [(2,5), (11,3), (15,2)], [(2,6), (3,5), (4,4), (5,3), (30,2)]]),
  (1589, [[(2,6), (3,4), (38,2)], [(2,6), (3,5), (5,4), (6,3), (21,2)], [(2,6), (5,4), (30,2)]]),
  (1590, [[(2,10), (5,3), (21,2)], [(4,5), (5,3), (21,2)], [(1,7), (2,6), (3,4), (38,2)]]),
  (1591, [[(2,6), (11,3), (14,2)], [(2,7), (3,5), (4,3), (34,2)], [(2,8), (3,5), (4,4), (8,3), (18,2)]]),
  (1592, [[(2,4), (10,3), (24,2)], [(2,5), (4,4), (7,3), (31,2)], [(2,10), (3,4), (7,3), (12,2)]]),
  (1593, [[(2,5), (4,4), (6,3), (33,2)], [(2,5), (4,4), (9,3), (24,2)], [(2,6), (4,5), (6,3), (17,2)]]),
  (1594, [[(2,7), (3,6), (8,3), (15,2)], [(2,7), (5,4), (6,3), (25,2)], [(2,7), (5,4), (29,2)]]),
  (1595, [[(2,7), (3,5), (4,4), (7,3), (25,2)], [(2,7), (3,5), (5,4), (7,3), (16,2)], [(2,7), (4,5), (7,3), (10,2)]]),
  (1596, [[(2,6), (3,5), (4,3), (35,2)], [(2,6), (3,5), (10,3), (17,2)], [(2,7), (3,5), (10,3), (15,2)]]),
  (1597, [[(2,5), (3,4), (10,3), (22,2)], [(2,7), (3,6), (4,3), (26,2)], [(2,7), (3,6), (4,4), (22,2)]]),
  (1598, [[(2,7), (4,4), (5,3), (33,2)], [(2,8), (4,4), (5,3), (31,2)], [(2,9), (5,3), (31,2)]]),
  (1599, [[(2,6), (3,5), (5,4), (7,3), (18,2)], [(2,7), (3,3), (38,2)], [(2,7), (3,6), (4,4), (5,3), (19,2)]]),
  (1600, [[(2,5), (7,3), (35,2)], [(2,6), (4,5), (7,3), (13,2)], [(2,6), (4,5), (8,3)]]),
  (1601, [[(2,4), (4,3), (39,2)], [(2,4), (6,3), (37,2)], [(2,5), (5,3), (38,2)]]),
  (1602, [[(2,5), (5,4), (6,3), (27,2)], [(2,5), (9,3), (29,2)], [(2,7), (3,6), (6,3), (23,2)]]),
  (1603, [[(2,4), (11,3), (16,2)], [(2,6), (3,4), (9,3), (27,2)], [(2,6), (3,5), (6,4)]]),
  (1604, [[(2,6), (3,5), (4,4), (8,3), (23,2)], [(2,8), (4,5), (18,2)], [(2,9), (3,5), (4,4), (8,3), (9,2)]]),
  (1605, [[(2,8), (3,5), (4,4), (9,3), (11,2)], [(2,9), (3,5), (5,4), (15,2)], [(2,9), (3,5), (9,3), (11,2)]]),
  (1606, [[(2,8), (5,3), (35,2)], [(4,4), (5,3), (35,2)], [(1,9), (2,8), (3,5), (4,4), (9,3), (11,2)]]),
  (1607, [[(2,5), (3,4), (5,3), (37,2)], [(2,7), (3,6), (5,3), (25,2)], [(1,9), (2,8), (5,3), (35,2)]]),
  (1608, [[(2,3), (40,2)], [(2,5), (10,3), (24,2)], [(2,6), (3,5), (5,4), (26,2)]]),
  (1609, [[(2,6), (4,4), (10,3), (17,2)], [(2,7), (3,4), (10,3), (20,2)], [(2,7), (4,4), (10,3), (15,2)]]),
  (1610, [[(2,5), (5,4), (8,3), (21,2)], [(2,8), (3,6), (5,4)], [(2,8), (3,6), (25,2)]]),
  (1611, [[(2,5), (5,4), (9,3), (15,2)], [(2,6), (3,5), (7,3), (31,2)], [(2,7), (3,5), (6,3), (32,2)]]),
  (1612, [[(2,5), (3,4), (7,3), (34,2)], [(2,5), (4,4), (10,3), (18,2)], [(2,6), (3,3), (39,2)]]),
  (1613, [[(2,5), (3,4), (11,3), (13,2)], [(2,6), (3,5), (5,4), (8,3), (13,2)], [(2,6), (4,5), (5,3), (20,2)]]),
  (1614, [[(2,6), (5,4), (9,3), (14,2)], [(2,7), (3,4), (9,3), (26,2)], [(2,7), (3,5), (7,3), (30,2)]]),
  (1615, [[(2,8), (3,5), (6,3), (30,2)], [(3,5), (4,4), (6,3), (30,2)], [(3,5), (6,3), (34,2)]]),
  (1616, [[(2,4), (40,2)], [(2,6), (3,5), (4,4), (9,3), (18,2)], [(2,6), (4,4), (8,3), (28,2)]]),
  (1617, [[(2,4), (8,3), (33,2)], [(2,5), (4,3), (39,2)], [(2,5), (6,3), (37,2)]]),
  (1618, [[(2,5), (5,4), (31,2)], [(2,6), (3,4), (8,3), (31,2)], [(2,7), (3,6), (4,4), (6,3), (17,2)]]),
  (1619, [[(2,5), (4,4), (11,3)], [(2,5), (11,3), (16,2)], [(3,6), (5,4), (6,3), (7,2)]]),
  (1620, [[(2,6), (3,4), (11,3), (12,2)], [(2,6), (3,5), (4,4), (6,3), (29,2)], [(2,6), (11,3), (15,2)]]),
  (1621, [[(2,5), (3,4), (4,3), (38,2)], [(2,7), (3,4), (8,3), (30,2)], [(2,7), (3,5), (5,4), (25,2)]]),
  (1622, [[(2,7), (5,3), (37,2)], [(2,8), (3,6), (4,4), (5,3), (16,2)], [(2,9), (3,6), (4,4), (5,3)]]),
  (1623, [[(2,7), (3,5), (4,4), (8,3), (22,2)], [(2,8), (4,5), (7,3)], [(2,8), (7,3), (32,2)]]),
  (1624, [[(2,6), (4,4), (7,3), (31,2)], [(2,7), (4,4), (6,3), (32,2)], [(2,7), (4,5), (6,3), (16,2)]]),
  (1625, [[(2,5), (3,4), (6,3), (36,2)], [(2,5), (5,4), (7,3), (25,2)], [(2,6), (4,4), (6,3), (33,2)]]),
  (1626, [[(2,5), (3,4), (9,3), (28,2)], [(2,7), (3,6), (5,4), (12,2)], [(2,7), (5,4), (8,3), (19,2)]]),
  (1627, [[(2,6), (4,5), (7,3), (14,2)], [(2,7), (3,5), (4,4), (6,3), (28,2)], [(2,7), (3,5), (4,4), (10,3)]]),
  (1628, [[(2,6), (4,5), (6,3), (18,2)], [(2,7), (3,5), (5,4), (7,3), (17,2)], [(2,7), (11,3), (13,2)]]),
  (1629, [[(2,6), (3,4), (10,3), (22,2)], [(2,7), (3,5), (5,4), (8,3), (11,2)], [(2,7), (3,5), (9,3), (23,2)]]),
  (1630, [[(2,7), (3,4), (5,3), (36,2)], [(2,8), (4,5), (5,3), (15,2)], [(2,10), (3,4), (5,3), (20,2)]]),
  (1631, [[(2,6), (3,5), (10,3), (18,2)], [(1,8), (2,7), (3,4), (5,3), (36,2)], [(1,9), (2,8), (4,5), (5,3), (15,2)]]),
  (1632, [[(2,5), (40,2)], [(2,6), (3,5), (5,4), (6,3), (22,2)], [(2,6), (7,3), (35,2)]]),
  (1633, [[(2,5), (8,3), (33,2)], [(2,6), (5,3), (38,2)], [(2,8), (3,4), (8,3), (28,2)]]),
  (1634, [[(2,5), (3,4), (39,2)], [(2,6), (5,4), (6,3), (27,2)], [(2,6), (9,3), (29,2)]]),
  (1635, [[(2,6), (3,5), (4,4), (7,3), (27,2)], [(1,6), (2,5), (3,4), (39,2)], [(1,7), (2,6), (5,4), (6,3), (27,2)]]),
  (1636, [[(2,4), (11,3), (17,2)], [(2,6), (3,5), (5,4), (7,3), (19,2)], [(2,7), (4,3), (38,2)]]),
  (1637, [[(3,4), (11,3), (15,2)], [(1,5), (2,4), (11,3), (17,2)], [(1,7), (2,6), (3,5), (5,4), (7,3), (19,2)]]),
  (1638, [[(2,5), (4,4), (5,3), (35,2)], [(2,6), (3,5), (11,3)], [(2,7), (3,6), (4,4), (5,3), (20,2)]]),
  (1639, [[(2,6), (3,4), (5,3), (37,2)], [(2,7), (4,5), (7,3), (12,2)], [(2,8), (3,6), (5,3), (23,2)]]),
  (1640, [[(2,5), (3,4), (11,3), (14,2)], [(2,6), (3,5), (5,4), (8,3), (14,2)], [(2,6), (10,3), (24,2)]]),
  (1641, [[(2,4), (10,3), (25,2)], [(2,5), (4,4), (8,3), (29,2)], [(2,7), (3,4), (7,3), (33,2)]]),
  (1642, [[(2,5), (3,4), (10,3), (23,2)], [(2,5), (4,4), (9,3), (25,2)], [(2,5), (5,4), (9,3), (16,2)]]),
  (1643, [[(2,4), (3,3), (40,2)], [(2,6), (5,4), (9,3), (15,2)], [(2,8), (3,5), (10,3), (12,2)]]),
  (1644, [[(2,6), (3,4), (7,3), (34,2)], [(2,6), (4,4), (10,3), (18,2)], [(2,9), (3,5), (4,4), (8,3), (11,2)]]),
  (1645, [[(2,4), (9,3), (30,2)], [(2,6), (3,4), (11,3), (13,2)], [(2,7), (3,5), (4,4), (9,3), (17,2)]]),
  (1646, [[(2,7), (3,5), (4,4), (7,3), (26,2)], [(2,8), (3,6), (5,4), (6,2)], [(2,9), (3,4), (9,3), (18,2)]]),
  (1647, [[(2,8), (3,5), (4,4), (6,3), (26,2)], [(2,9), (3,5), (6,3), (26,2)], [(1,8), (2,7), (3,5), (4,4), (7,3), (26,2)]]),
  (1648, [[(2,8), (3,5), (5,3), (32,2)], [(2,8), (3,6), (4,4), (7,3), (8,2)], [(2,9), (3,6), (7,3), (8,2)]]),
  (1649, [[(2,5), (3,4), (8,3), (32,2)], [(2,5), (4,4), (10,3), (19,2)], [(2,6), (3,5), (4,4), (5,3), (31,2)]]),
  (1650, [[(2,6), (5,4), (31,2)], [(2,7), (3,4), (6,3), (35,2)], [(2,7), (3,4), (10,3), (21,2)]]),
  (1651, [[(2,6), (3,5), (4,4), (8,3), (24,2)], [(2,6), (4,4), (11,3)], [(2,6), (11,3), (16,2)]]),
  (1652, [[(2,5), (6,4), (18,2)], [(2,5), (11,3), (17,2)], [(2,6), (3,5), (4,4), (33,2)]]),
  (1653, [[(2,5), (5,4), (8,3), (22,2)], [(2,6), (3,4), (4,3), (38,2)], [(2,6), (3,5), (4,4), (9,3), (19,2)]]),
  (1654, [[(2,6), (4,5), (5,3), (21,2)], [(3,6), (9,3), (14,2)], [(1,6), (2,5), (5,4), (8,3), (22,2)]]),
  (1655, [[(2,4), (7,3), (36,2)], [(2,5), (4,4), (7,3), (32,2)], [(2,7), (11,3), (14,2)]]),
  (1656, [[(2,6), (4,5), (7,3), (15,2)], [(2,8), (4,4), (10,3), (12,2)], [(2,8), (10,3), (20,2)]]),
  (1657, [[(2,5), (4,4), (37,2)], [(2,5), (5,4), (6,3), (28,2)], [(2,5), (5,4), (10,3)]]),
  (1658, [[(2,6), (3,4), (9,3), (28,2)], [(2,7), (3,6), (5,3), (26,2)], [(2,7), (3,6), (8,3), (17,2)]]),
  (1659, [[(2,5), (3,3), (40,2)], [(2,8), (3,6), (5,4), (7,2)], [(1,7), (2,6), (3,4), (9,3), (28,2)]]),
  (1660, [[(2,5), (4,4), (6,3), (34,2)], [(2,6), (3,5), (8,3), (29,2)], [(2,7), (3,5), (4,3), (35,2)]]),
  (1661, [[(2,5), (9,3), (30,2)], [(2,6), (3,5), (5,4), (9,3)], [(2,6), (3,5), (5,4), (27,2)]]),
  (1662, [[(2,4), (5,3), (39,2)], [(1,6), (2,5), (9,3), (30,2)], [(1,7), (2,6), (3,5), (5,4), (9,3)]]),
  (1663, [[(2,7), (3,5), (5,4), (7,3), (18,2)], [(2,8), (3,5), (5,4), (7,3), (14,2)], [(1,5), (2,4), (5,3), (39,2)]]),
  (1664, [[(2,6), (4,5), (24,2)], [(2,6), (40,2)], [(2,7), (4,5), (7,3), (13,2)]]),
  (1665, [[(2,6), (4,5), (6,3), (19,2)], [(2,6), (8,3), (33,2)], [(2,7), (4,4), (5,3), (34,2)]]),
  (1666, [[(2,6), (3,4), (39,2)], [(2,8), (3,6), (8,3), (13,2)], [(2,9), (3,6), (4,3), (19,2)]]),
  (1667, [[(2,6), (3,5), (4,3), (36,2)], [(2,6), (3,5), (6,4), (8,2)], [(2,7), (3,4), (9,3), (27,2)]]),
  (1668, [[(2,6), (3,5), (10,3), (19,2)], [(2,7), (3,5), (4,4), (8,3), (23,2)], [(2,8), (3,4), (11,3)]]),
  (1669, [[(2,5), (3,4), (11,3), (15,2)], [(2,6), (3,5), (5,4), (8,3), (15,2)], [(2,8), (3,5), (9,3), (21,2)]]),
  (1670, [[(2,6), (4,4), (5,3), (35,2)], [(3,6), (5,4), (6,3), (10,2)], [(1,6), (2,5), (3,4), (11,3), (15,2)]]),
  (1671, [[(2,4), (11,3), (18,2)], [(2,5), (6,4), (7,3)], [(2,5), (7,3), (36,2)]]),
  (1672, [[(2,6), (3,4), (11,3), (14,2)], [(2,7), (3,5), (5,4), (26,2)], [(2,7), (5,4), (7,3), (24,2)]]),
  (1673, [[(2,6), (4,4), (8,3), (29,2)], [(2,7), (4,4), (10,3), (17,2)], [(2,8), (5,4), (6,3), (24,2)]]),
  (1674, [[(2,6), (3,4), (10,3), (23,2)], [(2,6), (3,5), (7,3), (32,2)], [(2,6), (4,4), (9,3), (25,2)]]),
  (1675, [[(2,5), (5,4), (9,3), (17,2)], [(2,6), (3,5), (5,4), (7,3), (20,2)], [(2,7), (3,5), (7,3), (31,2)]]),
  (1676, [[(2,4), (6,3), (38,2)], [(2,5), (5,4), (7,3), (26,2)], [(2,6), (3,5), (37,2)]]),
  (1677, [[(2,6), (3,5), (5,4), (6,3), (23,2)], [(2,7), (3,5), (5,4), (8,3), (13,2)], [(2,7), (4,5), (5,3), (20,2)]]),
  (1678, [[(2,5), (5,3), (39,2)], [(2,7), (3,6), (5,4), (14,2)], [(2,7), (5,4), (9,3), (14,2)]]),
  (1679, [[(2,6), (3,5), (4,4), (6,3), (30,2)], [(2,6), (3,5), (6,3), (34,2)], [(2,7), (3,6), (4,4), (5,3), (21,2)]]),
  (1680, [[(2,4), (4,3), (40,2)], [(2,7), (3,5), (4,4), (9,3), (18,2)], [(2,7), (4,4), (8,3), (28,2)]]),
  (1681, [[(2,5), (3,4), (7,3), (35,2)], [(2,5), (5,4), (32,2)], [(2,6), (3,4), (8,3), (32,2)]]),
  (1682, [[(2,5), (3,4), (5,3), (38,2)], [(2,7), (3,4), (8,3), (31,2)], [(2,8), (3,6), (4,4), (6,3), (15,2)]]),
  (1683, [[(2,5), (3,4), (9,3), (29,2)], [(2,8), (3,5), (7,3), (29,2)], [(2,9), (3,4), (9,3), (19,2)]]),
  (1684, [[(2,4), (8,3), (34,2)], [(2,6), (3,5), (4,4), (10,3), (11,2)], [(2,6), (3,5), (6,4), (9,2)]]),
  (1685, [[(2,6), (5,4), (8,3), (22,2)], [(2,8), (3,6), (6,3), (22,2)], [(2,10), (5,4), (6,2)]]),
  (1686, [[(2,7), (3,6), (9,3), (10,2)], [(2,8), (3,6), (5,3), (24,2)], [(2,9), (3,6), (4,4), (5,3), (8,2)]]),
  (1687, [[(2,5), (11,3), (18,2)], [(2,6), (4,4), (7,3), (32,2)], [(2,6), (4,5), (7,3), (16,2)]]),
  (1688, [[(2,5), (4,4), (10,3), (20,2)], [(2,7), (4,4), (7,3), (31,2)], [(2,8), (7,3), (33,2)]]),
  (1689, [[(2,3), (41,2)], [(2,5), (3,4), (10,3), (24,2)], [(2,5), (6,4), (19,2)]]),
  (1690, [[(2,6), (3,5), (4,4), (7,3), (28,2)], [(2,7), (3,6), (4,4), (6,3), (19,2)], [(2,8), (3,4), (8,3), (29,2)]]),
  (1691, [[(2,6), (3,3), (40,2)], [(2,7), (4,5), (7,3), (14,2)], [(2,8), (3,4), (9,3), (25,2)]]),
  (1692, [[(2,4), (10,3), (26,2)], [(2,5), (6,3), (38,2)], [(2,6), (3,5), (4,4), (9,3), (20,2)]]),
  (1693, [[(2,5), (4,4), (9,3), (26,2)], [(2,6), (9,3), (30,2)], [(2,7), (3,4), (10,3), (22,2)]]),
  (1694, [[(2,8), (4,5), (5,3), (17,2)], [(2,10), (4,4), (5,3), (17,2)], [(1,6), (2,5), (4,4), (9,3), (26,2)]]),
  (1695, [[(2,7), (3,5), (10,3), (18,2)], [(2,8), (3,5), (10,3), (14,2)], [(2,9), (3,3), (34,2)]]),
  (1696, [[(2,5), (4,3), (40,2)], [(2,7), (3,5), (5,4), (6,3), (22,2)], [(2,7), (7,3), (35,2)]]),
  (1697, [[(2,4), (41,2)], [(2,6), (4,5), (5,3), (22,2)], [(2,7), (5,3), (38,2)]]),
  (1698, [[(2,5), (3,4), (4,3), (39,2)], [(2,5), (3,4), (6,3), (37,2)], [(2,5), (5,4), (8,3), (23,2)]]),
  (1699, [[(2,7), (3,5), (4,4), (7,3), (27,2)], [(1,6), (2,5), (3,4), (4,3), (39,2)], [(1,6), (2,5), (3,4), (6,3), (37,2)]]),
  (1700, [[(2,5), (3,4), (11,3), (16,2)], [(2,5), (4,4), (8,3), (30,2)], [(2,5), (8,3), (34,2)]]),
  (1701, [[(2,6), (3,4), (11,3), (15,2)], [(2,8), (3,5), (5,4), (6,3), (19,2)], [(3,4), (11,3), (17,2)]]),
  (1702, [[(2,7), (3,5), (11,3)], [(1,7), (2,6), (3,4), (11,3), (15,2)], [(1,9), (2,8), (3,5), (5,4), (6,3), (19,2)]]),
  (1703, [[(2,6), (3,5), (6,4), (10,2)], [(2,6), (6,4), (7,3)], [(2,6), (7,3), (36,2)]]),
  (1704, [[(2,6), (4,5), (6,3), (20,2)], [(2,7), (3,5), (5,4), (8,3), (14,2)], [(2,7), (10,3), (24,2)]]),
  (1705, [[(2,7), (3,6), (4,3), (28,2)], [(2,8), (3,6), (4,4), (7,3), (11,2)], [(2,9), (3,6), (4,3), (20,2)]]),
  (1706, [[(2,4), (9,3), (31,2)], [(2,7), (3,6), (4,4), (8,3), (9,2)], [(2,7), (5,4), (8,3), (21,2)]]),
  (1707, [[(2,6), (3,5), (4,4), (10,3), (12,2)], [(2,6), (3,5), (10,3), (20,2)], [(2,6), (5,4), (9,3), (17,2)]]),
  (1708, [[(2,4), (11,3), (19,2)], [(2,5), (10,3), (26,2)], [(2,6), (5,4), (7,3), (26,2)]]),
  (1709, [[(2,5), (4,4), (5,3), (36,2)], [(2,7), (3,4), (11,3), (13,2)], [(2,8), (3,4), (6,3), (34,2)]]),
  (1710, [[(2,5), (5,4), (9,3), (18,2)], [(2,6), (5,3), (39,2)], [(2,8), (3,6), (5,4), (10,2)]]),
  (1711, [[(2,7), (3,6), (5,3), (27,2)], [(2,9), (3,5), (4,4), (6,3), (22,2)], [(1,6), (2,5), (5,4), (9,3), (18,2)]]),
  (1712, [[(2,6), (3,5), (4,4), (5,3), (32,2)], [(2,6), (3,5), (9,3), (26,2)], [(2,7), (3,6), (4,4), (7,3), (16,2)]]),
  (1713, [[(2,5), (3,4), (40,2)], [(2,5), (41,2)], [(2,6), (3,4), (7,3), (35,2)]]),
  (1714, [[(2,5), (3,4), (8,3), (33,2)], [(2,5), (5,4), (6,3), (29,2)], [(2,6), (3,4), (5,3), (38,2)]]),
  (1715, [[(2,6), (3,4), (9,3), (29,2)], [(2,7), (3,5), (4,4), (8,3), (24,2)], [(2,7), (4,4), (11,3)]]),
  (1716, [[(2,6), (3,5), (5,4), (7,3), (21,2)], [(2,6), (3,5), (5,4), (28,2)], [(2,7), (3,5), (4,4), (33,2)]]),
  (1717, [[(2,7), (3,4), (4,3), (38,2)], [(2,7), (3,5), (4,4), (9,3), (19,2)], [(2,8), (3,5), (5,4), (8,3), (9,2)]]),
  (1718, [[(2,7), (4,5), (5,3), (21,2)], [(3,5), (5,4), (9,3), (11,2)], [(3,5), (11,3), (12,2)]]),
  (1719, [[(2,6), (3,5), (4,4), (34,2)], [(2,6), (3,5), (8,3), (30,2)], [(2,6), (11,3), (18,2)]]),
  (1720, [[(2,5), (4,4), (7,3), (33,2)], [(2,6), (4,4), (10,3), (20,2)], [(2,6), (4,5), (7,3), (17,2)]]),
  (1721, [[(2,6), (3,4), (10,3), (24,2)], [(2,6), (4,5), (8,3), (11,2)], [(2,6), (6,4), (19,2)]]),
  (1722, [[(2,5), (9,3), (31,2)], [(2,7), (3,4), (9,3), (28,2)], [(2,7), (3,6), (4,4), (5,3), (22,2)]]),
  (1723, [[(2,8), (3,5), (4,4), (7,3), (25,2)], [(2,8), (3,5), (5,4), (7,3), (16,2)], [(2,8), (4,5), (7,3), (10,2)]]),
  (1724, [[(2,4), (3,3), (41,2)], [(2,5), (11,3), (19,2)], [(2,6), (3,5), (5,4), (6,3), (24,2)]]),
  (1725, [[(2,6), (4,4), (9,3), (26,2)], [(2,7), (3,5), (5,4), (9,3)], [(2,7), (3,5), (5,4), (27,2)]]),
  (1726, [[(2,8), (4,4), (5,3), (33,2)], [(2,9), (5,3), (33,2)], [(1,7), (2,6), (4,4), (9,3), (26,2)]]),
  (1727, [[(2,8), (3,3), (38,2)], [(2,8), (3,6), (4,4), (5,3), (19,2)], [(2,9), (3,6), (5,3), (19,2)]]),
  (1728, [[(2,4), (7,3), (37,2)], [(2,5), (6,4), (20,2)], [(2,6), (3,5), (5,3), (36,2)]]),
  (1729, [[(2,5), (4,4), (6,3), (35,2)], [(2,5), (4,4), (10,3), (21,2)], [(2,5), (5,4), (7,3), (27,2)]]),
  (1730, [[(2,6), (3,4), (4,3), (39,2)], [(2,6), (3,4), (6,3), (37,2)], [(2,6), (5,4), (8,3), (23,2)]]),
  (1731, [[(2,7), (3,5), (4,3), (36,2)], [(2,7), (3,5), (6,4), (8,2)], [(2,8), (3,6), (5,4), (11,2)]]),
  (1732, [[(2,5), (4,4), (38,2)], [(2,6), (3,4), (11,3), (16,2)], [(2,6), (3,5), (4,4), (10,3), (13,2)]]),
  (1733, [[(2,5), (3,4), (11,3), (17,2)], [(2,6), (3,5), (4,4), (9,3), (21,2)], [(2,6), (3,5), (5,4), (8,3), (17,2)]]),
  (1734, [[(2,7), (4,4), (5,3), (35,2)], [(2,9), (4,4), (5,3), (29,2)], [(1,6), (2,5), (3,4), (11,3), (17,2)]]),
  (1735, [[(2,5), (6,4), (7,3), (8,2)], [(2,8), (3,6), (5,3), (25,2)], [(3,5), (6,4), (14,2)]]),
  (1736, [[(2,7), (3,4), (11,3), (14,2)], [(2,8), (3,5), (5,4), (8,3), (10,2)], [(2,9), (4,4), (7,3), (25,2)]]),
  (1737, [[(2,7), (4,4), (8,3), (29,2)], [(2,8), (3,4), (10,3), (20,2)], [(2,8), (4,4), (10,3), (15,2)]]),
  (1738, [[(2,5), (3,4), (10,3), (25,2)], [(2,7), (3,4), (10,3), (23,2)], [(2,7), (3,5), (7,3), (32,2)]]),
  (1739, [[(2,6), (3,5), (7,3), (33,2)], [(2,7), (3,5), (5,4), (7,3), (20,2)], [(2,8), (3,5), (6,3), (32,2)]]),
  (1740, [[(2,5), (3,3), (41,2)], [(2,6), (3,5), (4,3), (37,2)], [(2,6), (3,5), (4,4), (6,3), (31,2)]]),
  (1741, [[(2,4), (5,3), (40,2)], [(2,6), (4,4), (5,3), (36,2)], [(2,7), (3,5), (5,4), (6,3), (23,2)]]),
  (1742, [[(2,5), (3,4), (9,3), (30,2)], [(2,6), (4,5), (5,3), (23,2)], [(2,6), (5,4), (9,3), (18,2)]]),
  (1743, [[(2,7), (3,5), (4,4), (6,3), (30,2)], [(2,7), (3,5), (6,3), (34,2)], [(2,9), (3,6), (4,4), (5,3), (11,2)]]),
  (1744, [[(2,4), (12,3)], [(2,5), (7,3), (37,2)], [(2,6), (4,5), (8,3), (12,2)]]),
  (1745, [[(2,4), (10,3), (27,2)], [(2,5), (5,4), (8,3), (24,2)], [(2,6), (3,4), (40,2)]]),
  (1746, [[(2,5), (4,4), (9,3), (27,2)], [(2,5), (5,4), (33,2)], [(2,6), (3,4), (8,3), (33,2)]]),
  (1747, [[(2,4), (11,3), (20,2)], [(2,5), (5,4), (9,3), (19,2)], [(2,6), (3,5), (4,4), (7,3), (29,2)]]),
  (1748, [[(2,6), (3,5), (6,3), (35,2)], [(2,6), (3,5), (10,3), (21,2)], [(2,7), (3,5), (4,4), (10,3), (11,2)]]),
  (1749, [[(2,6), (4,5), (5,4), (6,2)], [(2,7), (3,6), (6,3), (26,2)], [(2,7), (5,4), (8,3), (22,2)]]),
  (1750, [[(2,8), (5,3), (37,2)], [(4,4), (5,3), (37,2)], [(1,7), (2,6), (4,5), (5,4), (6,2)]]),
  (1751, [[(2,6), (3,5), (4,4), (8,3), (26,2)], [(2,6), (3,5), (38,2)], [(2,7), (4,4), (7,3), (32,2)]]),
  (1752, [[(2,5), (3,4), (7,3), (36,2)], [(2,5), (6,4), (7,3), (9,2)], [(2,6), (4,4), (7,3), (33,2)]]),
  (1753, [[(2,4), (6,3), (39,2)], [(2,4), (8,3), (35,2)], [(2,7), (4,4), (37,2)]]),
  (1754, [[(2,6), (9,3), (31,2)], [(2,7), (3,5), (4,4), (7,3), (28,2)], [(2,8), (3,6), (5,4), (12,2)]]),
  (1755, [[(2,6), (4,5), (7,3), (18,2)], [(2,7), (3,3), (40,2)], [(2,7), (3,6), (9,3), (13,2)]]),
  (1756, [[(2,6), (11,3), (19,2)], [(2,7), (3,5), (4,4), (9,3), (20,2)], [(2,7), (4,4), (6,3), (34,2)]]),
  (1757, [[(2,5), (5,3), (40,2)], [(2,7), (3,6), (30,2)], [(2,7), (9,3), (30,2)]]),
  (1758, [[(2,8), (3,4), (5,3), (36,2)], [(1,6), (2,5), (5,3), (40,2)], [(1,8), (2,7), (3,6), (30,2)]]),
  (1759, [[(2,5), (3,4), (5,3), (39,2)], [(2,6), (3,5), (4,4), (10,3), (14,2)], [(2,6), (3,5), (5,4), (7,3), (22,2)]]),
  (1760, [[(2,5), (12,3)], [(2,6), (6,4), (20,2)], [(3,5), (5,4), (6,3), (26,2)]]),
  (1761, [[(2,4), (4,3), (41,2)], [(2,5), (4,4), (8,3), (31,2)], [(2,5), (10,3), (27,2)]]),
  (1762, [[(2,6), (4,5), (5,4), (7,2)], [(2,7), (3,6), (4,3), (29,2)], [(2,7), (3,6), (5,4), (6,3), (8,2)]]),
  (1763, [[(2,5), (4,4), (11,3), (12,2)], [(2,5), (11,3), (20,2)], [(2,9), (3,4), (9,3), (21,2)]]),
  (1764, [[(2,6), (4,4), (38,2)], [(2,6), (4,5), (26,2)], [(2,7), (3,5), (4,4), (8,3), (25,2)]]),
  (1765, [[(2,6), (3,4), (11,3), (17,2)], [(2,6), (3,5), (9,3), (27,2)], [(2,7), (3,4), (11,3), (15,2)]]),
  (1766, [[(2,7), (3,6), (5,3), (28,2)], [(2,8), (3,6), (4,4), (5,3), (20,2)], [(2,8), (4,5), (5,3), (19,2)]]),
  (1767, [[(2,6), (6,4), (7,3), (8,2)], [(2,7), (3,5), (6,4), (10,2)], [(2,7), (3,6), (4,4), (5,3), (23,2)]]),
  (1768, [[(2,5), (3,4), (11,3), (18,2)], [(2,6), (3,5), (5,4), (8,3), (18,2)], [(2,7), (4,5), (6,3), (20,2)]]),
  (1769, [[(2,4), (9,3), (32,2)], [(2,5), (6,3), (39,2)], [(2,5), (6,4), (21,2)]]),
  (1770, [[(2,6), (3,4), (10,3), (25,2)], [(2,7), (3,6), (4,4), (6,3), (21,2)], [(2,8), (3,4), (4,3), (37,2)]]),
  (1771, [[(2,5), (6,4), (7,3), (10,2)], [(2,7), (3,5), (4,4), (10,3), (12,2)], [(2,7), (3,5), (10,3), (20,2)]]),
  (1772, [[(2,3), (42,2)], [(2,5), (4,4), (10,3), (22,2)], [(2,6), (3,3), (41,2)]]),
  (1773, [[(2,5), (3,4), (6,3), (38,2)], [(2,5), (5,4), (6,3), (30,2)], [(2,6), (3,5), (5,4), (6,3), (25,2)]]),
  (1774, [[(2,6), (3,4), (9,3), (30,2)], [(2,7), (5,3), (39,2)], [(2,8), (3,5), (4,4), (7,3), (26,2)]]),
  (1775, [[(1,7), (2,6), (3,4), (9,3), (30,2)], [(1,8), (2,7), (5,3), (39,2)], [(1,9), (2,8), (3,5), (4,4), (7,3), (26,2)]]),
  (1776, [[(2,6), (3,5), (4,4), (9,3), (22,2)], [(2,6), (7,3), (37,2)], [(2,7), (3,5), (4,4), (5,3), (32,2)]]),
  (1777, [[(2,5), (3,4), (4,3), (40,2)], [(2,5), (4,3), (41,2)], [(2,6), (3,5), (4,4), (5,3), (33,2)]]),
  (1778, [[(2,5), (5,4), (10,3), (11,2)], [(2,6), (4,4), (9,3), (27,2)], [(2,6), (5,4), (33,2)]]),
  (1779, [[(2,6), (5,4), (9,3), (19,2)], [(2,7), (3,4), (9,3), (29,2)], [(2,7), (3,6), (5,4), (6,3), (9,2)]]),
  (1780, [[(2,4), (42,2)], [(2,6), (3,5), (8,3), (31,2)], [(2,7), (3,5), (5,4), (7,3), (21,2)]]),
  (1781, [[(2,5), (3,4), (8,3), (34,2)], [(2,8), (3,4), (38,2)], [(2,8), (3,5), (5,4), (6,3), (21,2)]]),
  (1782, [[(2,5), (4,4), (5,3), (37,2)], [(2,6), (3,5), (5,4), (9,3), (11,2)], [(2,6), (3,5), (11,3), (12,2)]]),
  (1783, [[(2,7), (3,5), (4,4), (34,2)], [(2,7), (3,5), (8,3), (30,2)], [(2,7), (11,3), (18,2)]]),
  (1784, [[(2,5), (5,4), (7,3), (28,2)], [(2,6), (3,4), (7,3), (36,2)], [(2,6), (6,4), (7,3), (9,2)]]),
  (1785, [[(2,5), (9,3), (32,2)], [(2,7), (3,4), (10,3), (24,2)], [(2,7), (4,5), (8,3), (11,2)]]),
  (1786, [[(2,5), (5,4), (9,3), (20,2)], [(2,8), (3,6), (5,3), (26,2)], [(2,8), (3,6), (8,3), (17,2)]]),
  (1787, [[(2,5), (4,4), (7,3), (34,2)], [(2,9), (3,5), (5,4), (7,3), (8,2)], [(2,9), (4,4), (7,3), (26,2)]]),
  (1788, [[(2,4), (11,3), (21,2)], [(2,5), (4,4), (11,3), (13,2)], [(2,6), (3,5), (4,4), (10,3), (15,2)]]),
  (1789, [[(2,5), (3,4), (10,3), (26,2)], [(2,6), (4,5), (5,3), (24,2)], [(2,6), (5,3), (40,2)]]),
  (1790, [[(1,6), (2,5), (3,4), (10,3), (26,2)], [(1,7), (2,6), (4,5), (5,3), (24,2)], [(1,7), (2,6), (5,3), (40,2)]]),
  (1791, [[(2,6), (3,4), (5,3), (39,2)], [(2,6), (3,5), (10,3), (22,2)], [(2,8), (3,5), (5,4), (7,3), (18,2)]]),
  (1792, [[(2,5), (6,4), (7,3), (11,2)], [(2,6), (4,5), (7,3), (19,2)], [(2,6), (12,3)]]),
  (1793, [[(2,6), (4,4), (8,3), (31,2)], [(2,6), (10,3), (27,2)], [(2,8), (4,4), (5,3), (34,2)]]),
  (1794, [[(2,5), (3,4), (41,2)], [(2,5), (5,4), (8,3), (25,2)], [(2,6), (4,5), (5,4), (9,2)]]),
  (1795, [[(2,6), (4,4), (11,3), (12,2)], [(2,6), (11,3), (20,2)], [(2,8), (3,4), (9,3), (27,2)]]),
  (1796, [[(2,5), (42,2)], [(2,6), (4,5), (8,3), (14,2)], [(2,7), (3,4), (11,3), (16,2)]]),
  (1797, [[(2,7), (3,5), (4,4), (9,3), (21,2)], [(2,7), (3,5), (5,4), (8,3), (17,2)], [(3,6), (5,4), (7,3), (10,2)]]),
  (1798, [[(2,7), (3,6), (5,4), (6,3), (10,2)], [(1,8), (2,7), (3,5), (4,4), (9,3), (21,2)], [(1,8), (2,7), (3,5), (5,4), (8,3), (17,2)]]),
  (1799, [[(2,6), (3,5), (6,4), (14,2)], [(3,5), (11,3), (15,2)], [(1,8), (2,7), (3,6), (5,4), (6,3), (10,2)]]),
  (1800, [[(2,4), (10,3), (28,2)], [(2,5), (4,4), (6,3), (36,2)], [(2,6), (3,4), (11,3), (18,2)]]),
  (1801, [[(2,5), (4,4), (9,3), (28,2)], [(2,5), (5,4), (10,3), (12,2)], [(2,6), (3,5), (5,3), (37,2)]]),
  (1802, [[(2,7), (3,6), (6,3), (27,2)], [(2,10), (3,6), (7,2)], [(3,6), (4,5), (7,2)]]),
  (1803, [[(2,4), (7,3), (38,2)], [(2,5), (3,4), (9,3), (31,2)], [(2,6), (3,5), (4,4), (6,3), (32,2)]]),
  (1804, [[(2,5), (11,3), (21,2)], [(2,6), (3,5), (4,4), (8,3), (27,2)], [(2,6), (3,5), (5,4), (7,3), (23,2)]]),
  (1805, [[(2,5), (3,4), (11,3), (19,2)], [(2,6), (3,4), (6,3), (38,2)], [(2,6), (3,5), (5,4), (8,3), (19,2)]]),
  (1806, [[(2,6), (3,5), (4,4), (7,3), (30,2)], [(2,6), (3,5), (7,3), (34,2)], [(2,7), (3,6), (5,4), (18,2)]]),
  (1807, [[(2,4), (3,3), (42,2)], [(2,6), (3,5), (11,3), (13,2)], [(2,8), (3,6), (4,4), (5,3), (21,2)]]),
  (1808, [[(2,7), (4,5), (8,3), (12,2)], [(2,8), (3,5), (4,4), (9,3), (18,2)], [(2,8), (4,4), (8,3), (28,2)]]),
  (1809, [[(2,5), (4,4), (39,2)], [(2,6), (3,4), (4,3), (40,2)], [(2,6), (4,3), (41,2)]]),
  (1810, [[(2,6), (5,4), (10,3), (11,2)], [(2,7), (3,4), (8,3), (33,2)], [(2,7), (3,6), (8,3), (21,2)]]),
  (1811, [[(2,7), (3,5), (4,4), (7,3), (29,2)], [(2,7), (3,5), (6,4), (12,2)], [(2,7), (3,6), (9,3), (15,2)]]),
  (1812, [[(2,5), (6,4), (22,2)], [(2,7), (3,5), (6,3), (35,2)], [(2,7), (3,5), (10,3), (21,2)]]),
  (1813, [[(2,5), (5,4), (34,2)], [(2,6), (3,4), (8,3), (34,2)], [(2,6), (4,5), (5,4), (10,2)]]),
  (1814, [[(2,6), (4,4), (5,3), (37,2)], [(2,7), (3,6), (4,4), (5,3), (24,2)], [(2,8), (3,6), (9,3), (10,2)]]),
  (1815, [[(2,5), (4,4), (11,3), (14,2)], [(2,5), (6,4), (7,3), (12,2)], [(2,6), (3,5), (4,3), (38,2)]]),
  (1816, [[(2,5), (10,3), (28,2)], [(2,6), (5,4), (7,3), (28,2)], [(2,7), (4,4), (7,3), (33,2)]]),
  (1817, [[(2,5), (4,4), (10,3), (23,2)], [(2,6), (4,5), (9,3)], [(2,6), (4,5), (27,2)]]),
  (1818, [[(2,6), (5,4), (9,3), (20,2)], [(2,7), (3,6), (31,2)], [(2,7), (9,3), (31,2)]]),
  (1819, [[(2,5), (7,3), (38,2)], [(2,6), (3,5), (4,4), (10,3), (16,2)], [(2,6), (3,5), (6,3), (36,2)]]),
  (1820, [[(2,6), (3,5), (9,3), (28,2)], [(2,6), (4,4), (11,3), (13,2)], [(2,7), (11,3), (19,2)]]),
  (1821, [[(2,6), (3,4), (10,3), (26,2)], [(2,6), (3,5), (4,4), (9,3), (23,2)], [(2,7), (3,6), (4,3), (30,2)]]),
  (1822, [[(2,4), (5,3), (41,2)], [(3,5), (5,4), (9,3), (15,2)], [(1,7), (2,6), (3,4), (10,3), (26,2)]]),
  (1823, [[(2,5), (3,3), (42,2)], [(2,7), (3,5), (4,4), (10,3), (14,2)], [(2,7), (3,5), (5,4), (7,3), (22,2)]]),
  (1824, [[(2,4), (8,3), (36,2)], [(2,5), (4,4), (8,3), (32,2)], [(2,6), (3,5), (5,4), (6,3), (26,2)]]),
  (1825, [[(2,5), (3,4), (7,3), (37,2)], [(2,6), (4,5), (8,3), (15,2)], [(2,7), (3,5), (5,4), (9,3), (10,2)]]),
  (1826, [[(2,5), (5,4), (10,3), (13,2)], [(2,6), (3,4), (41,2)], [(2,6), (5,4), (8,3), (25,2)]]),
  (1827, [[(2,5), (5,4), (9,3), (21,2)], [(2,8), (3,5), (4,4), (7,3), (27,2)], [(2,9), (3,5), (7,3), (27,2)]]),
  (1828, [[(2,6), (3,5), (6,4), (15,2)], [(2,6), (3,5), (39,2)], [(2,6), (42,2)]]),
  (1829, [[(2,7), (3,4), (11,3), (17,2)], [(2,7), (3,5), (9,3), (27,2)], [(3,5), (5,4), (31,2)]]),
  (1830, [[(2,6), (3,5), (5,4), (9,3), (13,2)], [(2,8), (3,5), (11,3)], [(2,9), (4,5), (5,3), (13,2)]]),
  (1831, [[(2,4), (11,3), (22,2)], [(2,6), (4,5), (7,3), (20,2)], [(2,7), (6,4), (7,3), (8,2)]]),
  (1832, [[(2,4), (6,3), (40,2)], [(2,6), (3,5), (5,4), (30,2)], [(2,6), (4,4), (6,3), (36,2)]]),
  (1833, [[(2,6), (4,4), (9,3), (28,2)], [(2,6), (4,5), (6,3), (23,2)], [(2,6), (5,4), (10,3), (12,2)]]),
  (1834, [[(2,4), (9,3), (33,2)], [(2,5), (5,4), (6,3), (31,2)], [(2,6), (3,5), (11,3), (14,2)]]),
  (1835, [[(2,6), (3,4), (9,3), (31,2)], [(2,8), (3,6), (5,4), (15,2)], [(2,8), (3,6), (9,3), (11,2)]]),
  (1836, [[(2,6), (3,5), (10,3), (23,2)], [(2,6), (11,3), (21,2)], [(2,7), (3,3), (41,2)]]),
  (1837, [[(2,6), (3,4), (11,3), (19,2)], [(2,7), (3,5), (5,4), (6,3), (25,2)], [(2,7), (3,5), (5,4), (29,2)]]),
  (1838, [[(2,5), (3,4), (5,3), (40,2)], [(2,5), (5,3), (41,2)], [(2,6), (4,5), (5,3), (25,2)]]),
  (1839, [[(2,8), (3,6), (5,3), (27,2)], [(2,10), (3,5), (4,4), (6,3), (10,2)], [(3,6), (4,4), (5,3), (27,2)]]),
  (1840, [[(2,5), (6,4), (7,3), (13,2)], [(2,5), (6,4), (8,3)], [(2,5), (8,3), (36,2)]]),
  (1841, [[(2,5), (3,4), (12,3)], [(2,5), (5,4), (7,3), (29,2)], [(2,6), (4,4), (39,2)]]),
  (1842, [[(2,5), (3,4), (10,3), (27,2)], [(2,7), (3,6), (4,4), (9,3)], [(2,7), (3,6), (4,4), (27,2)]]),
  (1843, [[(2,6), (3,5), (8,3), (32,2)], [(2,7), (3,6), (5,4), (19,2)], [(2,7), (5,4), (9,3), (19,2)]]),
  (1844, [[(2,4), (4,3), (42,2)], [(2,5), (3,4), (11,3), (20,2)], [(2,5), (4,4), (11,3), (15,2)]]),
  (1845, [[(2,5), (5,4), (8,3), (26,2)], [(2,6), (5,4), (34,2)], [(2,8), (3,4), (4,3), (38,2)]]),
  (1846, [[(2,7), (3,5), (5,4), (9,3), (11,2)], [(2,7), (3,5), (11,3), (12,2)], [(2,8), (4,5), (5,3), (21,2)]]),
  (1847, [[(2,5), (11,3), (22,2)], [(2,6), (4,4), (11,3), (14,2)], [(2,6), (6,4), (7,3), (12,2)]]),
  (1848, [[(2,5), (6,3), (40,2)], [(2,6), (10,3), (28,2)], [(2,7), (3,4), (7,3), (36,2)]]),
  (1849, [[(2,6), (4,4), (10,3), (23,2)], [(2,8), (3,4), (6,3), (36,2)], [(2,8), (3,5), (5,3), (35,2)]]),
  (1850, [[(2,5), (3,4), (6,3), (39,2)], [(2,5), (3,4), (8,3), (35,2)], [(2,5), (9,3), (33,2)]]),
  (1851, [[(2,6), (3,5), (5,4), (7,3), (24,2)], [(2,6), (7,3), (38,2)], [(2,9), (3,4), (9,3), (23,2)]]),
  (1852, [[(2,6), (3,5), (4,4), (10,3), (17,2)], [(2,7), (3,5), (4,4), (10,3), (15,2)], [(2,7), (3,5), (4,4), (35,2)]]),
  (1853, [[(2,5), (5,4), (10,3), (14,2)], [(2,7), (3,6), (8,3), (22,2)], [(2,7), (4,5), (5,3), (24,2)]]),
  (1854, [[(2,9), (4,4), (5,3), (31,2)], [(1,6), (2,5), (5,4), (10,3), (14,2)], [(1,8), (2,7), (3,6), (8,3), (22,2)]]),
  (1855, [[(2,6), (3,3), (42,2)], [(2,7), (3,4), (5,3), (39,2)], [(2,7), (3,5), (10,3), (22,2)]]),
  (1856, [[(2,5), (4,4), (7,3), (35,2)], [(2,6), (4,4), (8,3), (32,2)], [(2,6), (4,5), (8,3), (16,2)]]),
  (1857, [[(2,3), (43,2)], [(2,4), (10,3), (29,2)], [(2,5), (4,4), (5,3), (38,2)]]),
  (1858, [[(2,5), (3,4), (4,3), (41,2)], [(2,5), (4,4), (9,3), (29,2)], [(2,6), (5,4), (10,3), (13,2)]]),
  (1859, [[(2,6), (3,5), (4,4), (8,3), (28,2)], [(2,6), (3,5), (4,4), (36,2)], [(2,6), (3,5), (6,4), (16,2)]]),
  (1860, [[(2,5), (4,3), (42,2)], [(2,7), (4,5), (8,3), (14,2)], [(2,8), (3,5), (10,3), (19,2)]]),
  (1861, [[(2,8), (3,5), (5,4), (8,3), (15,2)], [(2,9), (3,5), (4,4), (9,3), (11,2)], [(1,6), (2,5), (4,3), (42,2)]]),
  (1862, [[(2,8), (4,4), (5,3), (35,2)], [(2,9), (5,3), (35,2)], [(1,9), (2,8), (3,5), (5,4), (8,3), (15,2)]]),
  (1863, [[(2,6), (3,5), (11,3), (15,2)], [(2,7), (3,5), (6,4), (14,2)], [(2,7), (3,6), (4,4), (5,3), (25,2)]]),
  (1864, [[(2,5), (4,4), (10,3), (24,2)], [(2,7), (3,4), (11,3), (18,2)], [(2,8), (3,4), (11,3), (14,2)]]),
  (1865, [[(2,4), (43,2)], [(2,7), (3,5), (5,3), (37,2)], [(2,7), (6,3), (39,2)]]),
  (1866, [[(2,5), (3,4), (9,3), (32,2)], [(2,6), (5,4), (6,3), (31,2)], [(2,8), (3,4), (10,3), (23,2)]]),
  (1867, [[(2,5), (6,4), (7,3), (14,2)], [(2,6), (3,5), (4,4), (7,3), (31,2)], [(2,7), (3,5), (4,4), (6,3), (32,2)]]),
  (1868, [[(2,6), (3,5), (4,4), (6,3), (33,2)], [(2,6), (3,5), (4,4), (9,3), (24,2)], [(2,7), (3,5), (4,4), (8,3), (27,2)]]),
  (1869, [[(2,7), (3,4), (6,3), (38,2)], [(2,7), (3,5), (5,4), (8,3), (19,2)], [(2,7), (3,5), (5,4), (9,3), (12,2)]]),
  (1870, [[(2,5), (5,4), (9,3), (22,2)], [(2,6), (3,4), (5,3), (40,2)], [(2,6), (5,3), (41,2)]]),
  (1871, [[(2,7), (3,5), (11,3), (13,2)], [(2,8), (3,5), (4,4), (6,3), (30,2)], [(2,8), (3,5), (6,3), (34,2)]]),
  (1872, [[(2,6), (4,5), (7,3), (21,2)], [(2,6), (4,5), (28,2)], [(2,6), (6,4), (7,3), (13,2)]]),
  (1873, [[(2,5), (4,4), (6,3), (37,2)], [(2,5), (10,3), (29,2)], [(2,6), (3,4), (12,3)]]),
  (1874, [[(2,6), (3,4), (10,3), (27,2)], [(2,7), (5,4), (10,3), (11,2)], [(2,8), (3,6), (4,4), (8,3), (11,2)]]),
  (1875, [[(2,5), (4,4), (11,3), (16,2)], [(2,6), (3,5), (7,3), (35,2)], [(2,7), (3,6), (9,3), (17,2)]]),
  (1876, [[(2,4), (11,3), (23,2)], [(2,6), (3,4), (11,3), (20,2)], [(2,6), (3,5), (5,3), (38,2)]]),
  (1877, [[(2,5), (3,4), (42,2)], [(2,6), (3,5), (5,4), (6,3), (27,2)], [(2,6), (3,5), (9,3), (29,2)]]),
  (1878, [[(2,7), (4,4), (5,3), (37,2)], [(2,9), (3,6), (4,4), (5,3), (16,2)], [(2,10), (3,6), (5,3)]]),
  (1879, [[(2,6), (11,3), (22,2)], [(2,7), (3,5), (4,3), (38,2)], [(2,8), (4,4), (7,3), (32,2)]]),
  (1880, [[(2,4), (7,3), (39,2)], [(2,6), (4,5), (6,3), (24,2)], [(2,6), (6,3), (40,2)]]),
  (1881, [[(2,5), (43,2)], [(2,7), (3,6), (4,4), (8,3), (16,2)], [(2,7), (3,6), (4,5)]]),
  (1882, [[(2,5), (5,4), (10,3), (15,2)], [(2,5), (5,4), (35,2)], [(2,6), (3,4), (6,3), (39,2)]]),
  (1883, [[(2,6), (3,5), (10,3), (24,2)], [(2,7), (3,5), (4,4), (10,3), (16,2)], [(2,7), (3,5), (6,3), (36,2)]]),
  (1884, [[(2,7), (3,5), (9,3), (28,2)], [(2,7), (4,4), (11,3), (13,2)], [(2,8), (3,5), (4,4), (9,3), (20,2)]]),
  (1885, [[(2,5), (3,4), (11,3), (21,2)], [(2,6), (3,5), (5,4), (8,3), (21,2)], [(2,6), (5,4), (10,3), (14,2)]]),
  (1886, [[(2,6), (3,5), (5,4), (9,3), (15,2)], [(2,9), (4,5), (5,3), (15,2)], [(3,5), (5,4), (9,3), (17,2)]]),
  (1887, [[(2,6), (3,5), (4,4), (10,3), (18,2)], [(3,4), (5,3), (41,2)], [(3,5), (5,4), (7,3), (26,2)]]),
  (1888, [[(2,5), (4,4), (40,2)], [(2,6), (4,4), (7,3), (35,2)], [(2,7), (3,5), (5,4), (6,3), (26,2)]]),
  (1889, [[(2,5), (4,4), (8,3), (33,2)], [(2,6), (4,4), (5,3), (38,2)], [(2,6), (4,5), (5,3), (26,2)]]),
  (1890, [[(2,6), (3,4), (4,3), (41,2)], [(2,6), (4,4), (9,3), (29,2)], [(2,7), (3,4), (41,2)]]),
  (1891, [[(1,7), (2,6), (3,4), (4,3), (41,2)], [(1,7), (2,6), (4,4), (9,3), (29,2)], [(1,8), (2,7), (3,4), (41,2)]]),
  (1892, [[(2,4), (3,3), (43,2)], [(2,5), (11,3), (23,2)], [(2,6), (3,5), (4,3), (39,2)]]),
  (1893, [[(2,6), (3,5), (5,4), (31,2)], [(2,8), (3,4), (11,3), (15,2)], [(3,6), (5,4), (7,3), (14,2)]]),
  (1894, [[(2,6), (3,5), (4,4), (11,3)], [(2,6), (3,5), (11,3), (16,2)], [(2,7), (3,5), (5,4), (9,3), (13,2)]]),
  (1895, [[(2,7), (4,5), (7,3), (20,2)], [(2,8), (3,5), (6,4), (10,2)], [(2,8), (3,6), (4,4), (5,3), (23,2)]]),
  (1896, [[(2,5), (6,4), (7,3), (15,2)], [(2,5), (7,3), (39,2)], [(2,6), (4,4), (10,3), (24,2)]]),
  (1897, [[(2,4), (8,3), (37,2)], [(2,5), (3,4), (10,3), (28,2)], [(2,5), (5,4), (6,3), (32,2)]]),
  (1898, [[(2,5), (5,4), (8,3), (27,2)], [(2,6), (3,4), (9,3), (32,2)], [(2,7), (3,5), (11,3), (14,2)]]),
  (1899, [[(2,6), (6,4), (7,3), (14,2)], [(2,7), (3,4), (9,3), (31,2)], [(2,8), (3,5), (4,4), (10,3), (12,2)]]),
  (1900, [[(2,5), (3,4), (7,3), (38,2)], [(2,5), (5,4), (7,3), (30,2)], [(2,6), (3,5), (5,4), (7,3), (25,2)]]),
  (1901, [[(2,4), (9,3), (34,2)], [(2,7), (3,4), (11,3), (19,2)], [(1,6), (2,5), (3,4), (7,3), (38,2)]]),
  (1902, [[(2,6), (5,4), (9,3), (22,2)], [(2,7), (4,5), (5,3), (25,2)], [(2,8), (5,3), (39,2)]]),
  (1903, [[(2,9), (3,5), (4,4), (6,3), (26,2)], [(3,5), (6,3), (38,2)], [(1,7), (2,6), (5,4), (9,3), (22,2)]]),
  (1904, [[(2,5), (6,4), (24,2)], [(2,8), (3,5), (4,4), (5,3), (32,2)], [(2,8), (3,5), (9,3), (26,2)]]),
  (1905, [[(2,4), (5,3), (42,2)], [(2,6), (4,4), (6,3), (37,2)], [(2,6), (10,3), (29,2)]]),
  (1906, [[(2,7), (3,6), (4,5), (5,2)], [(2,7), (3,6), (5,4), (7,3), (9,2)], [(2,8), (3,4), (5,3), (38,2)]]),
  (1907, [[(2,6), (3,5), (40,2)], [(2,6), (4,4), (11,3), (16,2)], [(2,7), (3,5), (8,3), (32,2)]]),
  (1908, [[(2,5), (3,3), (43,2)], [(2,5), (4,4), (11,3), (17,2)], [(2,6), (3,5), (8,3), (33,2)]]),
  (1909, [[(2,6), (3,4), (42,2)], [(2,6), (4,5), (5,4), (14,2)], [(2,7), (5,4), (34,2)]]),
  (1910, [[(2,7), (3,6), (9,3), (18,2)], [(2,8), (3,6), (9,3), (14,2)], [(3,6), (4,4), (9,3), (14,2)]]),
  (1911, [[(2,7), (4,4), (11,3), (14,2)], [(2,7), (6,4), (7,3), (12,2)], [(2,8), (3,5), (4,4), (34,2)]]),
  (1912, [[(2,7), (10,3), (28,2)], [(2,8), (4,4), (10,3), (20,2)], [(2,8), (4,5), (7,3), (17,2)]]),
  (1913, [[(2,4), (6,3), (41,2)], [(2,4), (12,3), (13,2)], [(2,5), (4,4), (10,3), (25,2)]]),
  (1914, [[(2,6), (5,4), (10,3), (15,2)], [(2,6), (5,4), (35,2)], [(2,7), (3,6), (4,4), (5,3), (26,2)]]),
  (1915, [[(2,5), (5,4), (9,3), (23,2)], [(2,6), (4,5), (7,3), (22,2)], [(2,7), (3,5), (5,4), (7,3), (24,2)]]),
  (1916, [[(2,4), (10,3), (30,2)], [(2,6), (3,5), (4,4), (8,3), (29,2)], [(2,7), (3,5), (4,4), (10,3), (17,2)]]),
  (1917, [[(2,5), (4,4), (9,3), (30,2)], [(2,5), (9,3), (34,2)], [(2,6), (3,4), (11,3), (21,2)]]),
  (1918, [[(1,6), (2,5), (4,4), (9,3), (30,2)], [(1,6), (2,5), (9,3), (34,2)], [(1,7), (2,6), (3,4), (11,3), (21,2)]]),
  (1919, [[(2,5), (3,4), (5,3), (41,2)], [(2,7), (3,3), (42,2)], [(2,9), (3,5), (5,4), (7,3), (14,2)]]),
  (1920, [[(2,6), (4,4), (40,2)], [(2,7), (4,4), (8,3), (32,2)], [(2,7), (4,5), (8,3), (16,2)]]),
  (1921, [[(2,5), (3,4), (8,3), (36,2)], [(2,5), (5,3), (42,2)], [(2,5), (6,4), (8,3), (9,2)]]),
  (1922, [[(2,7), (5,4), (10,3), (13,2)], [(2,8), (3,4), (4,3), (39,2)], [(2,8), (3,4), (6,3), (37,2)]]),
  (1923, [[(2,4), (11,3), (24,2)], [(2,7), (3,5), (4,4), (8,3), (28,2)], [(2,7), (3,5), (4,4), (36,2)]]),
  (1924, [[(2,6), (3,5), (4,4), (10,3), (19,2)], [(2,6), (4,5), (8,3), (18,2)], [(2,6), (11,3), (23,2)]]),
  (1925, [[(2,7), (3,6), (5,4), (7,3), (10,2)], [(2,8), (3,5), (4,4), (9,3), (21,2)], [(2,8), (3,5), (5,4), (8,3), (17,2)]]),
  (1926, [[(2,8), (3,6), (5,4), (6,3), (10,2)], [(1,8), (2,7), (3,6), (5,4), (7,3), (10,2)], [(1,9), (2,8), (3,5), (4,4), (9,3), (21,2)]]),
  (1927, [[(2,5), (4,4), (7,3), (36,2)], [(2,5), (6,4), (7,3), (16,2)], [(2,6), (3,5), (6,4), (18,2)]]),
  (1928, [[(2,5), (3,4), (11,3), (22,2)], [(2,6), (3,5), (5,4), (8,3), (22,2)], [(2,6), (6,4), (7,3), (15,2)]]),
  (1929, [[(2,4), (4,3), (43,2)], [(2,5), (3,4), (6,3), (40,2)], [(2,5), (6,3), (41,2)]]),
  (1930, [[(2,6), (3,5), (4,4), (7,3), (32,2)], [(2,6), (5,4), (8,3), (27,2)], [(2,7), (3,6), (4,5), (7,2)]]),
  (1931, [[(2,5), (3,4), (9,3), (33,2)], [(2,7), (3,5), (4,4), (7,3), (31,2)], [(2,8), (3,5), (7,3), (33,2)]]),
  (1932, [[(2,5), (10,3), (30,2)], [(2,6), (3,4), (7,3), (38,2)], [(2,6), (3,5), (4,4), (37,2)]]),
  (1933, [[(2,8), (4,4), (5,3), (36,2)], [(2,9), (5,3), (36,2)], [(2,10), (5,3), (28,2)]]),
  (1934, [[(2,5), (4,4), (5,3), (39,2)], [(2,7), (3,4), (5,3), (40,2)], [(2,7), (5,3), (41,2)]]),
  (1935, [[(2,6), (3,5), (4,4), (6,3), (34,2)], [(2,10), (3,5), (4,4), (6,3), (14,2)], [(3,5), (11,3), (19,2)]]),
  (1936, [[(2,6), (3,5), (9,3), (30,2)], [(2,6), (6,4), (24,2)], [(2,7), (4,5), (7,3), (21,2)]]),
  (1937, [[(2,7), (3,4), (12,3)], [(2,7), (5,4), (7,3), (29,2)], [(2,8), (3,4), (40,2)]]),
  (1938, [[(2,6), (4,5), (5,4), (15,2)], [(2,6), (4,5), (9,3), (11,2)], [(2,7), (3,4), (10,3), (27,2)]]),
  (1939, [[(2,5), (11,3), (24,2)], [(2,7), (3,5), (7,3), (35,2)], [(2,8), (3,5), (4,4), (7,3), (29,2)]]),
  (1940, [[(2,4), (12,3), (14,2)], [(2,5), (6,4), (8,3), (10,2)], [(2,6), (3,3), (43,2)]]),
  (1941, [[(2,5), (3,4), (4,3), (42,2)], [(2,7), (3,5), (5,4), (6,3), (27,2)], [(2,7), (3,5), (9,3), (29,2)]]),
  (1942, [[(2,6), (4,5), (5,3), (27,2)], [(2,7), (3,6), (4,4), (9,3), (10,2)], [(2,8), (3,6), (4,4), (5,3), (24,2)]]),
  (1943, [[(2,5), (4,4), (11,3), (18,2)], [(2,7), (3,6), (5,3), (31,2)], [(2,7), (11,3), (22,2)]]),
  (1944, [[(2,3), (44,2)], [(2,7), (4,5), (6,3), (24,2)], [(2,7), (6,3), (40,2)]]),
  (1945, [[(2,5), (4,3), (43,2)], [(2,6), (4,4), (10,3), (25,2)], [(2,6), (5,4), (10,3), (16,2)]]),
  (1946, [[(2,5), (5,4), (10,3), (17,2)], [(2,6), (3,5), (6,4), (7,3)], [(2,6), (3,5), (7,3), (36,2)]]),
  (1947, [[(2,6), (5,4), (9,3), (23,2)], [(2,7), (3,5), (10,3), (24,2)], [(2,7), (3,6), (9,3), (19,2)]]),
  (1948, [[(2,5), (4,4), (6,3), (38,2)], [(2,8), (11,3), (19,2)], [(2,9), (3,5), (5,4), (7,3), (15,2)]]),
  (1949, [[(2,6), (4,4), (9,3), (30,2)], [(2,6), (9,3), (34,2)], [(2,7), (3,5), (5,4), (8,3), (21,2)]]),
  (1950, [[(2,6), (3,5), (5,4), (9,3), (17,2)], [(2,7), (3,5), (5,4), (9,3), (15,2)], [(2,9), (4,5), (5,3), (17,2)]]),
  (1951, [[(2,6), (3,4), (5,3), (41,2)], [(2,6), (3,5), (5,4), (7,3), (26,2)], [(2,7), (3,5), (4,4), (10,3), (18,2)]]),
  (1952, [[(2,4), (44,2)], [(2,7), (4,4), (7,3), (35,2)], [(2,8), (6,4), (20,2)]]),
  (1953, [[(2,5), (5,4), (8,3), (28,2)], [(2,5), (5,4), (36,2)], [(2,5), (6,4), (25,2)]]),
  (1954, [[(2,5), (3,4), (10,3), (29,2)], [(2,7), (3,4), (4,3), (41,2)], [(2,7), (3,6), (4,4), (6,3), (25,2)]]),
  (1955, [[(2,10), (3,4), (9,3), (11,2)], [(3,5), (7,3), (37,2)], [(1,6), (2,5), (3,4), (10,3), (29,2)]]),
  (1956, [[(2,5), (4,4), (8,3), (34,2)], [(2,5), (12,3), (14,2)], [(2,6), (3,5), (5,4), (32,2)]]),
  (1957, [[(2,7), (3,5), (5,4), (31,2)], [(2,8), (3,4), (11,3), (17,2)], [(2,8), (3,5), (9,3), (27,2)]]),
  (1958, [[(2,7), (3,5), (4,4), (11,3)], [(2,7), (3,5), (11,3), (16,2)], [(3,5), (5,4), (9,3), (19,2)]]),
  (1959, [[(2,4), (7,3), (40,2)], [(2,6), (4,4), (7,3), (36,2)], [(2,6), (6,4), (7,3), (16,2)]]),
  (1960, [[(2,5), (6,4), (7,3), (17,2)], [(2,6), (3,4), (11,3), (22,2)], [(2,6), (4,5), (7,3), (23,2)]]),
  (1961, [[(2,5), (5,4), (7,3), (31,2)], [(2,5), (6,4), (8,3), (11,2)], [(2,6), (3,4), (6,3), (40,2)]]),
  (1962, [[(2,5), (3,4), (43,2)], [(2,5), (5,4), (6,3), (33,2)], [(2,5), (5,4), (9,3), (24,2)]]),
  (1963, [[(2,6), (3,4), (9,3), (33,2)], [(2,6), (3,5), (4,4), (10,3), (20,2)], [(2,7), (3,6), (4,4), (9,3), (11,2)]]),
  (1964, [[(2,5), (4,4), (10,3), (26,2)], [(2,6), (3,5), (6,4), (19,2)], [(2,6), (10,3), (30,2)]]),
  (1965, [[(2,8), (3,5), (5,4), (6,3), (25,2)], [(2,8), (3,5), (5,4), (29,2)], [(2,9), (3,4), (6,3), (34,2)]]),
  (1966, [[(2,6), (4,4), (5,3), (39,2)], [(2,7), (3,6), (5,4), (22,2)], [(2,7), (5,4), (9,3), (22,2)]]),
  (1967, [[(2,6), (3,5), (6,3), (38,2)], [(2,7), (3,6), (4,4), (5,3), (27,2)], [(2,10), (3,5), (6,3), (22,2)]]),
  (1968, [[(2,5), (44,2)], [(2,6), (3,5), (4,4), (9,3), (26,2)], [(2,8), (3,5), (4,4), (9,3), (22,2)]]),
  (1969, [[(2,4), (12,3), (15,2)], [(2,5), (4,4), (41,2)], [(2,6), (4,5), (5,4), (16,2)]]),
  (1970, [[(2,4), (9,3), (35,2)], [(2,8), (3,6), (4,4), (9,3)], [(2,8), (3,6), (4,4), (27,2)]]),
  (1971, [[(2,6), (3,5), (4,3), (40,2)], [(2,6), (11,3), (24,2)], [(2,7), (3,5), (40,2)]]),
  (1972, [[(2,4), (8,3), (38,2)], [(2,4), (11,3), (25,2)], [(2,6), (6,4), (8,3), (10,2)]]),
  (1973, [[(2,5), (3,4), (11,3), (23,2)], [(2,6), (3,4), (4,3), (42,2)], [(2,6), (3,5), (5,4), (8,3), (23,2)]]),
  (1974, [[(2,8), (3,5), (5,4), (9,3), (11,2)], [(2,8), (3,5), (11,3), (12,2)], [(3,5), (4,4), (11,3), (12,2)]]),
  (1975, [[(2,5), (7,3), (40,2)], [(2,6), (3,5), (4,4), (8,3), (30,2)], [(2,6), (3,5), (8,3), (34,2)]]),
  (1976, [[(2,8), (3,4), (7,3), (36,2)], [(2,8), (6,4), (7,3), (9,2)], [(1,6), (2,5), (7,3), (40,2)]]),
  (1977, [[(2,4), (10,3), (31,2)], [(2,5), (3,4), (7,3), (39,2)], [(2,6), (4,3), (43,2)]]),
  (1978, [[(2,5), (4,4), (9,3), (31,2)], [(2,6), (4,5), (5,4), (6,3), (7,2)], [(2,6), (5,4), (10,3), (17,2)]]),
  (1979, [[(2,4), (3,3), (44,2)], [(2,7), (4,5), (7,3), (22,2)], [(2,9), (3,5), (4,4), (7,3), (25,2)]]),
  (1980, [[(2,5), (4,4), (11,3), (19,2)], [(2,6), (4,4), (6,3), (38,2)], [(2,6), (4,5), (6,3), (26,2)]]),
  (1981, [[(2,5), (5,4), (10,3), (18,2)], [(2,7), (3,4), (11,3), (21,2)], [(2,7), (3,5), (4,4), (9,3), (25,2)]]),
  (1982, [[(2,9), (4,4), (5,3), (33,2)], [(3,5), (6,4), (7,3), (10,2)], [(1,6), (2,5), (5,4), (10,3), (18,2)]]),
  (1983, [[(2,6), (3,5), (10,3), (26,2)], [(2,8), (3,4), (5,3), (39,2)], [(2,8), (3,5), (10,3), (22,2)]]),
  (1984, [[(2,5), (6,4), (8,3), (12,2)], [(2,6), (3,5), (4,4), (5,3), (36,2)], [(2,7), (3,6), (7,3), (28,2)]]),
  (1985, [[(2,5), (12,3), (15,2)], [(2,6), (3,5), (5,4), (9,3), (18,2)], [(2,6), (5,4), (8,3), (28,2)]]),
  (1986, [[(2,5), (9,3), (35,2)], [(2,6), (3,4), (10,3), (29,2)], [(2,6), (4,5), (9,3), (13,2)]]),
  (1987, [[(2,7), (3,6), (5,4), (6,3), (17,2)], [(2,8), (4,4), (11,3), (12,2)], [(2,8), (11,3), (20,2)]]),
  (1988, [[(2,5), (5,4), (11,3)], [(2,5), (8,3), (38,2)], [(2,5), (11,3), (25,2)]]),
  (1989, [[(2,6), (3,5), (5,4), (6,3), (29,2)], [(3,5), (5,4), (10,3), (11,2)], [(1,6), (2,5), (5,4), (11,3)]]),
  (1990, [[(2,4), (5,3), (43,2)], [(2,10), (5,3), (29,2)], [(4,5), (5,3), (29,2)]]),
  (1991, [[(2,7), (3,5), (6,4), (18,2)], [(2,7), (3,5), (11,3), (17,2)], [(2,8), (3,5), (6,4), (14,2)]]),
  (1992, [[(2,6), (6,4), (7,3), (17,2)], [(2,7), (3,5), (5,4), (8,3), (22,2)], [(2,7), (6,4), (7,3), (15,2)]]),
  (1993, [[(2,5), (10,3), (31,2)], [(2,6), (4,5), (5,4), (6,3), (8,2)], [(2,6), (5,4), (7,3), (31,2)]]),
  (1994, [[(2,5), (3,4), (8,3), (37,2)], [(2,6), (3,4), (43,2)], [(2,6), (5,4), (6,3), (33,2)]]),
  (1995, [[(2,5), (3,3), (44,2)], [(2,5), (6,4), (7,3), (18,2)], [(2,6), (3,5), (4,4), (7,3), (33,2)]]),
  (1996, [[(2,4), (6,3), (42,2)], [(2,6), (4,4), (10,3), (26,2)], [(2,7), (3,4), (7,3), (38,2)]]),
  (1997, [[(2,6), (3,5), (9,3), (31,2)], [(2,6), (4,5), (5,3), (28,2)], [(2,8), (3,4), (6,3), (38,2)]]),
  (1998, [[(2,5), (3,4), (9,3), (34,2)], [(2,8), (3,5), (4,4), (7,3), (30,2)], [(2,8), (3,5), (7,3), (34,2)]]),
  (1999, [[(2,6), (3,5), (11,3), (19,2)], [(2,7), (3,5), (4,4), (6,3), (34,2)], [(2,8), (3,5), (11,3), (13,2)]]),
  (2000, [[(2,4), (12,3), (16,2)], [(2,5), (4,4), (7,3), (37,2)], [(2,6), (4,5), (8,3), (20,2)]]),
  (2001, [[(2,6), (4,4), (41,2)], [(2,7), (3,6), (10,3), (12,2)], [(2,8), (3,4), (4,3), (40,2)]]),
  (2002, [[(2,5), (3,4), (5,3), (42,2)], [(2,6), (4,5), (5,4), (17,2)], [(2,7), (3,6), (4,5), (11,2)]]),
  (2003, [[(2,6), (3,5), (6,4), (20,2)], [(2,8), (3,6), (9,3), (17,2)], [(2,10), (3,4), (9,3), (13,2)]]),
  (2004, [[(2,5), (6,4), (26,2)], [(2,6), (3,5), (4,4), (6,3), (35,2)], [(2,6), (3,5), (4,4), (10,3), (21,2)]]),
  (2005, [[(2,6), (3,4), (11,3), (23,2)], [(2,7), (3,6), (4,4), (6,3), (26,2)], [(2,8), (3,4), (8,3), (34,2)]]),
  (2006, [[(2,5), (5,3), (43,2)], [(2,7), (3,6), (4,5), (5,3)], [(2,7), (3,6), (5,3), (32,2)]]),
  (2007, [[(2,6), (3,5), (4,4), (38,2)], [(2,6), (4,5), (7,3), (24,2)], [(2,6), (7,3), (40,2)]]),
  (2008, [[(2,8), (5,4), (7,3), (28,2)], [(2,9), (4,4), (6,3), (32,2)], [(2,9), (4,5), (6,3), (16,2)]]),
  (2009, [[(2,5), (6,4), (8,3), (13,2)], [(2,6), (3,4), (7,3), (39,2)], [(2,7), (4,4), (10,3), (25,2)]]),
  (2010, [[(2,5), (3,4), (6,3), (41,2)], [(2,5), (3,4), (12,3), (13,2)], [(2,5), (5,4), (8,3), (29,2)]]),
  (2011, [[(2,5), (5,4), (9,3), (25,2)], [(2,7), (3,6), (4,4), (9,3), (13,2)], [(2,7), (3,6), (5,4), (23,2)]]),
  (2012, [[(2,5), (6,3), (42,2)], [(2,6), (4,4), (11,3), (19,2)], [(2,8), (3,5), (9,3), (28,2)]]),
  (2013, [[(2,5), (3,4), (10,3), (30,2)], [(2,5), (4,4), (5,3), (40,2)], [(2,6), (4,5), (9,3), (14,2)]]),
  (2014, [[(2,7), (3,5), (5,4), (9,3), (17,2)], [(2,9), (3,4), (5,3), (36,2)], [(2,10), (3,4), (5,3), (28,2)]]),
  (2015, [[(2,7), (3,4), (5,3), (41,2)], [(2,7), (3,5), (5,4), (7,3), (26,2)], [(3,5), (11,3), (21,2)]]),
  (2016, [[(2,4), (4,3), (44,2)], [(2,5), (4,4), (12,3)], [(2,5), (12,3), (16,2)]]),
  (2017, [[(2,5), (4,4), (10,3), (27,2)], [(2,6), (12,3), (15,2)], [(2,7), (3,4), (8,3), (36,2)]]),
  (2018, [[(2,5), (5,4), (10,3), (19,2)], [(2,6), (9,3), (35,2)], [(2,8), (3,4), (41,2)]]),
  (2019, [[(2,5), (4,4), (11,3), (20,2)], [(2,6), (3,5), (7,3), (37,2)], [(1,6), (2,5), (5,4), (10,3), (19,2)]]),
  (2020, [[(2,5), (3,4), (11,3), (24,2)], [(2,6), (3,5), (5,4), (8,3), (24,2)], [(2,6), (5,4), (11,3)]]),
  (2021, [[(2,6), (3,5), (4,4), (9,3), (27,2)], [(2,6), (3,5), (5,4), (33,2)], [(2,7), (3,6), (5,4), (7,3), (14,2)]]),
  (2022, [[(2,6), (3,5), (5,4), (9,3), (19,2)], [(2,7), (3,6), (4,4), (5,3), (28,2)], [(2,7), (3,6), (5,4), (6,3), (18,2)]]),
  (2023, [[(2,4), (11,3), (26,2)], [(2,7), (4,4), (7,3), (36,2)], [(2,7), (6,4), (7,3), (16,2)]]),
  (2024, [[(2,5), (5,4), (7,3), (32,2)], [(2,7), (3,4), (11,3), (22,2)], [(2,7), (4,5), (7,3), (23,2)]]),
  (2025, [[(2,5), (4,4), (6,3), (39,2)], [(2,5), (4,4), (8,3), (35,2)], [(2,6), (10,3), (31,2)]]),
  (2026, [[(2,5), (3,4), (4,3), (43,2)], [(2,5), (5,4), (37,2)], [(2,6), (3,4), (8,3), (37,2)]]),
  (2027, [[(2,6), (3,3), (44,2)], [(2,6), (3,5), (6,4), (7,3), (9,2)], [(2,6), (6,4), (7,3), (18,2)]]),
  (2028, [[(2,7), (3,5), (6,4), (19,2)], [(2,7), (10,3), (30,2)], [(2,8), (3,5), (10,3), (23,2)]]),
  (2029, [[(2,5), (5,4), (6,3), (34,2)], [(2,6), (4,5), (5,4), (6,3), (10,2)], [(2,8), (3,4), (11,3), (19,2)]]),
  (2030, [[(2,6), (3,4), (9,3), (34,2)], [(2,7), (4,4), (5,3), (39,2)], [(2,8), (4,5), (5,3), (25,2)]]),
  (2031, [[(2,7), (3,5), (6,3), (38,2)], [(1,7), (2,6), (3,4), (9,3), (34,2)], [(1,8), (2,7), (4,4), (5,3), (39,2)]]),
  (2032, [[(2,5), (4,3), (44,2)], [(2,5), (6,4), (7,3), (19,2)], [(2,6), (3,5), (5,3), (40,2)]]),
  (2033, [[(2,3), (45,2)], [(2,4), (12,3), (17,2)], [(2,6), (4,5), (6,3), (27,2)]]),
  (2034, [[(2,6), (3,4), (5,3), (42,2)], [(2,7), (3,6), (6,3), (31,2)], [(2,8), (3,6), (4,5), (5,2)]]),
  (2035, [[(2,6), (3,5), (12,3)], [(2,7), (3,5), (4,3), (40,2)], [(2,7), (11,3), (24,2)]]),
  (2036, [[(2,5), (6,4), (8,3), (14,2)], [(2,6), (3,5), (4,4), (8,3), (31,2)], [(2,6), (3,5), (10,3), (27,2)]]),
  (2037, [[(2,5), (3,4), (12,3), (14,2)], [(2,6), (4,5), (5,4), (18,2)], [(2,7), (3,4), (4,3), (42,2)]]),
  (2038, [[(2,6), (3,5), (4,4), (11,3), (12,2)], [(2,6), (3,5), (11,3), (20,2)], [(2,6), (5,3), (43,2)]]),
  (2039, [[(2,5), (11,3), (26,2)], [(2,7), (3,5), (4,4), (8,3), (30,2)], [(2,7), (3,5), (8,3), (34,2)]]),
  (2040, [[(2,4), (7,3), (41,2)], [(2,4), (10,3), (32,2)], [(2,8), (10,3), (28,2)]]),
  (2041, [[(2,4), (9,3), (36,2)], [(2,4), (45,2)], [(2,5), (4,4), (9,3), (32,2)]]),
  (2042, [[(2,6), (3,4), (6,3), (41,2)], [(2,6), (3,4), (12,3), (13,2)], [(2,6), (4,5), (9,3), (15,2)]]),
  (2043, [[(2,6), (5,4), (9,3), (25,2)], [(2,8), (3,5), (5,4), (7,3), (24,2)], [(2,8), (7,3), (38,2)]]),
  (2044, [[(2,6), (3,5), (6,3), (39,2)], [(2,6), (3,5), (6,4), (21,2)], [(2,6), (3,5), (8,3), (35,2)]]),
  (2045, [[(2,6), (3,4), (10,3), (30,2)], [(2,6), (4,4), (5,3), (40,2)], [(2,7), (3,6), (8,3), (26,2)]]),
  (2046, [[(2,6), (3,5), (6,4), (7,3), (10,2)], [(1,7), (2,6), (3,4), (10,3), (30,2)], [(1,7), (2,6), (4,4), (5,3), (40,2)]]),
  (2047, [[(2,6), (3,5), (4,4), (10,3), (22,2)], [(2,7), (3,5), (10,3), (26,2)], [(2,8), (3,3), (42,2)]]),
  (2048, [[(2,6), (3,5), (5,4), (6,3), (30,2)], [(2,6), (4,4), (12,3)], [(2,6), (12,3), (16,2)]]),
  (2049, [[(2,4), (8,3), (39,2)], [(2,5), (3,4), (44,2)], [(2,5), (12,3), (17,2)]]),
  (2050, [[(2,6), (4,5), (5,4), (6,3), (11,2)], [(2,6), (5,4), (10,3), (19,2)], [(2,7), (3,4), (10,3), (29,2)]]),
  (2051, [[(2,6), (4,4), (11,3), (20,2)], [(2,8), (3,5), (4,4), (8,3), (28,2)], [(2,8), (3,5), (4,4), (36,2)]]),
  (2052, [[(2,5), (4,4), (42,2)], [(2,6), (3,4), (11,3), (24,2)], [(2,6), (3,5), (4,3), (41,2)]]),
  (2053, [[(2,6), (3,5), (5,4), (10,3), (11,2)], [(2,7), (3,5), (5,4), (6,3), (29,2)], [(2,7), (3,6), (10,3), (14,2)]]),
  (2054, [[(2,6), (4,5), (5,3), (29,2)], [(3,6), (5,4), (6,3), (22,2)], [(1,7), (2,6), (3,5), (5,4), (10,3), (11,2)]]),
  (2055, [[(2,7), (3,6), (4,5), (5,3), (7,2)], [(2,8), (3,5), (11,3), (15,2)], [(3,4), (5,3), (43,2)]]),
  (2056, [[(2,5), (3,4), (7,3), (40,2)], [(2,5), (7,3), (41,2)], [(2,5), (10,3), (32,2)]]),
  (2057, [[(2,5), (5,4), (10,3), (20,2)], [(2,5), (6,4), (9,3)], [(2,5), (6,4), (27,2)]]),
  (2058, [[(2,6), (3,4), (4,3), (43,2)], [(2,6), (5,4), (37,2)], [(2,7), (3,4), (43,2)]]),
  (2059, [[(2,6), (3,5), (5,4), (7,3), (28,2)], [(2,7), (3,5), (4,4), (7,3), (33,2)], [(2,7), (3,6), (5,4), (6,3), (19,2)]]),
  (2060, [[(2,5), (4,4), (11,3), (21,2)], [(2,6), (3,5), (9,3), (32,2)], [(2,7), (4,4), (10,3), (26,2)]]),
  (2061, [[(2,6), (3,5), (5,4), (9,3), (20,2)], [(2,6), (5,4), (6,3), (34,2)], [(2,7), (3,5), (9,3), (31,2)]]),
  (2062, [[(2,5), (5,4), (9,3), (26,2)], [(2,6), (3,5), (4,4), (7,3), (34,2)], [(2,8), (3,4), (5,3), (40,2)]]),
  (2063, [[(2,6), (3,5), (4,4), (11,3), (13,2)], [(2,7), (3,5), (11,3), (19,2)], [(2,9), (3,6), (4,4), (5,3), (21,2)]]),
  (2064, [[(2,6), (4,3), (44,2)], [(2,6), (6,4), (7,3), (19,2)], [(2,7), (4,5), (8,3), (20,2)]]),
  (2065, [[(2,5), (6,4), (8,3), (15,2)], [(2,5), (8,3), (39,2)], [(2,7), (4,4), (41,2)]]),
  (2066, [[(2,5), (3,4), (12,3), (15,2)], [(2,7), (3,6), (4,4), (8,3), (21,2)], [(2,7), (4,5), (5,4), (17,2)]]),
  (2067, [[(2,5), (3,4), (9,3), (35,2)], [(2,6), (3,5), (6,4), (7,3), (11,2)], [(2,7), (3,5), (6,4), (20,2)]]),
  (2068, [[(2,4), (3,3), (45,2)], [(2,4), (12,3), (18,2)], [(2,6), (6,4), (8,3), (14,2)]]),
  (2069, [[(2,5), (3,4), (8,3), (38,2)], [(2,5), (3,4), (11,3), (25,2)], [(2,5), (5,4), (8,3), (30,2)]]),
  (2070, [[(2,7), (3,6), (4,5), (5,3), (8,2)], [(2,7), (3,6), (9,3), (22,2)], [(2,8), (3,6), (4,4), (9,3), (10,2)]]),
  (2071, [[(2,5), (6,4), (7,3), (20,2)], [(2,6), (3,5), (42,2)], [(2,6), (11,3), (26,2)]]),
  (2072, [[(2,5), (4,4), (10,3), (28,2)], [(2,8), (4,5), (6,3), (24,2)], [(2,8), (6,3), (40,2)]]),
  (2073, [[(2,6), (4,4), (9,3), (32,2)], [(2,6), (4,5), (5,4), (6,3), (12,2)], [(2,6), (4,5), (9,3), (16,2)]]),
  (2074, [[(2,5), (3,4), (10,3), (31,2)], [(2,6), (4,5), (5,4), (19,2)], [(2,7), (3,5), (6,4), (7,3), (8,2)]]),
  (2075, [[(2,5), (4,4), (7,3), (38,2)], [(2,6), (3,5), (4,4), (6,3), (36,2)], [(2,7), (3,6), (5,4), (8,3), (9,2)]]),
  (2076, [[(2,4), (11,3), (27,2)], [(2,6), (3,5), (4,4), (9,3), (28,2)], [(2,6), (3,5), (5,4), (10,3), (12,2)]]),
  (2077, [[(2,4), (5,3), (44,2)], [(2,7), (3,6), (4,3), (34,2)], [(2,7), (3,6), (4,5), (14,2)]]),
  (2078, [[(2,8), (3,5), (5,4), (9,3), (15,2)], [(3,5), (6,4), (7,3), (14,2)], [(1,5), (2,4), (5,3), (44,2)]]),
  (2079, [[(2,6), (3,5), (11,3), (21,2)], [(2,7), (3,6), (4,4), (5,3), (29,2)], [(2,8), (3,5), (4,4), (10,3), (18,2)]]),
  (2080, [[(2,7), (6,4), (8,3), (12,2)], [(2,8), (4,4), (7,3), (35,2)], [(2,9), (3,5), (5,4), (6,3), (22,2)]]),
  (2081, [[(2,4), (6,3), (43,2)], [(2,6), (3,4), (44,2)], [(2,6), (12,3), (17,2)]]),
  (2082, [[(2,7), (3,6), (10,3), (15,2)], [(2,7), (3,6), (35,2)], [(2,7), (9,3), (35,2)]]),
  (2083, [[(2,7), (3,5), (7,3), (37,2)], [(2,9), (3,5), (4,4), (7,3), (27,2)], [(3,6), (5,4), (9,3)]]),
  (2084, [[(2,5), (3,3), (45,2)], [(2,5), (12,3), (18,2)], [(2,6), (3,5), (4,4), (39,2)]]),
  (2085, [[(2,7), (3,5), (4,4), (9,3), (27,2)], [(2,7), (3,5), (5,4), (33,2)], [(2,8), (3,5), (5,4), (31,2)]]),
  (2086, [[(2,7), (3,5), (5,4), (9,3), (19,2)], [(2,8), (3,5), (4,4), (11,3)], [(2,8), (3,5), (11,3), (16,2)]]),
  (2087, [[(2,5), (3,4), (5,3), (43,2)], [(2,6), (3,5), (6,4), (22,2)], [(2,7), (3,6), (4,5), (5,3), (9,2)]]),
  (2088, [[(2,6), (3,4), (7,3), (40,2)], [(2,6), (3,5), (5,4), (34,2)], [(2,6), (4,5), (6,3), (28,2)]]),
  (2089, [[(2,5), (5,4), (7,3), (33,2)], [(2,6), (5,4), (10,3), (20,2)], [(2,6), (6,4), (9,3)]]),
  (2090, [[(2,6), (3,5), (4,4), (11,3), (14,2)], [(2,6), (3,5), (6,4), (7,3), (12,2)], [(2,7), (3,4), (8,3), (37,2)]]),
  (2091, [[(2,6), (3,5), (10,3), (28,2)], [(2,7), (3,3), (44,2)], [(2,7), (3,5), (6,4), (7,3), (9,2)]]),
  (2092, [[(2,5), (11,3), (27,2)], [(2,6), (3,5), (4,4), (10,3), (23,2)], [(2,6), (4,4), (11,3), (21,2)]]),
  (2093, [[(2,5), (3,4), (6,3), (42,2)], [(2,5), (5,3), (44,2)], [(2,7), (4,5), (5,4), (6,3), (10,2)]]),
  (2094, [[(2,5), (4,4), (5,3), (41,2)], [(2,6), (3,5), (7,3), (38,2)], [(2,6), (5,4), (9,3), (26,2)]]),
  (2095, [[(2,8), (3,6), (4,4), (5,3), (27,2)], [(2,9), (3,6), (5,3), (27,2)], [(1,6), (2,5), (4,4), (5,3), (41,2)]]),
  (2096, [[(2,5), (4,4), (8,3), (36,2)], [(2,5), (6,4), (8,3), (16,2)], [(2,7), (3,5), (5,3), (40,2)]]),
  (2097, [[(2,5), (3,4), (12,3), (16,2)], [(2,5), (6,3), (43,2)], [(2,6), (6,4), (8,3), (15,2)]]),
  (2098, [[(2,5), (5,4), (6,3), (35,2)], [(2,5), (5,4), (10,3), (21,2)], [(2,6), (3,4), (12,3), (15,2)]]),
  (2099, [[(2,6), (3,4), (9,3), (35,2)], [(2,6), (3,5), (4,4), (8,3), (32,2)], [(2,7), (3,5), (12,3)]]),
  (2100, [[(2,7), (3,5), (4,4), (8,3), (31,2)], [(2,7), (3,5), (10,3), (27,2)], [(2,7), (3,6), (7,3), (30,2)]]),
  (2101, [[(2,5), (5,4), (38,2)], [(2,6), (3,4), (8,3), (38,2)], [(2,6), (3,4), (11,3), (25,2)]]),
  (2102, [[(2,6), (3,5), (5,4), (9,3), (21,2)], [(2,7), (3,5), (4,4), (11,3), (12,2)], [(2,7), (3,5), (11,3), (20,2)]]),
  (2103, [[(2,5), (4,4), (11,3), (22,2)], [(2,6), (6,4), (7,3), (20,2)], [(2,10), (3,5), (8,3), (18,2)]]),
  (2104, [[(2,5), (4,4), (6,3), (40,2)], [(2,6), (4,4), (10,3), (28,2)], [(2,9), (4,5), (7,3), (15,2)]]),
  (2105, [[(2,4), (4,3), (45,2)], [(2,4), (10,3), (33,2)], [(2,4), (12,3), (19,2)]]),
  (2106, [[(2,5), (4,4), (9,3), (33,2)], [(2,6), (3,4), (10,3), (31,2)], [(2,6), (4,5), (9,3), (17,2)]]),
  (2107, [[(2,6), (4,4), (7,3), (38,2)], [(2,6), (4,5), (7,3), (26,2)], [(2,7), (3,6), (5,4), (25,2)]]),
  (2108, [[(2,7), (3,5), (6,3), (39,2)], [(2,7), (3,5), (6,4), (21,2)], [(2,7), (3,5), (8,3), (35,2)]]),
  (2109, [[(2,6), (3,5), (5,4), (6,3), (31,2)], [(2,7), (3,4), (10,3), (30,2)], [(2,7), (3,6), (4,4), (8,3), (22,2)]]),
  (2110, [[(2,7), (3,5), (6,4), (7,3), (10,2)], [(2,10), (5,3), (31,2)], [(4,5), (5,3), (31,2)]]),
  (2111, [[(2,7), (3,5), (4,4), (10,3), (22,2)], [(2,11), (3,3), (6,2)], [(3,5), (5,4), (7,3), (30,2)]]),
  (2112, [[(2,5), (6,4), (7,3), (21,2)], [(2,5), (6,4), (28,2)], [(2,6), (4,5), (32,2)]]),
  (2113, [[(2,5), (3,4), (4,3), (44,2)], [(2,6), (3,5), (5,3), (41,2)], [(2,6), (4,5), (5,3), (30,2)]]),
  (2114, [[(2,4), (9,3), (37,2)], [(2,7), (3,6), (5,4), (7,3), (17,2)], [(2,7), (4,5), (5,4), (6,3), (11,2)]]),
  (2115, [[(2,5), (5,4), (9,3), (27,2)], [(2,6), (3,5), (6,4), (7,3), (13,2)], [(2,6), (3,5), (6,4), (8,3)]]),
  (2116, [[(2,6), (3,3), (45,2)], [(2,6), (3,5), (5,4), (7,3), (29,2)], [(2,6), (12,3), (18,2)]]),
  (2117, [[(2,7), (3,5), (5,4), (10,3), (11,2)], [(2,9), (3,5), (5,4), (8,3), (15,2)], [(2,10), (3,5), (5,4), (15,2)]]),
  (2118, [[(2,7), (4,5), (5,3), (29,2)], [(2,9), (4,4), (5,3), (35,2)], [(1,8), (2,7), (3,5), (5,4), (10,3), (11,2)]]),
  (2119, [[(2,6), (3,4), (5,3), (43,2)], [(2,6), (3,5), (4,4), (11,3), (15,2)], [(2,8), (3,5), (6,4), (18,2)]]),
  (2120, [[(2,5), (3,4), (11,3), (26,2)], [(2,6), (3,5), (5,4), (8,3), (26,2)], [(2,6), (4,5), (5,4), (7,3), (8,2)]]),
  (2121, [[(2,5), (4,3), (45,2)], [(2,5), (10,3), (33,2)], [(2,5), (12,3), (19,2)]]),
  (2122, [[(2,6), (3,5), (11,3), (22,2)], [(2,7), (3,4), (4,3), (43,2)], [(2,7), (5,4), (37,2)]]),
  (2123, [[(2,4), (7,3), (42,2)], [(2,6), (3,5), (6,3), (40,2)], [(2,7), (3,5), (5,4), (7,3), (28,2)]]),
  (2124, [[(2,3), (46,2)], [(2,6), (11,3), (27,2)], [(2,7), (3,5), (9,3), (32,2)]]),
  (2125, [[(2,6), (3,4), (6,3), (42,2)], [(2,6), (3,5), (9,3), (33,2)], [(2,6), (4,5), (5,4), (6,3), (14,2)]]),
  (2126, [[(2,6), (4,4), (5,3), (41,2)], [(2,7), (3,5), (4,4), (7,3), (34,2)], [(3,5), (5,4), (9,3), (23,2)]]),
  (2127, [[(2,7), (3,5), (4,4), (11,3), (13,2)], [(2,7), (3,6), (4,5), (5,3), (11,2)], [(2,8), (3,5), (4,4), (6,3), (34,2)]]),
  (2128, [[(2,4), (8,3), (40,2)], [(2,6), (3,5), (5,4), (10,3), (14,2)], [(2,6), (4,4), (8,3), (36,2)]]),
  (2129, [[(2,5), (4,4), (10,3), (29,2)], [(2,5), (6,4), (8,3), (17,2)], [(2,6), (3,4), (12,3), (16,2)]]),
  (2130, [[(2,5), (3,4), (12,3), (17,2)], [(2,5), (5,4), (8,3), (31,2)], [(2,5), (9,3), (37,2)]]),
  (2131, [[(2,4), (11,3), (28,2)], [(2,6), (3,5), (4,4), (7,3), (35,2)], [(2,7), (3,5), (6,4), (7,3), (11,2)]]),
  (2132, [[(2,4), (46,2)], [(2,5), (5,4), (11,3), (12,2)], [(2,6), (3,5), (4,4), (5,3), (38,2)]]),
  (2133, [[(2,6), (3,5), (4,4), (9,3), (29,2)], [(2,6), (5,4), (38,2)], [(2,7), (3,4), (12,3), (14,2)]]),
  (2134, [[(2,8), (3,6), (4,5), (5,3)], [(2,8), (3,6), (5,3), (32,2)], [(2,8), (4,5), (5,3), (27,2)]]),
  (2135, [[(2,6), (3,5), (4,3), (42,2)], [(2,6), (4,4), (11,3), (22,2)], [(2,7), (3,5), (42,2)]]),
  (2136, [[(2,6), (4,4), (6,3), (40,2)], [(2,10), (5,4), (7,3), (12,2)], [(4,5), (5,4), (7,3), (12,2)]]),
  (2137, [[(2,5), (3,4), (7,3), (41,2)], [(2,5), (3,4), (10,3), (32,2)], [(2,5), (4,4), (43,2)]]),
  (2138, [[(2,5), (3,4), (9,3), (36,2)], [(2,5), (3,4), (45,2)], [(2,6), (4,4), (9,3), (33,2)]]),
  (2139, [[(2,5), (7,3), (42,2)], [(2,6), (3,5), (4,4), (10,3), (24,2)], [(2,7), (3,5), (4,4), (6,3), (36,2)]]),
  (2140, [[(2,7), (3,5), (4,4), (9,3), (28,2)], [(2,7), (3,5), (5,4), (10,3), (12,2)], [(2,9), (3,5), (4,4), (9,3), (20,2)]]),
  (2141, [[(2,5), (5,4), (10,3), (22,2)], [(2,6), (4,5), (9,3), (18,2)], [(2,8), (3,6), (4,4), (30,2)]]),
  (2142, [[(2,6), (3,5), (6,4), (7,3), (14,2)], [(2,8), (3,5), (5,4), (9,3), (17,2)], [(3,4), (5,3), (44,2)]]),
  (2143, [[(2,7), (3,5), (11,3), (21,2)], [(2,8), (3,4), (5,3), (41,2)], [(2,8), (3,5), (5,4), (7,3), (26,2)]]),
  (2144, [[(2,4), (12,3), (20,2)], [(2,5), (8,3), (40,2)], [(2,6), (6,4), (7,3), (21,2)]]),
  (2145, [[(2,6), (3,4), (4,3), (44,2)], [(2,6), (3,5), (5,4), (9,3), (22,2)], [(2,6), (4,5), (6,3), (29,2)]]),
  (2146, [[(2,5), (3,4), (8,3), (39,2)], [(2,7), (3,6), (4,3), (35,2)], [(2,7), (3,6), (4,5), (6,3), (7,2)]]),
  (2147, [[(2,5), (11,3), (28,2)], [(2,6), (5,4), (9,3), (27,2)], [(1,6), (2,5), (3,4), (8,3), (39,2)]]),
  (2148, [[(2,5), (4,4), (11,3), (23,2)], [(2,5), (46,2)], [(2,6), (3,5), (4,4), (6,3), (37,2)]]),
  (2149, [[(2,7), (3,6), (5,4), (7,3), (18,2)], [(2,8), (3,6), (5,4), (7,3), (14,2)], [(2,9), (3,4), (11,3), (15,2)]]),
  (2150, [[(2,6), (3,5), (4,4), (11,3), (16,2)], [(2,7), (3,6), (4,5), (5,3), (12,2)], [(2,8), (3,6), (4,4), (5,3), (28,2)]]),
  (2151, [[(2,7), (3,5), (6,4), (22,2)], [(2,8), (4,4), (7,3), (36,2)], [(2,8), (6,4), (7,3), (16,2)]]),
  (2152, [[(2,5), (4,4), (7,3), (39,2)], [(2,6), (3,4), (11,3), (26,2)], [(2,7), (3,4), (7,3), (40,2)]]),
  (2153, [[(2,6), (4,3), (45,2)], [(2,6), (10,3), (33,2)], [(2,6), (12,3), (19,2)]]),
  (2154, [[(2,6), (4,5), (5,4), (6,3), (15,2)], [(2,6), (4,5), (5,4), (21,2)], [(2,7), (3,5), (4,4), (11,3), (14,2)]]),
  (2155, [[(2,5), (6,4), (7,3), (22,2)], [(2,7), (3,5), (10,3), (28,2)], [(2,8), (3,4), (9,3), (33,2)]]),
  (2156, [[(2,5), (5,4), (7,3), (34,2)], [(2,6), (3,5), (43,2)], [(2,6), (4,5), (5,4), (7,3), (10,2)]]),
  (2157, [[(2,5), (5,4), (11,3), (13,2)], [(2,5), (6,4), (9,3), (10,2)], [(2,6), (3,5), (5,4), (10,3), (15,2)]]),
  (2158, [[(2,7), (3,5), (7,3), (38,2)], [(2,7), (3,6), (5,4), (26,2)], [(2,7), (5,4), (9,3), (26,2)]]),
  (2159, [[(2,4), (3,3), (46,2)], [(2,8), (3,5), (6,3), (38,2)], [(2,10), (3,5), (6,3), (26,2)]]),
  (2160, [[(2,5), (12,3), (20,2)], [(2,6), (4,5), (7,3), (27,2)], [(2,8), (3,5), (4,4), (9,3), (26,2)]]),
  (2161, [[(2,6), (4,4), (10,3), (29,2)], [(2,6), (6,4), (8,3), (17,2)], [(2,7), (3,6), (4,5), (6,3), (8,2)]]),
  (2162, [[(2,6), (3,4), (12,3), (17,2)], [(2,6), (5,4), (8,3), (31,2)], [(2,6), (9,3), (37,2)]]),
  (2163, [[(2,6), (3,5), (4,4), (40,2)], [(2,7), (3,4), (9,3), (35,2)], [(2,7), (3,5), (4,4), (8,3), (32,2)]]),
  (2164, [[(2,5), (6,4), (8,3), (18,2)], [(2,6), (3,5), (4,4), (8,3), (33,2)], [(2,6), (5,4), (11,3), (12,2)]]),
  (2165, [[(2,5), (3,4), (12,3), (18,2)], [(2,7), (3,4), (8,3), (38,2)], [(2,7), (3,4), (11,3), (25,2)]]),
  (2166, [[(2,4), (5,3), (45,2)], [(2,7), (3,5), (5,4), (9,3), (21,2)], [(2,7), (3,6), (4,4), (9,3), (18,2)]]),
  (2167, [[(2,6), (3,5), (11,3), (23,2)], [(2,7), (6,4), (7,3), (20,2)], [(2,8), (3,5), (4,4), (8,3), (30,2)]]),
  (2168, [[(2,4), (6,3), (44,2)], [(2,7), (4,4), (10,3), (28,2)], [(2,9), (4,4), (10,3), (20,2)]]),
  (2169, [[(2,5), (4,4), (8,3), (37,2)], [(2,5), (5,4), (6,3), (36,2)], [(2,5), (6,4), (29,2)]]),
  (2170, [[(2,5), (5,4), (9,3), (28,2)], [(2,6), (3,4), (9,3), (36,2)], [(2,6), (3,4), (45,2)]]),
  (2171, [[(2,6), (3,5), (6,4), (7,3), (15,2)], [(2,6), (3,5), (7,3), (39,2)], [(2,6), (7,3), (42,2)]]),
  (2172, [[(2,4), (10,3), (34,2)], [(2,6), (3,5), (5,4), (6,3), (32,2)], [(2,8), (4,4), (6,3), (38,2)]]),
  (2173, [[(2,5), (3,4), (11,3), (27,2)], [(2,5), (4,4), (9,3), (34,2)], [(2,6), (3,5), (5,4), (8,3), (27,2)]]),
  (2174, [[(2,5), (3,4), (5,3), (44,2)], [(2,6), (4,5), (5,3), (31,2)], [(1,6), (2,5), (3,4), (11,3), (27,2)]]),
  (2175, [[(2,5), (3,3), (46,2)], [(2,6), (3,5), (5,4), (7,3), (30,2)], [(2,7), (3,6), (4,5), (5,3), (13,2)]]),
  (2176, [[(2,6), (4,5), (8,3), (24,2)], [(2,6), (8,3), (40,2)], [(2,7), (4,5), (32,2)]]),
  (2177, [[(2,5), (4,4), (5,3), (42,2)], [(2,6), (4,5), (5,4), (7,3), (11,2)], [(2,6), (4,5), (33,2)]]),
  (2178, [[(2,5), (3,4), (6,3), (43,2)], [(2,5), (5,4), (39,2)], [(2,5), (6,4), (9,3), (11,2)]]),
  (2179, [[(2,6), (3,5), (6,4), (24,2)], [(2,6), (11,3), (28,2)], [(2,7), (3,5), (6,4), (7,3), (13,2)]]),
  (2180, [[(2,6), (4,4), (11,3), (23,2)], [(2,6), (46,2)], [(2,7), (3,3), (45,2)]]),
  (2181, [[(2,7), (3,6), (10,3), (18,2)], [(2,8), (3,5), (5,4), (6,3), (29,2)], [(2,8), (3,6), (10,3), (14,2)]]),
  (2182, [[(2,5), (5,3), (45,2)], [(2,7), (3,6), (5,4), (6,3), (22,2)], [(2,9), (3,6), (5,4), (6,3), (10,2)]]),
  (2183, [[(2,6), (3,5), (4,4), (11,3), (17,2)], [(2,7), (3,4), (5,3), (43,2)], [(2,7), (3,5), (4,4), (11,3), (15,2)]]),
  (2184, [[(2,5), (5,4), (11,3), (14,2)], [(2,5), (6,3), (44,2)], [(2,6), (4,4), (7,3), (39,2)]]),
  (2185, [[(2,4), (12,3), (21,2)], [(2,5), (4,4), (6,3), (41,2)], [(2,5), (4,4), (12,3), (13,2)]]),
  (2186, [[(2,5), (5,4), (10,3), (23,2)], [(2,7), (3,5), (11,3), (22,2)], [(2,7), (3,6), (5,4), (7,3), (19,2)]]),
  (2187, [[(2,6), (6,4), (7,3), (22,2)], [(2,7), (3,5), (6,3), (40,2)], [(2,8), (3,5), (4,4), (7,3), (33,2)]]),
  (2188, [[(2,4), (11,3), (29,2)], [(2,5), (4,4), (10,3), (30,2)], [(2,5), (10,3), (34,2)]]),
  (2189, [[(2,4), (9,3), (38,2)], [(2,6), (5,4), (11,3), (13,2)], [(2,6), (6,4), (9,3), (10,2)]]),
  (2190, [[(2,6), (3,5), (5,4), (9,3), (23,2)], [(2,7), (3,6), (5,4), (8,3), (14,2)], [(2,7), (4,4), (5,3), (41,2)]]),
  (2191, [[(2,8), (3,5), (11,3), (19,2)], [(2,10), (3,4), (5,3), (31,2)], [(3,5), (4,4), (11,3), (19,2)]]),
  (2192, [[(2,6), (3,5), (4,4), (9,3), (30,2)], [(2,6), (3,5), (9,3), (34,2)], [(2,6), (12,3), (20,2)]]),
  (2193, [[(2,5), (5,4), (8,3), (32,2)], [(2,7), (3,4), (12,3), (16,2)], [(2,7), (4,5), (8,3), (23,2)]]),
  (2194, [[(2,7), (5,4), (6,3), (35,2)], [(2,7), (5,4), (10,3), (21,2)], [(2,8), (3,6), (4,4), (8,3), (21,2)]]),
  (2195, [[(2,5), (4,4), (11,3), (24,2)], [(2,7), (3,5), (4,4), (7,3), (35,2)], [(2,8), (3,5), (6,4), (20,2)]]),
  (2196, [[(2,4), (4,3), (46,2)], [(2,6), (3,5), (5,3), (42,2)], [(2,6), (3,5), (6,4), (8,3), (9,2)]]),
  (2197, [[(2,6), (3,4), (12,3), (18,2)], [(2,6), (4,5), (5,4), (22,2)], [(2,7), (3,5), (4,4), (9,3), (29,2)]]),
  (2198, [[(2,8), (3,6), (4,5), (5,3), (8,2)], [(2,8), (3,6), (9,3), (22,2)], [(2,9), (3,6), (4,4), (5,3), (24,2)]]),
  (2199, [[(2,7), (3,5), (4,3), (42,2)], [(2,7), (3,6), (4,4), (5,3), (31,2)], [(2,7), (4,4), (11,3), (22,2)]]),
  (2200, [[(2,5), (6,4), (7,3), (23,2)], [(2,6), (4,5), (5,4), (7,3), (12,2)], [(2,7), (4,4), (6,3), (40,2)]]),
  (2201, [[(2,5), (6,4), (8,3), (19,2)], [(2,5), (6,4), (9,3), (12,2)], [(2,5), (12,3), (21,2)]]),
  (2202, [[(2,5), (3,4), (4,3), (45,2)], [(2,5), (3,4), (10,3), (33,2)], [(2,5), (3,4), (12,3), (19,2)]]),
  (2203, [[(2,7), (3,5), (4,4), (10,3), (24,2)], [(2,7), (3,6), (4,4), (9,3), (19,2)], [(2,8), (3,6), (5,4), (8,3), (9,2)]]),
  (2204, [[(2,5), (11,3), (29,2)], [(2,6), (3,5), (6,3), (41,2)], [(2,6), (3,5), (12,3), (13,2)]]),
  (2205, [[(2,5), (9,3), (38,2)], [(2,6), (3,4), (11,3), (27,2)], [(2,6), (4,4), (9,3), (34,2)]]),
  (2206, [[(2,6), (3,4), (5,3), (44,2)], [(2,7), (3,5), (6,4), (7,3), (14,2)], [(3,5), (6,4), (7,3), (18,2)]]),
  (2207, [[(2,6), (3,3), (46,2)], [(2,6), (3,5), (10,3), (30,2)], [(2,7), (3,6), (5,3), (35,2)]]),
  (2208, [[(2,4), (7,3), (43,2)], [(2,7), (6,4), (7,3), (21,2)], [(2,7), (6,4), (28,2)]]),
  (2209, [[(2,4), (8,3), (41,2)], [(2,6), (3,5), (4,4), (5,3), (39,2)], [(2,6), (4,4), (5,3), (42,2)]]),
  (2210, [[(2,6), (3,4), (6,3), (43,2)], [(2,6), (5,4), (39,2)], [(2,6), (6,4), (9,3), (11,2)]]),
  (2211, [[(2,5), (3,4), (9,3), (37,2)], [(2,7), (3,6), (5,4), (9,3)], [(2,7), (3,6), (5,4), (27,2)]]),
  (2212, [[(2,5), (4,3), (46,2)], [(2,5), (4,4), (12,3), (14,2)], [(2,7), (3,5), (4,4), (6,3), (37,2)]]),
  (2213, [[(2,4), (13,3)], [(2,5), (5,4), (11,3), (15,2)], [(2,8), (3,5), (4,4), (9,3), (27,2)]]),
  (2214, [[(2,6), (3,5), (11,3), (24,2)], [(2,6), (5,3), (45,2)], [(2,7), (3,5), (4,4), (11,3), (16,2)]]),
  (2215, [[(2,6), (3,5), (6,4), (8,3), (10,2)], [(2,6), (4,5), (7,3), (28,2)], [(2,8), (3,6), (4,5), (5,3), (9,2)]]),
  (2216, [[(2,6), (5,4), (11,3), (14,2)], [(2,6), (6,3), (44,2)], [(2,7), (3,4), (11,3), (26,2)]]),
  (2217, [[(2,3), (47,2)], [(2,6), (4,4), (6,3), (41,2)], [(2,6), (4,4), (12,3), (13,2)]]),
  (2218, [[(2,6), (3,5), (4,4), (11,3), (18,2)], [(2,6), (4,5), (5,4), (6,3), (17,2)], [(2,6), (5,4), (10,3), (23,2)]]),
  (2219, [[(2,7), (3,6), (5,4), (8,3), (15,2)], [(2,8), (3,3), (44,2)], [(2,8), (3,5), (6,4), (7,3), (9,2)]]),
  (2220, [[(2,5), (3,4), (7,3), (42,2)], [(2,6), (3,5), (4,3), (43,2)], [(2,6), (4,4), (10,3), (30,2)]]),
  (2221, [[(2,6), (3,5), (5,4), (10,3), (17,2)], [(2,7), (3,5), (5,4), (10,3), (15,2)], [(2,7), (3,5), (5,4), (35,2)]]),
  (2222, [[(2,8), (3,4), (9,3), (34,2)], [(2,8), (3,6), (5,4), (8,3), (10,2)], [(2,9), (3,4), (9,3), (30,2)]]),
  (2223, [[(2,6), (3,5), (4,4), (6,3), (38,2)], [(2,10), (3,5), (4,4), (6,3), (22,2)], [(3,5), (6,3), (42,2)]]),
  (2224, [[(2,5), (4,4), (44,2)], [(2,5), (7,3), (43,2)], [(2,7), (3,6), (4,5), (7,3)]]),
  (2225, [[(2,4), (47,2)], [(2,5), (3,4), (8,3), (40,2)], [(2,5), (5,4), (7,3), (35,2)]]),
  (2226, [[(2,5), (6,4), (9,3), (13,2)], [(2,7), (3,4), (12,3), (17,2)], [(2,7), (3,6), (37,2)]]),
  (2227, [[(2,5), (5,4), (9,3), (29,2)], [(2,6), (4,4), (11,3), (24,2)], [(2,7), (3,5), (4,4), (40,2)]]),
  (2228, [[(2,4), (12,3), (22,2)], [(2,5), (3,4), (11,3), (28,2)], [(2,5), (6,4), (30,2)]]),
  (2229, [[(2,5), (3,4), (46,2)], [(2,5), (13,3)], [(2,7), (3,6), (4,4), (6,3), (30,2)]]),
  (2230, [[(2,8), (3,5), (4,4), (11,3), (12,2)], [(2,8), (3,5), (11,3), (20,2)], [(2,8), (5,3), (43,2)]]),
  (2231, [[(2,5), (4,4), (7,3), (40,2)], [(2,6), (3,5), (4,4), (8,3), (34,2)], [(2,6), (3,5), (12,3), (14,2)]]),
  (2232, [[(2,6), (4,5), (10,3), (12,2)], [(2,6), (6,4), (7,3), (23,2)], [(2,9), (3,4), (7,3), (36,2)]]),
  (2233, [[(2,5), (5,4), (10,3), (24,2)], [(2,6), (6,4), (8,3), (19,2)], [(2,6), (6,4), (9,3), (12,2)]]),
  (2234, [[(2,6), (3,4), (4,3), (45,2)], [(2,6), (3,4), (10,3), (33,2)], [(2,6), (3,4), (12,3), (19,2)]]),
  (2235, [[(2,6), (3,5), (6,4), (7,3), (17,2)], [(2,7), (3,5), (6,4), (7,3), (15,2)], [(2,7), (3,5), (7,3), (39,2)]]),
  (2236, [[(2,6), (3,5), (5,4), (7,3), (31,2)], [(2,6), (3,5), (6,4), (8,3), (11,2)], [(2,6), (11,3), (29,2)]]),
  (2237, [[(2,6), (3,5), (5,4), (6,3), (33,2)], [(2,6), (3,5), (5,4), (9,3), (24,2)], [(2,6), (4,5), (5,3), (32,2)]]),
  (2238, [[(2,7), (4,5), (5,3), (31,2)], [(2,8), (3,5), (6,4), (7,3), (10,2)], [(2,10), (5,3), (33,2)]]),
  (2239, [[(2,6), (3,5), (4,4), (10,3), (26,2)], [(2,7), (3,5), (5,4), (7,3), (30,2)], [(2,8), (3,5), (4,4), (10,3), (22,2)]]),
  (2240, [[(2,5), (6,4), (8,3), (20,2)], [(2,7), (3,6), (4,4), (7,3), (28,2)], [(2,7), (4,5), (8,3), (24,2)]]),
  (2241, [[(2,4), (10,3), (35,2)], [(2,5), (3,4), (12,3), (20,2)], [(2,5), (4,4), (12,3), (15,2)]]),
  (2242, [[(2,5), (4,4), (9,3), (35,2)], [(2,5), (5,4), (6,3), (37,2)], [(2,6), (4,5), (5,4), (23,2)]]),
  (2243, [[(2,6), (3,4), (9,3), (37,2)], [(2,6), (3,5), (44,2)], [(2,7), (3,5), (6,4), (24,2)]]),
  (2244, [[(2,5), (4,4), (8,3), (38,2)], [(2,5), (4,4), (11,3), (25,2)], [(2,5), (5,4), (11,3), (16,2)]]),
  (2245, [[(2,6), (5,4), (11,3), (15,2)], [(2,8), (3,5), (5,4), (10,3), (11,2)], [(5,4), (11,3), (17,2)]]),
  (2246, [[(2,8), (4,5), (5,3), (29,2)], [(2,10), (4,4), (5,3), (29,2)], [(3,6), (5,4), (6,3), (26,2)]]),
  (2247, [[(2,4), (11,3), (30,2)], [(2,5), (6,4), (7,3), (24,2)], [(2,7), (3,5), (4,4), (11,3), (17,2)]]),
  (2248, [[(2,7), (4,4), (7,3), (39,2)], [(2,8), (4,5), (5,4), (7,3)], [(2,8), (4,5), (7,3), (25,2)]]),
  (2249, [[(2,5), (4,4), (10,3), (31,2)], [(2,7), (4,5), (5,4), (6,3), (16,2)], [(2,8), (3,5), (4,4), (5,3), (37,2)]]),
  (2250, [[(2,6), (3,5), (7,3), (40,2)], [(2,7), (3,6), (4,4), (8,3), (25,2)], [(2,7), (3,6), (5,4), (8,3), (16,2)]]),
  (2251, [[(2,7), (6,4), (7,3), (22,2)], [(2,8), (3,5), (5,4), (7,3), (28,2)], [(2,9), (3,5), (4,4), (6,3), (32,2)]]),
  (2252, [[(2,4), (3,3), (47,2)], [(2,6), (3,4), (7,3), (42,2)], [(2,6), (4,5), (5,4), (7,3), (14,2)]]),
  (2253, [[(2,5), (6,4), (9,3), (14,2)], [(2,6), (3,5), (4,4), (9,3), (31,2)], [(2,6), (4,5), (5,4), (6,3), (18,2)]]),
  (2254, [[(2,7), (3,5), (5,4), (9,3), (23,2)], [(2,8), (3,5), (4,4), (7,3), (34,2)], [(2,9), (3,5), (4,4), (7,3), (30,2)]]),
  (2255, [[(2,6), (3,5), (4,4), (11,3), (19,2)], [(2,8), (3,5), (4,4), (11,3), (13,2)], [(2,8), (3,6), (4,5), (5,3), (11,2)]]),
  (2256, [[(2,6), (3,5), (5,4), (10,3), (18,2)], [(2,6), (4,4), (44,2)], [(2,6), (7,3), (43,2)]]),
  (2257, [[(2,4), (5,3), (46,2)], [(2,4), (6,3), (45,2)], [(2,5), (5,4), (40,2)]]),
  (2258, [[(2,5), (5,4), (8,3), (33,2)], [(2,6), (4,5), (9,3), (21,2)], [(2,6), (6,4), (9,3), (13,2)]]),
  (2259, [[(2,6), (3,5), (6,4), (8,3), (12,2)], [(2,6), (5,4), (9,3), (29,2)], [(2,8), (3,5), (6,4), (7,3), (11,2)]]),
  (2260, [[(2,6), (3,4), (11,3), (28,2)], [(2,6), (3,5), (12,3), (15,2)], [(2,6), (6,4), (30,2)]]),
  (2261, [[(2,6), (3,4), (46,2)], [(2,6), (3,5), (9,3), (35,2)], [(2,6), (13,3)]]),
  (2262, [[(2,5), (4,4), (5,3), (43,2)], [(2,7), (3,6), (4,4), (5,3), (32,2)], [(2,7), (3,6), (4,5), (5,3), (16,2)]]),
  (2263, [[(2,5), (3,4), (5,3), (45,2)], [(2,5), (11,3), (30,2)], [(2,6), (3,5), (5,4), (11,3)]]),
  (2264, [[(2,7), (4,5), (5,4), (7,3), (12,2)], [(2,9), (5,4), (7,3), (28,2)], [(2,10), (4,5), (6,3)]]),
  (2265, [[(2,5), (3,4), (6,3), (44,2)], [(2,6), (4,5), (6,3), (31,2)], [(2,6), (5,4), (10,3), (24,2)]]),
  (2266, [[(2,4), (9,3), (39,2)], [(2,7), (3,5), (4,4), (7,3), (36,2)], [(2,7), (3,5), (6,4), (7,3), (16,2)]]),
  (2267, [[(2,8), (3,5), (4,4), (6,3), (36,2)], [(2,8), (3,6), (5,4), (6,3), (21,2)], [(2,9), (3,5), (4,4), (10,3), (16,2)]]),
  (2268, [[(2,5), (3,3), (47,2)], [(2,5), (4,4), (6,3), (42,2)], [(2,6), (3,5), (10,3), (31,2)]]),
  (2269, [[(2,5), (3,4), (10,3), (34,2)], [(2,7), (3,4), (11,3), (27,2)], [(2,7), (3,6), (4,4), (34,2)]]),
  (2270, [[(2,6), (3,5), (6,4), (7,3), (18,2)], [(2,7), (3,4), (5,3), (44,2)], [(1,6), (2,5), (3,4), (10,3), (34,2)]]),
  (2271, [[(2,7), (3,3), (46,2)], [(2,7), (3,5), (10,3), (30,2)], [(2,8), (3,5), (11,3), (21,2)]]),
  (2272, [[(2,5), (4,4), (12,3), (16,2)], [(2,6), (4,5), (7,3), (29,2)], [(2,6), (6,4), (8,3), (20,2)]]),
  (2273, [[(2,4), (12,3), (23,2)], [(2,5), (5,3), (46,2)], [(2,5), (6,3), (45,2)]]),
  (2274, [[(2,6), (4,4), (9,3), (35,2)], [(2,6), (5,4), (6,3), (37,2)], [(2,7), (3,4), (6,3), (43,2)]]),
  (2275, [[(2,6), (3,5), (4,4), (7,3), (37,2)], [(2,10), (3,4), (9,3), (21,2)], [(1,7), (2,6), (4,4), (9,3), (35,2)]]),
  (2276, [[(2,6), (4,4), (8,3), (38,2)], [(2,6), (4,4), (11,3), (25,2)], [(2,6), (4,5), (8,3), (26,2)]]),
  (2277, [[(2,5), (5,4), (11,3), (17,2)], [(2,8), (3,6), (5,4), (7,3), (18,2)], [(2,10), (3,5), (5,4), (6,3), (13,2)]]),
  (2278, [[(2,7), (3,5), (11,3), (24,2)], [(2,7), (3,6), (5,3), (36,2)], [(2,7), (5,3), (45,2)]]),
  (2279, [[(2,6), (3,5), (6,4), (26,2)], [(2,6), (6,4), (7,3), (24,2)], [(2,7), (3,5), (6,4), (8,3), (10,2)]]),
  (2280, [[(2,7), (5,4), (11,3), (14,2)], [(2,7), (6,3), (44,2)], [(2,8), (3,4), (7,3), (40,2)]]),
  (2281, [[(2,5), (6,4), (8,3), (21,2)], [(2,6), (3,5), (5,3), (43,2)], [(2,6), (4,4), (10,3), (31,2)]]),
  (2282, [[(2,5), (3,4), (12,3), (21,2)], [(2,5), (5,4), (10,3), (25,2)], [(2,5), (6,4), (9,3), (15,2)]]),
  (2283, [[(2,7), (3,6), (4,4), (9,3), (21,2)], [(2,7), (3,6), (5,4), (8,3), (17,2)], [(2,8), (3,5), (10,3), (28,2)]]),
  (2284, [[(2,6), (3,5), (6,4), (8,3), (13,2)], [(2,6), (4,5), (10,3), (14,2)], [(2,7), (3,5), (4,3), (43,2)]]),
  (2285, [[(2,5), (3,4), (11,3), (29,2)], [(2,6), (3,5), (5,4), (8,3), (29,2)], [(2,6), (6,4), (9,3), (14,2)]]),
  (2286, [[(2,5), (3,4), (9,3), (38,2)], [(2,5), (5,4), (9,3), (30,2)], [(2,6), (3,5), (5,4), (9,3), (25,2)]]),
  (2287, [[(2,6), (3,5), (6,3), (42,2)], [(2,7), (3,5), (4,4), (6,3), (38,2)], [(3,7), (4,3), (6,2)]]),
  (2288, [[(2,6), (3,5), (4,4), (5,3), (40,2)], [(2,7), (3,6), (4,5), (7,3), (8,2)], [(1,7), (2,6), (3,5), (6,3), (42,2)]]),
  (2289, [[(2,4), (4,3), (47,2)], [(2,5), (6,4), (31,2)], [(2,5), (12,3), (23,2)]]),
  (2290, [[(2,6), (4,5), (5,4), (6,3), (19,2)], [(2,6), (5,4), (8,3), (33,2)], [(2,7), (3,6), (4,3), (37,2)]]),
  (2291, [[(2,6), (3,5), (4,4), (12,3)], [(2,6), (3,5), (12,3), (16,2)], [(2,7), (4,4), (11,3), (24,2)]]),
  (2292, [[(2,4), (8,3), (42,2)], [(2,6), (3,5), (4,4), (10,3), (27,2)], [(2,7), (3,5), (5,4), (8,3), (28,2)]]),
  (2293, [[(2,5), (3,4), (4,3), (46,2)], [(2,6), (3,5), (5,4), (10,3), (19,2)], [(2,7), (3,6), (4,5), (6,3), (14,2)]]),
  (2294, [[(2,6), (3,5), (4,4), (11,3), (20,2)], [(2,6), (4,4), (5,3), (43,2)], [(2,8), (3,5), (5,4), (9,3), (21,2)]]),
  (2295, [[(2,4), (7,3), (44,2)], [(2,5), (4,4), (11,3), (26,2)], [(2,6), (3,4), (5,3), (45,2)]]),
  (2296, [[(2,5), (5,4), (7,3), (36,2)], [(2,5), (6,4), (7,3), (25,2)], [(2,7), (4,5), (10,3), (12,2)]]),
  (2297, [[(2,6), (3,4), (6,3), (44,2)], [(2,7), (3,6), (4,4), (7,3), (29,2)], [(2,7), (3,6), (6,4), (12,2)]]),
  (2298, [[(2,7), (3,4), (4,3), (45,2)], [(2,7), (3,4), (10,3), (33,2)], [(2,7), (3,4), (12,3), (19,2)]]),
  (2299, [[(2,6), (3,5), (5,4), (7,3), (32,2)], [(2,7), (3,5), (6,4), (7,3), (17,2)], [(2,8), (4,4), (7,3), (38,2)]]),
  (2300, [[(2,6), (3,3), (47,2)], [(2,6), (3,5), (4,4), (6,3), (39,2)], [(2,6), (3,5), (4,4), (8,3), (35,2)]]),
  (2301, [[(2,6), (3,4), (10,3), (34,2)], [(2,6), (3,5), (5,4), (37,2)], [(2,6), (4,5), (9,3), (22,2)]]),
  (2302, [[(2,6), (4,5), (5,3), (33,2)], [(1,7), (2,6), (3,4), (10,3), (34,2)], [(1,7), (2,6), (3,5), (5,4), (37,2)]]),
  (2303, [[(2,7), (3,5), (4,4), (10,3), (26,2)], [(2,8), (3,6), (4,5), (5,3), (13,2)], [(2,9), (3,3), (42,2)]]),
  (2304, [[(2,6), (3,5), (5,4), (6,3), (34,2)], [(2,6), (4,4), (12,3), (16,2)], [(2,8), (4,5), (32,2)]]),
  (2305, [[(2,5), (3,4), (7,3), (43,2)], [(2,5), (4,3), (47,2)], [(2,5), (4,4), (12,3), (17,2)]]),
  (2306, [[(2,5), (3,4), (8,3), (41,2)], [(2,6), (4,5), (5,4), (8,3), (9,2)], [(2,7), (4,5), (5,4), (23,2)]]),
  (2307, [[(2,6), (3,5), (4,3), (44,2)], [(2,6), (3,5), (6,4), (7,3), (19,2)], [(2,7), (3,4), (9,3), (37,2)]]),
  (2308, [[(2,4), (11,3), (31,2)], [(2,5), (8,3), (42,2)], [(2,7), (3,5), (4,4), (41,2)]]),
  (2309, [[(2,6), (5,4), (11,3), (17,2)], [(2,7), (3,6), (4,4), (10,3), (14,2)], [(2,7), (3,6), (5,4), (7,3), (22,2)]]),
  (2310, [[(2,5), (3,4), (13,3)], [(2,8), (3,6), (5,4), (6,3), (22,2)], [(1,7), (2,6), (5,4), (11,3), (17,2)]]),
  (2311, [[(2,5), (7,3), (44,2)], [(2,6), (3,5), (6,4), (8,3), (14,2)], [(2,7), (3,6), (5,4), (9,3), (10,2)]]),
  (2312, [[(2,3), (48,2)], [(2,4), (10,3), (36,2)], [(2,5), (4,4), (7,3), (41,2)]]),
  (2313, [[(2,5), (4,4), (9,3), (36,2)], [(2,5), (4,4), (45,2)], [(2,5), (6,4), (9,3), (16,2)]]),
  (2314, [[(2,6), (3,4), (12,3), (21,2)], [(2,6), (3,5), (11,3), (26,2)], [(2,6), (5,4), (10,3), (25,2)]]),
  (2315, [[(2,7), (3,6), (9,3), (27,2)], [(2,8), (3,5), (6,3), (40,2)], [(2,9), (3,5), (4,4), (7,3), (31,2)]]),
  (2316, [[(2,6), (3,5), (4,4), (9,3), (32,2)], [(2,7), (3,4), (7,3), (42,2)], [(2,7), (4,5), (5,4), (7,3), (14,2)]]),
  (2317, [[(2,5), (5,4), (6,3), (38,2)], [(2,6), (3,4), (11,3), (29,2)], [(2,7), (3,5), (4,4), (9,3), (31,2)]]),
  (2318, [[(2,6), (3,4), (9,3), (38,2)], [(2,6), (5,4), (9,3), (30,2)], [(2,7), (3,6), (5,4), (8,3), (18,2)]]),
  (2319, [[(2,7), (3,5), (4,4), (11,3), (19,2)], [(2,10), (3,4), (5,3), (33,2)], [(2,10), (3,6), (5,3), (21,2)]]),
  (2320, [[(2,4), (12,3), (24,2)], [(2,4), (48,2)], [(2,7), (3,5), (5,4), (10,3), (18,2)]]),
  (2321, [[(2,5), (4,4), (8,3), (39,2)], [(2,6), (6,4), (31,2)], [(2,6), (12,3), (23,2)]]),
  (2322, [[(2,5), (3,4), (47,2)], [(2,7), (3,6), (4,5), (6,3), (15,2)], [(2,7), (3,6), (4,5), (21,2)]]),
  (2323, [[(2,7), (3,5), (6,4), (8,3), (12,2)], [(2,7), (3,6), (5,4), (6,3), (25,2)], [(2,7), (3,6), (5,4), (29,2)]]),
  (2324, [[(2,5), (6,4), (8,3), (22,2)], [(2,5), (11,3), (31,2)], [(2,6), (3,5), (12,3), (17,2)]]),
  (2325, [[(2,5), (3,4), (12,3), (22,2)], [(2,5), (5,4), (8,3), (34,2)], [(2,6), (3,4), (4,3), (46,2)]]),
  (2326, [[(2,7), (3,6), (4,4), (9,3), (22,2)], [(2,9), (3,6), (4,4), (9,3), (10,2)], [(3,5), (5,4), (9,3), (27,2)]]),
  (2327, [[(2,6), (3,5), (4,4), (42,2)], [(2,6), (4,4), (11,3), (26,2)], [(2,7), (3,5), (5,4), (11,3)]]),
  (2328, [[(2,5), (6,4), (10,3)], [(2,5), (10,3), (36,2)], [(2,6), (4,5), (6,3), (32,2)]]),
  (2329, [[(2,6), (4,5), (5,4), (6,3), (20,2)], [(2,6), (4,5), (8,3), (27,2)], [(2,7), (4,5), (6,3), (31,2)]]),
  (2330, [[(2,7), (3,6), (4,5), (5,3), (18,2)], [(2,7), (3,6), (8,3), (31,2)], [(2,8), (3,6), (4,4), (33,2)]]),
  (2331, [[(2,6), (3,5), (7,3), (41,2)], [(2,6), (3,5), (10,3), (32,2)], [(2,6), (4,5), (7,3), (30,2)]]),
  (2332, [[(2,6), (3,5), (5,4), (10,3), (20,2)], [(2,6), (3,5), (6,4), (9,3)], [(2,6), (3,5), (6,4), (27,2)]]),
  (2333, [[(2,5), (5,4), (10,3), (26,2)], [(2,8), (3,6), (4,5), (18,2)], [(2,8), (4,5), (9,3), (18,2)]]),
  (2334, [[(2,7), (3,5), (6,4), (7,3), (18,2)], [(2,8), (3,5), (6,4), (7,3), (14,2)], [(2,9), (3,5), (5,4), (9,3), (15,2)]]),
  (2335, [[(2,6), (3,5), (4,4), (11,3), (21,2)], [(2,8), (3,6), (5,3), (35,2)], [(2,9), (3,5), (4,4), (10,3), (18,2)]]),
  (2336, [[(2,5), (12,3), (24,2)], [(2,5), (48,2)], [(2,7), (4,5), (7,3), (29,2)]]),
  (2337, [[(2,6), (3,4), (7,3), (43,2)], [(2,6), (3,5), (5,4), (9,3), (26,2)], [(2,6), (4,3), (47,2)]]),
  (2338, [[(2,5), (3,4), (10,3), (35,2)], [(2,5), (5,4), (41,2)], [(2,6), (3,4), (8,3), (41,2)]]),
  (2339, [[(2,7), (3,5), (4,4), (7,3), (37,2)], [(2,8), (3,6), (5,4), (9,3)], [(2,8), (3,6), (5,4), (27,2)]]),
  (2340, [[(2,5), (4,4), (12,3), (18,2)], [(2,6), (3,5), (6,4), (8,3), (15,2)], [(2,6), (3,5), (8,3), (39,2)]]),
  (2341, [[(2,7), (3,6), (10,3), (22,2)], [(2,9), (3,5), (5,4), (31,2)], [(3,5), (5,4), (8,3), (31,2)]]),
  (2342, [[(2,6), (3,4), (13,3)], [(2,8), (3,5), (4,4), (11,3), (16,2)], [(2,9), (3,5), (4,4), (11,3)]]),
  (2343, [[(2,6), (7,3), (44,2)], [(2,7), (3,5), (6,4), (26,2)], [(2,7), (6,4), (7,3), (24,2)]]),
  (2344, [[(2,5), (3,4), (11,3), (30,2)], [(2,6), (3,5), (5,4), (8,3), (30,2)], [(2,6), (4,4), (7,3), (41,2)]]),
  (2345, [[(2,4), (9,3), (40,2)], [(2,6), (4,4), (9,3), (36,2)], [(2,6), (4,4), (45,2)]]),
  (2346, [[(2,5), (6,4), (9,3), (17,2)], [(2,6), (3,5), (6,4), (7,3), (20,2)], [(2,6), (4,5), (5,4), (8,3), (11,2)]]),
  (2347, [[(2,4), (3,3), (48,2)], [(2,5), (5,4), (9,3), (31,2)], [(2,5), (6,4), (7,3), (26,2)]]),
  (2348, [[(2,4), (6,3), (46,2)], [(2,5), (4,4), (11,3), (27,2)], [(2,7), (3,5), (6,4), (8,3), (13,2)]]),
  (2349, [[(2,5), (4,4), (5,3), (44,2)], [(2,5), (5,4), (11,3), (19,2)], [(2,6), (5,4), (6,3), (38,2)]]),
  (2350, [[(2,4), (5,3), (47,2)], [(2,6), (3,5), (4,4), (7,3), (38,2)], [(2,7), (3,5), (5,4), (9,3), (25,2)]]),
  (2351, [[(2,7), (3,5), (6,3), (42,2)], [(2,7), (3,6), (5,3), (37,2)], [(2,9), (3,6), (4,4), (5,3), (27,2)]]),
  (2352, [[(2,5), (6,4), (32,2)], [(2,7), (3,5), (4,4), (5,3), (40,2)], [(2,8), (3,6), (4,5), (7,3)]]),
  (2353, [[(2,5), (4,4), (6,3), (43,2)], [(2,6), (4,4), (8,3), (39,2)], [(2,7), (3,6), (4,4), (6,3), (32,2)]]),
  (2354, [[(2,5), (3,4), (5,3), (46,2)], [(2,5), (3,4), (6,3), (45,2)], [(2,6), (3,4), (47,2)]]),
  (2355, [[(2,7), (3,5), (4,4), (12,3)], [(2,7), (3,5), (12,3), (16,2)], [(2,7), (3,6), (5,4), (8,3), (19,2)]]),
  (2356, [[(2,6), (6,4), (8,3), (22,2)], [(2,6), (11,3), (31,2)], [(2,7), (3,5), (4,4), (10,3), (27,2)]]),
  (2357, [[(2,6), (3,4), (12,3), (22,2)], [(2,6), (5,4), (8,3), (34,2)], [(2,7), (3,5), (5,4), (10,3), (19,2)]]),
  (2358, [[(2,7), (3,5), (4,4), (11,3), (20,2)], [(2,7), (4,4), (5,3), (43,2)], [(3,5), (11,3), (28,2)]]),
  (2359, [[(2,6), (3,5), (12,3), (18,2)], [(2,7), (3,4), (5,3), (45,2)], [(2,7), (11,3), (30,2)]]),
  (2360, [[(2,6), (6,4), (10,3)], [(2,6), (10,3), (36,2)], [(3,4), (7,3), (44,2)]]),
  (2361, [[(2,5), (9,3), (40,2)], [(2,7), (3,4), (6,3), (44,2)], [(2,8), (3,4), (7,3), (41,2)]]),
  (2362, [[(2,8), (3,4), (9,3), (36,2)], [(2,8), (3,4), (45,2)], [(2,8), (3,6), (4,4), (10,3), (11,2)]]),
  (2363, [[(2,5), (3,3), (48,2)], [(2,5), (3,4), (9,3), (39,2)], [(2,7), (3,5), (5,4), (7,3), (32,2)]]),
  (2364, [[(2,5), (6,3), (46,2)], [(2,6), (3,5), (5,4), (7,3), (33,2)], [(2,7), (3,3), (47,2)]]),
  (2365, [[(2,6), (5,4), (10,3), (26,2)], [(2,7), (3,4), (10,3), (34,2)], [(2,7), (3,5), (5,4), (37,2)]]),
  (2366, [[(2,5), (5,3), (47,2)], [(2,7), (4,5), (5,3), (33,2)], [(2,8), (4,5), (5,3), (31,2)]]),
  (2367, [[(2,6), (3,5), (11,3), (27,2)], [(2,7), (3,6), (4,5), (5,3), (19,2)], [(2,8), (3,5), (5,4), (7,3), (30,2)]]),
  (2368, [[(2,6), (3,5), (5,3), (44,2)], [(2,6), (12,3), (24,2)], [(2,6), (48,2)]]),
  (2369, [[(2,4), (12,3), (25,2)], [(2,5), (5,4), (7,3), (37,2)], [(2,5), (6,4), (8,3), (23,2)]]),
  (2370, [[(2,5), (3,4), (12,3), (23,2)], [(2,6), (3,4), (10,3), (35,2)], [(2,6), (4,5), (5,4), (6,3), (21,2)]]),
  (2371, [[(2,4), (11,3), (32,2)], [(2,6), (3,5), (4,4), (8,3), (36,2)], [(2,6), (3,5), (6,4), (8,3), (16,2)]]),
  (2372, [[(2,6), (3,5), (6,3), (43,2)], [(2,6), (4,4), (12,3), (18,2)], [(2,8), (4,4), (11,3), (23,2)]]),
  (2373, [[(2,6), (3,5), (5,4), (6,3), (35,2)], [(2,6), (3,5), (5,4), (10,3), (21,2)], [(2,7), (5,4), (11,3), (17,2)]]),
  (2374, [[(2,7), (3,6), (5,4), (6,3), (26,2)], [(2,10), (5,3), (35,2)], [(4,5), (5,3), (35,2)]]),
  (2375, [[(2,7), (3,5), (6,4), (8,3), (14,2)], [(2,8), (3,5), (4,4), (11,3), (17,2)], [(2,9), (3,5), (6,4), (18,2)]]),
  (2376, [[(2,6), (3,4), (11,3), (30,2)], [(2,6), (3,5), (5,4), (38,2)], [(2,7), (4,5), (5,4), (7,3), (16,2)]]),
  (2377, [[(2,4), (8,3), (43,2)], [(2,5), (4,4), (10,3), (33,2)], [(2,5), (4,4), (12,3), (19,2)]]),
  (2378, [[(2,6), (3,5), (4,4), (11,3), (22,2)], [(2,6), (6,4), (9,3), (17,2)], [(2,7), (3,4), (12,3), (21,2)]]),
  (2379, [[(2,6), (3,5), (4,4), (6,3), (40,2)], [(2,6), (5,4), (9,3), (31,2)], [(2,6), (6,4), (7,3), (26,2)]]),
  (2380, [[(2,6), (4,4), (11,3), (27,2)], [(2,6), (4,5), (5,4), (7,3), (18,2)], [(2,7), (3,5), (4,4), (9,3), (32,2)]]),
  (2381, [[(2,5), (6,4), (9,3), (18,2)], [(2,6), (3,5), (4,4), (9,3), (33,2)], [(2,6), (4,4), (5,3), (44,2)]]),
  (2382, [[(2,7), (3,4), (9,3), (38,2)], [(2,7), (3,6), (5,4), (30,2)], [(2,7), (5,4), (9,3), (30,2)]]),
  (2383, [[(2,9), (3,5), (4,4), (6,3), (34,2)], [(2,10), (3,5), (6,3), (30,2)], [(3,7), (14,2)]]),
  (2384, [[(2,4), (4,3), (48,2)], [(2,4), (7,3), (45,2)], [(2,6), (4,5), (6,4)]]),
  (2385, [[(2,4), (10,3), (37,2)], [(2,5), (5,4), (12,3)], [(2,5), (12,3), (25,2)]]),
  (2386, [[(2,5), (3,4), (4,3), (47,2)], [(2,5), (4,4), (9,3), (37,2)], [(2,5), (5,4), (10,3), (27,2)]]),
  (2387, [[(2,5), (11,3), (32,2)], [(2,6), (3,5), (6,4), (7,3), (21,2)], [(2,6), (3,5), (6,4), (28,2)]]),
  (2388, [[(2,5), (5,4), (11,3), (20,2)], [(2,7), (3,5), (12,3), (17,2)], [(2,8), (3,5), (5,3), (42,2)]]),
  (2389, [[(2,5), (3,4), (8,3), (42,2)], [(2,6), (4,5), (5,4), (26,2)], [(2,7), (3,4), (4,3), (46,2)]]),
  (2390, [[(2,6), (3,5), (5,4), (9,3), (27,2)], [(2,8), (3,6), (4,4), (5,3), (32,2)], [(2,8), (3,6), (4,5), (5,3), (16,2)]]),
  (2391, [[(2,7), (3,5), (4,4), (42,2)], [(2,7), (4,4), (11,3), (26,2)], [(2,10), (4,5), (7,3)]]),
  (2392, [[(2,5), (3,4), (7,3), (44,2)], [(2,6), (4,5), (7,3), (31,2)], [(2,7), (4,5), (6,3), (32,2)]]),
  (2393, [[(2,5), (8,3), (43,2)], [(2,6), (4,5), (6,3), (33,2)], [(2,6), (4,5), (9,3), (24,2)]]),
  (2394, [[(2,5), (5,4), (6,3), (39,2)], [(2,5), (5,4), (8,3), (35,2)], [(2,6), (4,5), (5,4), (8,3), (13,2)]]),
  (2395, [[(2,5), (4,4), (7,3), (42,2)], [(2,6), (3,3), (48,2)], [(2,6), (3,4), (9,3), (39,2)]]),
  (2396, [[(2,6), (3,5), (4,3), (45,2)], [(2,6), (3,5), (10,3), (33,2)], [(2,6), (3,5), (12,3), (19,2)]]),
  (2397, [[(2,8), (3,4), (11,3), (27,2)], [(2,8), (3,6), (4,4), (34,2)], [(2,8), (3,6), (8,3), (30,2)]]),
  (2398, [[(2,6), (5,3), (47,2)], [(2,8), (3,4), (5,3), (44,2)], [(2,9), (3,5), (5,4), (9,3), (17,2)]]),
  (2399, [[(2,7), (3,5), (4,4), (11,3), (21,2)], [(2,8), (3,3), (46,2)], [(2,8), (3,5), (10,3), (30,2)]]),
  (2400, [[(2,5), (4,3), (48,2)], [(2,5), (4,4), (8,3), (40,2)], [(2,5), (6,4), (7,3), (27,2)]]),
  (2401, [[(2,5), (10,3), (37,2)], [(2,6), (5,4), (7,3), (37,2)], [(2,6), (6,4), (8,3), (23,2)]]),
  (2402, [[(2,6), (3,4), (12,3), (23,2)], [(2,7), (3,4), (8,3), (41,2)], [(2,7), (3,6), (4,4), (10,3), (17,2)]]),
  (2403, [[(2,5), (4,4), (11,3), (28,2)], [(3,7), (6,3)], [(1,7), (2,6), (3,4), (12,3), (23,2)]]),
  (2404, [[(2,5), (4,4), (46,2)], [(2,6), (3,5), (4,4), (10,3), (29,2)], [(2,6), (3,5), (6,4), (8,3), (17,2)]]),
  (2405, [[(2,5), (3,4), (11,3), (31,2)], [(2,6), (3,5), (5,4), (8,3), (31,2)], [(2,6), (3,5), (9,3), (37,2)]]),
  (2406, [[(2,7), (3,4), (13,3)], [(2,7), (3,6), (4,5), (5,3), (20,2)], [(2,8), (3,5), (11,3), (24,2)]]),
  (2407, [[(2,6), (3,5), (5,4), (11,3), (12,2)], [(2,7), (3,6), (5,4), (9,3), (14,2)], [(2,7), (7,3), (44,2)]]),
  (2408, [[(2,7), (3,5), (5,4), (8,3), (30,2)], [(2,7), (4,4), (7,3), (41,2)], [(2,7), (4,4), (10,3), (32,2)]]),
  (2409, [[(2,3), (49,2)], [(2,4), (13,3), (14,2)], [(2,5), (3,4), (10,3), (36,2)]]),
  (2410, [[(2,5), (5,4), (9,3), (32,2)], [(2,7), (3,5), (6,4), (7,3), (20,2)], [(2,7), (3,6), (4,5), (23,2)]]),
  (2411, [[(2,7), (3,5), (4,4), (10,3), (28,2)], [(2,8), (3,6), (4,4), (9,3), (21,2)], [(2,8), (3,6), (5,4), (8,3), (17,2)]]),
  (2412, [[(2,6), (3,5), (4,4), (43,2)], [(2,6), (4,5), (10,3), (18,2)], [(2,8), (3,5), (4,3), (43,2)]]),
  (2413, [[(2,6), (4,5), (5,4), (6,3), (22,2)], [(2,6), (6,4), (9,3), (18,2)], [(2,7), (3,6), (11,3), (15,2)]]),
  (2414, [[(2,6), (3,5), (7,3), (42,2)], [(2,7), (3,5), (4,4), (7,3), (38,2)], [(2,9), (4,4), (5,3), (39,2)]]),
  (2415, [[(2,8), (3,5), (4,4), (6,3), (38,2)], [(2,9), (3,5), (6,3), (38,2)], [(2,10), (3,5), (4,4), (6,3), (26,2)]]),
  (2416, [[(2,5), (4,4), (12,3), (20,2)], [(2,5), (6,4), (8,3), (24,2)], [(2,6), (3,5), (5,4), (10,3), (22,2)]]),
  (2417, [[(2,4), (49,2)], [(2,5), (3,4), (12,3), (24,2)], [(2,5), (3,4), (48,2)]]),
  (2418, [[(2,5), (6,4), (9,3), (19,2)], [(2,6), (3,4), (4,3), (47,2)], [(2,6), (4,4), (9,3), (37,2)]]),
  (2419, [[(2,6), (3,5), (8,3), (40,2)], [(2,6), (4,5), (11,3)], [(2,6), (11,3), (32,2)]]),
  (2420, [[(2,4), (12,3), (26,2)], [(2,6), (5,4), (11,3), (20,2)], [(2,7), (3,6), (4,5), (7,3), (14,2)]]),
  (2421, [[(2,5), (5,4), (42,2)], [(2,6), (3,4), (8,3), (42,2)], [(2,6), (4,5), (5,4), (8,3), (14,2)]]),
  (2422, [[(2,6), (3,5), (11,3), (28,2)], [(2,9), (3,6), (4,4), (9,3), (14,2)], [(13,3), (15,2)]]),
  (2423, [[(2,6), (3,5), (4,4), (11,3), (23,2)], [(2,6), (3,5), (46,2)], [(2,7), (3,5), (12,3), (18,2)]]),
  (2424, [[(2,6), (3,4), (7,3), (44,2)], [(2,7), (6,4), (10,3)], [(2,7), (10,3), (36,2)]]),
  (2425, [[(2,5), (13,3), (14,2)], [(2,6), (8,3), (43,2)], [(2,7), (3,6), (7,3), (35,2)]]),
  (2426, [[(2,4), (9,3), (41,2)], [(2,6), (5,4), (6,3), (39,2)], [(2,6), (5,4), (8,3), (35,2)]]),
  (2427, [[(2,6), (3,5), (4,4), (7,3), (39,2)], [(2,6), (4,4), (7,3), (42,2)], [(2,7), (3,6), (5,4), (6,3), (27,2)]]),
  (2428, [[(2,7), (3,5), (5,4), (7,3), (33,2)], [(2,8), (3,5), (5,4), (7,3), (31,2)], [(2,8), (3,5), (6,4), (8,3), (11,2)]]),
  (2429, [[(2,5), (5,4), (11,3), (21,2)], [(2,7), (5,4), (10,3), (26,2)], [(2,8), (3,5), (5,4), (6,3), (33,2)]]),
  (2430, [[(2,6), (3,5), (6,4), (7,3), (22,2)], [(1,6), (2,5), (5,4), (11,3), (21,2)], [(1,8), (2,7), (5,4), (10,3), (26,2)]]),
  (2431, [[(2,6), (3,5), (5,4), (7,3), (34,2)], [(2,7), (3,5), (11,3), (27,2)], [(2,8), (3,5), (4,4), (10,3), (26,2)]]),
  (2432, [[(2,6), (3,5), (5,4), (11,3), (13,2)], [(2,6), (3,5), (6,4), (9,3), (10,2)], [(2,6), (4,3), (48,2)]]),
  (2433, [[(2,5), (7,4)], [(2,5), (49,2)], [(2,6), (4,5), (6,4), (7,2)]]),
  (2434, [[(2,7), (3,4), (10,3), (35,2)], [(2,7), (4,5), (5,4), (6,3), (21,2)], [(2,7), (5,4), (41,2)]]),
  (2435, [[(2,6), (3,5), (12,3), (20,2)], [(2,6), (4,4), (11,3), (28,2)], [(2,7), (3,5), (4,4), (8,3), (36,2)]]),
  (2436, [[(2,4), (11,3), (33,2)], [(2,5), (12,3), (26,2)], [(2,6), (4,4), (46,2)]]),
  (2437, [[(2,6), (3,4), (11,3), (31,2)], [(2,7), (3,5), (5,4), (6,3), (35,2)], [(2,7), (3,5), (5,4), (10,3), (21,2)]]),
  (2438, [[(2,4), (13,3), (15,2)], [(2,5), (4,4), (5,3), (45,2)], [(2,6), (4,5), (5,3), (35,2)]]),
  (2439, [[(2,6), (3,5), (6,4), (8,3), (18,2)], [(2,8), (3,6), (5,4), (9,3), (10,2)], [(2,9), (3,6), (4,5), (5,3), (7,2)]]),
  (2440, [[(2,5), (4,4), (6,3), (44,2)], [(2,7), (3,4), (11,3), (30,2)], [(2,7), (3,5), (5,4), (38,2)]]),
  (2441, [[(2,4), (6,3), (47,2)], [(2,5), (5,4), (10,3), (28,2)], [(2,6), (3,4), (10,3), (36,2)]]),
  (2442, [[(2,5), (3,4), (9,3), (40,2)], [(2,5), (9,3), (41,2)], [(2,6), (4,5), (5,4), (9,3)]]),
  (2443, [[(2,7), (3,5), (4,4), (6,3), (40,2)], [(2,7), (3,6), (5,4), (31,2)], [(2,7), (5,4), (9,3), (31,2)]]),
  (2444, [[(2,4), (3,3), (49,2)], [(2,5), (4,4), (10,3), (34,2)], [(2,5), (5,4), (7,3), (38,2)]]),
  (2445, [[(2,4), (5,3), (48,2)], [(2,5), (3,4), (6,3), (46,2)], [(2,6), (3,5), (5,4), (9,3), (28,2)]]),
  (2446, [[(2,8), (3,6), (5,4), (8,3), (18,2)], [(1,5), (2,4), (5,3), (48,2)], [(1,6), (2,5), (3,4), (6,3), (46,2)]]),
  (2447, [[(2,5), (3,4), (5,3), (47,2)], [(2,7), (3,6), (4,5), (5,3), (21,2)], [(2,8), (3,5), (4,4), (11,3), (19,2)]]),
  (2448, [[(2,6), (3,5), (4,4), (9,3), (34,2)], [(2,6), (4,4), (12,3), (20,2)], [(2,6), (4,5), (6,4), (8,2)]]),
  (2449, [[(2,5), (6,4), (10,3), (11,2)], [(2,6), (3,4), (12,3), (24,2)], [(2,6), (3,4), (48,2)]]),
  (2450, [[(2,6), (4,5), (5,4), (8,3), (15,2)], [(2,6), (6,4), (9,3), (19,2)], [(2,7), (3,4), (5,3), (46,2)]]),
  (2451, [[(2,7), (3,5), (6,4), (7,3), (21,2)], [(2,7), (3,5), (6,4), (28,2)], [(2,8), (3,5), (6,4), (8,3), (12,2)]]),
  (2452, [[(2,5), (11,3), (33,2)], [(2,6), (3,5), (4,4), (5,3), (42,2)], [(2,8), (3,4), (11,3), (28,2)]]),
  (2453, [[(2,6), (3,5), (5,4), (39,2)], [(2,6), (3,5), (6,4), (9,3), (11,2)], [(2,6), (5,4), (42,2)]]),
  (2454, [[(2,5), (13,3), (15,2)], [(2,7), (3,5), (5,4), (9,3), (27,2)], [(2,8), (3,6), (4,4), (9,3), (22,2)]]),
  (2455, [[(2,5), (6,4), (7,3), (28,2)], [(2,6), (4,5), (7,3), (32,2)], [(2,8), (3,5), (5,4), (11,3)]]),
  (2456, [[(2,6), (4,5), (5,4), (7,3), (20,2)], [(2,7), (4,5), (7,3), (31,2)], [(2,10), (7,3), (33,2)]]),
  (2457, [[(2,5), (4,4), (12,3), (21,2)], [(2,5), (6,3), (47,2)], [(2,5), (6,4), (9,3), (20,2)]]),
  (2458, [[(2,6), (4,5), (5,4), (6,3), (23,2)], [(2,7), (3,6), (4,5), (6,3), (19,2)], [(2,7), (3,6), (8,3), (33,2)]]),
  (2459, [[(2,6), (3,5), (5,4), (11,3), (14,2)], [(2,6), (3,5), (6,3), (44,2)], [(2,7), (3,3), (48,2)]]),
  (2460, [[(2,4), (10,3), (38,2)], [(2,5), (3,3), (49,2)], [(2,5), (4,4), (11,3), (29,2)]]),
  (2461, [[(2,5), (4,4), (9,3), (38,2)], [(2,5), (5,3), (48,2)], [(2,6), (3,5), (5,4), (10,3), (23,2)]]),
  (2462, [[(2,7), (5,3), (47,2)], [(2,8), (3,5), (6,4), (7,3), (18,2)], [(2,10), (4,5), (5,3), (17,2)]]),
  (2463, [[(2,6), (3,5), (4,4), (10,3), (30,2)], [(2,6), (3,5), (10,3), (34,2)], [(2,7), (3,6), (4,4), (5,3), (35,2)]]),
  (2464, [[(2,4), (8,3), (44,2)], [(2,8), (4,5), (7,3), (29,2)], [(2,8), (6,4), (8,3), (20,2)]]),
  (2465, [[(2,5), (5,4), (8,3), (36,2)], [(2,5), (6,4), (8,3), (25,2)], [(2,6), (4,5), (6,4), (9,2)]]),
  (2466, [[(2,5), (3,4), (12,3), (25,2)], [(2,7), (3,4), (12,3), (23,2)], [(2,7), (3,6), (4,4), (8,3), (29,2)]]),
  (2467, [[(2,7), (3,6), (4,4), (9,3), (25,2)], [(2,7), (3,6), (5,4), (9,3), (16,2)], [(2,8), (3,5), (4,4), (7,3), (37,2)]]),
  (2468, [[(2,5), (3,4), (11,3), (32,2)], [(2,6), (3,5), (5,4), (8,3), (32,2)], [(2,6), (12,3), (26,2)]]),
  (2469, [[(2,4), (13,3), (16,2)], [(2,7), (3,5), (5,4), (8,3), (31,2)], [(2,7), (3,5), (9,3), (37,2)]]),
  (2470, [[(2,6), (3,5), (4,4), (11,3), (24,2)], [(2,6), (4,4), (5,3), (45,2)], [(2,9), (3,5), (5,4), (9,3), (19,2)]]),
  (2471, [[(2,7), (3,5), (5,4), (11,3), (12,2)], [(2,8), (3,5), (6,4), (26,2)], [(2,8), (6,4), (7,3), (24,2)]]),
  (2472, [[(2,5), (5,4), (11,3), (22,2)], [(2,5), (6,4), (10,3), (12,2)], [(2,6), (4,4), (6,3), (44,2)]]),
  (2473, [[(2,4), (12,3), (27,2)], [(2,5), (5,4), (6,3), (40,2)], [(2,6), (5,4), (10,3), (28,2)]]),
  (2474, [[(2,5), (3,4), (8,3), (43,2)], [(2,6), (3,4), (9,3), (40,2)], [(2,6), (9,3), (41,2)]]),
  (2475, [[(2,4), (7,3), (46,2)], [(2,5), (5,4), (9,3), (33,2)], [(2,6), (3,5), (6,4), (7,3), (23,2)]]),
  (2476, [[(2,5), (10,3), (38,2)], [(2,6), (3,5), (6,4), (8,3), (19,2)], [(2,6), (3,5), (6,4), (9,3), (12,2)]]),
  (2477, [[(2,6), (3,4), (6,3), (46,2)], [(2,7), (3,6), (6,4), (18,2)], [(2,7), (3,6), (11,3), (17,2)]]),
  (2478, [[(2,7), (3,5), (7,3), (42,2)], [(2,7), (3,6), (5,4), (8,3), (22,2)], [(2,8), (3,5), (5,4), (9,3), (25,2)]]),
  (2479, [[(2,6), (3,4), (5,3), (47,2)], [(2,6), (3,5), (11,3), (29,2)], [(2,8), (3,5), (6,3), (42,2)]]),
  (2480, [[(2,5), (4,4), (7,3), (43,2)], [(2,5), (8,3), (44,2)], [(2,6), (3,5), (9,3), (38,2)]]),
  (2481, [[(2,4), (4,3), (49,2)], [(2,5), (3,4), (4,3), (48,2)], [(2,5), (3,4), (7,3), (45,2)]]),
  (2482, [[(2,5), (3,4), (10,3), (37,2)], [(2,7), (3,4), (4,3), (47,2)], [(2,7), (3,6), (4,4), (37,2)]]),
  (2483, [[(2,7), (3,5), (8,3), (40,2)], [(2,7), (4,5), (11,3)], [(2,7), (11,3), (32,2)]]),
  (2484, [[(2,5), (6,4), (34,2)], [(2,6), (4,5), (6,4), (10,2)], [(2,6), (11,3), (33,2)]]),
  (2485, [[(2,5), (4,4), (13,3)], [(2,5), (13,3), (16,2)], [(2,7), (3,4), (8,3), (42,2)]]),
  (2486, [[(2,6), (13,3), (15,2)], [(2,7), (3,5), (11,3), (28,2)], [(2,7), (3,6), (9,3), (30,2)]]),
  (2487, [[(2,6), (3,5), (4,3), (46,2)], [(2,6), (3,5), (4,4), (12,3), (14,2)], [(2,6), (6,4), (7,3), (28,2)]]),
  (2488, [[(2,6), (3,5), (5,4), (11,3), (15,2)], [(2,6), (4,5), (10,3), (20,2)], [(2,7), (3,4), (7,3), (44,2)]]),
  (2489, [[(2,5), (12,3), (27,2)], [(2,6), (4,4), (12,3), (21,2)], [(2,6), (6,3), (47,2)]]),
  (2490, [[(2,7), (3,6), (4,5), (5,3), (22,2)], [(2,7), (5,4), (6,3), (39,2)], [(2,7), (5,4), (8,3), (35,2)]]),
  (2491, [[(2,5), (7,3), (46,2)], [(2,7), (3,5), (4,4), (7,3), (39,2)], [(2,7), (4,4), (7,3), (42,2)]]),
  (2492, [[(2,6), (3,3), (49,2)], [(2,6), (4,4), (11,3), (29,2)], [(2,8), (3,3), (47,2)]]),
  (2493, [[(2,6), (4,4), (9,3), (38,2)], [(2,6), (4,5), (9,3), (26,2)], [(2,6), (5,3), (48,2)]]),
  (2494, [[(2,7), (3,5), (6,4), (7,3), (22,2)], [(2,8), (4,5), (5,3), (33,2)], [(2,9), (3,5), (6,4), (7,3), (10,2)]]),
  (2495, [[(2,7), (3,5), (5,4), (7,3), (34,2)], [(2,8), (3,6), (4,5), (5,3), (19,2)], [(2,9), (3,5), (4,4), (10,3), (22,2)]]),
  (2496, [[(2,7), (3,5), (5,4), (11,3), (13,2)], [(2,7), (3,5), (6,4), (9,3), (10,2)], [(2,7), (3,6), (6,4), (7,3)]]),
  (2497, [[(2,5), (4,3), (49,2)], [(2,5), (4,4), (47,2)], [(2,5), (6,4), (10,3), (13,2)]]),
  (2498, [[(2,5), (5,4), (10,3), (29,2)], [(2,5), (6,4), (9,3), (21,2)], [(2,6), (3,4), (12,3), (25,2)]]),
  (2499, [[(2,6), (3,5), (4,4), (44,2)], [(2,6), (3,5), (7,3), (43,2)], [(2,7), (3,5), (12,3), (20,2)]]),
  (2500, [[(2,5), (4,4), (12,3), (22,2)], [(2,6), (3,4), (11,3), (32,2)], [(2,6), (3,5), (5,4), (7,3), (35,2)]]),
  (2501, [[(2,6), (3,5), (6,4), (9,3), (13,2)], [(2,7), (3,4), (11,3), (31,2)], [(2,7), (3,6), (5,4), (7,3), (26,2)]]),
  (2502, [[(2,4), (13,3), (17,2)], [(2,6), (3,5), (5,4), (9,3), (29,2)], [(2,7), (4,5), (5,3), (35,2)]]),
  (2503, [[(2,4), (11,3), (34,2)], [(2,6), (3,5), (6,4), (30,2)], [(2,7), (3,5), (6,4), (8,3), (18,2)]]),
  (2504, [[(2,6), (3,5), (13,3)], [(2,6), (5,4), (11,3), (22,2)], [(2,6), (6,4), (10,3), (12,2)]]),
  (2505, [[(2,6), (4,5), (5,4), (6,3), (24,2)], [(2,6), (4,5), (6,4), (11,2)], [(2,6), (5,4), (6,3), (40,2)]]),
  (2506, [[(2,5), (3,4), (13,3), (14,2)], [(2,5), (5,4), (43,2)], [(2,6), (3,4), (8,3), (43,2)]]),
  (2507, [[(2,6), (5,4), (9,3), (33,2)], [(2,8), (3,7), (4,3)], [(2,8), (3,7), (8,2)]]),
  (2508, [[(2,3), (50,2)], [(2,6), (3,5), (5,4), (10,3), (24,2)], [(2,6), (10,3), (38,2)]]),
  (2509, [[(2,4), (9,3), (42,2)], [(2,6), (4,5), (5,3), (36,2)], [(2,7), (3,5), (5,4), (9,3), (28,2)]]),
  (2510, [[(2,8), (3,4), (9,3), (38,2)], [(2,8), (3,6), (5,4), (30,2)], [(2,8), (5,4), (9,3), (30,2)]]),
  (2511, [[(2,9), (3,5), (4,4), (11,3), (13,2)], [(2,9), (3,6), (4,5), (5,3), (11,2)], [(3,7), (18,2)]]),
  (2512, [[(2,5), (6,4), (7,3), (29,2)], [(2,6), (4,4), (7,3), (43,2)], [(2,6), (8,3), (44,2)]]),
  (2513, [[(2,5), (4,4), (10,3), (35,2)], [(2,6), (3,4), (4,3), (48,2)], [(2,6), (3,4), (7,3), (45,2)]]),
  (2514, [[(2,5), (3,4), (49,2)], [(2,5), (7,4), (9,2)], [(2,6), (3,4), (10,3), (37,2)]]),
  (2515, [[(2,6), (3,5), (6,4), (8,3), (20,2)], [(2,9), (3,5), (6,4), (7,3), (11,2)], [(2,9), (3,6), (4,4), (9,3), (17,2)]]),
  (2516, [[(2,4), (50,2)], [(2,5), (6,4), (8,3), (26,2)], [(2,6), (3,5), (4,4), (12,3), (15,2)]]),
  (2517, [[(2,5), (3,4), (12,3), (26,2)], [(2,5), (5,4), (11,3), (23,2)], [(2,6), (3,5), (4,4), (9,3), (35,2)]]),
  (2518, [[(2,5), (13,3), (17,2)], [(2,7), (3,6), (4,4), (9,3), (26,2)], [(2,10), (5,3), (37,2)]]),
  (2519, [[(2,5), (4,4), (11,3), (30,2)], [(2,5), (11,3), (34,2)], [(2,6), (3,5), (4,4), (8,3), (38,2)]]),
  (2520, [[(2,6), (4,5), (7,3), (33,2)], [(2,7), (4,5), (5,4), (7,3), (20,2)], [(2,8), (4,5), (6,3), (32,2)]]),
  (2521, [[(2,5), (5,4), (7,3), (39,2)], [(2,6), (12,3), (27,2)], [(2,7), (3,5), (5,3), (45,2)]]),
  (2522, [[(2,6), (3,5), (6,4), (7,3), (24,2)], [(2,7), (4,5), (5,4), (6,3), (23,2)], [(2,8), (3,6), (4,4), (5,3), (34,2)]]),
  (2523, [[(2,5), (3,4), (9,3), (41,2)], [(2,6), (7,3), (46,2)], [(2,7), (3,5), (5,4), (11,3), (14,2)]]),
  (2524, [[(2,5), (6,4), (10,3), (14,2)], [(2,6), (3,5), (4,4), (10,3), (31,2)], [(2,7), (3,5), (4,4), (6,3), (41,2)]]),
  (2525, [[(2,5), (9,3), (42,2)], [(2,7), (3,5), (5,4), (10,3), (23,2)], [(2,7), (3,6), (4,4), (8,3), (30,2)]]),
  (2526, [[(2,10), (3,4), (5,3), (36,2)], [(5,3), (49,2)], [(1,6), (2,5), (9,3), (42,2)]]),
  (2527, [[(2,7), (3,5), (4,4), (10,3), (30,2)], [(2,7), (3,5), (10,3), (34,2)], [(2,8), (3,5), (4,4), (11,3), (21,2)]]),
  (2528, [[(2,4), (12,3), (28,2)], [(2,6), (3,5), (6,4), (9,3), (14,2)], [(2,6), (4,5), (6,4), (12,2)]]),
  (2529, [[(2,5), (4,4), (5,3), (46,2)], [(2,5), (4,4), (6,3), (45,2)], [(2,6), (4,3), (49,2)]]),
  (2530, [[(2,6), (5,4), (10,3), (29,2)], [(2,6), (6,4), (9,3), (21,2)], [(2,8), (3,4), (8,3), (41,2)]]),
  (2531, [[(3,6), (5,4), (6,3), (31,2)], [(1,7), (2,6), (5,4), (10,3), (29,2)], [(1,7), (2,6), (6,4), (9,3), (21,2)]]),
  (2532, [[(2,5), (50,2)], [(2,6), (3,5), (5,4), (40,2)], [(2,6), (3,5), (10,3), (35,2)]]),
  (2533, [[(2,5), (3,4), (11,3), (33,2)], [(2,5), (7,4), (10,2)], [(2,6), (3,5), (5,4), (8,3), (33,2)]]),
  (2534, [[(2,7), (3,5), (4,4), (11,3), (24,2)], [(2,7), (3,6), (4,4), (5,3), (36,2)], [(2,7), (4,4), (5,3), (45,2)]]),
  (2535, [[(2,5), (3,4), (13,3), (15,2)], [(2,7), (3,6), (4,5), (5,3), (23,2)], [(2,7), (3,6), (5,4), (9,3), (18,2)]]),
  (2536, [[(2,4), (6,3), (48,2)], [(2,7), (4,4), (6,3), (44,2)], [(2,8), (3,5), (5,4), (8,3), (30,2)]]),
  (2537, [[(2,4), (10,3), (39,2)], [(2,4), (13,3), (18,2)], [(2,6), (3,5), (4,4), (5,3), (43,2)]]),
  (2538, [[(2,5), (3,4), (6,3), (47,2)], [(2,5), (4,4), (9,3), (39,2)], [(2,5), (5,4), (8,3), (37,2)]]),
  (2539, [[(2,7), (3,5), (6,4), (7,3), (23,2)], [(2,7), (3,6), (5,4), (6,3), (29,2)], [(2,8), (3,5), (4,4), (10,3), (28,2)]]),
  (2540, [[(2,6), (4,5), (5,4), (7,3), (22,2)], [(2,7), (3,5), (6,4), (8,3), (19,2)], [(2,7), (3,5), (6,4), (9,3), (12,2)]]),
  (2541, [[(2,5), (6,4), (9,3), (22,2)], [(2,7), (3,4), (6,3), (46,2)], [(2,8), (3,6), (11,3), (15,2)]]),
  (2542, [[(2,4), (5,3), (49,2)], [(2,5), (3,4), (5,3), (48,2)], [(2,5), (5,4), (9,3), (34,2)]]),
  (2543, [[(2,4), (3,3), (50,2)], [(2,6), (3,5), (4,4), (6,3), (42,2)], [(2,7), (3,4), (5,3), (47,2)]]),
  (2544, [[(2,5), (12,3), (28,2)], [(2,6), (6,4), (7,3), (29,2)], [(2,7), (3,5), (9,3), (38,2)]]),
  (2545, [[(2,5), (4,4), (12,3), (23,2)], [(2,6), (4,4), (10,3), (35,2)], [(2,7), (3,6), (4,4), (7,3), (33,2)]]),
  (2546, [[(2,6), (3,4), (49,2)], [(2,6), (4,5), (9,3), (27,2)], [(2,6), (7,4), (9,2)]]),
  (2547, [[(2,6), (3,5), (4,4), (12,3), (16,2)], [(2,7), (3,6), (9,3), (31,2)], [(2,9), (3,4), (9,3), (35,2)]]),
  (2548, [[(2,6), (3,5), (5,3), (46,2)], [(2,6), (3,5), (6,3), (45,2)], [(2,6), (6,4), (8,3), (26,2)]]),
  (2549, [[(2,6), (3,4), (12,3), (26,2)], [(2,6), (4,5), (5,4), (8,3), (18,2)], [(2,6), (5,4), (11,3), (23,2)]]),
  (2550, [[(2,6), (13,3), (17,2)], [(2,7), (13,3), (15,2)], [(2,9), (3,5), (5,4), (9,3), (21,2)]]),
  (2551, [[(2,6), (4,4), (11,3), (30,2)], [(2,6), (11,3), (34,2)], [(2,7), (3,5), (4,3), (46,2)]]),
  (2552, [[(2,5), (6,3), (48,2)], [(2,6), (3,5), (5,4), (11,3), (17,2)], [(2,7), (3,5), (5,4), (11,3), (15,2)]]),
  (2553, [[(2,4), (8,3), (45,2)], [(2,5), (6,4), (10,3), (15,2)], [(2,5), (6,4), (35,2)]]),
  (2554, [[(2,5), (5,4), (6,3), (41,2)], [(2,5), (5,4), (12,3), (13,2)], [(2,5), (7,4), (11,2)]]),
  (2555, [[(2,6), (3,4), (9,3), (41,2)], [(2,7), (3,6), (4,5), (5,4), (7,2)], [(2,8), (3,6), (5,4), (6,3), (27,2)]]),
  (2556, [[(2,6), (3,5), (6,4), (8,3), (21,2)], [(2,6), (6,4), (10,3), (14,2)], [(2,7), (3,3), (49,2)]]),
  (2557, [[(2,5), (3,4), (10,3), (38,2)], [(2,5), (5,4), (10,3), (30,2)], [(2,6), (3,5), (5,4), (10,3), (25,2)]]),
  (2558, [[(2,5), (5,3), (49,2)], [(3,5), (5,4), (9,3), (31,2)], [(3,5), (6,4), (7,3), (26,2)]]),
  (2559, [[(2,5), (3,3), (50,2)], [(2,8), (3,5), (11,3), (27,2)], [(2,9), (3,6), (4,5), (5,3), (13,2)]]),
  (2560, [[(2,7), (3,6), (6,4), (7,3), (8,2)], [(2,8), (3,5), (5,3), (44,2)], [(2,8), (12,3), (24,2)]]),
  (2561, [[(2,5), (3,4), (8,3), (44,2)], [(2,6), (3,5), (5,4), (9,3), (30,2)], [(2,6), (4,4), (5,3), (46,2)]]),
  (2562, [[(2,7), (3,4), (12,3), (25,2)], [(2,7), (3,6), (4,5), (8,3), (13,2)], [(2,8), (3,4), (10,3), (35,2)]]),
  (2563, [[(2,6), (4,5), (5,4), (9,3), (11,2)], [(2,6), (4,5), (11,3), (12,2)], [(2,7), (3,5), (4,4), (44,2)]]),
  (2564, [[(2,5), (4,4), (8,3), (42,2)], [(2,5), (5,4), (11,3), (24,2)], [(2,6), (3,5), (6,4), (31,2)]]),
  (2565, [[(2,6), (3,4), (11,3), (33,2)], [(2,6), (7,4), (10,2)], [(2,7), (3,5), (6,4), (9,3), (13,2)]]),
  (2566, [[(2,5), (3,4), (13,3), (16,2)], [(2,7), (3,5), (5,4), (9,3), (29,2)], [(2,9), (3,6), (5,4), (6,3), (22,2)]]),
  (2567, [[(2,5), (4,4), (7,3), (44,2)], [(2,6), (3,4), (13,3), (15,2)], [(2,7), (3,5), (6,4), (30,2)]]),
  (2568, [[(2,4), (7,3), (47,2)], [(2,7), (3,5), (13,3)], [(2,7), (5,4), (11,3), (22,2)]]),
  (2569, [[(2,5), (6,4), (8,3), (27,2)], [(2,5), (8,3), (45,2)], [(2,7), (3,6), (7,3), (37,2)]]),
  (2570, [[(2,5), (3,4), (12,3), (27,2)], [(2,6), (3,4), (6,3), (47,2)], [(2,6), (3,5), (4,4), (11,3), (26,2)]]),
  (2571, [[(2,5), (6,4), (7,3), (30,2)], [(2,6), (3,5), (5,4), (7,3), (36,2)], [(2,6), (3,5), (6,4), (7,3), (25,2)]]),
  (2572, [[(2,4), (11,3), (35,2)], [(2,5), (3,4), (7,3), (46,2)], [(2,6), (4,5), (10,3), (22,2)]]),
  (2573, [[(2,6), (6,4), (9,3), (22,2)], [(2,7), (4,5), (5,3), (36,2)], [(2,8), (3,5), (4,4), (9,3), (33,2)]]),
  (2574, [[(2,4), (13,3), (19,2)], [(2,6), (3,4), (5,3), (48,2)], [(2,6), (5,4), (9,3), (34,2)]]),
  (2575, [[(2,8), (3,6), (4,5), (5,3), (21,2)], [(2,10), (3,6), (4,4), (5,3), (21,2)], [(3,5), (6,3), (46,2)]]),
  (2576, [[(2,6), (12,3), (28,2)], [(2,7), (4,4), (7,3), (43,2)], [(2,7), (8,3), (44,2)]]),
  (2577, [[(2,5), (7,4), (12,2)], [(2,6), (4,4), (12,3), (23,2)], [(2,7), (3,4), (4,3), (48,2)]]),
  (2578, [[(2,5), (3,4), (4,3), (49,2)], [(2,7), (3,4), (10,3), (37,2)], [(2,7), (4,5), (5,4), (8,3), (17,2)]]),
  (2579, [[(2,7), (3,5), (6,4), (8,3), (20,2)], [(2,8), (3,5), (6,4), (7,3), (21,2)], [(2,8), (3,5), (6,4), (28,2)]]),
  (2580, [[(2,4), (4,3), (50,2)], [(2,5), (4,4), (11,3), (31,2)], [(2,6), (3,5), (4,3), (47,2)]]),
  (2581, [[(2,5), (5,4), (12,3), (14,2)], [(2,7), (3,5), (4,4), (9,3), (35,2)], [(2,7), (3,5), (5,4), (6,3), (37,2)]]),
  (2582, [[(2,6), (4,5), (5,3), (37,2)], [(2,7), (3,6), (4,5), (5,3), (24,2)], [(2,7), (3,6), (5,3), (40,2)]]),
  (2583, [[(2,6), (3,5), (8,3), (42,2)], [(2,7), (3,5), (4,4), (8,3), (38,2)], [(2,7), (3,5), (4,4), (11,3), (25,2)]]),
  (2584, [[(2,5), (4,4), (10,3), (36,2)], [(2,5), (6,4), (10,3), (16,2)], [(2,5), (7,3), (47,2)]]),
  (2585, [[(2,4), (12,3), (29,2)], [(2,6), (4,5), (5,4), (7,3), (23,2)], [(2,6), (6,4), (10,3), (15,2)]]),
  (2586, [[(2,5), (6,4), (9,3), (23,2)], [(2,6), (3,5), (7,3), (44,2)], [(2,6), (4,5), (5,4), (8,3), (19,2)]]),
  (2587, [[(2,6), (3,5), (4,4), (7,3), (41,2)], [(2,6), (3,5), (4,4), (10,3), (32,2)], [(2,6), (3,5), (5,4), (11,3), (18,2)]]),
  (2588, [[(2,5), (11,3), (35,2)], [(2,6), (3,5), (4,4), (9,3), (36,2)], [(2,6), (3,5), (4,4), (45,2)]]),
  (2589, [[(2,6), (3,4), (10,3), (38,2)], [(2,6), (5,4), (10,3), (30,2)], [(2,7), (3,6), (4,5), (8,3), (14,2)]]),
  (2590, [[(2,5), (13,3), (19,2)], [(2,6), (5,3), (49,2)], [(2,8), (5,3), (47,2)]]),
  (2591, [[(2,6), (3,3), (50,2)], [(2,8), (3,6), (4,4), (5,3), (35,2)], [(2,9), (3,6), (5,3), (35,2)]]),
  (2592, [[(2,5), (4,4), (12,3), (24,2)], [(2,5), (4,4), (48,2)], [(2,6), (3,5), (5,4), (6,3), (38,2)]]),
  (2593, [[(2,5), (5,4), (44,2)], [(2,6), (3,4), (8,3), (44,2)], [(2,7), (4,3), (49,2)]]),
  (2594, [[(2,4), (9,3), (43,2)], [(2,7), (3,6), (6,3), (39,2)], [(2,7), (3,6), (6,4), (21,2)]]),
  (2595, [[(2,8), (3,6), (4,4), (9,3), (25,2)], [(2,8), (3,6), (5,4), (9,3), (16,2)], [(2,9), (3,6), (5,4), (9,3)]]),
  (2596, [[(2,5), (4,3), (50,2)], [(2,6), (3,5), (4,4), (8,3), (39,2)], [(2,6), (4,4), (8,3), (42,2)]]),
  (2597, [[(2,7), (3,5), (5,4), (8,3), (33,2)], [(2,7), (3,6), (4,4), (10,3), (22,2)], [(2,8), (3,5), (5,4), (8,3), (31,2)]]),
  (2598, [[(2,6), (3,4), (13,3), (16,2)], [(2,7), (3,6), (5,4), (6,3), (30,2)], [(2,9), (3,5), (4,4), (11,3), (16,2)]]),
  (2599, [[(2,5), (3,4), (13,3), (17,2)], [(2,6), (3,5), (6,4), (8,3), (22,2)], [(2,6), (3,5), (11,3), (31,2)]]),
  (2600, [[(2,5), (3,4), (11,3), (34,2)], [(2,5), (5,4), (7,3), (40,2)], [(2,6), (3,5), (5,4), (8,3), (34,2)]]),
  (2601, [[(2,5), (12,3), (29,2)], [(2,6), (4,5), (9,3), (28,2)], [(2,6), (6,4), (8,3), (27,2)]]),
  (2602, [[(2,5), (7,4), (13,2)], [(2,6), (3,4), (12,3), (27,2)], [(2,7), (3,4), (13,3), (14,2)]]),
  (2603, [[(2,6), (3,5), (6,4), (10,3)], [(2,6), (3,5), (10,3), (36,2)], [(2,6), (6,4), (7,3), (30,2)]]),
  (2604, [[(2,6), (3,4), (7,3), (46,2)], [(2,7), (4,5), (5,4), (7,3), (22,2)], [(2,8), (3,5), (4,4), (43,2)]]),
  (2605, [[(2,6), (4,5), (5,4), (6,3), (26,2)], [(2,8), (3,6), (6,4), (18,2)], [(2,8), (3,6), (11,3), (17,2)]]),
  (2606, [[(2,5), (3,4), (9,3), (42,2)], [(2,7), (3,6), (4,5), (5,4), (10,2)], [(2,7), (4,5), (5,4), (9,3), (10,2)]]),
  (2607, [[(2,7), (3,5), (4,4), (6,3), (42,2)], [(2,7), (3,6), (4,4), (5,3), (37,2)], [(2,8), (3,7), (4,3), (10,2)]]),
  (2608, [[(2,6), (3,5), (5,4), (10,3), (26,2)], [(2,7), (6,4), (7,3), (29,2)], [(2,8), (3,5), (5,4), (10,3), (22,2)]]),
  (2609, [[(2,3), (51,2)], [(2,6), (4,5), (6,4), (15,2)], [(2,6), (4,5), (39,2)]]),
  (2610, [[(2,5), (5,4), (12,3), (15,2)], [(2,5), (9,3), (43,2)], [(2,6), (3,4), (4,3), (49,2)]]),
  (2611, [[(2,5), (5,4), (9,3), (35,2)], [(2,6), (3,5), (12,3), (24,2)], [(2,6), (3,5), (48,2)]]),
  (2612, [[(2,6), (4,4), (11,3), (31,2)], [(2,7), (3,5), (5,3), (46,2)], [(2,7), (3,5), (6,3), (45,2)]]),
  (2613, [[(2,4), (13,3), (20,2)], [(2,5), (3,4), (50,2)], [(2,5), (5,4), (8,3), (38,2)]]),
  (2614, [[(2,7), (13,3), (17,2)], [(2,8), (3,5), (11,3), (28,2)], [(2,8), (3,6), (9,3), (30,2)]]),
  (2615, [[(2,6), (3,5), (4,4), (12,3), (18,2)], [(2,6), (4,5), (11,3), (14,2)], [(2,7), (4,4), (11,3), (30,2)]]),
  (2616, [[(2,4), (10,3), (40,2)], [(2,6), (4,4), (10,3), (36,2)], [(2,6), (6,4), (10,3), (16,2)]]),
  (2617, [[(2,4), (51,2)], [(2,5), (4,4), (9,3), (40,2)], [(2,5), (6,4), (10,3), (17,2)]]),
  (2618, [[(2,5), (5,4), (10,3), (31,2)], [(2,6), (6,4), (9,3), (23,2)], [(2,7), (3,6), (4,5), (8,3), (15,2)]]),
  (2619, [[(2,7), (3,4), (9,3), (41,2)], [(2,7), (3,6), (5,4), (8,3), (25,2)], [(2,8), (3,5), (4,4), (7,3), (39,2)]]),
  (2620, [[(2,5), (4,4), (6,3), (46,2)], [(2,6), (11,3), (35,2)], [(2,7), (3,5), (6,4), (8,3), (21,2)]]),
  (2621, [[(2,6), (3,5), (6,4), (9,3), (17,2)], [(2,7), (3,5), (5,4), (10,3), (25,2)], [(2,7), (3,5), (6,4), (9,3), (15,2)]]),
  (2622, [[(2,5), (4,4), (5,3), (47,2)], [(2,6), (3,5), (5,4), (9,3), (31,2)], [(2,6), (3,5), (6,4), (7,3), (26,2)]]),
  (2623, [[(2,6), (3,5), (4,4), (11,3), (27,2)], [(2,8), (3,5), (5,4), (7,3), (34,2)], [(2,9), (3,5), (5,4), (7,3), (30,2)]]),
  (2624, [[(2,5), (6,4), (8,3), (28,2)], [(2,5), (6,4), (36,2)], [(2,6), (3,5), (4,4), (5,3), (44,2)]]),
  (2625, [[(2,5), (3,4), (12,3), (28,2)], [(2,6), (4,5), (5,4), (8,3), (20,2)], [(2,6), (5,4), (44,2)]]),
  (2626, [[(2,7), (3,6), (4,4), (9,3), (28,2)], [(2,7), (3,6), (4,5), (6,3), (23,2)], [(2,7), (3,6), (5,4), (10,3), (12,2)]]),
  (2627, [[(2,6), (3,5), (6,4), (32,2)], [(2,7), (3,6), (4,5), (5,4), (11,2)], [(2,7), (4,5), (5,4), (9,3), (11,2)]]),
  (2628, [[(2,6), (3,5), (4,4), (6,3), (43,2)], [(2,6), (4,3), (50,2)], [(2,7), (3,5), (6,4), (31,2)]]),
  (2629, [[(2,5), (7,4), (14,2)], [(2,5), (13,3), (20,2)], [(2,7), (3,4), (11,3), (33,2)]]),
  (2630, [[(2,8), (4,5), (5,3), (35,2)], [(2,10), (4,4), (5,3), (35,2)], [(3,7), (7,3), (10,2)]]),
  (2631, [[(2,6), (3,4), (13,3), (17,2)], [(2,7), (3,4), (13,3), (15,2)], [(2,7), (3,6), (4,5), (5,3), (25,2)]]),
  (2632, [[(2,5), (6,4), (7,3), (31,2)], [(2,5), (10,3), (40,2)], [(2,6), (3,4), (11,3), (34,2)]]),
  (2633, [[(2,4), (6,3), (49,2)], [(2,5), (3,4), (6,3), (48,2)], [(2,5), (6,4), (9,3), (24,2)]]),
  (2634, [[(2,5), (3,4), (10,3), (39,2)], [(2,5), (3,4), (13,3), (18,2)], [(2,6), (7,4), (13,2)]]),
  (2635, [[(2,7), (3,5), (5,4), (7,3), (36,2)], [(2,7), (3,5), (6,4), (7,3), (25,2)], [(2,9), (6,4), (7,3), (22,2)]]),
  (2636, [[(2,6), (3,5), (9,3), (40,2)], [(2,7), (4,5), (10,3), (22,2)], [(2,8), (3,5), (4,4), (8,3), (37,2)]]),
  (2637, [[(2,5), (5,4), (6,3), (42,2)], [(2,7), (3,6), (6,4), (22,2)], [(2,7), (6,4), (9,3), (22,2)]]),
  (2638, [[(2,6), (3,4), (9,3), (42,2)], [(2,6), (4,5), (5,4), (9,3), (14,2)], [(2,7), (3,4), (5,3), (48,2)]]),
  (2639, [[(2,5), (3,4), (5,3), (49,2)], [(2,6), (3,5), (6,3), (46,2)], [(2,8), (3,7), (14,2)]]),
  (2640, [[(2,6), (4,5), (6,4), (16,2)], [(2,7), (3,6), (4,4), (11,3), (14,2)], [(2,7), (3,6), (6,4), (7,3), (12,2)]]),
  (2641, [[(2,4), (5,3), (50,2)], [(2,5), (4,4), (12,3), (25,2)], [(2,5), (5,4), (12,3), (16,2)]]),
  (2642, [[(2,6), (5,4), (12,3), (15,2)], [(2,6), (9,3), (43,2)], [(2,7), (3,6), (4,4), (10,3), (23,2)]]),
  (2643, [[(2,4), (11,3), (36,2)], [(2,5), (4,4), (11,3), (32,2)], [(2,6), (5,4), (9,3), (35,2)]]),
  (2644, [[(2,4), (3,3), (51,2)], [(2,4), (8,3), (46,2)], [(2,4), (12,3), (30,2)]]),
  (2645, [[(2,6), (3,4), (50,2)], [(2,6), (5,4), (8,3), (38,2)], [(2,6), (5,4), (11,3), (25,2)]]),
  (2646, [[(2,7), (4,5), (5,3), (37,2)], [(2,8), (3,6), (4,4), (9,3), (26,2)], [(2,9), (3,6), (4,4), (5,3), (32,2)]]),
  (2647, [[(2,7), (3,5), (8,3), (42,2)], [(2,8), (4,5), (7,3), (32,2)], [(2,10), (4,4), (7,3), (32,2)]]),
  (2648, [[(2,7), (6,3), (48,2)], [(2,8), (4,5), (5,4), (7,3), (20,2)], [(2,9), (4,5), (5,4), (7,3), (12,2)]]),
  (2649, [[(2,5), (4,4), (8,3), (43,2)], [(2,5), (6,3), (49,2)], [(2,6), (4,4), (9,3), (40,2)]]),
  (2650, [[(2,5), (3,4), (8,3), (45,2)], [(2,6), (5,4), (10,3), (31,2)], [(2,7), (3,5), (7,3), (44,2)]]),
  (2651, [[(2,7), (3,5), (4,4), (7,3), (41,2)], [(2,7), (3,5), (4,4), (10,3), (32,2)], [(2,7), (3,5), (5,4), (11,3), (18,2)]]),
  (2652, [[(2,5), (6,4), (10,3), (18,2)], [(2,6), (3,5), (4,4), (10,3), (33,2)], [(2,6), (3,5), (4,4), (12,3), (19,2)]]),
  (2653, [[(2,7), (3,4), (10,3), (38,2)], [(2,7), (5,4), (10,3), (30,2)], [(2,8), (3,5), (5,4), (10,3), (23,2)]]),
  (2654, [[(2,4), (13,3), (21,2)], [(2,6), (4,4), (5,3), (47,2)], [(2,7), (5,3), (49,2)]]),
  (2655, [[(2,7), (3,3), (50,2)], [(2,8), (3,5), (4,4), (10,3), (30,2)], [(2,8), (3,5), (10,3), (34,2)]]),
  (2656, [[(2,5), (4,4), (7,3), (45,2)], [(2,6), (3,5), (6,4), (9,3), (18,2)], [(2,6), (4,5), (7,3), (35,2)]]),
  (2657, [[(2,5), (4,4), (10,3), (37,2)], [(2,5), (5,3), (50,2)], [(2,6), (3,4), (12,3), (28,2)]]),
  (2658, [[(2,5), (7,4), (15,2)], [(2,6), (4,5), (5,4), (6,3), (27,2)], [(2,6), (4,5), (9,3), (29,2)]]),
  (2659, [[(2,5), (6,4), (11,3)], [(2,5), (11,3), (36,2)], [(2,7), (3,6), (5,4), (6,3), (31,2)]]),
  (2660, [[(2,5), (3,3), (51,2)], [(2,5), (8,3), (46,2)], [(2,5), (12,3), (30,2)]]),
  (2661, [[(2,6), (3,5), (4,4), (9,3), (37,2)], [(2,6), (3,5), (5,4), (10,3), (27,2)], [(2,6), (7,4), (14,2)]]),
  (2662, [[(2,6), (3,5), (11,3), (32,2)], [(2,7), (3,4), (13,3), (16,2)], [(2,8), (3,5), (4,4), (11,3), (24,2)]]),
  (2663, [[(2,4), (7,3), (48,2)], [(2,6), (3,5), (5,4), (11,3), (20,2)], [(2,7), (3,5), (6,4), (8,3), (22,2)]]),
  (2664, [[(2,5), (5,4), (11,3), (26,2)], [(2,6), (4,5), (10,3), (24,2)], [(2,6), (6,4), (7,3), (31,2)]]),
  (2665, [[(2,5), (3,4), (7,3), (47,2)], [(2,6), (3,4), (6,3), (48,2)], [(2,6), (6,4), (9,3), (24,2)]]),
  (2666, [[(2,6), (3,4), (10,3), (39,2)], [(2,6), (3,4), (13,3), (18,2)], [(2,6), (4,5), (5,4), (8,3), (21,2)]]),
  (2667, [[(2,6), (4,5), (5,4), (9,3), (15,2)], [(2,7), (3,5), (6,4), (10,3)], [(2,7), (3,5), (10,3), (36,2)]]),
  (2668, [[(2,6), (3,5), (8,3), (43,2)], [(2,7), (3,4), (7,3), (46,2)], [(2,8), (3,5), (6,4), (8,3), (19,2)]]),
  (2669, [[(2,5), (3,4), (11,3), (35,2)], [(2,6), (3,5), (5,4), (6,3), (39,2)], [(2,6), (3,5), (5,4), (8,3), (35,2)]]),
  (2670, [[(2,5), (13,3), (21,2)], [(2,6), (3,5), (4,4), (7,3), (42,2)], [(2,7), (3,6), (5,4), (8,3), (26,2)]]),
  (2671, [[(2,5), (3,4), (13,3), (19,2)], [(2,6), (3,4), (5,3), (49,2)], [(2,8), (3,4), (5,3), (47,2)]]),
  (2672, [[(2,7), (3,5), (5,4), (10,3), (26,2)], [(2,7), (3,6), (11,3), (22,2)], [(2,8), (3,5), (9,3), (38,2)]]),
  (2673, [[(2,6), (4,4), (12,3), (25,2)], [(2,6), (4,5), (6,3), (37,2)], [(2,6), (4,5), (6,4), (17,2)]]),
  (2674, [[(2,5), (5,4), (12,3), (17,2)], [(2,6), (4,5), (5,4), (31,2)], [(2,7), (3,4), (4,3), (49,2)]]),
  (2675, [[(2,6), (3,5), (4,3), (48,2)], [(2,6), (3,5), (4,4), (8,3), (40,2)], [(2,6), (3,5), (6,4), (7,3), (27,2)]]),
  (2676, [[(2,6), (3,5), (10,3), (37,2)], [(2,7), (4,4), (11,3), (31,2)], [(2,8), (3,6), (4,5), (7,3), (18,2)]]),
  (2677, [[(2,5), (3,4), (4,3), (50,2)], [(2,7), (3,5), (5,4), (41,2)], [(2,7), (4,5), (5,4), (30,2)]]),
  (2678, [[(2,6), (3,5), (4,4), (11,3), (28,2)], [(2,7), (3,6), (5,4), (10,3), (14,2)], [(2,8), (13,3), (15,2)]]),
  (2679, [[(2,5), (7,3), (48,2)], [(2,6), (3,5), (4,4), (46,2)], [(2,7), (3,5), (4,4), (12,3), (18,2)]]),
  (2680, [[(2,7), (4,4), (10,3), (36,2)], [(2,7), (6,4), (10,3), (16,2)], [(2,7), (7,3), (47,2)]]),
  (2681, [[(2,4), (4,3), (51,2)], [(2,4), (9,3), (44,2)], [(2,5), (4,4), (13,3), (14,2)]]),
  (2682, [[(2,5), (3,4), (12,3), (29,2)], [(2,5), (5,4), (9,3), (36,2)], [(2,5), (5,4), (45,2)]]),
  (2683, [[(2,7), (3,6), (4,4), (9,3), (29,2)], [(2,8), (3,6), (4,5), (5,4), (7,2)], [(2,9), (3,5), (6,4), (7,3), (17,2)]]),
  (2684, [[(2,6), (6,4), (10,3), (18,2)], [(2,7), (11,3), (35,2)], [(2,8), (3,3), (49,2)]]),
  (2685, [[(2,6), (3,5), (5,4), (9,3), (32,2)], [(2,7), (3,5), (6,4), (9,3), (17,2)], [(2,7), (3,6), (4,3), (42,2)]]),
  (2686, [[(2,7), (3,5), (5,4), (9,3), (31,2)], [(2,7), (3,5), (6,4), (7,3), (26,2)], [(2,7), (13,3), (19,2)]]),
  (2687, [[(2,7), (3,5), (4,4), (11,3), (27,2)], [(2,9), (3,5), (4,4), (10,3), (26,2)], [(3,5), (10,3), (38,2)]]),
  (2688, [[(2,6), (4,4), (7,3), (45,2)], [(2,6), (4,5), (40,2)], [(2,7), (3,5), (4,4), (5,3), (44,2)]]),
  (2689, [[(2,5), (4,4), (49,2)], [(2,5), (6,4), (10,3), (19,2)], [(2,5), (7,4), (16,2)]]),
  (2690, [[(2,5), (5,4), (8,3), (39,2)], [(2,6), (7,4), (15,2)], [(2,8), (3,4), (12,3), (25,2)]]),
  (2691, [[(2,5), (3,4), (9,3), (43,2)], [(2,6), (3,5), (4,4), (12,3), (20,2)], [(2,6), (3,5), (6,4), (8,3), (24,2)]]),
  (2692, [[(2,5), (4,4), (12,3), (26,2)], [(2,6), (3,3), (51,2)], [(2,6), (3,5), (6,4), (33,2)]]),
  (2693, [[(2,6), (3,5), (6,4), (9,3), (19,2)], [(2,8), (3,5), (6,4), (9,3), (13,2)], [(2,9), (3,6), (4,4), (10,3), (14,2)]]),
  (2694, [[(2,8), (3,5), (5,4), (9,3), (29,2)], [(2,10), (3,6), (5,4), (6,3), (10,2)], [(3,6), (4,5), (5,4), (6,3), (10,2)]]),
  (2695, [[(2,5), (6,4), (7,3), (32,2)], [(2,7), (3,4), (13,3), (17,2)], [(2,7), (3,6), (5,4), (9,3), (22,2)]]),
  (2696, [[(2,6), (3,5), (5,4), (42,2)], [(2,6), (5,4), (11,3), (26,2)], [(2,7), (3,4), (11,3), (34,2)]]),
  (2697, [[(2,4), (10,3), (41,2)], [(2,4), (13,3), (22,2)], [(2,5), (4,3), (51,2)]]),
  (2698, [[(2,5), (4,4), (9,3), (41,2)], [(2,6), (4,5), (5,4), (9,3), (16,2)], [(2,7), (3,6), (4,4), (6,3), (37,2)]]),
  (2699, [[(2,8), (3,6), (4,4), (9,3), (27,2)], [(2,8), (3,6), (5,4), (33,2)], [(2,8), (3,7), (4,4)]]),
  (2700, [[(2,6), (3,5), (13,3), (14,2)], [(2,7), (3,5), (9,3), (40,2)], [(2,7), (3,6), (4,4), (11,3), (16,2)]]),
  (2701, [[(2,6), (3,4), (11,3), (35,2)], [(2,8), (4,5), (5,3), (36,2)], [(2,9), (3,5), (4,4), (9,3), (31,2)]]),
  (2702, [[(2,6), (13,3), (21,2)], [(2,7), (3,4), (9,3), (42,2)], [(2,7), (3,6), (4,5), (5,4), (14,2)]]),
  (2703, [[(2,6), (3,4), (13,3), (19,2)], [(2,7), (3,5), (6,3), (46,2)], [(2,8), (3,7), (4,3), (14,2)]]),
  (2704, [[(2,6), (3,5), (5,4), (11,3), (21,2)], [(2,7), (4,5), (6,4), (16,2)], [(2,8), (4,4), (7,3), (43,2)]]),
  (2705, [[(2,4), (12,3), (31,2)], [(2,7), (3,5), (5,3), (47,2)], [(2,8), (3,4), (4,3), (48,2)]]),
  (2706, [[(2,6), (5,4), (12,3), (17,2)], [(2,7), (3,6), (43,2)], [(2,7), (5,4), (12,3), (15,2)]]),
  (2707, [[(2,7), (3,6), (5,4), (10,3), (15,2)], [(2,7), (3,6), (5,4), (35,2)], [(2,7), (5,4), (9,3), (35,2)]]),
  (2708, [[(2,5), (4,4), (11,3), (33,2)], [(2,6), (3,5), (7,4)], [(2,6), (3,5), (49,2)]]),
  (2709, [[(2,5), (5,4), (12,3), (18,2)], [(2,6), (3,4), (4,3), (50,2)], [(2,6), (4,5), (5,4), (8,3), (22,2)]]),
  (2710, [[(2,5), (3,4), (13,3), (20,2)], [(2,5), (4,4), (13,3), (15,2)], [(2,7), (3,6), (4,5), (9,3), (10,2)]]),
  (2711, [[(2,6), (3,5), (12,3), (26,2)], [(2,6), (7,3), (48,2)], [(2,8), (3,5), (4,4), (8,3), (38,2)]]),
  (2712, [[(2,3), (52,2)], [(2,8), (3,7), (5,3), (12,2)], [(2,8), (4,5), (7,3), (33,2)]]),
  (2713, [[(2,5), (3,4), (10,3), (40,2)], [(2,5), (4,4), (6,3), (47,2)], [(2,5), (10,3), (41,2)]]),
  (2714, [[(2,5), (3,4), (51,2)], [(2,6), (3,4), (12,3), (29,2)], [(2,6), (5,4), (9,3), (36,2)]]),
  (2715, [[(2,6), (3,5), (4,4), (6,3), (44,2)], [(2,8), (3,6), (4,5), (5,4), (9,2)], [(2,8), (7,3), (46,2)]]),
  (2716, [[(2,4), (11,3), (37,2)], [(2,6), (3,5), (5,4), (10,3), (28,2)], [(2,7), (3,5), (4,4), (10,3), (33,2)]]),
  (2717, [[(2,5), (4,4), (5,3), (48,2)], [(2,5), (5,4), (11,3), (27,2)], [(2,6), (3,5), (9,3), (41,2)]]),
  (2718, [[(2,7), (4,4), (5,3), (47,2)], [(2,9), (3,5), (6,4), (7,3), (18,2)], [(2,11), (4,4), (5,3), (17,2)]]),
  (2719, [[(2,6), (3,5), (4,4), (10,3), (34,2)], [(2,6), (3,5), (5,4), (7,3), (38,2)], [(2,10), (3,5), (4,4), (10,3), (14,2)]]),
  (2720, [[(2,4), (52,2)], [(2,7), (3,5), (6,4), (9,3), (18,2)], [(2,7), (4,5), (7,3), (35,2)]]),
  (2721, [[(2,5), (12,3), (31,2)], [(2,6), (4,4), (49,2)], [(2,6), (6,4), (10,3), (19,2)]]),
  (2722, [[(2,5), (5,4), (6,3), (43,2)], [(2,5), (7,4), (17,2)], [(2,6), (5,4), (8,3), (39,2)]]),
  (2723, [[(2,6), (3,4), (9,3), (43,2)], [(2,7), (3,6), (5,4), (8,3), (27,2)], [(2,8), (3,7), (6,3), (8,2)]]),
  (2724, [[(2,6), (3,5), (6,4), (10,3), (11,2)], [(2,6), (4,4), (12,3), (26,2)], [(2,7), (3,5), (5,4), (12,3)]]),
  (2725, [[(2,7), (3,5), (4,4), (9,3), (37,2)], [(2,7), (3,5), (5,4), (10,3), (27,2)], [(2,7), (3,6), (5,4), (7,3), (30,2)]]),
  (2726, [[(2,7), (3,5), (11,3), (32,2)], [(2,8), (3,6), (5,4), (6,3), (30,2)], [(3,6), (5,4), (6,3), (34,2)]]),
  (2727, [[(2,6), (3,5), (11,3), (33,2)], [(2,6), (4,5), (6,4), (7,3)], [(2,6), (4,5), (7,3), (36,2)]]),
  (2728, [[(2,5), (6,4), (10,3), (20,2)], [(2,7), (4,5), (10,3), (24,2)], [(2,7), (6,4), (7,3), (31,2)]]),
  (2729, [[(2,6), (3,5), (13,3), (15,2)], [(2,6), (4,3), (51,2)], [(2,6), (6,4), (37,2)]]),
  (2730, [[(2,5), (3,4), (6,3), (49,2)], [(2,6), (3,5), (6,4), (7,3), (28,2)], [(2,6), (4,4), (9,3), (41,2)]]),
  (2731, [[(2,6), (4,5), (5,4), (9,3), (17,2)], [(2,7), (3,6), (4,5), (5,4), (15,2)], [(2,7), (3,6), (4,5), (9,3), (11,2)]]),
  (2732, [[(2,4), (6,3), (50,2)], [(2,5), (4,4), (10,3), (38,2)], [(2,5), (11,3), (37,2)]]),
  (2733, [[(2,5), (6,4), (9,3), (26,2)], [(2,7), (3,5), (5,4), (6,3), (39,2)], [(2,7), (3,5), (5,4), (8,3), (35,2)]]),
  (2734, [[(2,6), (4,5), (5,3), (39,2)], [(2,7), (3,5), (4,4), (7,3), (42,2)], [(2,8), (3,6), (4,5), (5,4), (10,2)]]),
  (2735, [[(2,6), (3,5), (4,4), (11,3), (29,2)], [(2,7), (3,4), (5,3), (49,2)], [(2,7), (3,6), (4,5), (5,3), (27,2)]]),
  (2736, [[(2,5), (4,4), (8,3), (44,2)], [(2,5), (52,2)], [(2,6), (3,5), (4,4), (9,3), (38,2)]]),
  (2737, [[(2,4), (8,3), (47,2)], [(2,6), (4,5), (5,4), (32,2)], [(2,7), (4,4), (12,3), (25,2)]]),
  (2738, [[(2,5), (3,4), (5,3), (50,2)], [(2,7), (3,6), (4,4), (10,3), (25,2)], [(2,7), (3,6), (5,4), (10,3), (16,2)]]),
  (2739, [[(2,7), (3,5), (4,3), (48,2)], [(2,7), (3,5), (4,4), (8,3), (40,2)], [(2,7), (3,5), (6,4), (7,3), (27,2)]]),
  (2740, [[(2,5), (3,4), (11,3), (36,2)], [(2,5), (6,4), (8,3), (30,2)], [(2,6), (3,5), (5,4), (8,3), (36,2)]]),
  (2741, [[(2,5), (3,4), (8,3), (46,2)], [(2,5), (3,4), (12,3), (30,2)], [(2,5), (4,4), (13,3), (16,2)]]),
  (2742, [[(2,4), (5,3), (51,2)], [(2,4), (13,3), (23,2)], [(2,6), (3,4), (13,3), (20,2)]]),
  (2743, [[(2,6), (4,5), (11,3), (18,2)], [(2,7), (3,5), (4,4), (46,2)], [(2,8), (4,4), (11,3), (30,2)]]),
  (2744, [[(2,8), (3,5), (5,4), (11,3), (17,2)], [(2,10), (3,4), (7,3), (36,2)], [(2,10), (6,4), (7,3), (9,2)]]),
  (2745, [[(2,5), (4,4), (12,3), (27,2)], [(2,6), (3,4), (10,3), (40,2)], [(2,6), (4,4), (6,3), (47,2)]]),
  (2746, [[(2,5), (5,4), (10,3), (33,2)], [(2,5), (5,4), (12,3), (19,2)], [(2,6), (3,4), (51,2)]]),
  (2747, [[(2,4), (3,3), (52,2)], [(2,5), (4,4), (7,3), (46,2)], [(2,6), (3,5), (5,4), (11,3), (22,2)]]),
  (2748, [[(2,5), (6,3), (50,2)], [(2,6), (3,5), (5,4), (6,3), (40,2)], [(2,6), (4,5), (6,3), (38,2)]]),
  (2749, [[(2,6), (4,4), (5,3), (48,2)], [(2,6), (5,4), (11,3), (27,2)], [(2,7), (3,5), (5,4), (9,3), (32,2)]]),
  (2750, [[(2,6), (3,5), (5,4), (9,3), (33,2)], [(2,9), (4,5), (5,3), (33,2)], [(1,7), (2,6), (4,4), (5,3), (48,2)]]),
  (2751, [[(2,5), (3,4), (13,3), (21,2)], [(2,6), (3,5), (10,3), (38,2)], [(2,9), (3,6), (4,5), (5,3), (19,2)]]),
  (2752, [[(2,7), (3,6), (4,4), (7,3), (36,2)], [(2,7), (3,6), (6,4), (7,3), (16,2)], [(2,7), (4,4), (7,3), (45,2)]]),
  (2753, [[(2,5), (8,3), (47,2)], [(2,6), (12,3), (31,2)], [(2,7), (3,6), (4,5), (7,3), (23,2)]]),
  (2754, [[(2,6), (4,5), (5,4), (8,3), (23,2)], [(2,6), (5,4), (6,3), (43,2)], [(2,6), (7,4), (17,2)]]),
  (2755, [[(2,5), (5,4), (9,3), (37,2)], [(2,6), (3,5), (4,4), (7,3), (43,2)], [(2,6), (3,5), (8,3), (44,2)]]),
  (2756, [[(2,6), (3,5), (4,4), (8,3), (41,2)], [(2,6), (4,5), (8,3), (34,2)], [(2,7), (3,3), (51,2)]]),
  (2757, [[(2,5), (7,4), (18,2)], [(2,7), (3,5), (6,4), (9,3), (19,2)], [(2,7), (3,6), (10,3), (30,2)]]),
  (2758, [[(2,5), (5,3), (51,2)], [(2,5), (13,3), (23,2)], [(2,9), (3,6), (5,4), (6,3), (26,2)]]),
  (2759, [[(2,6), (3,5), (6,4), (34,2)], [(2,7), (3,6), (4,4), (5,3), (39,2)], [(2,8), (3,4), (13,3), (15,2)]]),
  (2760, [[(2,4), (7,3), (49,2)], [(2,4), (14,3)], [(2,5), (3,4), (7,3), (48,2)]]),
  (2761, [[(2,7), (3,4), (7,3), (47,2)], [(2,9), (4,5), (10,3), (15,2)], [(2,9), (4,5), (35,2)]]),
  (2762, [[(2,6), (3,4), (6,3), (49,2)], [(2,7), (3,6), (4,5), (5,4), (16,2)], [(2,7), (4,5), (5,4), (9,3), (16,2)]]),
  (2763, [[(2,5), (3,3), (52,2)], [(2,8), (3,5), (5,4), (7,3), (36,2)], [(2,8), (3,5), (6,4), (7,3), (25,2)]]),
  (2764, [[(2,5), (5,4), (7,3), (42,2)], [(2,6), (3,5), (12,3), (27,2)], [(2,6), (4,4), (10,3), (38,2)]]),
  (2765, [[(2,6), (6,4), (9,3), (26,2)], [(2,7), (3,4), (11,3), (35,2)], [(2,7), (3,6), (6,4), (8,3), (10,2)]]),
  (2766, [[(2,6), (3,5), (7,3), (46,2)], [(2,6), (4,5), (5,4), (9,3), (18,2)], [(2,7), (13,3), (21,2)]]),
  (2767, [[(2,7), (3,4), (13,3), (19,2)], [(2,8), (3,7), (18,2)], [(2,10), (3,5), (11,3), (13,2)]]),
  (2768, [[(2,4), (12,3), (32,2)], [(2,6), (4,4), (8,3), (44,2)], [(2,6), (52,2)]]),
  (2769, [[(2,5), (5,4), (8,3), (40,2)], [(2,5), (6,4), (10,3), (21,2)], [(2,6), (4,5), (41,2)]]),
  (2770, [[(2,4), (9,3), (45,2)], [(2,6), (3,4), (5,3), (50,2)], [(2,6), (4,5), (5,4), (6,3), (29,2)]]),
  (2771, [[(2,7), (3,6), (4,5), (5,4), (6,3), (7,2)], [(2,7), (3,6), (5,4), (10,3), (17,2)], [(2,10), (3,6), (9,3), (17,2)]]),
  (2772, [[(2,5), (5,4), (11,3), (28,2)], [(2,5), (6,4), (38,2)], [(2,6), (3,4), (11,3), (36,2)]]),
  (2773, [[(2,5), (5,4), (46,2)], [(2,6), (3,4), (8,3), (46,2)], [(2,6), (3,4), (12,3), (30,2)]]),
  (2774, [[(2,5), (4,4), (13,3), (17,2)], [(2,8), (4,5), (5,3), (37,2)], [(2,10), (4,4), (5,3), (37,2)]]),
  (2775, [[(2,5), (4,4), (11,3), (34,2)], [(2,6), (3,5), (4,4), (12,3), (22,2)], [(2,7), (3,5), (12,3), (26,2)]]),
  (2776, [[(2,5), (7,3), (49,2)], [(2,5), (14,3)], [(2,8), (6,3), (48,2)]]),
  (2777, [[(2,6), (4,4), (12,3), (27,2)], [(2,7), (3,5), (4,4), (5,3), (45,2)], [(2,7), (4,4), (13,3), (14,2)]]),
  (2778, [[(2,5), (3,4), (4,3), (51,2)], [(2,5), (3,4), (9,3), (44,2)], [(2,6), (4,5), (9,3), (31,2)]]),
  (2779, [[(2,6), (4,4), (7,3), (46,2)], [(2,7), (3,5), (4,4), (6,3), (44,2)], [(2,7), (3,6), (4,5), (9,3), (13,2)]]),
  (2780, [[(2,4), (10,3), (42,2)], [(2,6), (4,5), (11,3), (19,2)], [(2,6), (6,3), (50,2)]]),
  (2781, [[(2,5), (4,4), (9,3), (42,2)], [(2,6), (3,5), (5,4), (43,2)], [(2,7), (3,5), (9,3), (41,2)]]),
  (2782, [[(2,8), (5,3), (49,2)], [(3,5), (6,4), (7,3), (30,2)], [(4,4), (5,3), (49,2)]]),
  (2783, [[(2,6), (3,4), (13,3), (21,2)], [(2,7), (3,5), (4,4), (10,3), (34,2)], [(2,7), (3,5), (5,4), (7,3), (38,2)]]),
  (2784, [[(2,4), (4,3), (52,2)], [(2,5), (12,3), (32,2)], [(2,6), (4,5), (6,4), (20,2)]]),
  (2785, [[(2,5), (5,4), (12,3), (20,2)], [(2,6), (4,5), (5,4), (7,3), (27,2)], [(2,6), (8,3), (47,2)]]),
  (2786, [[(2,5), (6,4), (9,3), (27,2)], [(2,5), (9,3), (45,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (8,2)]]),
  (2787, [[(2,6), (3,5), (6,4), (7,3), (29,2)], [(2,6), (5,4), (9,3), (37,2)], [(2,7), (3,4), (9,3), (43,2)]]),
  (2788, [[(2,5), (4,4), (50,2)], [(2,6), (3,5), (4,4), (10,3), (35,2)], [(2,7), (3,5), (6,4), (10,3), (11,2)]]),
  (2789, [[(2,4), (13,3), (24,2)], [(2,6), (3,5), (7,4), (9,2)], [(2,6), (7,4), (18,2)]]),
  (2790, [[(2,6), (5,3), (51,2)], [(2,6), (13,3), (23,2)], [(2,7), (3,6), (4,5), (5,3), (28,2)]]),
  (2791, [[(2,4), (11,3), (38,2)], [(2,6), (3,5), (6,4), (8,3), (26,2)], [(2,6), (4,5), (6,4), (7,3), (8,2)]]),
  (2792, [[(2,6), (3,4), (7,3), (48,2)], [(2,6), (3,5), (5,4), (11,3), (23,2)], [(2,6), (6,4), (7,3), (33,2)]]),
  (2793, [[(2,6), (3,5), (13,3), (17,2)], [(2,7), (3,5), (13,3), (15,2)], [(2,7), (3,6), (4,5), (8,3), (20,2)]]),
  (2794, [[(2,5), (3,4), (10,3), (41,2)], [(2,5), (3,4), (13,3), (22,2)], [(2,5), (7,4), (19,2)]]),
  (2795, [[(2,6), (3,3), (52,2)], [(2,7), (3,6), (4,5), (5,4), (17,2)], [(2,7), (4,5), (5,4), (9,3), (17,2)]]),
  (2796, [[(2,5), (10,3), (42,2)], [(2,6), (3,5), (5,4), (7,3), (39,2)], [(2,6), (5,4), (7,3), (42,2)]]),
  (2797, [[(2,8), (3,6), (4,4), (11,3), (15,2)], [(2,8), (4,5), (5,4), (6,3), (26,2)], [(2,9), (3,6), (11,3), (15,2)]]),
  (2798, [[(2,7), (4,5), (5,3), (39,2)], [(2,8), (3,6), (5,4), (8,3), (26,2)], [(2,9), (3,5), (4,4), (7,3), (38,2)]]),
  (2799, [[(2,6), (3,5), (6,4), (10,3), (14,2)], [(2,7), (3,5), (4,4), (11,3), (29,2)], [(2,8), (3,7), (4,4), (10,2)]]),
  (2800, [[(2,5), (4,3), (52,2)], [(2,5), (4,4), (12,3), (28,2)], [(2,6), (3,5), (9,3), (42,2)]]),
  (2801, [[(2,5), (6,4), (8,3), (31,2)], [(2,6), (4,5), (5,4), (8,3), (24,2)], [(2,6), (5,4), (8,3), (40,2)]]),
  (2802, [[(2,5), (3,4), (12,3), (31,2)], [(2,6), (4,5), (5,4), (33,2)], [(2,8), (3,4), (4,3), (49,2)]]),
  (2803, [[(2,5), (6,4), (11,3), (12,2)], [(2,6), (4,5), (5,4), (9,3), (19,2)], [(2,7), (3,6), (4,4), (9,3), (31,2)]]),
  (2804, [[(2,6), (3,5), (4,4), (5,3), (46,2)], [(2,6), (3,5), (4,4), (6,3), (45,2)], [(2,6), (5,4), (11,3), (28,2)]]),
  (2805, [[(2,5), (13,3), (24,2)], [(2,6), (5,4), (46,2)], [(2,7), (3,6), (4,4), (11,3), (19,2)]]),
  (2806, [[(2,6), (4,4), (13,3), (17,2)], [(2,7), (3,4), (13,3), (20,2)], [(2,7), (3,6), (4,5), (9,3), (14,2)]]),
  (2807, [[(2,5), (11,3), (38,2)], [(2,6), (3,5), (50,2)], [(2,6), (4,4), (11,3), (34,2)]]),
  (2808, [[(2,5), (4,4), (6,3), (48,2)], [(2,6), (3,5), (7,4), (10,2)], [(2,6), (4,5), (6,4), (7,3), (9,2)]]),
  (2809, [[(2,5), (4,4), (10,3), (39,2)], [(2,5), (4,4), (13,3), (18,2)], [(2,5), (5,4), (6,3), (44,2)]]),
  (2810, [[(2,6), (3,4), (4,3), (51,2)], [(2,6), (3,4), (9,3), (44,2)], [(2,7), (3,4), (51,2)]]),
  (2811, [[(2,7), (3,5), (5,4), (11,3), (22,2)], [(2,7), (3,5), (6,4), (10,3), (12,2)], [(2,7), (3,6), (9,3), (35,2)]]),
  (2812, [[(2,5), (6,4), (10,3), (22,2)], [(2,7), (3,5), (5,4), (6,3), (40,2)], [(2,7), (4,5), (6,3), (38,2)]]),
  (2813, [[(2,5), (3,4), (11,3), (37,2)], [(2,5), (5,4), (10,3), (34,2)], [(2,6), (3,5), (4,4), (9,3), (39,2)]]),
  (2814, [[(2,5), (4,4), (5,3), (49,2)], [(2,7), (3,5), (5,4), (9,3), (33,2)], [(2,8), (3,5), (5,4), (9,3), (31,2)]]),
  (2815, [[(2,7), (3,5), (10,3), (38,2)], [(2,8), (3,5), (4,4), (11,3), (27,2)], [(2,9), (3,5), (11,3), (27,2)]]),
  (2816, [[(2,6), (3,5), (6,4), (9,3), (22,2)], [(2,6), (4,5), (12,3)], [(2,6), (12,3), (32,2)]]),
  (2817, [[(2,3), (53,2)], [(2,5), (3,4), (52,2)], [(2,6), (3,5), (5,4), (9,3), (34,2)]]),
  (2818, [[(2,6), (6,4), (9,3), (27,2)], [(2,6), (9,3), (45,2)], [(2,7), (3,6), (10,3), (31,2)]]),
  (2819, [[(2,6), (3,5), (12,3), (28,2)], [(2,6), (4,5), (11,3), (20,2)], [(2,7), (3,5), (4,4), (7,3), (43,2)]]),
  (2820, [[(2,6), (3,5), (4,4), (12,3), (23,2)], [(2,6), (4,4), (50,2)], [(2,7), (3,5), (4,4), (8,3), (41,2)]]),
  (2821, [[(2,9), (3,5), (5,4), (6,3), (35,2)], [(2,9), (3,5), (5,4), (10,3), (21,2)], [(2,9), (3,6), (4,4), (10,3), (18,2)]]),
  (2822, [[(2,7), (3,6), (4,5), (5,4), (6,3), (10,2)], [(3,5), (5,4), (9,3), (35,2)], [(5,4), (13,3)]]),
  (2823, [[(2,7), (3,5), (6,4), (34,2)], [(2,8), (3,4), (13,3), (17,2)], [(2,8), (3,6), (5,4), (9,3), (22,2)]]),
  (2824, [[(2,7), (3,5), (4,4), (13,3)], [(2,7), (3,5), (13,3), (16,2)], [(2,7), (6,4), (10,3), (20,2)]]),
  (2825, [[(2,4), (53,2)], [(2,5), (4,4), (8,3), (45,2)], [(2,6), (4,5), (6,3), (39,2)]]),
  (2826, [[(2,5), (5,4), (12,3), (21,2)], [(2,6), (3,4), (10,3), (41,2)], [(2,6), (3,4), (13,3), (22,2)]]),
  (2827, [[(2,5), (6,4), (7,3), (34,2)], [(2,6), (3,5), (6,3), (48,2)], [(2,6), (4,5), (6,4), (7,3), (10,2)]]),
  (2828, [[(2,5), (6,4), (11,3), (13,2)], [(2,6), (3,5), (6,4), (10,3), (15,2)], [(2,6), (3,5), (6,4), (35,2)]]),
  (2829, [[(2,5), (3,4), (6,3), (50,2)], [(2,5), (5,4), (11,3), (29,2)], [(2,6), (3,5), (5,4), (6,3), (41,2)]]),
  (2830, [[(2,5), (5,4), (9,3), (38,2)], [(2,7), (3,5), (7,3), (46,2)], [(2,7), (3,6), (4,5), (5,4), (18,2)]]),
  (2831, [[(2,7), (3,6), (5,3), (43,2)], [(2,8), (3,5), (6,3), (46,2)], [(2,8), (3,7), (4,3), (18,2)]]),
  (2832, [[(2,4), (8,3), (48,2)], [(2,6), (3,5), (5,4), (10,3), (30,2)], [(2,6), (4,3), (52,2)]]),
  (2833, [[(2,4), (6,3), (51,2)], [(2,4), (12,3), (33,2)], [(2,5), (7,4), (20,2)]]),
  (2834, [[(2,5), (3,4), (8,3), (47,2)], [(2,6), (3,4), (12,3), (31,2)], [(2,6), (4,5), (5,4), (10,3), (11,2)]]),
  (2835, [[(2,6), (6,4), (11,3), (12,2)], [(2,7), (3,6), (4,5), (9,3), (15,2)], [(2,7), (3,6), (5,4), (8,3), (29,2)]]),
  (2836, [[(2,7), (3,4), (11,3), (36,2)], [(2,7), (3,5), (4,3), (49,2)], [(2,7), (3,5), (4,4), (47,2)]]),
  (2837, [[(2,6), (13,3), (24,2)], [(2,7), (3,4), (8,3), (46,2)], [(2,7), (3,4), (12,3), (30,2)]]),
  (2838, [[(2,4), (13,3), (25,2)], [(2,7), (3,6), (4,4), (5,3), (40,2)], [(2,8), (3,6), (4,5), (9,3), (10,2)]]),
  (2839, [[(2,5), (3,4), (5,3), (51,2)], [(2,5), (3,4), (13,3), (23,2)], [(2,6), (3,5), (4,4), (8,3), (42,2)]]),
  (2840, [[(2,5), (4,4), (7,3), (47,2)], [(2,6), (4,4), (6,3), (48,2)], [(2,6), (4,5), (5,4), (7,3), (28,2)]]),
  (2841, [[(2,5), (6,4), (9,3), (28,2)], [(2,5), (53,2)], [(2,6), (4,4), (10,3), (39,2)]]),
  (2842, [[(2,6), (3,5), (4,4), (7,3), (44,2)], [(2,6), (4,5), (5,4), (9,3), (20,2)], [(2,7), (3,6), (4,4), (10,3), (27,2)]]),
  (2843, [[(2,7), (3,6), (4,5), (5,4), (6,3), (11,2)], [(2,7), (3,6), (5,4), (10,3), (19,2)], [(2,7), (4,4), (7,3), (46,2)]]),
  (2844, [[(2,5), (4,4), (11,3), (35,2)], [(2,6), (3,5), (6,4), (8,3), (27,2)], [(2,6), (3,5), (8,3), (45,2)]]),
  (2845, [[(2,4), (5,3), (52,2)], [(2,6), (3,4), (11,3), (37,2)], [(2,6), (5,4), (10,3), (34,2)]]),
  (2846, [[(2,5), (4,4), (13,3), (19,2)], [(2,6), (3,5), (6,4), (7,3), (30,2)], [(2,6), (4,4), (5,3), (49,2)]]),
  (2847, [[(2,7), (3,4), (13,3), (21,2)], [(2,7), (3,6), (4,5), (5,3), (29,2)], [(2,9), (3,6), (4,4), (5,3), (35,2)]]),
  (2848, [[(2,5), (8,3), (48,2)], [(2,6), (4,5), (6,4), (7,3), (11,2)], [(2,7), (4,5), (6,4), (20,2)]]),
  (2849, [[(2,5), (5,4), (7,3), (43,2)], [(2,5), (6,3), (51,2)], [(2,5), (6,4), (39,2)]]),
  (2850, [[(2,5), (5,4), (8,3), (41,2)], [(2,6), (4,5), (5,4), (8,3), (25,2)], [(2,7), (3,6), (4,4), (6,3), (39,2)]]),
  (2851, [[(2,7), (3,5), (6,4), (7,3), (29,2)], [(2,7), (3,6), (5,4), (37,2)], [(2,7), (5,4), (9,3), (37,2)]]),
  (2852, [[(2,4), (3,3), (53,2)], [(2,6), (3,5), (7,4), (12,2)], [(2,6), (4,5), (42,2)]]),
  (2853, [[(2,7), (3,5), (7,4), (9,2)], [(2,7), (7,4), (18,2)], [(2,8), (3,5), (4,4), (9,3), (37,2)]]),
  (2854, [[(2,5), (5,4), (13,3)], [(2,5), (13,3), (25,2)], [(2,7), (3,6), (5,4), (6,3), (34,2)]]),
  (2855, [[(2,5), (6,4), (11,3), (14,2)], [(2,6), (3,5), (4,4), (11,3), (31,2)], [(2,7), (3,5), (6,4), (8,3), (26,2)]]),
  (2856, [[(2,6), (3,5), (5,4), (12,3), (14,2)], [(2,7), (3,4), (7,3), (48,2)], [(2,7), (3,5), (5,4), (11,3), (23,2)]]),
  (2857, [[(2,5), (3,4), (7,3), (49,2)], [(2,5), (3,4), (14,3)], [(2,5), (4,4), (12,3), (29,2)]]),
  (2858, [[(2,6), (5,4), (12,3), (21,2)], [(2,7), (3,5), (4,4), (11,3), (30,2)], [(2,7), (3,5), (11,3), (34,2)]]),
  (2859, [[(2,4), (7,3), (50,2)], [(2,6), (3,5), (4,4), (10,3), (36,2)], [(2,6), (3,5), (6,4), (10,3), (16,2)]]),
  (2860, [[(2,6), (4,5), (11,3), (21,2)], [(2,6), (6,4), (11,3), (13,2)], [(2,7), (3,5), (5,4), (7,3), (39,2)]]),
  (2861, [[(2,4), (9,3), (46,2)], [(2,5), (5,3), (52,2)], [(2,6), (3,4), (6,3), (50,2)]]),
  (2862, [[(2,6), (5,4), (9,3), (38,2)], [(2,8), (3,5), (4,4), (7,3), (42,2)], [(2,9), (3,5), (7,3), (42,2)]]),
  (2863, [[(2,6), (3,5), (11,3), (35,2)], [(2,7), (3,5), (6,4), (10,3), (14,2)], [(2,8), (3,4), (5,3), (49,2)]]),
  (2864, [[(2,5), (6,4), (8,3), (32,2)], [(2,7), (3,5), (9,3), (42,2)], [(2,7), (3,6), (11,3), (26,2)]]),
  (2865, [[(2,4), (10,3), (43,2)], [(2,5), (3,4), (12,3), (32,2)], [(2,6), (3,5), (13,3), (19,2)]]),
  (2866, [[(2,5), (4,4), (9,3), (43,2)], [(2,5), (5,4), (47,2)], [(2,6), (3,4), (8,3), (47,2)]]),
  (2867, [[(2,5), (3,4), (9,3), (45,2)], [(2,6), (3,5), (4,4), (12,3), (24,2)], [(2,6), (3,5), (4,4), (48,2)]]),
  (2868, [[(2,4), (11,3), (39,2)], [(2,5), (3,3), (53,2)], [(2,6), (3,5), (5,4), (44,2)]]),
  (2869, [[(2,5), (5,4), (12,3), (22,2)], [(2,6), (4,5), (5,4), (34,2)], [(2,7), (5,4), (46,2)]]),
  (2870, [[(2,7), (4,4), (13,3), (17,2)], [(2,8), (3,5), (4,4), (11,3), (28,2)], [(2,8), (3,6), (4,4), (9,3), (30,2)]]),
  (2871, [[(2,6), (3,4), (5,3), (51,2)], [(2,6), (3,4), (13,3), (23,2)], [(2,6), (3,5), (4,3), (50,2)]]),
  (2872, [[(2,6), (4,4), (7,3), (47,2)], [(2,6), (4,5), (10,3), (28,2)], [(2,7), (3,5), (7,4), (10,2)]]),
  (2873, [[(2,6), (6,4), (9,3), (28,2)], [(2,6), (53,2)], [(2,8), (3,7), (4,4), (5,3), (7,2)]]),
  (2874, [[(2,5), (7,4), (21,2)], [(2,7), (3,4), (4,3), (51,2)], [(2,7), (3,4), (9,3), (44,2)]]),
  (2875, [[(2,5), (7,3), (50,2)], [(2,6), (3,5), (5,4), (7,3), (40,2)], [(2,6), (4,5), (7,3), (38,2)]]),
  (2876, [[(2,6), (3,5), (12,3), (29,2)], [(2,6), (4,4), (11,3), (35,2)], [(2,8), (6,4), (10,3), (18,2)]]),
  (2877, [[(2,5), (3,4), (10,3), (42,2)], [(2,5), (9,3), (46,2)], [(2,6), (3,5), (7,4), (13,2)]]),
  (2878, [[(2,6), (4,4), (13,3), (19,2)], [(2,9), (3,5), (6,4), (7,3), (22,2)], [(1,6), (2,5), (3,4), (10,3), (42,2)]]),
  (2879, [[(2,9), (3,5), (5,4), (7,3), (34,2)], [(2,11), (3,4), (5,3), (25,2)], [(3,6), (5,3), (45,2)]]),
  (2880, [[(2,6), (8,3), (48,2)], [(2,7), (3,5), (6,4), (9,3), (22,2)], [(2,7), (4,5), (12,3)]]),
  (2881, [[(2,5), (3,4), (4,3), (52,2)], [(2,5), (10,3), (43,2)], [(2,6), (5,4), (7,3), (43,2)]]),
  (2882, [[(2,5), (5,4), (10,3), (35,2)], [(2,6), (4,5), (5,4), (10,3), (13,2)], [(2,6), (5,4), (8,3), (41,2)]]),
  (2883, [[(2,6), (4,5), (5,4), (9,3), (21,2)], [(2,7), (3,5), (12,3), (28,2)], [(2,7), (4,5), (11,3), (20,2)]]),
  (2884, [[(2,5), (6,4), (11,3), (15,2)], [(2,5), (11,3), (39,2)], [(2,7), (3,5), (4,4), (12,3), (23,2)]]),
  (2885, [[(2,5), (4,4), (13,3), (20,2)], [(2,6), (3,5), (5,4), (12,3), (15,2)], [(2,6), (3,5), (9,3), (43,2)]]),
  (2886, [[(2,5), (3,4), (13,3), (24,2)], [(2,6), (3,5), (5,4), (9,3), (35,2)], [(2,6), (5,4), (13,3)]]),
  (2887, [[(2,6), (6,4), (11,3), (14,2)], [(2,7), (3,6), (5,4), (9,3), (26,2)], [(2,8), (3,6), (4,4), (5,3), (39,2)]]),
  (2888, [[(2,5), (3,4), (11,3), (38,2)], [(2,5), (4,4), (10,3), (40,2)], [(2,5), (5,4), (11,3), (30,2)]]),
  (2889, [[(2,4), (4,3), (53,2)], [(2,4), (13,3), (26,2)], [(2,5), (4,4), (51,2)]]),
  (2890, [[(2,6), (4,5), (5,4), (6,3), (31,2)], [(2,7), (3,4), (10,3), (41,2)], [(2,7), (3,4), (13,3), (22,2)]]),
  (2891, [[(2,7), (3,5), (6,3), (48,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (13,2)], [(2,7), (4,5), (6,4), (7,3), (10,2)]]),
  (2892, [[(2,6), (3,5), (4,4), (9,3), (40,2)], [(2,6), (3,5), (6,4), (10,3), (17,2)], [(2,7), (3,5), (6,4), (10,3), (15,2)]]),
  (2893, [[(2,6), (3,5), (5,4), (10,3), (31,2)], [(2,6), (5,3), (52,2)], [(2,7), (3,5), (5,4), (6,3), (41,2)]]),
  (2894, [[(2,6), (4,5), (5,3), (41,2)], [(2,7), (3,6), (5,4), (8,3), (30,2)], [(2,8), (13,3), (21,2)]]),
  (2895, [[(2,6), (3,5), (4,4), (6,3), (46,2)], [(2,8), (3,4), (13,3), (19,2)], [(2,8), (3,7), (4,4), (14,2)]]),
  (2896, [[(2,5), (6,4), (7,3), (35,2)], [(2,6), (4,5), (6,4), (7,3), (13,2)], [(2,6), (4,5), (6,4), (8,3)]]),
  (2897, [[(2,6), (3,4), (12,3), (32,2)], [(2,6), (3,5), (4,4), (5,3), (47,2)], [(2,6), (4,5), (5,4), (7,3), (29,2)]]),
  (2898, [[(2,5), (5,4), (6,3), (45,2)], [(2,5), (6,4), (9,3), (29,2)], [(2,6), (4,4), (9,3), (43,2)]]),
  (2899, [[(2,6), (3,4), (9,3), (45,2)], [(2,6), (3,5), (6,4), (8,3), (28,2)], [(2,6), (3,5), (6,4), (36,2)]]),
  (2900, [[(2,4), (12,3), (34,2)], [(2,6), (3,3), (53,2)], [(2,7), (3,6), (4,4), (7,3), (38,2)]]),
  (2901, [[(2,6), (4,5), (5,4), (8,3), (26,2)], [(2,6), (5,4), (12,3), (22,2)], [(2,7), (13,3), (24,2)]]),
  (2902, [[(2,9), (3,6), (4,4), (9,3), (26,2)], [(2,10), (3,6), (4,5), (5,3)], [(2,10), (3,6), (5,3), (32,2)]]),
  (2903, [[(2,6), (4,5), (11,3), (22,2)], [(2,7), (3,5), (4,4), (8,3), (42,2)], [(2,7), (3,5), (5,4), (11,3), (24,2)]]),
  (2904, [[(2,5), (6,4), (10,3), (24,2)], [(2,6), (3,5), (7,4), (14,2)], [(2,6), (3,5), (13,3), (20,2)]]),
  (2905, [[(2,5), (4,3), (53,2)], [(2,5), (4,4), (6,3), (49,2)], [(2,5), (13,3), (26,2)]]),
  (2906, [[(2,6), (4,5), (9,3), (33,2)], [(2,6), (7,4), (21,2)], [(2,7), (3,5), (4,4), (7,3), (44,2)]]),
  (2907, [[(2,5), (5,4), (9,3), (39,2)], [(2,6), (3,5), (6,4), (7,3), (31,2)], [(2,6), (3,5), (10,3), (40,2)]]),
  (2908, [[(2,6), (3,5), (6,4), (9,3), (24,2)], [(2,6), (3,5), (51,2)], [(2,7), (3,5), (6,4), (8,3), (27,2)]]),
  (2909, [[(2,6), (3,4), (10,3), (42,2)], [(2,6), (4,5), (5,4), (10,3), (14,2)], [(2,6), (9,3), (46,2)]]),
  (2910, [[(2,7), (3,5), (6,4), (7,3), (30,2)], [(2,7), (4,4), (5,3), (49,2)], [(2,10), (3,5), (5,4), (9,3), (17,2)]]),
  (2911, [[(2,8), (3,5), (4,4), (10,3), (34,2)], [(2,8), (3,5), (5,4), (7,3), (38,2)], [(2,9), (3,5), (4,4), (10,3), (30,2)]]),
  (2912, [[(2,6), (3,5), (5,4), (6,3), (42,2)], [(2,7), (4,5), (6,4), (7,3), (11,2)], [(3,7), (5,4), (10,2)]]),
  (2913, [[(2,5), (4,4), (5,3), (50,2)], [(2,6), (3,4), (4,3), (52,2)], [(2,6), (4,5), (6,4), (23,2)]]),
  (2914, [[(2,5), (5,4), (12,3), (23,2)], [(2,6), (5,4), (10,3), (35,2)], [(2,7), (3,6), (5,4), (7,3), (33,2)]]),
  (2915, [[(2,5), (4,4), (11,3), (36,2)], [(2,5), (6,4), (11,3), (16,2)], [(2,8), (3,4), (9,3), (43,2)]]),
  (2916, [[(2,5), (4,4), (8,3), (46,2)], [(2,5), (4,4), (12,3), (30,2)], [(2,5), (12,3), (34,2)]]),
  (2917, [[(2,5), (7,4), (22,2)], [(2,6), (4,4), (13,3), (20,2)], [(2,7), (3,6), (11,3), (27,2)]]),
  (2918, [[(2,6), (3,4), (13,3), (24,2)], [(2,6), (3,5), (4,4), (11,3), (32,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (14,2)]]),
  (2919, [[(2,7), (3,5), (4,4), (11,3), (31,2)], [(2,7), (3,6), (4,4), (5,3), (41,2)], [(2,8), (3,5), (11,3), (33,2)]]),
  (2920, [[(2,6), (3,4), (11,3), (38,2)], [(2,6), (4,4), (10,3), (40,2)], [(2,6), (5,4), (11,3), (30,2)]]),
  (2921, [[(2,6), (4,4), (51,2)], [(2,7), (3,6), (4,4), (8,3), (36,2)], [(2,7), (3,6), (6,4), (8,3), (16,2)]]),
  (2922, [[(2,5), (3,4), (53,2)], [(2,7), (3,6), (4,5), (8,3), (23,2)], [(2,7), (3,6), (6,3), (43,2)]]),
  (2923, [[(2,6), (4,5), (6,4), (7,3), (14,2)], [(2,7), (3,5), (4,4), (10,3), (36,2)], [(2,7), (3,5), (6,4), (10,3), (16,2)]]),
  (2924, [[(2,3), (54,2)], [(2,6), (3,5), (4,4), (8,3), (43,2)], [(2,6), (3,5), (6,3), (49,2)]]),
  (2925, [[(2,7), (3,4), (6,3), (50,2)], [(2,7), (3,5), (6,4), (9,3), (23,2)], [(2,7), (5,4), (11,3), (29,2)]]),
  (2926, [[(2,5), (4,4), (13,3), (21,2)], [(2,6), (4,5), (5,4), (9,3), (22,2)], [(2,7), (3,6), (5,4), (38,2)]]),
  (2927, [[(2,6), (3,5), (6,4), (10,3), (18,2)], [(2,7), (3,5), (11,3), (35,2)], [(2,8), (3,5), (4,4), (11,3), (29,2)]]),
  (2928, [[(2,5), (6,4), (40,2)], [(2,6), (6,4), (7,3), (35,2)], [(2,7), (3,6), (4,4), (11,3), (22,2)]]),
  (2929, [[(2,4), (8,3), (49,2)], [(2,5), (3,4), (8,3), (48,2)], [(2,5), (6,4), (8,3), (33,2)]]),
  (2930, [[(2,5), (3,4), (6,3), (51,2)], [(2,5), (3,4), (12,3), (33,2)], [(2,6), (5,4), (6,3), (45,2)]]),
  (2931, [[(2,6), (3,5), (4,4), (7,3), (45,2)], [(2,7), (3,5), (4,4), (12,3), (24,2)], [(2,7), (3,5), (4,4), (48,2)]]),
  (2932, [[(2,4), (54,2)], [(2,6), (3,5), (4,4), (10,3), (37,2)], [(2,6), (3,5), (5,3), (50,2)]]),
  (2933, [[(2,5), (5,4), (8,3), (42,2)], [(2,6), (3,5), (7,4), (15,2)], [(2,7), (4,5), (5,4), (34,2)]]),
  (2934, [[(2,6), (3,5), (6,4), (11,3)], [(2,6), (3,5), (11,3), (36,2)], [(2,7), (3,6), (4,5), (9,3), (18,2)]]),
  (2935, [[(2,5), (3,4), (13,3), (25,2)], [(2,5), (4,4), (7,3), (48,2)], [(2,6), (3,5), (8,3), (46,2)]]),
  (2936, [[(2,4), (6,3), (52,2)], [(2,5), (5,4), (7,3), (44,2)], [(2,6), (6,4), (10,3), (24,2)]]),
  (2937, [[(2,6), (4,3), (53,2)], [(2,6), (4,4), (6,3), (49,2)], [(2,6), (4,5), (43,2)]]),
  (2938, [[(2,6), (4,5), (5,4), (10,3), (15,2)], [(2,6), (4,5), (5,4), (35,2)], [(2,7), (3,6), (4,5), (6,3), (29,2)]]),
  (2939, [[(2,6), (3,5), (5,4), (11,3), (26,2)], [(2,6), (5,4), (9,3), (39,2)], [(2,7), (3,5), (5,4), (7,3), (40,2)]]),
  (2940, [[(2,7), (3,5), (12,3), (29,2)], [(2,7), (3,6), (5,4), (9,3), (27,2)], [(2,7), (4,4), (11,3), (35,2)]]),
  (2941, [[(2,7), (3,5), (7,4), (13,2)], [(2,8), (3,6), (5,4), (11,3)], [(2,8), (3,6), (8,3), (38,2)]]),
  (2942, [[(2,4), (13,3), (27,2)], [(2,5), (3,4), (5,3), (52,2)], [(2,7), (4,4), (13,3), (19,2)]]),
  (2943, [[(2,8), (3,5), (10,3), (38,2)], [(2,10), (3,5), (10,3), (26,2)], [(3,3), (54,2)]]),
  (2944, [[(2,7), (8,3), (48,2)], [(2,9), (3,6), (6,4), (7,3), (8,2)], [(2,10), (3,5), (4,4), (5,3), (36,2)]]),
  (2945, [[(2,5), (7,4), (8,3)], [(2,5), (8,3), (49,2)], [(2,6), (3,5), (13,3), (21,2)]]),
  (2946, [[(2,6), (5,4), (12,3), (23,2)], [(2,7), (3,6), (4,3), (45,2)], [(2,7), (3,6), (10,3), (33,2)]]),
  (2947, [[(2,4), (11,3), (40,2)], [(2,6), (4,4), (11,3), (36,2)], [(2,6), (6,4), (11,3), (16,2)]]),
  (2948, [[(2,5), (6,4), (11,3), (17,2)], [(2,5), (54,2)], [(2,6), (4,4), (8,3), (46,2)]]),
  (2949, [[(2,5), (5,4), (11,3), (31,2)], [(2,6), (3,5), (5,4), (12,3), (17,2)], [(2,6), (7,4), (22,2)]]),
  (2950, [[(2,4), (5,3), (53,2)], [(2,7), (3,5), (5,4), (9,3), (35,2)], [(2,7), (5,4), (13,3)]]),
  (2951, [[(2,7), (6,4), (11,3), (14,2)], [(2,8), (3,5), (6,4), (34,2)], [(2,9), (3,5), (6,4), (30,2)]]),
  (2952, [[(2,4), (10,3), (44,2)], [(2,5), (6,3), (52,2)], [(2,6), (4,5), (6,4), (7,3), (15,2)]]),
  (2953, [[(2,5), (4,4), (9,3), (44,2)], [(2,5), (5,4), (10,3), (36,2)], [(2,5), (6,4), (10,3), (25,2)]]),
  (2954, [[(2,4), (9,3), (47,2)], [(2,6), (3,4), (53,2)], [(2,6), (3,5), (7,3), (48,2)]]),
  (2955, [[(2,7), (3,6), (5,4), (8,3), (31,2)], [(2,7), (3,6), (9,3), (37,2)], [(2,8), (3,7), (4,4), (16,2)]]),
  (2956, [[(2,5), (3,4), (7,3), (50,2)], [(2,6), (3,5), (4,4), (13,3), (14,2)], [(2,6), (3,5), (5,4), (7,3), (41,2)]]),
  (2957, [[(2,5), (6,4), (9,3), (30,2)], [(2,6), (3,5), (5,4), (9,3), (36,2)], [(2,6), (3,5), (5,4), (45,2)]]),
  (2958, [[(2,5), (3,4), (9,3), (46,2)], [(2,5), (13,3), (27,2)], [(2,6), (4,4), (13,3), (21,2)]]),
  (2959, [[(2,4), (3,3), (54,2)], [(2,7), (3,5), (4,4), (6,3), (46,2)], [(2,8), (3,6), (5,3), (43,2)]]),
  (2960, [[(2,4), (7,3), (51,2)], [(2,6), (4,5), (6,4), (24,2)], [(2,6), (6,4), (40,2)]]),
  (2961, [[(2,5), (5,4), (12,3), (24,2)], [(2,5), (5,4), (48,2)], [(2,6), (3,4), (8,3), (48,2)]]),
  (2962, [[(2,5), (3,4), (10,3), (43,2)], [(2,5), (7,4), (23,2)], [(2,6), (3,4), (6,3), (51,2)]]),
  (2963, [[(2,5), (11,3), (40,2)], [(2,7), (3,4), (9,3), (45,2)], [(2,7), (3,5), (6,4), (8,3), (28,2)]]),
  (2964, [[(2,6), (3,5), (4,4), (49,2)], [(2,6), (3,5), (6,4), (10,3), (19,2)], [(2,6), (3,5), (7,4), (16,2)]]),
  (2965, [[(2,5), (3,4), (11,3), (39,2)], [(2,6), (3,5), (5,4), (8,3), (39,2)], [(2,6), (5,4), (8,3), (42,2)]]),
  (2966, [[(2,5), (5,3), (53,2)], [(2,7), (3,6), (5,4), (10,3), (22,2)], [(2,8), (3,6), (4,4), (5,3), (40,2)]]),
  (2967, [[(2,5), (6,4), (7,3), (36,2)], [(2,6), (3,4), (13,3), (25,2)], [(2,6), (3,5), (4,4), (12,3), (26,2)]]),
  (2968, [[(2,5), (10,3), (44,2)], [(2,6), (5,4), (7,3), (44,2)], [(2,7), (3,5), (7,4), (14,2)]]),
  (2969, [[(2,4), (12,3), (35,2)], [(2,5), (4,4), (10,3), (41,2)], [(2,5), (4,4), (13,3), (22,2)]]),
  (2970, [[(2,5), (9,3), (47,2)], [(2,6), (3,5), (6,4), (7,3), (32,2)], [(2,7), (3,6), (4,5), (5,4), (7,3), (11,2)]]),
  (2971, [[(2,6), (4,5), (5,4), (9,3), (23,2)], [(2,7), (3,5), (6,4), (7,3), (31,2)], [(2,7), (3,5), (10,3), (40,2)]]),
  (2972, [[(2,6), (3,5), (4,3), (51,2)], [(2,6), (3,5), (6,4), (37,2)], [(2,6), (3,5), (9,3), (44,2)]]),
  (2973, [[(2,6), (3,5), (4,4), (9,3), (41,2)], [(2,6), (4,5), (9,3), (34,2)], [(2,7), (3,4), (10,3), (42,2)]]),
  (2974, [[(2,6), (3,4), (5,3), (52,2)], [(3,6), (5,4), (11,3), (17,2)], [(1,7), (2,6), (3,5), (4,4), (9,3), (41,2)]]),
  (2975, [[(2,5), (3,3), (54,2)], [(2,8), (3,4), (13,3), (21,2)], [(2,8), (3,6), (4,5), (5,3), (29,2)]]),
  (2976, [[(2,5), (7,3), (51,2)], [(2,7), (3,5), (5,4), (6,3), (42,2)], [(2,8), (4,5), (6,4), (20,2)]]),
  (2977, [[(2,5), (4,4), (12,3), (31,2)], [(2,6), (4,5), (5,3), (42,2)], [(2,6), (4,5), (6,4), (8,3), (9,2)]]),
  (2978, [[(2,7), (3,6), (4,5), (5,4), (6,3), (16,2)], [(2,7), (5,4), (10,3), (35,2)], [(2,8), (3,6), (4,4), (6,3), (39,2)]]),
  (2979, [[(2,8), (3,5), (6,4), (7,3), (29,2)], [(2,8), (3,6), (5,4), (37,2)], [(2,8), (3,7), (4,4), (6,3), (8,2)]]),
  (2980, [[(2,6), (6,4), (11,3), (17,2)], [(2,6), (54,2)], [(2,7), (3,5), (4,4), (12,3), (25,2)]]),
  (2981, [[(2,6), (5,4), (11,3), (31,2)], [(2,7), (3,6), (5,4), (7,3), (34,2)], [(2,7), (4,4), (13,3), (20,2)]]),
  (2982, [[(2,7), (3,4), (13,3), (24,2)], [(2,7), (3,5), (4,4), (11,3), (32,2)], [(2,7), (3,6), (5,4), (11,3), (13,2)]]),
  (2983, [[(2,5), (6,4), (11,3), (18,2)], [(2,6), (3,5), (4,4), (11,3), (33,2)], [(2,6), (4,5), (6,4), (7,3), (16,2)]]),
  (2984, [[(2,6), (3,5), (5,4), (12,3), (18,2)], [(2,6), (6,3), (52,2)], [(2,7), (3,4), (11,3), (38,2)]]),
  (2985, [[(2,4), (14,3), (15,2)], [(2,5), (12,3), (35,2)], [(2,6), (3,5), (4,4), (13,3), (15,2)]]),
  (2986, [[(2,5), (3,4), (4,3), (53,2)], [(2,5), (3,4), (13,3), (26,2)], [(2,5), (5,4), (9,3), (40,2)]]),
  (2987, [[(2,7), (4,5), (6,4), (7,3), (14,2)], [(2,8), (3,3), (52,2)], [(2,9), (3,6), (5,4), (10,3), (11,2)]]),
  (2988, [[(2,5), (4,4), (11,3), (37,2)], [(2,6), (3,4), (7,3), (50,2)], [(2,6), (3,5), (4,4), (6,3), (47,2)]]),
  (2989, [[(2,5), (5,4), (6,3), (46,2)], [(2,6), (6,4), (9,3), (30,2)], [(2,7), (3,6), (6,4), (8,3), (18,2)]]),
  (2990, [[(2,6), (3,4), (9,3), (46,2)], [(2,6), (13,3), (27,2)], [(2,7), (3,6), (4,5), (5,4), (22,2)]]),
  (2991, [[(2,7), (3,5), (6,4), (10,3), (18,2)], [(2,8), (3,5), (6,4), (10,3), (14,2)], [(2,8), (3,7), (4,3), (22,2)]]),
  (2992, [[(2,5), (4,4), (52,2)], [(2,6), (3,5), (4,4), (5,3), (48,2)], [(2,6), (3,5), (5,4), (11,3), (27,2)]]),
  (2993, [[(2,6), (5,4), (12,3), (24,2)], [(2,6), (5,4), (48,2)], [(2,7), (3,6), (4,5), (5,4), (7,3), (12,2)]]),
  (2994, [[(2,6), (3,4), (10,3), (43,2)], [(2,6), (7,4), (23,2)], [(2,7), (3,6), (4,4), (8,3), (37,2)]]),
  (2995, [[(2,6), (4,5), (11,3), (24,2)], [(2,6), (11,3), (40,2)], [(2,7), (3,5), (4,4), (7,3), (45,2)]]),
  (2996, [[(2,4), (4,3), (54,2)], [(2,5), (6,4), (8,3), (34,2)], [(2,6), (3,5), (12,3), (31,2)]]),
  (2997, [[(2,4), (13,3), (28,2)], [(2,5), (3,4), (12,3), (34,2)], [(2,6), (3,4), (11,3), (39,2)]]),
  (2998, [[(2,6), (5,3), (53,2)], [(2,7), (3,5), (6,4), (11,3)], [(2,7), (3,5), (11,3), (36,2)]]),
  (2999, [[(2,6), (6,4), (7,3), (36,2)], [(2,7), (3,5), (8,3), (46,2)], [(2,7), (3,5), (12,3), (30,2)]]),
  (3000, [[(2,6), (10,3), (44,2)], [(2,7), (6,4), (10,3), (24,2)], [(2,8), (3,5), (7,4), (10,2)]]),
  (3001, [[(2,5), (14,3), (15,2)], [(2,6), (4,4), (10,3), (41,2)], [(2,6), (4,4), (13,3), (22,2)]]),
  (3002, [[(2,6), (4,5), (5,4), (10,3), (17,2)], [(2,6), (9,3), (47,2)], [(2,7), (3,6), (4,4), (5,3), (42,2)]]),
  (3003, [[(2,6), (3,5), (6,4), (10,3), (20,2)], [(2,7), (3,5), (5,4), (11,3), (26,2)], [(2,7), (3,6), (5,4), (39,2)]]),
  (3004, [[(2,5), (4,4), (6,3), (50,2)], [(2,5), (6,4), (10,3), (26,2)], [(2,9), (3,5), (6,4), (8,3), (21,2)]]),
  (3005, [[(2,8), (3,5), (4,4), (9,3), (39,2)], [(2,8), (3,5), (5,4), (8,3), (37,2)], [(2,8), (3,6), (4,4), (42,2)]]),
  (3006, [[(2,10), (3,5), (6,4), (7,3), (10,2)], [(1,9), (2,8), (3,5), (4,4), (9,3), (39,2)], [(1,9), (2,8), (3,5), (5,4), (8,3), (37,2)]]),
  (3007, [[(2,6), (3,3), (54,2)], [(2,6), (3,5), (4,4), (10,3), (38,2)], [(2,6), (3,5), (11,3), (37,2)]]),
  (3008, [[(2,6), (3,5), (6,4), (9,3), (26,2)], [(2,6), (7,3), (51,2)], [(2,7), (3,6), (4,5), (7,3), (28,2)]]),
  (3009, [[(2,5), (4,4), (8,3), (47,2)], [(2,5), (6,4), (41,2)], [(2,5), (7,4), (24,2)]]),
  (3010, [[(2,5), (5,4), (12,3), (25,2)], [(2,7), (3,6), (4,4), (6,3), (41,2)], [(2,7), (3,6), (4,4), (12,3), (13,2)]]),
  (3011, [[(2,6), (3,5), (4,4), (8,3), (44,2)], [(2,6), (3,5), (52,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (17,2)]]),
  (3012, [[(2,5), (4,3), (54,2)], [(2,5), (5,4), (11,3), (32,2)], [(2,6), (4,5), (12,3), (14,2)]]),
  (3013, [[(2,5), (13,3), (28,2)], [(2,7), (3,5), (5,4), (12,3), (17,2)], [(2,7), (3,6), (4,4), (10,3), (30,2)]]),
  (3014, [[(2,5), (4,4), (5,3), (51,2)], [(2,5), (4,4), (13,3), (23,2)], [(2,10), (4,5), (5,3), (29,2)]]),
  (3015, [[(2,6), (3,5), (6,4), (8,3), (30,2)], [(2,6), (6,4), (11,3), (18,2)], [(2,8), (3,6), (5,4), (9,3), (26,2)]]),
  (3016, [[(2,4), (14,3), (16,2)], [(2,6), (3,5), (4,4), (13,3), (16,2)], [(2,6), (4,5), (6,4), (7,3), (17,2)]]),
  (3017, [[(2,6), (4,5), (5,4), (7,3), (31,2)], [(2,6), (4,5), (6,4), (8,3), (11,2)], [(2,6), (12,3), (35,2)]]),
  (3018, [[(2,5), (5,4), (8,3), (43,2)], [(2,5), (6,4), (9,3), (31,2)], [(2,6), (3,4), (4,3), (53,2)]]),
  (3019, [[(2,8), (3,5), (6,3), (48,2)], [(2,8), (3,6), (4,5), (5,4), (6,3), (13,2)], [(2,8), (3,7), (24,2)]]),
  (3020, [[(2,5), (6,4), (11,3), (19,2)], [(2,6), (3,5), (4,4), (12,3), (27,2)], [(2,6), (4,4), (11,3), (37,2)]]),
  (3021, [[(2,6), (3,5), (5,4), (10,3), (33,2)], [(2,6), (3,5), (5,4), (12,3), (19,2)], [(2,6), (5,4), (6,3), (46,2)]]),
  (3022, [[(2,6), (3,5), (4,4), (7,3), (46,2)], [(2,7), (4,4), (13,3), (21,2)], [(2,8), (3,6), (5,4), (8,3), (30,2)]]),
  (3023, [[(2,6), (3,5), (6,3), (50,2)], [(2,8), (3,7), (4,4), (18,2)], [(2,9), (3,7), (18,2)]]),
  (3024, [[(2,6), (4,4), (52,2)], [(2,6), (4,5), (44,2)], [(2,7), (4,5), (6,4), (24,2)]]),
  (3025, [[(2,5), (5,4), (7,3), (45,2)], [(2,7), (3,4), (8,3), (48,2)], [(2,7), (3,6), (4,5), (10,3), (12,2)]]),
  (3026, [[(2,5), (3,4), (8,3), (49,2)], [(2,5), (5,4), (10,3), (37,2)], [(2,5), (7,4), (8,3), (9,2)]]),
  (3027, [[(2,8), (3,6), (4,5), (9,3), (17,2)], [(2,8), (6,4), (11,3), (12,2)], [(2,10), (3,5), (6,4), (7,3), (11,2)]]),
  (3028, [[(2,4), (8,3), (50,2)], [(2,4), (11,3), (41,2)], [(2,6), (3,5), (8,3), (47,2)]]),
  (3029, [[(2,5), (3,4), (54,2)], [(2,6), (3,4), (12,3), (34,2)], [(2,7), (3,5), (5,4), (8,3), (39,2)]]),
  (3030, [[(2,6), (3,5), (5,4), (9,3), (37,2)], [(2,7), (3,6), (4,5), (5,3), (32,2)], [(2,7), (3,6), (9,3), (38,2)]]),
  (3031, [[(2,6), (4,5), (7,3), (40,2)], [(2,7), (3,4), (13,3), (25,2)], [(2,7), (3,5), (4,4), (12,3), (26,2)]]),
  (3032, [[(2,5), (4,4), (7,3), (49,2)], [(2,5), (4,4), (14,3)], [(2,5), (14,3), (16,2)]]),
  (3033, [[(2,3), (55,2)], [(2,5), (3,4), (6,3), (52,2)], [(2,6), (3,5), (5,3), (51,2)]]),
  (3034, [[(2,7), (3,5), (6,4), (7,3), (32,2)], [(2,8), (3,5), (4,4), (7,3), (44,2)], [(2,8), (3,6), (4,5), (5,3), (30,2)]]),
  (3035, [[(2,6), (3,5), (6,4), (7,3), (33,2)], [(2,7), (3,6), (4,5), (5,4), (23,2)], [(2,7), (4,5), (5,4), (9,3), (23,2)]]),
  (3036, [[(2,6), (4,4), (6,3), (50,2)], [(2,6), (6,4), (10,3), (26,2)], [(2,7), (3,5), (4,3), (51,2)]]),
  (3037, [[(2,6), (4,5), (5,4), (10,3), (18,2)], [(2,7), (3,5), (4,4), (9,3), (41,2)], [(2,7), (3,6), (4,3), (46,2)]]),
  (3038, [[(2,7), (3,4), (5,3), (52,2)], [(2,7), (3,6), (5,4), (11,3), (15,2)], [(2,8), (3,5), (6,4), (7,3), (30,2)]]),
  (3039, [[(2,5), (3,4), (13,3), (27,2)], [(2,6), (3,5), (5,4), (7,3), (42,2)], [(2,9), (3,3), (50,2)]]),
  (3040, [[(2,4), (12,3), (36,2)], [(2,5), (4,4), (12,3), (32,2)], [(2,5), (6,4), (7,3), (37,2)]]),
  (3041, [[(2,4), (6,3), (53,2)], [(2,4), (10,3), (45,2)], [(2,4), (55,2)]]),
  (3042, [[(2,5), (4,4), (9,3), (45,2)], [(2,6), (4,5), (9,3), (35,2)], [(2,6), (5,4), (12,3), (25,2)]]),
  (3043, [[(2,9), (3,6), (5,4), (6,3), (31,2)], [(3,6), (6,4), (9,3), (17,2)], [(1,6), (2,5), (4,4), (9,3), (45,2)]]),
  (3044, [[(2,5), (3,4), (11,3), (40,2)], [(2,5), (8,3), (50,2)], [(2,5), (11,3), (41,2)]]),
  (3045, [[(2,5), (7,4), (8,3), (10,2)], [(2,6), (13,3), (28,2)], [(2,7), (3,6), (4,5), (5,4), (7,3), (14,2)]]),
  (3046, [[(2,6), (4,4), (5,3), (51,2)], [(2,6), (4,4), (13,3), (23,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (18,2)]]),
  (3047, [[(2,5), (3,4), (5,3), (53,2)], [(2,6), (3,5), (5,4), (11,3), (28,2)], [(2,6), (3,5), (6,4), (38,2)]]),
  (3048, [[(2,6), (3,5), (5,4), (46,2)], [(2,7), (3,5), (5,4), (12,3), (18,2)], [(2,7), (6,3), (52,2)]]),
  (3049, [[(2,4), (9,3), (48,2)], [(2,4), (14,3), (17,2)], [(2,5), (3,4), (10,3), (44,2)]]),
  (3050, [[(2,5), (5,4), (13,3), (14,2)], [(2,6), (3,5), (4,4), (11,3), (34,2)], [(2,6), (5,4), (8,3), (43,2)]]),
  (3051, [[(2,5), (3,4), (9,3), (47,2)], [(2,6), (3,5), (7,3), (49,2)], [(2,6), (3,5), (14,3)]]),
  (3052, [[(2,5), (4,4), (10,3), (42,2)], [(2,6), (6,4), (11,3), (19,2)], [(2,7), (3,4), (7,3), (50,2)]]),
  (3053, [[(2,7), (3,6), (6,4), (30,2)], [(2,7), (6,4), (9,3), (30,2)], [(2,8), (3,4), (6,3), (50,2)]]),
  (3054, [[(2,4), (13,3), (29,2)], [(2,7), (3,4), (9,3), (46,2)], [(2,7), (3,6), (13,3)]]),
  (3055, [[(2,8), (3,5), (11,3), (35,2)], [(2,8), (3,7), (8,3), (10,2)], [(2,9), (3,7), (4,4), (10,2)]]),
  (3056, [[(2,5), (6,4), (12,3)], [(2,5), (12,3), (36,2)], [(2,6), (3,5), (4,4), (9,3), (42,2)]]),
  (3057, [[(2,4), (5,3), (54,2)], [(2,5), (3,4), (7,3), (51,2)], [(2,5), (6,3), (53,2)]]),
  (3058, [[(2,5), (5,4), (49,2)], [(2,5), (7,4), (25,2)], [(2,6), (3,4), (8,3), (49,2)]]),
  (3059, [[(2,5), (6,4), (11,3), (20,2)], [(2,6), (3,5), (12,3), (32,2)], [(2,7), (4,5), (11,3), (24,2)]]),
  (3060, [[(2,6), (3,5), (5,4), (12,3), (20,2)], [(2,6), (4,5), (6,4), (26,2)], [(2,7), (3,5), (12,3), (31,2)]]),
  (3061, [[(2,5), (4,4), (13,3), (24,2)], [(2,5), (5,4), (12,3), (26,2)], [(2,6), (3,4), (54,2)]]),
  (3062, [[(2,6), (4,5), (5,3), (43,2)], [(2,7), (5,3), (53,2)], [(2,8), (3,6), (4,5), (9,3), (18,2)]]),
  (3063, [[(2,4), (7,3), (52,2)], [(2,5), (4,4), (11,3), (38,2)], [(2,6), (3,5), (4,4), (50,2)]]),
  (3064, [[(2,6), (4,4), (7,3), (49,2)], [(2,6), (4,4), (14,3)], [(2,6), (14,3), (16,2)]]),
  (3065, [[(2,5), (6,4), (8,3), (35,2)], [(2,5), (9,3), (48,2)], [(2,5), (14,3), (17,2)]]),
  (3066, [[(2,5), (3,4), (12,3), (35,2)], [(2,5), (7,4), (8,3), (11,2)], [(2,6), (4,5), (5,4), (8,3), (29,2)]]),
  (3067, [[(2,5), (5,4), (9,3), (41,2)], [(2,6), (4,5), (5,4), (9,3), (25,2)], [(2,7), (3,5), (6,4), (10,3), (20,2)]]),
  (3068, [[(2,4), (3,3), (55,2)], [(2,6), (4,5), (6,3), (42,2)], [(2,8), (3,5), (12,3), (29,2)]]),
  (3069, [[(2,6), (3,5), (7,4), (19,2)], [(2,7), (3,6), (4,4), (8,3), (38,2)], [(2,7), (3,6), (4,4), (11,3), (25,2)]]),
  (3070, [[(2,5), (13,3), (29,2)], [(2,8), (4,4), (13,3), (19,2)], [(2,9), (3,5), (5,4), (9,3), (31,2)]]),
  (3071, [[(2,6), (3,4), (13,3), (27,2)], [(2,6), (3,5), (10,3), (42,2)], [(2,7), (3,3), (54,2)]]),
  (3072, [[(2,6), (4,4), (12,3), (32,2)], [(2,6), (4,5), (12,3), (16,2)], [(2,6), (6,4), (7,3), (37,2)]]),
  (3073, [[(2,5), (5,3), (54,2)], [(2,7), (4,4), (12,3), (31,2)], [(2,7), (4,5), (5,4), (8,3), (28,2)]]),
  (3074, [[(2,6), (4,4), (9,3), (45,2)], [(2,6), (4,5), (5,4), (10,3), (19,2)], [(2,7), (3,6), (4,4), (10,3), (31,2)]]),
  (3075, [[(2,6), (3,5), (4,3), (52,2)], [(2,6), (3,5), (4,4), (12,3), (28,2)], [(2,7), (3,5), (4,4), (8,3), (44,2)]]),
  (3076, [[(2,6), (3,4), (11,3), (40,2)], [(2,6), (3,5), (6,4), (8,3), (31,2)], [(2,6), (8,3), (50,2)]]),
  (3077, [[(2,5), (5,4), (11,3), (33,2)], [(2,6), (7,4), (8,3), (10,2)], [(2,7), (3,6), (4,5), (10,3), (14,2)]]),
  (3078, [[(2,6), (3,5), (6,4), (11,3), (12,2)], [(2,7), (3,6), (6,4), (9,3), (14,2)], [(2,8), (3,5), (5,4), (9,3), (35,2)]]),
  (3079, [[(2,5), (5,4), (13,3), (15,2)], [(2,5), (7,3), (52,2)], [(2,6), (3,4), (5,3), (53,2)]]),
  (3080, [[(2,6), (3,5), (13,3), (24,2)], [(2,6), (4,5), (5,4), (7,3), (32,2)], [(2,7), (3,5), (4,4), (13,3), (16,2)]]),
  (3081, [[(2,5), (6,4), (9,3), (32,2)], [(2,6), (3,4), (10,3), (44,2)], [(2,7), (4,5), (5,4), (7,3), (31,2)]]),
  (3082, [[(2,5), (3,4), (14,3), (15,2)], [(2,5), (5,4), (6,3), (47,2)], [(2,6), (3,5), (11,3), (38,2)]]),
  (3083, [[(2,6), (3,4), (9,3), (47,2)], [(2,6), (3,5), (4,4), (6,3), (48,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (19,2)]]),
  (3084, [[(2,4), (14,3), (18,2)], [(2,5), (3,3), (55,2)], [(2,6), (3,5), (4,4), (10,3), (39,2)]]),
  (3085, [[(2,6), (4,5), (5,4), (6,3), (34,2)], [(2,7), (3,5), (5,4), (10,3), (33,2)], [(2,7), (3,5), (5,4), (12,3), (19,2)]]),
  (3086, [[(2,7), (3,5), (4,4), (7,3), (46,2)], [(2,8), (4,5), (5,3), (41,2)], [(2,9), (3,4), (9,3), (42,2)]]),
  (3087, [[(2,6), (3,5), (6,4), (10,3), (22,2)], [(2,7), (3,5), (6,3), (50,2)], [(2,7), (3,6), (4,4), (5,3), (43,2)]]),
  (3088, [[(2,6), (3,5), (5,4), (10,3), (34,2)], [(2,6), (4,5), (6,4), (7,3), (19,2)], [(2,6), (6,4), (12,3)]]),
  (3089, [[(2,5), (7,4), (8,3), (12,2)], [(2,6), (3,4), (7,3), (51,2)], [(2,6), (3,5), (4,4), (5,3), (49,2)]]),
  (3090, [[(2,6), (5,4), (49,2)], [(2,6), (7,4), (25,2)], [(2,8), (3,6), (4,4), (43,2)]]),
  (3091, [[(2,6), (6,4), (11,3), (20,2)], [(2,8), (3,4), (9,3), (45,2)], [(2,8), (3,5), (6,4), (8,3), (28,2)]]),
  (3092, [[(2,5), (6,4), (42,2)], [(2,6), (4,5), (6,4), (8,3), (14,2)], [(2,7), (3,5), (8,3), (47,2)]]),
  (3093, [[(2,5), (3,4), (4,3), (54,2)], [(2,6), (4,4), (13,3), (24,2)], [(2,6), (5,4), (12,3), (26,2)]]),
  (3094, [[(2,5), (3,4), (13,3), (28,2)], [(2,7), (3,5), (5,4), (9,3), (37,2)], [(2,7), (3,6), (4,5), (9,3), (22,2)]]),
  (3095, [[(2,6), (4,4), (11,3), (38,2)], [(2,6), (4,5), (11,3), (26,2)], [(2,7), (3,6), (4,5), (5,3), (33,2)]]),
  (3096, [[(2,7), (3,5), (7,4), (18,2)], [(2,8), (3,5), (7,4), (14,2)], [(2,8), (3,5), (13,3), (20,2)]]),
  (3097, [[(2,5), (4,4), (53,2)], [(2,6), (6,4), (8,3), (35,2)], [(2,6), (9,3), (48,2)]]),
  (3098, [[(2,6), (3,4), (12,3), (35,2)], [(2,6), (7,4), (8,3), (11,2)], [(2,7), (3,6), (5,3), (46,2)]]),
  (3099, [[(2,6), (5,4), (9,3), (41,2)], [(2,7), (3,5), (6,4), (7,3), (33,2)], [(2,7), (3,6), (4,5), (5,4), (8,3), (9,2)]]),
  (3100, [[(2,5), (6,4), (11,3), (21,2)], [(2,5), (14,3), (18,2)], [(2,6), (3,5), (4,4), (8,3), (45,2)]]),
  (3101, [[(2,5), (5,4), (10,3), (38,2)], [(2,6), (3,5), (5,4), (12,3), (21,2)], [(2,7), (4,5), (5,4), (10,3), (18,2)]]),
  (3102, [[(2,6), (3,5), (6,4), (7,3), (34,2)], [(2,6), (13,3), (29,2)], [(2,7), (3,6), (5,4), (11,3), (17,2)]]),
  (3103, [[(2,6), (3,5), (6,4), (11,3), (13,2)], [(2,7), (3,5), (5,4), (7,3), (42,2)], [(2,10), (3,6), (5,3), (35,2)]]),
  (3104, [[(2,5), (4,4), (8,3), (48,2)], [(2,6), (3,5), (5,4), (11,3), (29,2)], [(2,7), (4,5), (6,4), (8,3), (12,2)]]),
  (3105, [[(2,4), (4,3), (55,2)], [(2,5), (4,4), (6,3), (51,2)], [(2,5), (4,4), (12,3), (33,2)]]),
  (3106, [[(2,7), (3,6), (4,5), (10,3), (15,2)], [(2,7), (3,6), (4,5), (35,2)], [(2,7), (3,6), (6,4), (8,3), (21,2)]]),
  (3107, [[(2,7), (3,6), (5,4), (10,3), (25,2)], [(2,7), (3,6), (6,4), (9,3), (15,2)], [(2,7), (3,6), (9,3), (39,2)]]),
  (3108, [[(2,6), (3,5), (7,4), (20,2)], [(2,7), (3,5), (5,4), (8,3), (40,2)], [(2,7), (3,5), (6,4), (10,3), (21,2)]]),
  (3109, [[(2,5), (7,4), (26,2)], [(2,6), (5,4), (11,3), (33,2)], [(2,7), (13,3), (28,2)]]),
  (3110, [[(2,5), (4,4), (13,3), (25,2)], [(2,5), (5,4), (13,3), (16,2)], [(2,7), (4,4), (5,3), (51,2)]]),
  (3111, [[(2,4), (11,3), (42,2)], [(2,6), (5,4), (13,3), (15,2)], [(2,6), (7,3), (52,2)]]),
  (3112, [[(2,5), (6,4), (10,3), (28,2)], [(2,6), (4,5), (7,3), (41,2)], [(2,6), (4,5), (10,3), (32,2)]]),
  (3113, [[(2,4), (12,3), (37,2)], [(2,4), (13,3), (30,2)], [(2,5), (3,4), (14,3), (16,2)]]),
  (3114, [[(2,5), (5,4), (12,3), (27,2)], [(2,5), (7,4), (8,3), (13,2)], [(2,6), (3,4), (14,3), (15,2)]]),
  (3115, [[(2,5), (6,4), (7,3), (38,2)], [(2,6), (3,5), (4,4), (7,3), (47,2)], [(2,7), (3,5), (7,3), (49,2)]]),
  (3116, [[(2,5), (5,4), (7,3), (46,2)], [(2,6), (3,3), (55,2)], [(2,6), (3,5), (6,4), (9,3), (28,2)]]),
  (3117, [[(2,5), (4,4), (5,3), (52,2)], [(2,8), (3,6), (6,4), (8,3), (18,2)], [(2,8), (3,7), (5,4), (7,2)]]),
  (3118, [[(2,6), (4,5), (5,4), (9,3), (26,2)], [(2,7), (3,6), (4,5), (5,4), (8,3), (10,2)], [(2,8), (3,6), (4,5), (5,4), (22,2)]]),
  (3119, [[(2,6), (3,5), (4,4), (11,3), (35,2)], [(2,8), (3,5), (6,4), (10,3), (18,2)], [(2,8), (3,7), (26,2)]]),
  (3120, [[(2,7), (3,5), (4,4), (9,3), (42,2)], [(2,7), (3,6), (4,4), (11,3), (26,2)], [(2,8), (6,4), (7,3), (35,2)]]),
  (3121, [[(2,4), (14,3), (19,2)], [(2,5), (4,3), (55,2)], [(2,6), (3,5), (4,4), (13,3), (19,2)]]),
  (3122, [[(2,7), (3,4), (8,3), (49,2)], [(2,7), (3,6), (4,5), (5,4), (6,3), (20,2)], [(2,7), (3,6), (4,5), (8,3), (27,2)]]),
  (3123, [[(2,6), (3,5), (8,3), (48,2)], [(2,7), (3,5), (12,3), (32,2)], [(2,8), (3,5), (4,4), (7,3), (45,2)]]),
  (3124, [[(2,6), (3,5), (5,4), (7,3), (43,2)], [(2,6), (3,5), (6,3), (51,2)], [(2,6), (3,5), (6,4), (39,2)]]),
  (3125, [[(2,5), (3,4), (8,3), (50,2)], [(2,5), (3,4), (11,3), (41,2)], [(2,6), (3,4), (4,3), (54,2)]]),
  (3126, [[(2,6), (3,4), (13,3), (28,2)], [(2,7), (4,5), (5,3), (43,2)], [(2,8), (3,5), (6,4), (11,3)]]),
  (3127, [[(2,5), (11,3), (42,2)], [(2,6), (4,5), (6,4), (7,3), (20,2)], [(2,7), (3,5), (4,4), (50,2)]]),
  (3128, [[(2,7), (4,4), (7,3), (49,2)], [(2,7), (4,4), (14,3)], [(2,7), (14,3), (16,2)]]),
  (3129, [[(2,4), (8,3), (51,2)], [(2,5), (12,3), (37,2)], [(2,5), (13,3), (30,2)]]),
  (3130, [[(2,6), (3,5), (6,4), (11,3), (14,2)], [(2,7), (3,6), (4,3), (47,2)], [(2,7), (3,6), (4,4), (12,3), (17,2)]]),
  (3131, [[(2,5), (4,4), (7,3), (50,2)], [(2,7), (3,6), (4,5), (5,4), (25,2)], [(2,7), (4,5), (5,4), (9,3), (25,2)]]),
  (3132, [[(2,4), (10,3), (46,2)], [(2,6), (3,5), (4,4), (12,3), (29,2)], [(2,6), (3,5), (6,4), (10,3), (23,2)]]),
  (3133, [[(2,5), (4,4), (9,3), (46,2)], [(2,6), (5,4), (10,3), (38,2)], [(2,7), (3,5), (7,4), (19,2)]]),
  (3134, [[(2,10), (4,5), (5,3), (31,2)], [(2,11), (5,3), (31,2)], [(1,6), (2,5), (4,4), (9,3), (46,2)]]),
  (3135, [[(2,7), (3,4), (13,3), (27,2)], [(2,7), (3,5), (10,3), (42,2)], [(2,8), (3,6), (5,3), (45,2)]]),
  (3136, [[(2,5), (6,4), (8,3), (36,2)], [(2,6), (3,5), (5,3), (52,2)], [(2,6), (4,4), (8,3), (48,2)]]),
  (3137, [[(2,5), (3,4), (12,3), (36,2)], [(2,5), (4,4), (10,3), (43,2)], [(2,5), (14,3), (19,2)]]),
  (3138, [[(2,5), (3,4), (6,3), (53,2)], [(2,5), (3,4), (10,3), (45,2)], [(2,5), (3,4), (55,2)]]),
  (3139, [[(2,6), (3,5), (6,4), (8,3), (32,2)], [(2,7), (3,5), (4,3), (52,2)], [(2,7), (3,5), (4,4), (12,3), (28,2)]]),
  (3140, [[(2,5), (4,4), (11,3), (39,2)], [(2,6), (4,5), (12,3), (18,2)], [(2,7), (3,4), (11,3), (40,2)]]),
  (3141, [[(2,5), (7,4), (8,3), (14,2)], [(2,6), (3,5), (4,4), (9,3), (43,2)], [(2,6), (3,5), (5,4), (47,2)]]),
  (3142, [[(2,6), (4,4), (13,3), (25,2)], [(2,6), (5,4), (13,3), (16,2)], [(2,7), (3,5), (6,4), (11,3), (12,2)]]),
  (3143, [[(2,5), (5,4), (13,3), (17,2)], [(2,5), (6,4), (11,3), (22,2)], [(2,7), (3,4), (5,3), (53,2)]]),
  (3144, [[(2,3), (56,2)], [(2,5), (5,4), (11,3), (34,2)], [(2,6), (3,5), (5,4), (12,3), (22,2)]]),
  (3145, [[(2,5), (8,3), (51,2)], [(2,6), (3,4), (14,3), (16,2)], [(2,6), (4,5), (5,4), (7,3), (33,2)]]),
  (3146, [[(2,4), (9,3), (49,2)], [(2,5), (3,4), (9,3), (48,2)], [(2,5), (3,4), (14,3), (17,2)]]),
  (3147, [[(2,6), (6,4), (7,3), (38,2)], [(2,7), (3,4), (9,3), (47,2)], [(2,7), (3,5), (4,4), (6,3), (48,2)]]),
  (3148, [[(2,4), (6,3), (54,2)], [(2,5), (10,3), (46,2)], [(2,6), (4,5), (11,3), (27,2)]]),
  (3149, [[(2,6), (3,5), (7,4), (21,2)], [(2,6), (4,4), (5,3), (52,2)], [(2,6), (4,5), (5,3), (44,2)]]),
  (3150, [[(2,5), (5,4), (9,3), (42,2)], [(2,6), (3,5), (7,3), (50,2)], [(2,7), (3,6), (5,4), (8,3), (34,2)]]),
  (3151, [[(2,5), (3,4), (13,3), (29,2)], [(2,7), (3,5), (6,4), (10,3), (22,2)], [(2,8), (3,7), (8,3), (14,2)]]),
  (3152, [[(2,4), (56,2)], [(2,6), (3,5), (9,3), (46,2)], [(2,6), (4,5), (6,4), (8,3), (16,2)]]),
  (3153, [[(2,6), (4,3), (55,2)], [(2,6), (4,5), (6,3), (43,2)], [(2,7), (3,4), (7,3), (51,2)]]),
  (3154, [[(2,5), (3,4), (5,3), (54,2)], [(2,6), (4,5), (5,4), (6,3), (35,2)], [(2,6), (4,5), (5,4), (10,3), (21,2)]]),
  (3155, [[(2,7), (6,4), (11,3), (20,2)], [(2,9), (3,6), (4,5), (5,4), (6,3), (7,2)], [(2,9), (3,6), (5,4), (10,3), (17,2)]]),
  (3156, [[(2,6), (3,5), (10,3), (43,2)], [(2,7), (4,5), (6,4), (8,3), (14,2)], [(2,8), (3,5), (4,4), (49,2)]]),
  (3157, [[(2,5), (5,4), (50,2)], [(2,6), (3,4), (8,3), (50,2)], [(2,6), (3,4), (11,3), (41,2)]]),
  (3158, [[(2,7), (3,6), (5,4), (10,3), (26,2)], [(2,8), (3,6), (4,5), (5,3), (32,2)], [(2,8), (3,6), (9,3), (38,2)]]),
  (3159, [[(2,6), (3,5), (6,4), (11,3), (15,2)], [(2,6), (3,5), (11,3), (39,2)], [(2,6), (11,3), (42,2)]]),
  (3160, [[(2,4), (14,3), (20,2)], [(2,5), (3,4), (7,3), (52,2)], [(2,6), (3,5), (4,4), (13,3), (20,2)]]),
  (3161, [[(2,5), (4,4), (13,3), (26,2)], [(2,6), (12,3), (37,2)], [(2,6), (13,3), (30,2)]]),
  (3162, [[(2,5), (7,4), (9,3)], [(2,5), (7,4), (27,2)], [(2,5), (9,3), (49,2)]]),
  (3163, [[(2,6), (3,5), (4,4), (10,3), (40,2)], [(2,6), (3,5), (5,4), (11,3), (30,2)], [(2,6), (4,4), (7,3), (50,2)]]),
  (3164, [[(2,5), (6,3), (54,2)], [(2,6), (3,5), (4,4), (51,2)], [(2,7), (3,5), (4,4), (8,3), (45,2)]]),
  (3165, [[(2,6), (4,4), (9,3), (46,2)], [(2,7), (3,5), (5,4), (12,3), (21,2)], [(2,7), (3,6), (4,4), (12,3), (18,2)]]),
  (3166, [[(2,4), (5,3), (55,2)], [(2,7), (3,5), (6,4), (7,3), (34,2)], [(2,7), (13,3), (29,2)]]),
  (3167, [[(2,7), (3,5), (6,4), (11,3), (13,2)], [(2,9), (3,5), (4,4), (10,3), (34,2)], [(2,9), (3,5), (5,4), (7,3), (38,2)]]),
  (3168, [[(2,4), (7,3), (53,2)], [(2,5), (56,2)], [(2,6), (4,5), (6,4), (7,3), (21,2)]]),
  (3169, [[(2,5), (5,4), (12,3), (28,2)], [(2,5), (6,4), (10,3), (29,2)], [(2,6), (3,4), (12,3), (36,2)]]),
  (3170, [[(2,5), (7,4), (8,3), (15,2)], [(2,6), (3,4), (6,3), (53,2)], [(2,6), (3,4), (10,3), (45,2)]]),
  (3171, [[(2,6), (3,5), (6,4), (7,3), (35,2)], [(2,6), (4,5), (5,4), (9,3), (27,2)], [(2,7), (3,6), (6,4), (9,3), (17,2)]]),
  (3172, [[(2,5), (4,4), (12,3), (34,2)], [(2,6), (4,4), (11,3), (39,2)], [(2,7), (3,5), (7,4), (20,2)]]),
  (3173, [[(2,6), (3,5), (5,4), (6,3), (45,2)], [(2,6), (3,5), (6,4), (9,3), (29,2)], [(2,6), (7,4), (8,3), (14,2)]]),
  (3174, [[(2,4), (13,3), (31,2)], [(2,7), (3,6), (4,4), (5,3), (44,2)], [(2,7), (3,6), (5,4), (11,3), (19,2)]]),
  (3175, [[(2,6), (5,4), (13,3), (17,2)], [(2,6), (6,4), (11,3), (22,2)], [(2,7), (5,4), (13,3), (15,2)]]),
  (3176, [[(2,5), (14,3), (20,2)], [(2,6), (5,4), (11,3), (34,2)], [(2,7), (4,5), (7,3), (41,2)]]),
  (3177, [[(2,5), (5,4), (6,3), (48,2)], [(2,5), (6,4), (43,2)], [(2,6), (4,5), (10,3), (33,2)]]),
  (3178, [[(2,5), (5,4), (10,3), (39,2)], [(2,5), (5,4), (13,3), (18,2)], [(2,6), (3,4), (9,3), (48,2)]]),
  (3179, [[(2,4), (3,3), (56,2)], [(2,6), (3,5), (6,4), (10,3), (24,2)], [(2,7), (3,5), (4,4), (7,3), (47,2)]]),
  (3180, [[(2,6), (3,5), (4,3), (53,2)], [(2,6), (3,5), (4,4), (6,3), (49,2)], [(2,6), (3,5), (13,3), (26,2)]]),
  (3181, [[(2,5), (3,4), (14,3), (18,2)], [(2,8), (3,6), (6,4), (30,2)], [(2,8), (6,4), (9,3), (30,2)]]),
  (3182, [[(2,5), (5,3), (55,2)], [(2,6), (3,5), (5,4), (9,3), (39,2)], [(2,6), (5,4), (9,3), (42,2)]]),
  (3183, [[(2,6), (3,4), (13,3), (29,2)], [(2,7), (3,5), (4,4), (11,3), (35,2)], [(2,8), (3,7), (4,3), (26,2)]]),
  (3184, [[(2,5), (7,3), (53,2)], [(2,8), (3,5), (4,4), (5,3), (48,2)], [(2,8), (3,5), (5,4), (11,3), (27,2)]]),
  (3185, [[(2,6), (4,5), (6,4), (8,3), (17,2)], [(2,7), (3,5), (4,4), (13,3), (19,2)], [(2,7), (3,6), (4,5), (7,3), (31,2)]]),
  (3186, [[(2,6), (3,4), (5,3), (54,2)], [(2,6), (4,5), (5,4), (8,3), (31,2)], [(2,6), (4,5), (9,3), (37,2)]]),
  (3187, [[(2,7), (3,5), (8,3), (48,2)], [(2,7), (3,6), (4,5), (5,4), (8,3), (13,2)], [(2,8), (4,5), (11,3), (24,2)]]),
  (3188, [[(2,4), (12,3), (38,2)], [(2,5), (6,4), (11,3), (23,2)], [(2,6), (3,5), (4,4), (5,3), (50,2)]]),
  (3189, [[(2,6), (3,5), (5,4), (12,3), (23,2)], [(2,6), (5,4), (50,2)], [(2,6), (5,5)]]),
  (3190, [[(2,5), (13,3), (31,2)], [(2,6), (3,5), (4,4), (11,3), (36,2)], [(2,6), (3,5), (6,4), (11,3), (16,2)]]),
  (3191, [[(2,6), (3,5), (4,4), (8,3), (46,2)], [(2,6), (3,5), (4,4), (12,3), (30,2)], [(2,6), (3,5), (12,3), (34,2)]]),
  (3192, [[(2,5), (6,4), (7,3), (39,2)], [(2,6), (3,4), (7,3), (52,2)], [(2,6), (3,5), (7,4), (22,2)]]),
  (3193, [[(2,6), (4,4), (13,3), (26,2)], [(2,7), (3,5), (5,4), (13,3)], [(2,7), (3,5), (13,3), (25,2)]]),
  (3194, [[(2,5), (5,4), (8,3), (45,2)], [(2,6), (7,4), (9,3)], [(2,6), (7,4), (27,2)]]),
  (3195, [[(2,5), (3,3), (56,2)], [(2,6), (4,5), (7,3), (42,2)], [(2,8), (3,5), (6,4), (10,3), (20,2)]]),
  (3196, [[(2,4), (11,3), (43,2)], [(2,6), (6,3), (54,2)], [(2,7), (3,5), (4,4), (12,3), (29,2)]]),
  (3197, [[(2,6), (4,5), (5,4), (10,3), (22,2)], [(2,7), (5,4), (10,3), (38,2)], [(2,8), (3,6), (4,4), (8,3), (38,2)]]),
  (3198, [[(2,9), (3,5), (5,4), (9,3), (33,2)], [(1,7), (2,6), (4,5), (5,4), (10,3), (22,2)], [(1,8), (2,7), (5,4), (10,3), (38,2)]]),
  (3199, [[(2,8), (3,3), (54,2)], [(2,8), (3,5), (4,4), (10,3), (38,2)], [(2,8), (3,5), (11,3), (37,2)]]),
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma table_all : ∀ e ∈ table,
    (match e.2 with
     | [a, b, c] => repOK e.1 a && repOK e.1 b && repOK e.1 c && (a != b) && (a != c) && (b != c)
     | _ => false) = true := by
  have h : table.all (fun e =>
      match e.2 with
      | [a, b, c] => repOK e.1 a && repOK e.1 b && repOK e.1 c && (a != b) && (a != c) && (b != c)
      | _ => false) = true := by decide
  intro e he
  exact List.all_eq_true.mp h e he

lemma three_reps_ge3 {n : ℕ} {L1 L2 L3 : List (ℕ × ℕ)}
    (h1 : Rep n L1) (h2 : Rep n L2) (h3 : Rep n L3)
    (d12 : L1 ≠ L2) (d13 : L1 ≠ L3) (d23 : L2 ≠ L3) : 3 ≤ ways n := by
  have hfin : {L : List (ℕ × ℕ) | Rep n L}.Finite := finite_rep n
  have hsub : ({L1, L2, L3} : Set (List (ℕ × ℕ))) ⊆ {L : List (ℕ × ℕ) | Rep n L} := by
    intro L hL
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    exacts [h1, h2, h3]
  have hcard : ({L1, L2, L3} : Set (List (ℕ × ℕ))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [d12, d13]),
        Set.ncard_insert_of_notMem (by simp [d23]), Set.ncard_singleton]
  calc (3 : ℕ) = ({L1, L2, L3} : Set (List (ℕ × ℕ))).ncard := hcard.symm
    _ ≤ ways n := Set.ncard_le_ncard hsub hfin

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
lemma range_eq : (table.map (fun e => e.1)) =
    (List.range' 1447 (3199 - 1447 + 1)).filter (fun n => n != 1542 && n != 1543) := by
  decide

lemma table_entry {n : ℕ} {reps : List (List (ℕ × ℕ))}
    (h : (match reps with
          | [a, b, c] => repOK n a && repOK n b && repOK n c && (a != b) && (a != c) && (b != c)
          | _ => false) = true) :
    ∃ a b c, reps = [a, b, c] ∧ repOK n a = true ∧ repOK n b = true ∧ repOK n c = true ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  cases reps with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      cases ys with
      | nil => simp at h
      | cons z zs =>
        cases zs with
        | nil =>
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
          obtain ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, d12⟩, d13⟩, d23⟩ := h
          exact ⟨x, y, z, rfl, ha, hb, hc, d12, d13, d23⟩
        | cons w ws => simp at h

theorem finite_part (n : ℕ) (h1 : 1446 < n) (h2 : n ≤ 3199) (hne1 : n ≠ 1542) (hne2 : n ≠ 1543) :
    ways n ≠ 2 := by
  have hmem : n ∈ table.map (fun e => e.1) := by
    rw [range_eq, List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [List.mem_range'_1]; omega
    · simp [hne1, hne2]
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  obtain ⟨m, reps⟩ := e
  simp only at heq
  subst heq
  have hall := table_all (m, reps) he
  obtain ⟨a, b, c, rfl, ha, hb, hc, d12, d13, d23⟩ := table_entry hall
  have h3 : 3 ≤ ways m :=
    three_reps_ge3 (repOK_sound ha) (repOK_sound hb) (repOK_sound hc) d12 d13 d23
  omega

theorem FinitePart : ∀ n : ℕ, 1446 < n → n ≤ 3199 → ways n ≠ 2 := by
  intro n h1 h2
  by_cases hne1 : n = 1542
  · subst hne1; rw [ways_1542]; omega
  by_cases hne2 : n = 1543
  · subst hne2; rw [ways_1543]; omega
  exact finite_part n h1 h2 hne1 hne2
theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1.H1 := FinitePart
