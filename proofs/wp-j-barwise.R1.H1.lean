import OMAReductions.R_wp_j_barwise_R1

/-!
Proof of `wp-j-barwise.R1.H1`:
primitive-recursive bottom-up table evaluation of Gödel-coded MSO formulas,
tracking free element and set variable lists to decide `Formula.IsSentence`.
-/

open OMA.S_wp_j_barwise

private def eraseNat (x : ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun y acc => if y = x then acc else y :: acc) []

private lemma mem_eraseNat (x y : ℕ) (l : List ℕ) :
    y ∈ eraseNat x l ↔ y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => simp [eraseNat]
  | cons a t ih =>
    simp only [eraseNat, List.foldr_cons] at ih ⊢
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨hy, hne⟩; exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact (hne rfl).elim
        · exact ⟨hy, hne⟩
    · simp only [hax, ↓reduceIte, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hax⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

private lemma toFinset_eraseNat (x : ℕ) (l : List ℕ) :
    (eraseNat x l).toFinset = l.toFinset.erase x := by
  ext y
  simp [mem_eraseNat, and_comm]

private lemma primrec₂_eraseNat : Primrec₂ eraseNat := by
  have hstep : Primrec₂ (fun (p : ℕ × List ℕ) (ys : ℕ × List ℕ) =>
      if ys.1 = p.1 then ys.2 else ys.1 :: ys.2) := by
    refine Primrec.ite ?_ (Primrec.snd.comp Primrec.snd) ?_
    · exact Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
    · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr (Primrec.snd : Primrec (fun p : ℕ × List ℕ => p.2))
    (Primrec.const ([] : List ℕ)) hstep

private abbrev FreePair := List ℕ × List ℕ

private def nextVal (k : ℕ) (tbl : List (Option FreePair)) : Option FreePair :=
  let tag := (Nat.unpair k).1
  let arg := (Nat.unpair k).2
  if tag = 0 then some ([(Nat.unpair arg).1, (Nat.unpair arg).2], [])
  else if tag = 1 then some ([(Nat.unpair arg).1, (Nat.unpair arg).2], [])
  else if tag = 2 then some ([(Nat.unpair arg).1], [(Nat.unpair arg).2])
  else if tag = 3 then tbl.getD arg none
  else if tag = 4 then
    Option.bind (tbl.getD (Nat.unpair arg).1 none) fun p1 =>
      Option.bind (tbl.getD (Nat.unpair arg).2 none) fun p2 =>
        some (p1.1 ++ p2.1, p1.2 ++ p2.2)
  else if tag = 5 then
    Option.bind (tbl.getD (Nat.unpair arg).2 none) fun p =>
      some (eraseNat (Nat.unpair arg).1 p.1, p.2)
  else if tag = 6 then
    Option.bind (tbl.getD (Nat.unpair arg).2 none) fun p =>
      some (p.1, eraseNat (Nat.unpair arg).1 p.2)
  else none

private lemma primrec₂_nextVal : Primrec₂ nextVal := by
  have htag : Primrec (fun p : ℕ × List (Option FreePair) => (Nat.unpair p.1).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have harg : Primrec (fun p : ℕ × List (Option FreePair) => (Nat.unpair p.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have ha1 : Primrec (fun p : ℕ × List (Option FreePair) => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp harg)
  have ha2 : Primrec (fun p : ℕ × List (Option FreePair) => (Nat.unpair (Nat.unpair p.1).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp harg)
  have hpair01 : Primrec (fun p : ℕ × List (Option FreePair) =>
      some ([(Nat.unpair (Nat.unpair p.1).2).1, (Nat.unpair (Nat.unpair p.1).2).2], ([] : List ℕ))) :=
    Primrec.option_some.comp
      ((Primrec.list_cons.comp ha1
        (Primrec.list_cons.comp ha2 (Primrec.const []))).pair (Primrec.const []))
  have hpair2 : Primrec (fun p : ℕ × List (Option FreePair) =>
      some ([(Nat.unpair (Nat.unpair p.1).2).1], [(Nat.unpair (Nat.unpair p.1).2).2])) :=
    Primrec.option_some.comp
      ((Primrec.list_cons.comp ha1 (Primrec.const [])).pair
        (Primrec.list_cons.comp ha2 (Primrec.const [])))
  have hgetArg : Primrec (fun p : ℕ × List (Option FreePair) => p.2.getD (Nat.unpair p.1).2 none) :=
    (Primrec.list_getD (none : Option FreePair)).comp Primrec.snd harg
  have hget1 : Primrec (fun p : ℕ × List (Option FreePair) =>
      p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none) :=
    (Primrec.list_getD (none : Option FreePair)).comp Primrec.snd ha1
  have hget2 : Primrec (fun p : ℕ × List (Option FreePair) =>
      p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) :=
    (Primrec.list_getD (none : Option FreePair)).comp Primrec.snd ha2
  have h4 : Primrec (fun p : ℕ × List (Option FreePair) =>
      Option.bind (p.2.getD (Nat.unpair (Nat.unpair p.1).2).1 none) fun p1 =>
        Option.bind (p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) fun p2 =>
          some (p1.1 ++ p2.1, p1.2 ++ p2.2)) := by
    refine Primrec.option_bind hget1 ?_
    refine Primrec.option_bind (hget2.comp Primrec.fst) ?_
    refine Primrec.option_some.comp ?_
    have hp1 : Primrec (fun q : ((ℕ × List (Option FreePair)) × FreePair) × FreePair => q.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hp2 : Primrec (fun q : ((ℕ × List (Option FreePair)) × FreePair) × FreePair => q.2) :=
      Primrec.snd
    exact (Primrec.list_append.comp (Primrec.fst.comp hp1) (Primrec.fst.comp hp2)).pair
      (Primrec.list_append.comp (Primrec.snd.comp hp1) (Primrec.snd.comp hp2))
  have h5 : Primrec (fun p : ℕ × List (Option FreePair) =>
      Option.bind (p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) fun q =>
        some (eraseNat (Nat.unpair (Nat.unpair p.1).2).1 q.1, q.2)) := by
    refine Primrec.option_bind hget2 ?_
    refine Primrec.option_some.comp ?_
    exact (primrec₂_eraseNat.comp (ha1.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)
  have h6 : Primrec (fun p : ℕ × List (Option FreePair) =>
      Option.bind (p.2.getD (Nat.unpair (Nat.unpair p.1).2).2 none) fun q =>
        some (q.1, eraseNat (Nat.unpair (Nat.unpair p.1).2).1 q.2)) := by
    refine Primrec.option_bind hget2 ?_
    refine Primrec.option_some.comp ?_
    exact (Primrec.fst.comp Primrec.snd).pair
      (primrec₂_eraseNat.comp (ha1.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  unfold nextVal
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hpair01 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hpair01 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hpair2 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hgetArg ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) h5 ?_
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) h6 (Primrec.const none)

private def buildTable : ℕ → List (Option FreePair) :=
  Nat.rec [] (fun k tbl => tbl ++ [nextVal k tbl])

private lemma primrec_buildTable : Primrec buildTable := by
  unfold buildTable
  refine Primrec.nat_rec₁ [] ?_
  exact Primrec.list_concat.comp Primrec.snd primrec₂_nextVal

private lemma buildTable_length (m : ℕ) : (buildTable m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change ((buildTable m) ++ [nextVal m (buildTable m)]).length = m + 1
    simp [ih]

private lemma buildTable_getD_lt {m k : ℕ} (hk : k < m) :
    (buildTable (m + 1)).getD k none = (buildTable m).getD k none := by
  change ((buildTable m) ++ [nextVal m (buildTable m)]).getD k none = (buildTable m).getD k none
  have hlen : k < (buildTable m).length := by rw [buildTable_length]; exact hk
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

private lemma buildTable_getD_self (m : ℕ) :
    (buildTable (m + 1)).getD m none = nextVal m (buildTable m) := by
  change ((buildTable m) ++ [nextVal m (buildTable m)]).getD m none = nextVal m (buildTable m)
  have hlen : (buildTable m).length = m := buildTable_length m
  simp [List.getD_eq_getElem?_getD, hlen]

private lemma buildTable_getD_mono {m n k : ℕ} (hkm : k < m) (hmn : m ≤ n) :
    (buildTable n).getD k none = (buildTable m).getD k none := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih => rw [buildTable_getD_lt (lt_of_lt_of_le hkm hmn), ih]

private lemma arg_lt_of_pos_tag {k : ℕ} (htag : 1 ≤ (Nat.unpair k).1) :
    (Nat.unpair k).2 < k := by
  have heq : Nat.pair (Nat.unpair k).1 (Nat.unpair k).2 = k := Nat.pair_unpair k
  conv_rhs => rw [← heq]
  rw [Nat.pair]
  set a := (Nat.unpair k).1
  set b := (Nat.unpair k).2
  split_ifs with h
  · have hb : 2 ≤ b := by omega
    have hbb : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb
    omega
  · have ha : 1 ≤ a * a := Nat.mul_pos (by omega) (by omega)
    omega

private lemma eval_sound : ∀ m k, k < m →
    ((buildTable m).getD k none = none → ¬ ∃ φ : Formula, φ.code = k) ∧
    (∀ e s, (buildTable m).getD k none = some (e, s) →
      ∃ φ : Formula, φ.code = k ∧ e.toFinset = φ.freeElem ∧ s.toFinset = φ.freeSet) := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    by_cases hkm : k < m
    · rw [buildTable_getD_lt hkm]
      exact ih k hkm
    · have hkeq : k = m := by omega
      subst hkeq
      rw [buildTable_getD_self]
      unfold nextVal
      set tag := (Nat.unpair k).1
      set arg := (Nat.unpair k).2
      have hk_pair : Nat.pair tag arg = k := Nat.pair_unpair k
      have harg_pair : Nat.pair (Nat.unpair arg).1 (Nat.unpair arg).2 = arg := Nat.pair_unpair arg
      dsimp only
      split_ifs with h0 h1 h2 h3 h4 h5 h6
      · refine ⟨by simp, ?_⟩
        intro e s hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        refine ⟨Formula.lt (Nat.unpair arg).1 (Nat.unpair arg).2, ?_, ?_, ?_⟩
        · simp [Formula.code, harg_pair, ← h0, hk_pair]
        · ext x; simp [Formula.freeElem]
        · simp [Formula.freeSet]
      · refine ⟨by simp, ?_⟩
        intro e s hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        refine ⟨Formula.eq (Nat.unpair arg).1 (Nat.unpair arg).2, ?_, ?_, ?_⟩
        · simp [Formula.code, harg_pair, ← h1, hk_pair]
        · ext x; simp [Formula.freeElem]
        · simp [Formula.freeSet]
      · refine ⟨by simp, ?_⟩
        intro e s hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        refine ⟨Formula.mem (Nat.unpair arg).1 (Nat.unpair arg).2, ?_, ?_, ?_⟩
        · simp [Formula.code, harg_pair, ← h2, hk_pair]
        · simp [Formula.freeElem]
        · simp [Formula.freeSet]
      · have harg_lt : arg < k := arg_lt_of_pos_tag (by omega)
        have hrec := ih arg harg_lt
        refine ⟨?_, ?_⟩
        · intro hnone ⟨φ, hφ⟩
          have hφ_cases : ∃ ψ : Formula, ψ.code = arg := by
            cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> try omega
            exact ⟨_, hφ.2⟩
          exact hrec.1 hnone hφ_cases
        · intro e s hs
          obtain ⟨ψ, hψc, hψe, hψs⟩ := hrec.2 e s hs
          exact ⟨Formula.neg ψ, by simp [Formula.code, hψc, ← h3, hk_pair], hψe, hψs⟩
      · have harg_lt : arg < k := arg_lt_of_pos_tag (by omega)
        have ha1_lt : (Nat.unpair arg).1 < k := lt_of_le_of_lt (Nat.unpair_left_le arg) harg_lt
        have ha2_lt : (Nat.unpair arg).2 < k := lt_of_le_of_lt (Nat.unpair_right_le arg) harg_lt
        have hrec1 := ih _ ha1_lt
        have hrec2 := ih _ ha2_lt
        cases hv1 : (buildTable k).getD (Nat.unpair arg).1 none with
        | none =>
          refine ⟨?_, by simp⟩
          intro _ ⟨φ, hφ⟩
          have hsub : ∃ ψ : Formula, ψ.code = (Nat.unpair arg).1 := by
            cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> try omega
            have hp : Nat.pair _ _ = arg := hφ.2
            rw [← harg_pair, Nat.pair_eq_pair] at hp
            exact ⟨_, hp.1⟩
          exact hrec1.1 hv1 hsub
        | some p1 =>
          cases hv2 : (buildTable k).getD (Nat.unpair arg).2 none with
          | none =>
            refine ⟨?_, by simp⟩
            intro _ ⟨φ, hφ⟩
            have hsub : ∃ ψ : Formula, ψ.code = (Nat.unpair arg).2 := by
              cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> try omega
              have hp : Nat.pair _ _ = arg := hφ.2
              rw [← harg_pair, Nat.pair_eq_pair] at hp
              exact ⟨_, hp.2⟩
            exact hrec2.1 hv2 hsub
          | some p2 =>
            refine ⟨by simp, ?_⟩
            intro e s hs
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            obtain ⟨ψ1, hψ1c, hψ1e, hψ1s⟩ := hrec1.2 p1.1 p1.2 hv1
            obtain ⟨ψ2, hψ2c, hψ2e, hψ2s⟩ := hrec2.2 p2.1 p2.2 hv2
            refine ⟨Formula.conj ψ1 ψ2, ?_, ?_, ?_⟩
            · simp [Formula.code, hψ1c, hψ2c, harg_pair, ← h4, hk_pair]
            · simp [Formula.freeElem, List.toFinset_append, hψ1e, hψ2e]
            · simp [Formula.freeSet, List.toFinset_append, hψ1s, hψ2s]
      · have harg_lt : arg < k := arg_lt_of_pos_tag (by omega)
        have ha2_lt : (Nat.unpair arg).2 < k := lt_of_le_of_lt (Nat.unpair_right_le arg) harg_lt
        have hrec2 := ih _ ha2_lt
        cases hv2 : (buildTable k).getD (Nat.unpair arg).2 none with
        | none =>
          refine ⟨?_, by simp⟩
          intro _ ⟨φ, hφ⟩
          have hsub : ∃ ψ : Formula, ψ.code = (Nat.unpair arg).2 := by
            cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> try omega
            have hp : Nat.pair _ _ = arg := hφ.2
            rw [← harg_pair, Nat.pair_eq_pair] at hp
            exact ⟨_, hp.2⟩
          exact hrec2.1 hv2 hsub
        | some p =>
          refine ⟨by simp, ?_⟩
          intro e s hs
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨ψ, hψc, hψe, hψs⟩ := hrec2.2 p.1 p.2 hv2
          refine ⟨Formula.exElem (Nat.unpair arg).1 ψ, ?_, ?_, ?_⟩
          · simp [Formula.code, hψc, harg_pair, ← h5, hk_pair]
          · rw [toFinset_eraseNat, hψe]; rfl
          · exact hψs
      · have harg_lt : arg < k := arg_lt_of_pos_tag (by omega)
        have ha2_lt : (Nat.unpair arg).2 < k := lt_of_le_of_lt (Nat.unpair_right_le arg) harg_lt
        have hrec2 := ih _ ha2_lt
        cases hv2 : (buildTable k).getD (Nat.unpair arg).2 none with
        | none =>
          refine ⟨?_, by simp⟩
          intro _ ⟨φ, hφ⟩
          have hsub : ∃ ψ : Formula, ψ.code = (Nat.unpair arg).2 := by
            cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> try omega
            have hp : Nat.pair _ _ = arg := hφ.2
            rw [← harg_pair, Nat.pair_eq_pair] at hp
            exact ⟨_, hp.2⟩
          exact hrec2.1 hv2 hsub
        | some p =>
          refine ⟨by simp, ?_⟩
          intro e s hs
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          obtain ⟨ψ, hψc, hψe, hψs⟩ := hrec2.2 p.1 p.2 hv2
          refine ⟨Formula.exSet (Nat.unpair arg).1 ψ, ?_, ?_, ?_⟩
          · simp [Formula.code, hψc, harg_pair, ← h6, hk_pair]
          · exact hψe
          · rw [toFinset_eraseNat, hψs]; rfl
      · refine ⟨?_, by simp⟩
        intro _ ⟨φ, hφ⟩
        cases φ <;> simp only [Formula.code, ← hk_pair, Nat.pair_eq_pair] at hφ <;> omega

private lemma formula_code_inj : Function.Injective Formula.code := by
  intro φ
  induction φ with
  | lt x y =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | eq x y =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | mem x X =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, rfl⟩; rfl
  | neg φ ih =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg Formula.neg (ih h.2)
  | conj φ₁ φ₂ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, h₁, h₂⟩; exact congrArg₂ Formula.conj (ih₁ h₁) (ih₂ h₂)
  | exElem x φ ih =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, hφ⟩; exact congrArg (Formula.exElem x) (ih hφ)
  | exSet X φ ih =>
    intro ψ h; cases ψ <;> simp only [Formula.code, Nat.pair_eq_pair] at h <;> try omega
    rcases h with ⟨_, rfl, hφ⟩; exact congrArg (Formula.exSet X) (ih hφ)

private def isSentenceCode (n : ℕ) : Bool :=
  decide ((buildTable (n + 1)).getD n none = some ([], []))

private lemma primrec_isSentenceCode : Primrec isSentenceCode := by
  unfold isSentenceCode
  have hget : Primrec (fun n : ℕ => (buildTable (n + 1)).getD n none) :=
    (Primrec.list_getD (none : Option FreePair)).comp
      (primrec_buildTable.comp Primrec.succ) Primrec.id
  exact Primrec.ite (Primrec.eq.comp hget (Primrec.const (some ([], []))))
    (Primrec.const true) (Primrec.const false) |>.of_eq fun n => by
      by_cases h : (buildTable (n + 1)).getD n none = some ([], []) <;> simp

theorem OMA.solution : OMA.R_wp_j_barwise_R1.H1 := by
  unfold OMA.R_wp_j_barwise_R1.H1
  rw [ComputablePred.computable_iff]
  refine ⟨isSentenceCode, primrec_isSentenceCode.to_comp, ?_⟩
  funext n
  apply propext
  simp only [isSentenceCode, decide_eq_true_eq]
  constructor
  · rintro ⟨φ, hφc, hφe, hφs⟩
    have hsound := eval_sound (n + 1) n (Nat.lt_succ_self n)
    cases hv : (buildTable (n + 1)).getD n none with
    | none => exact (hsound.1 hv ⟨φ, hφc⟩).elim
    | some p =>
      rcases p with ⟨e, s⟩
      obtain ⟨ψ, hψc, hψe, hψs⟩ := hsound.2 e s hv
      have hψeq : ψ = φ := formula_code_inj (hψc.trans hφc.symm)
      subst hψeq
      have he : e = [] := by
        cases e with
        | nil => rfl
        | cons a t =>
          have hmem : a ∈ (a :: t).toFinset := List.mem_toFinset.mpr (by simp)
          rw [hψe, hφe] at hmem
          exact (Finset.notMem_empty a hmem).elim
      have hs : s = [] := by
        cases s with
        | nil => rfl
        | cons a t =>
          have hmem : a ∈ (a :: t).toFinset := List.mem_toFinset.mpr (by simp)
          rw [hψs, hφs] at hmem
          exact (Finset.notMem_empty a hmem).elim
      rw [he, hs]
  · intro h
    obtain ⟨φ, hφc, hφe, hφs⟩ := (eval_sound (n + 1) n (Nat.lt_succ_self n)).2 [] [] h
    exact ⟨φ, hφc, by simpa using hφe.symm, by simpa using hφs.symm⟩
