import OMAStatements.S_mo_339464
import Mathlib

namespace MO339464
open OMA.S_mo_339464 Polynomial
open scoped BigOperators

private def Respects {n k : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ e ∈ F, c e.1 = c e.2

private def Proper {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ e ∈ E, c e.1 ≠ c e.2

private instance {n k : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    Decidable (Respects F c) := by
  unfold Respects
  infer_instance

private instance {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    Decidable (Proper E c) := by
  unfold Proper
  infer_instance

private theorem monochromatic_of_adj {n k : ℕ} {F : Finset (Fin n × Fin n)}
    {c : Fin n → Fin k} (h : Respects F c) {i j : Fin n} (ha : (graph F).Adj i j) :
    c i = c j :=
  ha.2.elim (fun hF => h (i, j) hF) (fun hF => (h (j, i) hF).symm)

private theorem component_count {n k : ℕ} (F : Finset (Fin n × Fin n))
    (hF : F ⊆ possibleEdges n) :
    Nat.card {c : Fin n → Fin k // Respects F c} = k ^ Nat.card (graph F).ConnectedComponent := by
  classical
  let G := graph F
  let e : (G.ConnectedComponent → Fin k) ≃ {c : Fin n → Fin k // Respects F c} :=
    { toFun := fun f => ⟨fun i => f (G.connectedComponentMk i), fun (i, j) h => by
        have hij : i < j := (Finset.mem_filter.mp (hF h)).2
        exact congrArg f (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (show G.Adj i j from ⟨hij.ne, Or.inl h⟩)))⟩
      invFun := fun f => SimpleGraph.ConnectedComponent.lift f.val fun _ _ w hpath => by
        clear hpath
        induction w with
        | nil => rfl
        | cons ha w ih => exact (monochromatic_of_adj f.property ha).trans ih
      left_inv := fun f => by
        funext q
        induction q using SimpleGraph.ConnectedComponent.ind with
        | h i => rfl
      right_inv := fun f => Subtype.ext (funext fun _ => rfl) }
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]

private theorem coloring_count {n k : ℕ} (E : Finset (Fin n × Fin n))
    (hE : E ⊆ possibleEdges n) :
    Nat.card {c : Fin n → Fin k // Proper E c} = Nat.card ((graph E).Coloring (Fin k)) := by
  refine Nat.card_congr
    { toFun := fun f => SimpleGraph.Coloring.mk f.val fun {i j} h =>
        h.2.elim (fun h => f.property (i, j) h) (fun h => (f.property (j, i) h).symm)
      invFun := fun f => ⟨f, fun (i, j) h => by
        have hij : i < j := (Finset.mem_filter.mp (hE h)).2
        exact f.valid ⟨hij.ne, Or.inl h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by ext i; rfl }

private theorem cast_card_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Nat.card (Subtype p) : ℤ) = ∑ x : α, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

private theorem signed_sum_for_color {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    ∑ F ∈ E.powerset, ((-1 : ℤ) ^ F.card) * (if Respects F c then 1 else 0) =
      if Proper E c then 1 else 0 := by
  classical
  let bad := E.filter (fun e => c e.1 = c e.2)
  have he (F : Finset (Fin n × Fin n)) : F ∈ bad.powerset ↔ F ∈ E.powerset ∧ Respects F c := by
    simp only [Finset.mem_powerset, Finset.subset_iff, Respects, bad, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun e he => (h he).1, fun e he => (h he).2⟩
    · rintro ⟨h₁, h₂⟩ e he
      exact ⟨h₁ he, h₂ e he⟩
  have hf : E.powerset.filter (fun F => Respects F c) = bad.powerset := by
    ext F
    simp only [Finset.mem_filter, he]
  have hb : bad = ∅ ↔ Proper E c := by
    simp [bad, Finset.filter_eq_empty_iff, Proper]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hf]
  by_cases h : Proper E c
  · simp [hb.mpr h, h]
  · have hn := Finset.nonempty_iff_ne_empty.mpr (mt hb.mp h)
    simp [h, Finset.sum_powerset_neg_one_pow_card_of_nonempty hn]

theorem eval_eq_colorings (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n) (k : ℕ) :
    (chromaticPolynomial E).eval (k : ℤ) = (Nat.card ((graph E).Coloring (Fin k)) : ℤ) := by
  classical
  calc
    _ = ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (∑ c : Fin n → Fin k, if Respects F c then 1 else 0) := by
      simp only [chromaticPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_congr rfl
      intro F hF
      have hh := component_count (k := k) F ((Finset.mem_powerset.mp hF).trans hE)
      rw [← cast_card_subtype, hh, Nat.cast_pow]
    _ = ∑ c : Fin n → Fin k, if Proper E c then 1 else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => signed_sum_for_color E c)
    _ = _ := by rw [← cast_card_subtype, coloring_count E hE]

/-- The registered polynomial is invariant under relabeling the vertices. -/
theorem polynomial_eq_of_iso {n : ℕ} {E F : Finset (Fin n × Fin n)}
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges n) (e : graph E ≃g graph F) :
    chromaticPolynomial E = chromaticPolynomial F := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial E).eval (k : ℤ) = (chromaticPolynomial F).eval (k : ℤ)
  rw [eval_eq_colorings n E hE k, eval_eq_colorings n F hF k]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun c => c.comp e.symm.toHom
      invFun := fun c => c.comp e.toHom
      left_inv := fun c => by ext v; simp
      right_inv := fun c => by ext v; simp }

/-- The complete graph's polynomial counts injections, giving the falling factorial. -/
theorem polynomial_complete (n : ℕ) :
    chromaticPolynomial (possibleEdges n) = descPochhammer ℤ n := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial (possibleEdges n)).eval (k : ℤ) =
    (descPochhammer ℤ n).eval (k : ℤ)
  rw [eval_eq_colorings n (possibleEdges n) (fun _ h => h) k,
    ← coloring_count (possibleEdges n) (fun _ h => h),
    descPochhammer_eval_eq_descFactorial]
  have e : {c : Fin n → Fin k // Proper (possibleEdges n) c} ≃ (Fin n ↪ Fin k) :=
    { toFun := fun c => ⟨c.val, fun i j he => by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · exact c.property (i, j) (by simp [possibleEdges, h]) he
        · exact c.property (j, i) (by simp [possibleEdges, h]) he.symm⟩
      invFun := fun c => ⟨c, fun (i, j) he => by
        have h : i < j := (Finset.mem_filter.mp he).2
        exact c.injective.ne h.ne⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- Split colorings by equality across a missing edge to get addition–contraction. -/
theorem polynomial_add_contract {n m : ℕ} (E : Finset (Fin n × Fin n))
    (F : Finset (Fin m × Fin m)) (u v : Fin n)
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges m) (huv : u < v)
    (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hcollapse : ∀ i j, π i = π j → i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : π u = π v)
    (hprop : ∀ (k : ℕ) (c : Fin m → Fin k), Proper F c ↔ Proper E (c ∘ π)) :
    chromaticPolynomial E = chromaticPolynomial (insert (u, v) E) + chromaticPolynomial F := by
  classical
  have hins : insert (u, v) E ⊆ possibleEdges n :=
    Finset.insert_subset_iff.mpr ⟨by simp [possibleEdges, huv], hE⟩
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial E).eval (k : ℤ) =
    (chromaticPolynomial (insert (u, v) E) + chromaticPolynomial F).eval (k : ℤ)
  rw [eval_add]
  rw [eval_eq_colorings n E hE k, eval_eq_colorings n _ hins k, eval_eq_colorings m F hF k,
    ← coloring_count E hE, ← coloring_count _ hins, ← coloring_count F hF, ← Nat.cast_add]
  congr 1
  let Good := {c : Fin n → Fin k // Proper E c}
  let differs (c : Good) : Prop := c.val u ≠ c.val v
  let eNe : {c : Good // differs c} ≃ {c : Fin n → Fin k // Proper (insert (u, v) E) c} :=
    { toFun := fun c => ⟨c.val.val, fun e he => by
        rcases Finset.mem_insert.mp he with he | he
        · subst e
          exact c.property
        · exact c.val.property e he⟩
      invFun := fun c => ⟨⟨c.val, fun e he => c.property e (Finset.mem_insert_of_mem he)⟩,
        c.property _ (Finset.mem_insert_self _ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eEq : {c : Fin m → Fin k // Proper F c} ≃ {c : Good // ¬differs c} :=
    Equiv.ofBijective
      (fun c => ⟨⟨c.val ∘ π, (hprop k c.val).mp c.property⟩, fun h => h (congrArg c.val huveq)⟩)
      ⟨fun a b hab => by
        apply Subtype.ext
        funext x
        obtain ⟨y, rfl⟩ := hπ x
        exact congrArg (fun c : {c : Good // ¬differs c} => c.val.val y) hab,
      fun c => by
        have he : c.val.val u = c.val.val v := not_not.mp c.property
        let lift := c.val.val ∘ hπ.hasRightInverse.choose
        have hl : lift ∘ π = c.val.val := by
          funext i
          have hr := hπ.hasRightInverse.choose_spec (π i)
          rcases hcollapse _ _ hr with hi | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact congrArg c.val.val hi
          · change c.val.val (hπ.hasRightInverse.choose (π i)) = c.val.val i
            rw [hi, hj, he]
          · change c.val.val (hπ.hasRightInverse.choose (π i)) = c.val.val i
            rw [hi, hj, he]
        have hp : Proper F lift := (hprop k lift).mpr (hl.symm ▸ c.val.property)
        exact ⟨⟨lift, hp⟩, Subtype.ext (Subtype.ext hl)⟩⟩
  let e := (Equiv.sumCongr eNe.symm eEq).trans (Equiv.sumCompl differs)
  rw [← Nat.card_congr e, Nat.card_sum]

/-- The coefficient of X in the falling factorial for a complete graph. -/
def completeLinear : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -((n + 1 : ℕ) : ℤ) * completeLinear (n + 1)

theorem coefficient_complete (n : ℕ) :
    (chromaticPolynomial (possibleEdges n)).coeff 1 = completeLinear n := by
  rw [polynomial_complete]
  induction n with
  | zero => simp [completeLinear, coeff_one]
  | succ n ih =>
    cases n with
    | zero => simp [completeLinear]
    | succ n =>
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X]
      rw [coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero _ (Nat.succ_ne_zero _)]
      rw [show ((n + 1 : ℕ) : ℤ[X]) = C ((n + 1 : ℕ) : ℤ) by simp, coeff_mul_C, ih]
      simp only [completeLinear]
      ring

private theorem proper_iff_adj {n k : ℕ} (E : Finset (Fin n × Fin n))
    (hE : E ⊆ possibleEdges n) (c : Fin n → Fin k) :
    Proper E c ↔ ∀ i j, (graph E).Adj i j → c i ≠ c j := by
  constructor
  · intro h i j hAdj
    exact hAdj.2.elim (fun hE => h (i, j) hE) (fun hE => (h (j, i) hE).symm)
  · intro h e he
    have hl := (Finset.mem_filter.mp (hE he)).2
    exact h _ _ ⟨hl.ne, Or.inl he⟩

/-- Addition–contraction can be checked using vertex adjacency alone. -/
theorem coefficient_add_contract {n m : ℕ} (E : Finset (Fin n × Fin n))
    (F : Finset (Fin m × Fin m)) (u v : Fin n)
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges m) (huv : u < v)
    (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hcollapse : ∀ i j, π i = π j → i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : π u = π v)
    (hpush : ∀ i j, (graph E).Adj i j → (graph F).Adj (π i) (π j))
    (hpull : ∀ x y, (graph F).Adj x y → ∃ i j, (graph E).Adj i j ∧ π i = x ∧ π j = y) :
    (chromaticPolynomial E).coeff 1 =
      (chromaticPolynomial (insert (u, v) E)).coeff 1 + (chromaticPolynomial F).coeff 1 := by
  have hp (k : ℕ) (c : Fin m → Fin k) : Proper F c ↔ Proper E (c ∘ π) := by
    rw [proper_iff_adj F hF, proper_iff_adj E hE]
    constructor
    · intro h i j hij
      exact h _ _ (hpush i j hij)
    · intro h x y hxy
      obtain ⟨i, j, hij, rfl, rfl⟩ := hpull x y hxy
      exact h i j hij
  rw [polynomial_add_contract E F u v hE hF huv π hπ hcollapse huveq hp, coeff_add]

/-- A certified list of representatives suffices to compute the image of the
coefficient, whether or not its entries are pairwise nonisomorphic. -/
theorem classCount_eq_of_cover (n : ℕ) (reps : Finset (Finset (Fin n × Fin n)))
    (hvalid : ∀ R ∈ reps, R ⊆ possibleEdges n)
    (hcover : ∀ E ⊆ possibleEdges n, ∃ R ∈ reps, Nonempty (graph E ≃g graph R)) :
    classCount n = (reps.image fun R => (chromaticPolynomial R).coeff 1).card := by
  classical
  unfold classCount
  congr 1
  ext a
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨R, hR, ⟨e⟩⟩ := hcover E hE
    exact ⟨R, hR, congrArg (fun p : ℤ[X] => p.coeff 1)
      (polynomial_eq_of_iso hE (hvalid R hR) e).symm⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, hvalid R hR, rfl⟩

/-- The arithmetic in an addition–contraction table is justified by
induction on the vertex count and then the number of missing edges. -/
theorem coefficient_eq_of_table
    (reps : (n : ℕ) → Finset (Finset (Fin n × Fin n)))
    (value : (n : ℕ) → Finset (Fin n × Fin n) → ℤ)
    (hvalid : ∀ n E, E ∈ reps n → E ⊆ possibleEdges n)
    (hrow : ∀ n E, E ∈ reps n →
      (E = possibleEdges n ∧ value n E = completeLinear n) ∨
      ∃ (m : ℕ) (A : Finset (Fin n × Fin n)) (F : Finset (Fin m × Fin m)),
        m < n ∧ A ∈ reps n ∧ F ∈ reps m ∧ E.card < A.card ∧
          (chromaticPolynomial E).coeff 1 =
            (chromaticPolynomial A).coeff 1 + (chromaticPolynomial F).coeff 1 ∧
          value n E = value n A + value m F) :
    ∀ n E, E ∈ reps n → (chromaticPolynomial E).coeff 1 = value n E := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro E hE
    let size := (possibleEdges n).card
    obtain ⟨d, hd⟩ : ∃ d : ℕ, size - E.card = d := ⟨_, rfl⟩
    induction d using Nat.strong_induction_on generalizing E with
    | h d ihd =>
      rcases hrow n E hE with ⟨hcomplete, hvalue⟩ |
        ⟨m, A, F, hmn, hA, hF, hs, heq, hvalue⟩
      · rw [hvalue, hcomplete, coefficient_complete]
      · have hbound : A.card ≤ size := Finset.card_le_card (hvalid n A hA)
        have hlt : size - A.card < d := by omega
        rw [heq, ihd _ hlt A hA rfl, ihn _ hmn F hF, hvalue]

end MO339464

namespace MO339464
open OMA.S_mo_339464

/-- Boolean masks use the edge ordering grouped by larger endpoint. -/
def decodeEdges (n mask : ℕ) : Finset (Fin n × Fin n) :=
  (possibleEdges n).filter
    (fun e => mask.testBit (e.2.val * (e.2.val - 1) / 2 + e.1.val))

theorem decode_valid (n mask : ℕ) : decodeEdges n mask ⊆ possibleEdges n :=
  Finset.filter_subset _ _

noncomputable def normalizedEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (Fin n × Fin n) := by
  classical
  exact (possibleEdges n).filter (fun e => G.Adj e.1 e.2)

private theorem normalized_valid {n : ℕ} (G : SimpleGraph (Fin n)) :
    normalizedEdges G ⊆ possibleEdges n := by
  classical
  exact Finset.filter_subset _ _

theorem graph_normalized {n : ℕ} (G : SimpleGraph (Fin n)) : graph (normalizedEdges G) = G := by
  classical
  ext i j
  change (i ≠ j ∧ ((i, j) ∈ normalizedEdges G ∨ (j, i) ∈ normalizedEdges G)) ↔ G.Adj i j
  simp only [normalizedEdges, possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases lt_or_gt_of_ne h.ne with hij | hji
    · exact Or.inl ⟨hij, h⟩
    · exact Or.inr ⟨hji, h.symm⟩

private def extendAdj {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    Fin (n + 1) → Fin (n + 1) → Prop :=
  Fin.lastCases (Fin.lastCases False fun j => s j)
    (fun i => Fin.lastCases (s i) fun j => G.Adj i j)

def extendGraph {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    SimpleGraph (Fin (n + 1)) where
  Adj := extendAdj G s
  symm.symm := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;>
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendAdj, SimpleGraph.adj_comm]
  loopless.irrefl := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [extendAdj]

private def extend_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H)
    (s : Fin n → Bool) :
    extendGraph G s ≃g extendGraph H (fun j => s (e.symm j)) := by
  let f : Fin (n + 1) ≃ Fin (n + 1) :=
    finSuccEquivLast.trans ((Equiv.optionCongr e.toEquiv).trans finSuccEquivLast.symm)
  have fLast : f (Fin.last n) = Fin.last n := by simp [f]
  have fCast (i : Fin n) : f i.castSucc = (e i).castSucc := by simp [f]
  refine { toEquiv := f, map_rel_iff' := ?_ }
  intro i j
  change extendAdj H (fun j => s (e.symm j)) (f i) (f j) ↔ extendAdj G s i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [fLast, fCast, extendAdj, e.map_adj_iff]

private theorem extend_induced {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    G = extendGraph (G.comap Fin.castSucc) (fun i => decide (G.Adj i.castSucc (Fin.last n))) := by
  classical
  ext i j
  change G.Adj i j ↔ extendAdj _ _ i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendAdj, SimpleGraph.adj_comm]

private theorem bit_codes_surjective (n : ℕ) (s : Fin n → Bool) :
    ∃ b : Fin (2 ^ n), ∀ i : Fin n, b.val.testBit i.val = s i := by
  induction n with
  | zero => exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (fun i => s i.succ)
    refine ⟨⟨Nat.bit (s 0) b.val, ?_⟩, ?_⟩
    · have h := b.isLt
      cases h₀ : s 0 <;> simp [Nat.bit, pow_succ] <;> omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa only [Fin.val_succ, Nat.testBit_bit_succ] using hb j

/-- Coverage of one order follows from checked extensions of the previous order. -/
theorem cover_next {n a b : ℕ} (old : Fin a → ℕ) (next : Fin b → ℕ)
    (hold : ∀ G : SimpleGraph (Fin n), ∃ i, Nonempty (G ≃g graph (decodeEdges n (old i))))
    (hstep : ∀ (i : Fin a) (s : Fin (2 ^ n)), ∃ j,
      Nonempty (extendGraph (graph (decodeEdges n (old i))) (fun v => s.val.testBit v.val) ≃g
        graph (decodeEdges (n + 1) (next j)))) :
    ∀ G : SimpleGraph (Fin (n + 1)), ∃ j, Nonempty (G ≃g graph (decodeEdges (n + 1) (next j))) := by
  classical
  intro G
  obtain ⟨i, ⟨e⟩⟩ := hold (G.comap Fin.castSucc)
  let s (i : Fin n) := decide (G.Adj i.castSucc (Fin.last n))
  obtain ⟨bits, hbits⟩ := bit_codes_surjective n fun j => s (e.symm j)
  obtain ⟨j, ⟨w⟩⟩ := hstep i bits
  have he : G ≃g extendGraph (graph (decodeEdges n (old i))) (fun v => bits.val.testBit v.val) := by
    rw [extend_induced G]
    exact (funext hbits).symm ▸ extend_iso e s
  exact ⟨j, ⟨he.trans w⟩⟩

/-- Test adjacency without constructing a finset of edges. -/
def maskAdj {n : ℕ} (mask : ℕ) (i j : Fin n) : Bool :=
  if i < j then mask.testBit (j.val * (j.val - 1) / 2 + i.val)
  else if j < i then mask.testBit (i.val * (i.val - 1) / 2 + j.val)
  else false

theorem maskAdj_iff {n : ℕ} (mask : ℕ) (i j : Fin n) :
    maskAdj mask i j ↔ (graph (decodeEdges n mask)).Adj i j := by
  change _ ↔ i ≠ j ∧ ((i, j) ∈ decodeEdges n mask ∨ (j, i) ∈ decodeEdges n mask)
  simp only [decodeEdges, possibleEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [maskAdj, h, h.ne, not_lt_of_gt h]
  · simp [maskAdj]
  · simp [maskAdj, h, h.ne.symm, not_lt_of_gt h]

/-- Boolean adjacency after adjoining vertex n with neighbors given by a mask. -/
def extendBit {n : ℕ} (mask incident : ℕ) (i j : Fin (n + 1)) : Bool :=
  Fin.lastCases (Fin.lastCases false fun j => incident.testBit j.val)
    (fun i => Fin.lastCases (incident.testBit i.val) fun j => maskAdj mask i j) i j

theorem extendBit_iff {n : ℕ} (mask incident : ℕ) (i j : Fin (n + 1)) :
    extendBit mask incident i j ↔
      (extendGraph (graph (decodeEdges n mask)) (fun v => incident.testBit v.val)).Adj i j := by
  change _ ↔ extendAdj _ _ i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;>
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [extendBit, extendAdj, maskAdj_iff]

/-- A permutation certificate records each image in a three-bit field. -/
def permImage (n code : ℕ) (i : Fin n) : Fin n :=
  ⟨(code >>> (3 * i.val) &&& 7) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private noncomputable def isoOfCheck {n : ℕ} (G H : SimpleGraph (Fin n)) (code : ℕ)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, G.Adj (permImage n code i) (permImage n code j) ↔ H.Adj i j) :
    H ≃g G :=
  { toEquiv := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    map_rel_iff' := fun {i j} => hadj i j }

theorem extension_of_check {n : ℕ} (old incident target code : ℕ)
    (hinj : Function.Injective (permImage (n + 1) code))
    (hadj : ∀ i j, extendBit old incident (permImage (n + 1) code i)
      (permImage (n + 1) code j) = maskAdj target i j) :
    Nonempty (extendGraph (graph (decodeEdges n old)) (fun v => incident.testBit v.val) ≃g
      graph (decodeEdges (n + 1) target)) := by
  refine ⟨(isoOfCheck _ _ code hinj (fun i j => ?_)).symm⟩
  rw [← extendBit_iff, ← maskAdj_iff, hadj]

theorem mask_iso_of_check {n : ℕ} (src target code : ℕ)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, maskAdj src (permImage n code i) (permImage n code j) = maskAdj target i j) :
    Nonempty (graph (decodeEdges n src) ≃g graph (decodeEdges n target)) := by
  refine ⟨(isoOfCheck _ _ code hinj (fun i j => ?_)).symm⟩
  rw [← maskAdj_iff, ← maskAdj_iff, hadj]

/-- Test the result of adding one edge. -/
def addBit {n : ℕ} (mask : ℕ) (u v i j : Fin n) : Bool :=
  maskAdj mask i j || decide ((i = u ∧ j = v) ∨ (i = v ∧ j = u))

theorem addBit_iff {n : ℕ} (mask : ℕ) {u v : Fin n} (huv : u < v) (i j : Fin n) :
    addBit mask u v i j ↔ (graph (insert (u, v) (decodeEdges n mask))).Adj i j := by
  change _ ↔ i ≠ j ∧ ((i, j) ∈ insert (u, v) (decodeEdges n mask) ∨
    (j, i) ∈ insert (u, v) (decodeEdges n mask))
  simp only [addBit, Bool.or_eq_true, decide_eq_true_eq, maskAdj_iff, Finset.mem_insert,
    Prod.mk.injEq]
  change ((i ≠ j ∧ ((i, j) ∈ decodeEdges n mask ∨ (j, i) ∈ decodeEdges n mask)) ∨
    (i = u ∧ j = v) ∨ (i = v ∧ j = u)) ↔ _
  have hn := huv.ne
  aesop

theorem addition_iso_of_check {n : ℕ} (src target code : ℕ) {u v : Fin n} (huv : u < v)
    (hinj : Function.Injective (permImage n code))
    (hadj : ∀ i j, addBit src u v (permImage n code i) (permImage n code j) = maskAdj target i j) :
    Nonempty (graph (insert (u, v) (decodeEdges n src)) ≃g graph (decodeEdges n target)) := by
  refine ⟨(isoOfCheck _ _ code hinj (fun i j => ?_)).symm⟩
  rw [← addBit_iff _ huv, ← maskAdj_iff, hadj]

/-- Images of original vertices in the contracted representative. -/
def quotientImage {n : ℕ} (m : ℕ) [NeZero m] (code : ℕ) (i : Fin n) : Fin m :=
  ⟨(code >>> (3 * i.val) &&& 7) % m, Nat.mod_lt _ (NeZero.pos m)⟩

theorem recurrence_of_check {n m : ℕ} [NeZero m] (src plus minus perm quot : ℕ)
    {u v : Fin n} (huv : u < v)
    (hinj : Function.Injective (permImage n perm))
    (hadd : ∀ i j, addBit src u v (permImage n perm i) (permImage n perm j) = maskAdj plus i j)
    (hsurj : ∀ x : Fin m, ∃ i : Fin n, quotientImage m quot i = x)
    (hcollapse : ∀ i j : Fin n, quotientImage m quot i = quotientImage m quot j →
      i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : quotientImage m quot u = quotientImage m quot v)
    (hpush : ∀ i j : Fin n, maskAdj src i j →
      maskAdj minus (quotientImage m quot i) (quotientImage m quot j))
    (hpull : ∀ x y : Fin m, maskAdj minus x y →
      ∃ i j : Fin n, maskAdj src i j ∧ quotientImage m quot i = x ∧ quotientImage m quot j = y) :
    (chromaticPolynomial (decodeEdges n src)).coeff 1 =
      (chromaticPolynomial (decodeEdges n plus)).coeff 1 +
      (chromaticPolynomial (decodeEdges m minus)).coeff 1 := by
  obtain ⟨e⟩ := addition_iso_of_check src plus perm huv hinj hadd
  have hins := Finset.insert_subset_iff.mpr
    ⟨(by simp [possibleEdges, huv] : (u, v) ∈ possibleEdges n), decode_valid n src⟩
  rw [coefficient_add_contract _ _ u v (decode_valid n src) (decode_valid m minus) huv
    (quotientImage m quot) hsurj hcollapse huveq ?_ ?_,
    polynomial_eq_of_iso hins (decode_valid n plus) e]
  · simpa only [maskAdj_iff] using hpush
  · simpa only [maskAdj_iff] using hpull

/-- Verify a level from the previous level and its own rows. -/
theorem verify_level {n a b : ℕ} (prev : Fin a → ℕ) (next : Fin b → ℕ)
    (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (hprev : ∀ i, (chromaticPolynomial (decodeEdges n (prev i))).coeff 1 = prevValue i)
    (hrow : ∀ i,
      (decodeEdges (n + 1) (next i) = possibleEdges (n + 1) ∧ nextValue i = completeLinear (n + 1)) ∨
      ∃ (j : Fin b) (k : Fin a),
        (decodeEdges (n + 1) (next i)).card < (decodeEdges (n + 1) (next j)).card ∧
        (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 =
          (chromaticPolynomial (decodeEdges (n + 1) (next j))).coeff 1 +
            (chromaticPolynomial (decodeEdges n (prev k))).coeff 1 ∧
        nextValue i = nextValue j + prevValue k) :
    ∀ i, (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 = nextValue i := by
  intro i
  let bound := (possibleEdges (n + 1)).card
  obtain ⟨d, hd⟩ : ∃ d : ℕ, bound - (decodeEdges (n + 1) (next i)).card = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rcases hrow i with ⟨hc, hv⟩ | ⟨j, k, hlt, he, hv⟩
    · rw [hv, hc, coefficient_complete]
    · have hbound : (decodeEdges (n + 1) (next j)).card ≤ bound :=
        Finset.card_le_card (decode_valid (n + 1) (next j))
      have hj : bound - (decodeEdges (n + 1) (next j)).card < d := by omega
      rw [he, ih _ hj j rfl, hprev k, hv]

theorem classCount_eq_table {n b : ℕ} (mask : Fin b → ℕ) (value : Fin b → ℤ)
    (hcover : ∀ G : SimpleGraph (Fin n), ∃ i, Nonempty (G ≃g graph (decodeEdges n (mask i))))
    (hval : ∀ i, (chromaticPolynomial (decodeEdges n (mask i))).coeff 1 = value i) :
    classCount n = (Finset.univ.image value).card := by
  classical
  rw [classCount_eq_of_cover n (Finset.univ.image (fun i => decodeEdges n (mask i))) ?_ ?_]
  · simp only [Finset.image_image, Function.comp_def, hval]
  · intro R hR
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
    exact decode_valid _ _
  · intro E _
    obtain ⟨i, hi⟩ := hcover (graph E)
    exact ⟨decodeEdges n (mask i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

def ExtensionCheck (n old incident target code : ℕ) : Prop :=
  (∀ i j : Fin (n + 1), permImage (n + 1) code i = permImage (n + 1) code j → i = j) ∧
  ∀ i j : Fin (n + 1), extendBit old incident (permImage (n + 1) code i)
    (permImage (n + 1) code j) = maskAdj target i j

instance (n old incident target code : ℕ) : Decidable (ExtensionCheck n old incident target code) := by
  unfold ExtensionCheck
  infer_instance

theorem extension_of_certificate {n old incident target code : ℕ}
    (h : ExtensionCheck n old incident target code) :
    Nonempty (extendGraph (graph (decodeEdges n old)) (fun v => incident.testBit v.val) ≃g
      graph (decodeEdges (n + 1) target)) :=
  extension_of_check old incident target code (fun _ _ => h.1 _ _) h.2

/-- A row of a coefficient certificate refers to two representatives. -/
structure CertificateRow where
  u : ℕ
  v : ℕ
  added : ℕ
  contracted : ℕ
  permutation : ℕ
  quotient : ℕ
  deriving Inhabited

def arrayAt {α : Type*} [Inhabited α] (block : Array (Array α)) (i : ℕ) : α :=
  ((block[i / 32]?.getD #[])[i % 32]?).getD default

def arrayAtLarge {α : Type*} [Inhabited α] (pages : Array (Array (Array α))) (i : ℕ) : α :=
  arrayAt (pages[i / 512]?.getD #[]) (i % 512)

def certificateIndex (m : ℕ) [NeZero m] (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩

def certificateCheck {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (row : CertificateRow) (i : Fin b) : Prop :=
  let u := certificateIndex (n + 1) row.u
  let v := certificateIndex (n + 1) row.v
  let j := certificateIndex b row.added
  let k := certificateIndex a row.contracted
  let p := permImage (n + 1) row.permutation
  let q := quotientImage n row.quotient
  if u = v then
    decodeEdges (n + 1) (next i) = possibleEdges (n + 1) ∧ nextValue i = completeLinear (n + 1)
  else
    u < v ∧ (decodeEdges (n + 1) (next i)).card < (decodeEdges (n + 1) (next j)).card ∧
    nextValue i = nextValue j + prevValue k ∧
    (∀ x y, p x = p y → x = y) ∧
    (∀ x y, addBit (next i) u v (p x) (p y) = maskAdj (next j) x y) ∧
    (∀ x, ∃ y, q y = x) ∧
    (∀ x y, q x = q y → x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ q u = q v ∧
    (∀ x y, maskAdj (next i) x y → maskAdj (prev k) (q x) (q y)) ∧
    (∀ x y, maskAdj (prev k) x y →
      ∃ s t, maskAdj (next i) s t ∧ q s = x ∧ q t = y)

instance {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (row : CertificateRow) (i : Fin b) :
    Decidable (certificateCheck (n := n) prev next prevValue nextValue row i) := by
  unfold certificateCheck
  infer_instance

theorem verify_checked_level {n a b : ℕ} [NeZero n] [NeZero a] [NeZero b]
    (prev : Fin a → ℕ) (next : Fin b → ℕ) (prevValue : Fin a → ℤ) (nextValue : Fin b → ℤ)
    (rows : Fin b → CertificateRow)
    (hprev : ∀ i, (chromaticPolynomial (decodeEdges n (prev i))).coeff 1 = prevValue i)
    (hcheck : ∀ i, certificateCheck (n := n) prev next prevValue nextValue (rows i) i) :
    ∀ i, (chromaticPolynomial (decodeEdges (n + 1) (next i))).coeff 1 = nextValue i := by
  refine verify_level prev next prevValue nextValue hprev fun i => ?_
  have h := hcheck i
  dsimp only [certificateCheck] at h
  split at h
  · exact Or.inl h
  · rcases h with ⟨hlt, hcard, hval, hinj, hadd, hsurj, hcollapse, huveq, hpush, hpull⟩
    exact Or.inr ⟨_, _, hcard,
      recurrence_of_check _ _ _ _ _ hlt (fun _ _ => hinj _ _) hadd hsurj hcollapse huveq hpush hpull,
      hval⟩

end MO339464
namespace MO339464
open OMA.S_mo_339464

private def mask0 : Fin 1 → ℕ := fun _ => 0
private def value0 : Fin 1 → ℤ := fun _ => 0

private theorem cover0 (G : SimpleGraph (Fin 0)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 0 (mask0 i))) :=
  ⟨0, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {i} => Fin.elim0 i }⟩⟩

private theorem coeff0 (i : Fin 1) :
    (chromaticPolynomial (decodeEdges 0 (mask0 i))).coeff 1 = value0 i := by
  have he : decodeEdges 0 0 = possibleEdges 0 := by decide +kernel
  change (chromaticPolynomial (decodeEdges 0 0)).coeff 1 = 0
  rw [he, coefficient_complete]
  rfl

private theorem check_chunked {b : ℕ} [NeZero b] (p : Fin b → Prop)
    (h : ∀ i : Fin ((b + 7) / 8), ∀ j : Fin 8, p (certificateIndex b (8 * i.val + j.val))) :
    ∀ x, p x := by
  intro x
  have hi : x.val / 8 < (b + 7) / 8 := by omega
  have hj : x.val % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : certificateIndex b (8 * (x.val / 8) + x.val % 8) = x := by
    apply Fin.ext
    have hx := x.isLt
    change (8 * (x.val / 8) + x.val % 8) % b = x.val
    rw [Nat.add_comm, Nat.mod_add_div, Nat.mod_eq_of_lt hx]
  exact he ▸ h ⟨_, hi⟩ ⟨_, hj⟩

private def masks1 : Array (Array ℕ) := #[
  #[0]
]

private def values1 : Array (Array ℤ) := #[
  #[1]
]

private def extensions1 : Array (Array ℕ) := #[
  #[0]
]

private def mask1 (i : Fin 1) : ℕ := arrayAt masks1 i.val
private def value1 (i : Fin 1) : ℤ := arrayAt values1 i.val
private def extensionCode1 (i : Fin 1) (s : Fin 1) : ℕ :=
  arrayAt extensions1 (i.val * 1 + s.val)
private def extensionTarget1 (i : Fin 1) (s : Fin 1) : Fin 1 :=
  certificateIndex 1 (extensionCode1 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension1 (i : Fin 1) : ∀ s : Fin 1,
    ExtensionCheck 0 (mask0 i) s.val (mask1 (extensionTarget1 i s))
      (extensionCode1 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover1 (G : SimpleGraph (Fin 1)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 1 (mask1 i))) :=
  cover_next mask0 mask1 cover0
    (fun i s => ⟨extensionTarget1 i s, extension_of_certificate (checkedExtension1 i s)⟩) G

private theorem coeff1 (i : Fin 1) :
    (chromaticPolynomial (decodeEdges 1 (mask1 i))).coeff 1 = value1 i := by
  fin_cases i
  have he : decodeEdges 1 (mask1 0) = possibleEdges 1 := by decide +kernel
  change (chromaticPolynomial (decodeEdges 1 (mask1 0))).coeff 1 = value1 0
  rw [he, coefficient_complete]
  rfl

private def masks2 : Array (Array ℕ) := #[
  #[0, 1]
]

private def values2 : Array (Array ℤ) := #[
  #[0, -1]
]

private def extensions2 : Array (Array ℕ) := #[
  #[1, 2097153]
]

private def mask2 (i : Fin 2) : ℕ := arrayAt masks2 i.val
private def value2 (i : Fin 2) : ℤ := arrayAt values2 i.val
private def extensionCode2 (i : Fin 1) (s : Fin 2) : ℕ :=
  arrayAt extensions2 (i.val * 2 + s.val)
private def extensionTarget2 (i : Fin 1) (s : Fin 2) : Fin 2 :=
  certificateIndex 2 (extensionCode2 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension2 (i : Fin 1) : ∀ s : Fin 2,
    ExtensionCheck 1 (mask1 i) s.val (mask2 (extensionTarget2 i s))
      (extensionCode2 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover2 (G : SimpleGraph (Fin 2)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 2 (mask2 i))) :=
  cover_next mask1 mask2 cover1
    (fun i s => ⟨extensionTarget2 i s, extension_of_certificate (checkedExtension2 i s)⟩) G

private def rows2 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,1,0⟩, ⟨0,0,0,0,0,0⟩]
]

private def row2 (i : Fin 2) : CertificateRow := arrayAt rows2 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows2 (block : Fin 1) : ∀ j : Fin 8,
    let i := certificateIndex 2 (8 * block.val + j.val)
    certificateCheck (n := 1) mask1 mask2 value1 value2 (row2 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff2 (i : Fin 2) :
    (chromaticPolynomial (decodeEdges 2 (mask2 i))).coeff 1 = value2 i :=
  verify_checked_level mask1 mask2 value1 value2 row2 coeff1
    (check_chunked _ checkedRows2) i

private def masks3 : Array (Array ℕ) := #[
  #[0, 2, 6, 7]
]

private def values3 : Array (Array ℤ) := #[
  #[0, 0, 1, 2]
]

private def extensions3 : Array (Array ℕ) := #[
  #[10, 2097162, 2097218, 4194433, 2097169, 4194314, 4194370, 6291466]
]

private def mask3 (i : Fin 4) : ℕ := arrayAt masks3 i.val
private def value3 (i : Fin 4) : ℤ := arrayAt values3 i.val
private def extensionCode3 (i : Fin 2) (s : Fin 4) : ℕ :=
  arrayAt extensions3 (i.val * 4 + s.val)
private def extensionTarget3 (i : Fin 2) (s : Fin 4) : Fin 4 :=
  certificateIndex 4 (extensionCode3 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension3 (i : Fin 2) : ∀ s : Fin 4,
    ExtensionCheck 2 (mask2 i) s.val (mask3 (extensionTarget3 i s))
      (extensionCode3 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover3 (G : SimpleGraph (Fin 3)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 3 (mask3 i))) :=
  cover_next mask2 mask3 cover2
    (fun i s => ⟨extensionTarget3 i s, extension_of_certificate (checkedExtension3 i s)⟩) G

private def rows3 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,17,9⟩, ⟨0,1,2,1,10,9⟩, ⟨0,1,3,1,10,9⟩, ⟨0,0,0,0,0,0⟩]
]

private def row3 (i : Fin 4) : CertificateRow := arrayAt rows3 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows3 (block : Fin 1) : ∀ j : Fin 8,
    let i := certificateIndex 4 (8 * block.val + j.val)
    certificateCheck (n := 2) mask2 mask3 value2 value3 (row3 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff3 (i : Fin 4) :
    (chromaticPolynomial (decodeEdges 3 (mask3 i))).coeff 1 = value3 i :=
  verify_checked_level mask2 mask3 value2 value3 row3 coeff2
    (check_chunked _ checkedRows3) i

private def masks4 : Array (Array ℕ) := #[
  #[0, 8, 24, 56, 18, 26, 42, 58, 30, 62, 63]
]

private def values4 : Array (Array ℤ) := #[
  #[0, 0, 0, -1, 0, -1, 0, -2, -3, -4, -6]
]

private def extensions4 : Array (Array ℕ) := #[
  #[83, 2097235, 2097683, 4195969, 2098187, 4195906, 4195850, 6293002, 2097242, 4194387, 8388691, 10485843, 4195395, 12583051, 10486851, 14681610, 4195521, 10485850, 10486298, 16777299, 6292491, 14681099, 14681155, 18875585, 12583002, 14680154, 14680602, 18874451, 14681113, 18874507, 18875011, 20971603]
]

private def mask4 (i : Fin 11) : ℕ := arrayAt masks4 i.val
private def value4 (i : Fin 11) : ℤ := arrayAt values4 i.val
private def extensionCode4 (i : Fin 4) (s : Fin 8) : ℕ :=
  arrayAt extensions4 (i.val * 8 + s.val)
private def extensionTarget4 (i : Fin 4) (s : Fin 8) : Fin 11 :=
  certificateIndex 11 (extensionCode4 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension4 (i : Fin 4) : ∀ s : Fin 8,
    ExtensionCheck 3 (mask3 i) s.val (mask4 (extensionTarget4 i s))
      (extensionCode4 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover4 (G : SimpleGraph (Fin 4)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 4 (mask4 i))) :=
  cover_next mask3 mask4 cover3
    (fun i s => ⟨extensionTarget4 i s, extension_of_certificate (checkedExtension4 i s)⟩) G

private def rows4 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,153,82⟩, ⟨0,1,2,1,139,82⟩, ⟨0,1,6,1,83,82⟩, ⟨0,1,7,2,1553,1033⟩, ⟨0,1,5,2,209,82⟩, ⟨0,1,7,2,83,82⟩, ⟨0,1,7,3,139,82⟩, ⟨0,1,9,3,202,82⟩, ⟨0,1,9,2,83,82⟩, ⟨0,1,10,3,83,82⟩, ⟨0,0,0,0,0,0⟩]
]

private def row4 (i : Fin 11) : CertificateRow := arrayAt rows4 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows4 (block : Fin 2) : ∀ j : Fin 8,
    let i := certificateIndex 11 (8 * block.val + j.val)
    certificateCheck (n := 3) mask3 mask4 value3 value4 (row4 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff4 (i : Fin 11) :
    (chromaticPolynomial (decodeEdges 4 (mask4 i))).coeff 1 = value4 i :=
  verify_checked_level mask3 mask4 value3 value4 row4 coeff3
    (check_chunked _ checkedRows4) i

private def masks5 : Array (Array ℕ) := #[
  #[0, 64, 192, 448, 960, 136, 200, 392, 456, 584, 712, 968, 216, 344, 472, 728, 856, 984, 504, 1016, 338, 466, 978, 410, 474, 730, 986, 874, 1002, 506, 1018, 990],
  #[1022, 1023]
]

private def values5 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 0, 1, 3, 0, 2, 4, 7, 8, 0, 2, 4, 4, 6, 4, 8, 0, 6, 10, 12, 14],
  #[18, 24]
]

private def extensions5 : Array (Array ℕ) := #[
  #[668, 2097820, 2101404, 4211905, 2105436, 4211394, 4210890, 6309386, 2109524, 4211331, 4210827, 6308875, 4210771, 6308371, 6307923, 8405075, 2097827, 4194972, 10486428, 12583580, 10486876, 12584028, 14696531, 16795216, 4207236, 18875988, 12595844, 20988043, 12596292, 20987987, 16793683, 23085139],
  #[4207873, 12583587, 12587171, 25166492, 14693388, 27277392, 27277329, 29378177, 6304780, 20983948, 20984452, 31471745, 16790540, 33568848, 33568785, 35669633, 6305802, 16791632, 16791569, 29374593, 16791562, 29374530, 29374474, 37763082, 8400980, 23081044, 23081492, 35666049, 23081996, 35665986, 35665930, 39860234],
  #[10486547, 14680739, 14684386, 27263644, 14688803, 41943708, 27271708, 44058122, 14692450, 27275348, 41947348, 44057667, 27272716, 44057114, 44056659, 46153811, 12583699, 16777891, 27263651, 29360796, 27276384, 44040860, 48235164, 50332316, 16790624, 33566804, 44053572, 52443272, 29373508, 52430931, 50345028, 54542419],
  #[18875491, 20972643, 41943715, 44040867, 20979811, 31458396, 44048931, 52429916, 20983906, 31458900, 44053026, 52430420, 31467076, 56624332, 52438596, 58736779, 20984074, 33566818, 44054538, 50332323, 33567840, 52429923, 50340387, 60831754, 23081058, 35663956, 46149716, 54538324, 35664964, 58732684, 54539332, 62928906],
  #[25166611, 29360915, 29364499, 37749404, 29370113, 50332442, 50336026, 60818076, 29373697, 50332435, 50336019, 60818132, 37758476, 60827148, 60827204, 65028179, 31467265, 52438792, 52438785, 60818083, 35661569, 54534243, 54534691, 65019996, 35665153, 54538338, 54538786, 65024084, 39855628, 62924300, 62924356, 67118849],
  #[56623779, 58720931, 58724515, 62915235, 58728547, 62915683, 62919715, 67109532, 58732642, 62916194, 62920226, 67109588, 62924321, 67110092, 67114180, 69206684]
]

private def mask5 (i : Fin 34) : ℕ := arrayAt masks5 i.val
private def value5 (i : Fin 34) : ℤ := arrayAt values5 i.val
private def extensionCode5 (i : Fin 11) (s : Fin 16) : ℕ :=
  arrayAt extensions5 (i.val * 16 + s.val)
private def extensionTarget5 (i : Fin 11) (s : Fin 16) : Fin 34 :=
  certificateIndex 34 (extensionCode5 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension5 (i : Fin 11) : ∀ s : Fin 16,
    ExtensionCheck 4 (mask4 i) s.val (mask5 (extensionTarget5 i s))
      (extensionCode5 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover5 (G : SimpleGraph (Fin 5)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 5 (mask5 i))) :=
  cover_next mask4 mask5 cover4
    (fun i s => ⟨extensionTarget5 i s, extension_of_certificate (checkedExtension5 i s)⟩) G

private def rows5 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,1249,667⟩, ⟨0,1,2,1,1228,667⟩, ⟨0,1,9,1,668,667⟩, ⟨0,1,10,2,16593,13321⟩, ⟨0,1,11,3,16537,12370⟩, ⟨0,1,6,2,2201,667⟩, ⟨0,1,10,2,668,667⟩, ⟨0,1,13,5,16537,667⟩, ⟨0,1,16,5,16537,667⟩, ⟨0,1,10,6,1676,1115⟩, ⟨0,1,15,6,2187,1115⟩, ⟨0,1,17,7,16523,12370⟩, ⟨0,1,15,2,668,667⟩, ⟨0,1,21,5,1123,667⟩, ⟨0,1,25,5,668,667⟩, ⟨0,1,27,6,724,1115⟩, ⟨0,1,25,7,1676,12370⟩, ⟨0,1,28,7,16467,12370⟩, ⟨0,1,29,8,14353,667⟩, ⟨0,1,30,9,14353,9737⟩, ⟨0,1,21,7,1676,667⟩, ⟨0,1,25,7,2257,667⟩, ⟨0,1,26,9,16593,8283⟩, ⟨0,1,24,7,2257,667⟩, ⟨0,1,26,7,668,667⟩, ⟨0,1,28,7,724,1115⟩, ⟨0,1,30,9,2131,8283⟩, ⟨0,1,28,10,1228,667⟩, ⟨0,1,30,10,2187,667⟩, ⟨0,1,31,9,668,667⟩, ⟨0,1,32,10,1802,667⟩, ⟨0,1,32,9,787,8283⟩],
  #[⟨0,1,33,10,668,667⟩, ⟨0,0,0,0,0,0⟩]
]

private def row5 (i : Fin 34) : CertificateRow := arrayAt rows5 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows5 (block : Fin 5) : ∀ j : Fin 8,
    let i := certificateIndex 34 (8 * block.val + j.val)
    certificateCheck (n := 4) mask4 mask5 value4 value5 (row5 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff5 (i : Fin 34) :
    (chromaticPolynomial (decodeEdges 5 (mask5 i))).coeff 1 = value5 i :=
  verify_checked_level mask4 mask5 value4 value5 row5 coeff4
    (check_chunked _ checkedRows5) i

private def masks6 : Array (Array ℕ) := #[
  #[0, 1024, 3072, 7168, 15360, 31744, 2112, 3136, 6208, 7232, 14400, 15424, 17472, 19520, 23616, 31808, 3264, 5312, 7360, 12480, 13504, 15552, 19648, 21696, 23744, 28864, 29888, 31936, 7616, 11712, 15808, 24000],
  #[28096, 32192, 16320, 32704, 4232, 5256, 7304, 9352, 11400, 13448, 15496, 27784, 31880, 6344, 7368, 10440, 11464, 13512, 14536, 15560, 19656, 21704, 23752, 27848, 31944, 6536, 7560, 9608, 11656, 15752, 22920, 23944],
  #[25992, 28040, 32136, 7624, 11720, 14792, 15816, 24008, 26056, 28104, 31176, 32200, 26184, 28232, 32328, 11976, 14024, 16072, 28360, 30408, 32456, 16328, 32712, 13528, 15576, 27864, 31960, 6488, 7512, 11608, 14680, 15704],
  #[27992, 31064, 32088, 7640, 11736, 13784, 15832, 24024, 28120, 30168, 32216, 28376, 30424, 32472, 31576, 32600, 16344, 32728, 7672, 15864, 32248, 32760, 10578, 11602, 15698, 21842, 23890, 32082, 11730, 13778, 15826, 24018],
  #[28114, 30162, 32210, 16338, 32722, 15770, 32154, 14810, 15834, 24026, 28122, 32218, 28378, 30426, 32474, 16346, 32730, 30570, 32618, 16362, 32746, 15866, 32250, 32762, 16350, 32734, 32766, 32767]
]

private def values6 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, -1, -3, 0, 0, 0, -1, -2, -4, 0, -3, -7, 0],
  #[-4, -8, -15, -16, 0, 0, -1, 0, 0, 0, -2, 0, -4, -1, -3, 0, 0, -2, -4, -6, 0, -2, -4, 0, -8, 0, -3, 0, -2, -6, 0, -4],
  #[-2, -4, -8, -7, -6, -10, -14, -8, -4, -8, -12, -16, 0, 0, -6, 0, -4, -10, 0, -6, -12, -22, -24, -6, -10, 0, -14, -5, -9, -4, -8, -12],
  #[-8, -12, -16, -17, -10, -16, -24, -20, -14, -20, -28, 0, -12, -18, -16, -24, -32, -36, -31, -38, -46, -54, 0, -4, -8, 0, -6, -12, -12, -14, -20, -12],
  #[-16, -18, -24, -32, -36, -22, -30, -26, -34, -30, -28, -42, -18, -24, -36, -46, -54, 0, -24, -42, -48, -48, -60, -72, -64, -78, -96, -120]
]

private def extensions6Page0 : Array (Array ℕ) := #[
  #[5349, 2102501, 2131173, 4368129, 2163429, 4364034, 4359946, 6469642, 2196133, 4363523, 4359435, 6465547, 4358931, 6461459, 6457427, 8568915, 2228893, 4363460, 4359372, 6465036, 4358868, 6460948, 6456916, 8564820, 4358812, 6460444, 6456412, 8560732, 6455964, 8556700, 8553116, 10650268],
  #[2102508, 4199653, 12588261, 14685413, 12591845, 14688997, 16942676, 19056208, 12595877, 14693029, 16942172, 19055704, 16941724, 19055256, 21136028, 23249560, 4330693, 25182877, 14816453, 27428044, 14820037, 27427540, 19039828, 29525588, 14824069, 27427484, 19039324, 29525084, 19038876, 29524636, 23233180, 31621788],
  #[4335425, 14685420, 14714092, 33559781, 16918029, 35804752, 35804689, 37930625, 16921613, 35804248, 35804185, 37930177, 39997523, 42124488, 42124481, 44221633, 6432269, 27395277, 27399365, 46290113, 19015181, 48387664, 48387601, 50513537, 19018765, 48387160, 48387097, 50513089, 52580435, 54707400, 54707393, 56804545],
  #[6437386, 19027536, 19027473, 37901953, 19027466, 37901890, 37901834, 58873354, 21114965, 42095256, 42094745, 60970177, 42094682, 60969666, 60969162, 63096330, 8532053, 29492821, 29496853, 50484865, 29500941, 50484802, 50484746, 65164810, 23212117, 54678168, 54677657, 67261633, 54677594, 67261122, 67260618, 69387786],
  #[8540243, 23220888, 23220377, 44192961, 23220314, 44192450, 44191946, 63067658, 23220307, 44192387, 44191883, 63067147, 44191827, 63066643, 63066195, 71454803, 10617501, 31589021, 31592605, 56775873, 31596637, 56775362, 56774858, 69359114, 31600725, 56775299, 56774795, 69358603, 56774739, 69358099, 69357651, 73551955],
  #[12588380, 16782572, 16811307, 35656933, 75502821, 77599973, 77628701, 79870081, 16880684, 81794725, 35755045, 84066443, 77698085, 86151331, 79872139, 88260747, 16909419, 35783773, 81823901, 84062852, 77726813, 79868548, 86147740, 88257156, 35767309, 84054179, 84050588, 90342044, 79856284, 88248483, 88244892, 92439196],
  #[14685532, 18879724, 35656940, 37754085, 77603564, 79697125, 94377189, 96474341, 35796072, 83891877, 98571941, 100669093, 94516293, 102942344, 105022108, 107136648, 19018856, 48366685, 84030085, 109205128, 79836229, 111281245, 102924956, 113428104, 37893189, 109073052, 100807301, 115507868, 96613445, 113410716, 107119260, 117605020],
  #[16910931, 39977629, 77628764, 94377196, 77661020, 94380780, 119578923, 121816656, 39989893, 123749973, 94475308, 126009483, 94478892, 126009427, 121815123, 128106579, 21103275, 42074781, 86114973, 102892189, 86115421, 102892637, 130175059, 132302416, 42087045, 134398035, 102904453, 136495243, 102904901, 136495187, 132300883, 138592339],
  #[19020368, 52560541, 79837825, 96474348, 79837762, 96477932, 121787984, 140662352, 42087080, 134235733, 105001605, 142788232, 105002053, 142788176, 144855123, 146982480, 23212712, 54657693, 88224389, 113399432, 88224837, 113399376, 132273744, 149050960, 44184197, 151012949, 107098757, 153273992, 107099205, 153273936, 155340883, 157468240],
  #[25178796, 27275948, 81794732, 83891884, 81798764, 83895916, 123754068, 134239828, 27361964, 46150309, 83988652, 109064869, 83992684, 109065317, 134336596, 151017555, 27394731, 46154397, 84021419, 109068957, 84025451, 109069405, 134369363, 151017044, 46252677, 159397973, 109167237, 161646220, 109167685, 161646164, 151113812, 163743316],
  #[27395403, 48366699, 84037771, 100669100, 86122603, 102913616, 125980811, 142759560, 48378984, 109064876, 100765868, 165826699, 102912083, 167923795, 142758027, 170049675, 29492331, 50463837, 90309277, 115475101, 88219755, 113378397, 136466571, 153245320, 50476101, 161613453, 115487365, 172118155, 113390661, 174215251, 153243787, 176341131],
  #[29493843, 54657707, 88232075, 107107976, 88232019, 107107920, 128077907, 146953808, 54669992, 151013971, 107106443, 170021003, 107106387, 170020947, 146952275, 178409555, 31589035, 56754845, 92406429, 117572253, 92406877, 117572701, 138563667, 157439568, 56767109, 163710549, 117584517, 176312459, 117584965, 176312403, 157438035, 180506707],
  #[33559900, 37754204, 37782876, 58725605, 119543013, 121640165, 121668837, 140514533, 37864769, 100670115, 100698787, 165680805, 121750541, 182620323, 182616739, 184731265, 37893441, 100670108, 100698780, 165681309, 121779213, 182620316, 182616732, 184727681, 58835981, 165789837, 165790341, 186811036, 140624909, 184717468, 184713884, 188908188],
  #[35768912, 79697244, 94405980, 121640172, 94438243, 121643819, 190846181, 192943333, 42058576, 102877776, 125944453, 195152520, 104964204, 182558821, 197249546, 199411336, 42087752, 102906504, 104992939, 182587549, 125973573, 195181136, 197278225, 199407696, 60932741, 167886933, 142721669, 201508488, 142750789, 201504848, 203602000, 205699152],
  #[37894785, 96474460, 96503132, 140514540, 121780746, 192943340, 192972012, 207623397, 60962113, 142723720, 142723713, 209832577, 144847885, 211929680, 211929617, 214091393, 44184897, 107100808, 107100801, 184695425, 128070669, 199375440, 199375377, 216159873, 63058957, 170012813, 170013317, 218285697, 146945037, 220382856, 220382849, 222480001],
  #[46253377, 109169288, 109169281, 165680812, 130139149, 195156104, 195156097, 209836161, 50447681, 115442348, 115445932, 186745509, 132236301, 201447560, 201447553, 218224769, 50476353, 115475115, 115478699, 186778269, 132264973, 201479816, 201479809, 218257025, 65127437, 172081293, 172081797, 224512641, 149013517, 226670728, 226670721, 228767873]
]

private def extensions6Page1 : Array (Array ℕ) := #[
  #[48351824, 111248492, 102895787, 182587563, 102867052, 182558828, 197253186, 211933264, 54641488, 113345644, 136430213, 201443976, 107061356, 184655973, 203541002, 220321872, 54670664, 113377963, 107090091, 184684701, 136459333, 201472592, 203569681, 220354184, 67224197, 174178389, 153207429, 226638472, 153236549, 226609744, 230803978, 232962128],
  #[50477697, 113392264, 113392257, 184702593, 132266506, 199382664, 199382657, 214062721, 67253569, 153209480, 153209473, 218221185, 155333645, 220318288, 220318225, 235034241, 56767809, 117572267, 117575851, 188875421, 138556429, 205666896, 205666833, 222451329, 69350413, 176304269, 176304773, 228735617, 157430797, 232929872, 232929809, 237131393],
  #[58837514, 140626512, 140626449, 207623516, 140626442, 207627100, 207659356, 239080677, 63031818, 146917968, 146917905, 214026881, 146917898, 214026818, 214026762, 241289738, 63060490, 146946640, 146946577, 214055553, 146946570, 214055490, 214055434, 241318410, 71417941, 178372693, 178373141, 234998401, 178373645, 234998338, 234998282, 243447818],
  #[65128970, 149015120, 149015057, 216124033, 149015050, 216123970, 216123914, 241293322, 69323274, 157403728, 157403665, 222415489, 157403658, 222415426, 222415370, 243386890, 69351946, 157432400, 157432337, 222444161, 157432330, 222444098, 222444042, 243415562, 73515093, 180469845, 180470293, 237095553, 180470797, 237095490, 237095434, 245484042],
  #[81794396, 85988700, 123737324, 125834476, 86053212, 130032427, 125898988, 195040485, 123745388, 125842540, 247469285, 249566437, 125907052, 195048549, 249630949, 251839002, 86118746, 130040491, 125964522, 195041493, 130105899, 253764381, 195107013, 256018060, 125972586, 195049557, 249696469, 251830812, 195115077, 256017052, 251822748, 258114204],
  #[84029770, 102765916, 134353130, 142611692, 102830428, 195040492, 142676204, 209720549, 125972810, 197275733, 249595564, 260052197, 197276741, 262296090, 260116709, 264422922, 88224074, 132253353, 136450282, 201461973, 132261417, 255985293, 201462981, 266491402, 128069738, 199372885, 251801685, 268588225, 199373893, 270684698, 268617226, 272811530],
  #[90309459, 136446803, 136450394, 203555485, 136454979, 251810330, 203563549, 264394250, 136458570, 203567189, 251809875, 264393795, 203564557, 264393242, 264392787, 274878547, 92406611, 138543787, 138547434, 205652637, 138551851, 258081437, 205660701, 272782858, 138555498, 205664341, 258085077, 272782403, 205661709, 272781850, 272781395, 276975699],
  #[98571612, 104863068, 104892762, 144708844, 104927587, 197137644, 144773419, 211817701, 104964932, 197247082, 197239340, 262149349, 144810540, 262251045, 211919397, 279101523, 104989523, 144835243, 197264043, 211944093, 197212201, 262275741, 262213917, 279098436, 144818282, 211927125, 262258773, 279093795, 211892237, 279089434, 279085724, 281182876],
  #[100668764, 106960220, 142611804, 146805996, 182522204, 199234796, 211817708, 213914853, 142751048, 203441833, 260082332, 264246501, 211956840, 278926565, 283120869, 285218021, 107099464, 155321003, 203555499, 220332701, 199373928, 270664349, 279065669, 287463048, 146945128, 220219021, 264385605, 289571484, 214053957, 287330972, 285357125, 291668636],
  #[109167944, 151093932, 167777964, 169875116, 195144008, 251663596, 262149356, 264246508, 113362248, 153191084, 201425580, 218202789, 199338312, 268534437, 279028268, 289505957, 113390920, 153223851, 201458347, 218235549, 199370568, 268567197, 279061035, 289538717, 149013608, 226506893, 266454085, 293718664, 216122437, 295712909, 287425605, 297973896],
  #[115475283, 153224019, 201462099, 220332715, 201467720, 268454483, 279072851, 285218028, 153236808, 230830165, 268580161, 289505964, 220345448, 289420396, 285319724, 300044371, 117572435, 157418155, 205652651, 222429853, 205665384, 272761501, 281150109, 291635869, 157430888, 232927317, 272774213, 297941640, 222442565, 297929299, 291648581, 302141523],
  #[159393388, 161490540, 253764332, 255861484, 161547884, 171976300, 255918828, 266347244, 161580140, 171979884, 255951532, 266351276, 172044396, 224405093, 266416684, 293611109, 161612907, 171983979, 255984299, 266355371, 172048491, 224405597, 266420779, 293611613, 172081258, 224409685, 266453546, 293615701, 224475205, 304097037, 293681221, 306349260],
  #[161613131, 174195819, 255986315, 270664363, 174202987, 226624619, 270672427, 287318764, 174207082, 226625130, 270676522, 287322796, 226633320, 293611116, 287388204, 308433035, 163710059, 176292971, 258081451, 272761515, 176300139, 228721757, 272769579, 297927773, 176304234, 228722261, 272773674, 297928277, 228730437, 306316493, 297936453, 310530187],
  #[165790026, 184554844, 209720668, 213914972, 184619356, 216015708, 213979484, 241177829, 169984330, 220215626, 264358410, 285218147, 220281160, 287318883, 285282659, 312480997, 170013002, 220219210, 264387082, 285218140, 220284744, 287318876, 285282652, 312481053, 178372714, 234995797, 274841685, 300007509, 234996805, 308396173, 300008517, 314750986],
  #[172081482, 226507082, 266455562, 287427208, 226572616, 295797868, 287427082, 312481004, 176275786, 232898666, 272747018, 291603116, 232899688, 297895020, 291611180, 314690058, 176304458, 232927338, 272775690, 291635883, 232928360, 297927787, 291643947, 314718730, 180469866, 237092949, 276938837, 302104661, 237093957, 310493325, 302105669, 316787210],
  #[186778451, 218235731, 218239315, 234887507, 218244929, 289538906, 289542490, 299898092, 218248513, 289538899, 289542483, 299898540, 234961217, 299970668, 299971116, 318772453, 188875603, 222430035, 222433619, 243401373, 222439233, 291636058, 291639642, 314704541, 222442817, 291636051, 291639635, 314704597, 243410445, 314713613, 314713669, 321015891]
]

private def extensions6Page2 : Array (Array ℕ) := #[
  #[224475457, 293681480, 293681473, 308286700, 228669761, 297875784, 297875777, 314639084, 228698433, 297904456, 297904449, 314671788, 237058369, 302067820, 302068268, 320942181, 228730689, 297936712, 297936705, 314704555, 237061953, 302071915, 302072363, 320946269, 237094209, 302104682, 302105130, 320979029, 245446669, 316749837, 316749893, 323041601],
  #[304092396, 306189548, 306218220, 310383852, 306250476, 310387436, 310419692, 316675308, 306283180, 310391468, 310423724, 316675756, 310456428, 316679788, 316712492, 322966757, 306315947, 310395563, 310427819, 316676267, 310460523, 316680299, 316713003, 322966813, 310493290, 316684394, 316717098, 322967317, 316749865, 322971405, 323004165, 325063909]
]

private def extensions6 : Array (Array (Array ℕ)) := #[extensions6Page0, extensions6Page1, extensions6Page2]

private def mask6 (i : Fin 156) : ℕ := arrayAt masks6 i.val
private def value6 (i : Fin 156) : ℤ := arrayAt values6 i.val
private def extensionCode6 (i : Fin 34) (s : Fin 32) : ℕ :=
  arrayAtLarge extensions6 (i.val * 32 + s.val)
private def extensionTarget6 (i : Fin 34) (s : Fin 32) : Fin 156 :=
  certificateIndex 156 (extensionCode6 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension6 (i : Fin 34) : ∀ s : Fin 32,
    ExtensionCheck 5 (mask5 i) s.val (mask6 (extensionTarget6 i s))
      (extensionCode6 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover6 (G : SimpleGraph (Fin 6)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 6 (mask6 i))) :=
  cover_next mask5 mask6 cover5
    (fun i s => ⟨extensionTarget6 i s, extension_of_certificate (checkedExtension6 i s)⟩) G

private def rows6 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,10025,5348⟩, ⟨0,1,2,1,9997,5348⟩, ⟨0,1,12,1,5349,5348⟩, ⟨0,1,13,2,165649,140809⟩, ⟨0,1,14,3,166041,143442⟩, ⟨0,1,15,4,165089,131739⟩, ⟨0,1,7,2,21729,5348⟩, ⟨0,1,13,2,5349,5348⟩, ⟨0,1,17,6,165537,5348⟩, ⟨0,1,23,6,165537,5348⟩, ⟨0,1,20,8,165089,144000⟩, ⟨0,1,26,8,165089,144000⟩, ⟨0,1,13,9,17613,12964⟩, ⟨0,1,22,9,21708,12964⟩, ⟨0,1,24,10,165516,132187⟩, ⟨0,1,27,11,165068,131739⟩, ⟨0,1,22,2,5349,5348⟩, ⟨0,1,40,6,8940,5348⟩, ⟨0,1,52,6,5349,5348⟩, ⟨0,1,59,7,21148,131739⟩, ⟨0,1,64,8,21148,144000⟩, ⟨0,1,72,8,22681,144000⟩, ⟨0,1,76,9,6301,12964⟩, ⟨0,1,52,10,17613,132187⟩, ⟨0,1,77,10,164564,132187⟩, ⟨0,1,64,8,151705,131739⟩, ⟨0,1,72,11,21148,131739⟩, ⟨0,1,78,11,164508,131739⟩, ⟨0,1,79,12,151761,5348⟩, ⟨0,1,80,13,151705,115328⟩, ⟨0,1,81,14,180433,144393⟩, ⟨0,1,82,15,151761,115721⟩],
  #[⟨0,1,83,16,151705,115328⟩, ⟨0,1,84,17,180433,144393⟩, ⟨0,1,85,18,151705,114770⟩, ⟨0,1,86,19,151705,114770⟩, ⟨0,1,37,7,10473,5348⟩, ⟨0,1,38,8,17613,5348⟩, ⟨0,1,53,8,5349,5348⟩, ⟨0,1,40,10,18061,5796⟩, ⟨0,1,52,10,22681,5796⟩, ⟨0,1,49,16,169632,135323⟩, ⟨0,1,54,16,166041,135323⟩, ⟨0,1,55,15,166041,98980⟩, ⟨0,1,56,17,166041,131739⟩, ⟨0,1,49,8,22737,5348⟩, ⟨0,1,54,8,5349,5348⟩, ⟨0,1,48,10,22681,5796⟩, ⟨0,1,55,10,5797,5796⟩, ⟨0,1,65,16,21148,135323⟩, ⟨0,1,68,16,22681,135323⟩, ⟨0,1,73,16,22681,135323⟩, ⟨0,1,77,10,6301,12964⟩, ⟨0,1,54,16,17613,131739⟩, ⟨0,1,83,16,164508,131739⟩, ⟨0,1,82,15,21148,98980⟩, ⟨0,1,84,17,164508,131739⟩, ⟨0,1,58,14,42792,5348⟩, ⟨0,1,87,14,8933,5348⟩, ⟨0,1,60,21,18061,5348⟩, ⟨0,1,93,21,19097,5348⟩, ⟨0,1,95,24,180377,5348⟩, ⟨0,1,93,25,133841,115776⟩, ⟨0,1,96,25,166097,115776⟩],
  #[⟨0,1,68,25,18061,98980⟩, ⟨0,1,96,25,180377,98980⟩, ⟨0,1,98,26,180377,131739⟩, ⟨0,1,88,14,8933,5348⟩, ⟨0,1,96,21,19097,5348⟩, ⟨0,1,101,24,151705,5348⟩, ⟨0,1,105,24,22737,5348⟩, ⟨0,1,108,25,19153,115776⟩, ⟨0,1,73,25,18061,98980⟩, ⟨0,1,108,25,133785,98980⟩, ⟨0,1,105,26,151705,131739⟩, ⟨0,1,111,26,180377,131739⟩, ⟨0,1,77,27,14477,9828⟩, ⟨0,1,82,27,22156,9828⟩, ⟨0,1,84,28,165516,132187⟩, ⟨0,1,89,15,5797,5796⟩, ⟨0,1,96,25,22667,5796⟩, ⟨0,1,104,25,22667,5796⟩, ⟨0,1,107,27,19083,9828⟩, ⟨0,1,108,28,166027,132187⟩, ⟨0,1,109,28,166027,132187⟩, ⟨0,1,112,29,151691,114770⟩, ⟨0,1,113,30,151691,114770⟩, ⟨0,1,96,16,21155,135323⟩, ⟨0,1,108,16,164515,135323⟩, ⟨0,1,107,15,6812,98980⟩, ⟨0,1,109,17,164508,131739⟩, ⟨0,1,94,14,8989,5348⟩, ⟨0,1,95,14,8989,5348⟩, ⟨0,1,122,21,5349,5348⟩, ⟨0,1,125,24,164963,5348⟩, ⟨0,1,129,24,164963,5348⟩],
  #[⟨0,1,127,25,21603,98980⟩, ⟨0,1,126,26,164963,131739⟩, ⟨0,1,130,26,164963,131739⟩, ⟨0,1,103,14,5349,5348⟩, ⟨0,1,127,21,5349,5348⟩, ⟨0,1,133,24,9059,5348⟩, ⟨0,1,137,24,5349,5348⟩, ⟨0,1,141,25,131741,115776⟩, ⟨0,1,140,25,6812,98980⟩, ⟨0,1,138,26,18061,131739⟩, ⟨0,1,142,26,164508,131739⟩, ⟨0,1,145,27,5909,9828⟩, ⟨0,1,140,28,14477,132187⟩, ⟨0,1,146,28,164564,132187⟩, ⟨0,1,138,30,115333,114770⟩, ⟨0,1,142,30,165516,114770⟩, ⟨0,1,147,29,151635,114770⟩, ⟨0,1,148,30,151635,114770⟩, ⟨0,1,115,18,8933,5348⟩, ⟨0,1,149,29,8933,5348⟩, ⟨0,1,150,31,178193,131739⟩, ⟨0,1,151,32,117265,79881⟩, ⟨0,1,119,22,13665,5348⟩, ⟨0,1,120,22,13413,5348⟩, ⟨0,1,128,26,165642,5348⟩, ⟨0,1,122,28,9997,8932⟩, ⟨0,1,127,28,22156,8932⟩, ⟨0,1,130,30,165516,98980⟩, ⟨0,1,128,22,5349,5348⟩, ⟨0,1,133,26,13420,5348⟩, ⟨0,1,138,26,5349,5348⟩, ⟨0,1,140,28,19153,8932⟩],
  #[⟨0,1,141,26,35029,13412⟩, ⟨0,1,137,30,18061,98980⟩, ⟨0,1,142,30,166097,98980⟩, ⟨0,1,143,31,151761,5348⟩, ⟨0,1,144,32,151761,77924⟩, ⟨0,1,137,26,22737,5348⟩, ⟨0,1,139,30,166097,98980⟩, ⟨0,1,136,26,22737,5348⟩, ⟨0,1,139,26,5349,5348⟩, ⟨0,1,142,28,19153,8932⟩, ⟨0,1,142,26,6812,13412⟩, ⟨0,1,144,30,21148,98980⟩, ⟨0,1,146,28,5909,9828⟩, ⟨0,1,142,30,14477,99428⟩, ⟨0,1,148,30,21204,99428⟩, ⟨0,1,150,31,19027,5348⟩, ⟨0,1,151,32,19027,77924⟩, ⟨0,1,146,33,9997,5348⟩, ⟨0,1,148,33,21708,5348⟩, ⟨0,1,150,32,19083,5348⟩, ⟨0,1,151,33,19083,5348⟩, ⟨0,1,150,30,5349,5348⟩, ⟨0,1,153,32,21148,66276⟩, ⟨0,1,154,33,14666,5348⟩, ⟨0,1,153,31,5349,5348⟩, ⟨0,1,154,32,6483,77924⟩, ⟨0,1,155,33,5349,5348⟩, ⟨0,0,0,0,0,0⟩]
]

private def row6 (i : Fin 156) : CertificateRow := arrayAt rows6 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows6 (block : Fin 20) : ∀ j : Fin 8,
    let i := certificateIndex 156 (8 * block.val + j.val)
    certificateCheck (n := 5) mask5 mask6 value5 value6 (row6 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff6 (i : Fin 156) :
    (chromaticPolynomial (decodeEdges 6 (mask6 i))).coeff 1 = value6 i :=
  verify_checked_level mask5 mask6 value5 value6 row6 coeff5
    (check_chunked _ checkedRows6) i

set_option maxRecDepth 4096 in
private def masks7 : Array (Array ℕ) := #[
  #[0, 32768, 98304, 229376, 491520, 1015808, 2064384, 66560, 99328, 197632, 230400, 459776, 492544, 984064, 1016832, 1082368, 1147904, 1278976, 1541120, 2065408, 101376, 166912, 232448, 396288, 429056, 494592, 920576, 953344, 1018880, 1149952, 1215488, 1281024],
  #[1444864, 1477632, 1543168, 1969152, 2001920, 2067456, 236544, 367616, 498688, 826368, 891904, 1022976, 1285120, 1416192, 1547264, 1874944, 1940480, 2071552, 506880, 769024, 1031168, 1555456, 1817600, 2079744, 1047552, 2096128, 133184, 165952, 231488, 395328, 428096, 493632],
  #[559168, 624704, 690240, 755776, 952384, 1017920, 1673280, 1804352, 2066496, 199744, 232512, 396352, 429120, 461888, 494656, 592960, 625728, 691264, 724032, 756800, 953408, 986176, 1018944, 1150016, 1215552, 1281088, 1477696, 1543232, 1674304, 1805376, 2067520, 202816],
  #[235584, 333888, 366656, 464960, 497728, 563264, 628800, 759872, 825408, 890944, 1022016, 1251392, 1284160, 1382464, 1415232, 1513536, 1546304, 1611840, 1677376, 1808448, 1873984, 1939520, 2070592, 236608, 367680, 465984, 498752, 629824, 728128, 760896, 826432, 859200],
  #[891968, 990272, 1023040, 1285184, 1416256, 1514560, 1547328, 1612864, 1678400, 1776704, 1809472, 1875008, 1907776, 1940544, 2038848, 2071616, 473152, 505920, 571456, 636992, 768064, 1030208, 1521728, 1554496, 1620032, 1685568, 1816640, 2078784, 506944, 638016, 769088, 998464],
  #[1031232, 1555520, 1621056, 1686592, 1817664, 2047040, 2079808, 1623104, 1688640, 1819712, 2081856, 642112, 707648, 773184, 969792, 1035328, 1690688, 1756224, 1821760, 2018368, 2083904, 777280, 908352, 1039424, 1825856, 1956928, 2088000, 1047616, 2096192, 396480, 429248, 494784],
  #[691392, 756928, 953536, 1019072, 1674432, 1805504, 2067648, 201920, 234688, 300224, 332992, 365760, 464064, 496832, 627904, 726208, 758976, 824512, 857280, 890048, 922816, 955584, 988352, 1021120, 1676480, 1774784, 1807552, 1873088, 1905856, 1938624, 2036928, 2069696],
  #[236736, 367808, 400576, 433344, 498880, 629952, 695488, 761024, 826560, 892096, 924864, 957632, 1023168, 1285312, 1416384, 1449152, 1481920, 1547456, 1678528, 1744064, 1809600, 1875136, 1940672, 1973440, 2006208, 2071744, 504000, 635072, 766144, 1028288, 1683648, 1749184],
  #[1814720, 2076864, 439488, 472256, 505024, 636096, 734400, 767168, 963776, 996544, 1029312, 1488064, 1520832, 1553600, 1684672, 1750208, 1782976, 1815744, 1979584, 2012352, 2045120, 2077888, 507072, 638144, 703680, 769216, 933056, 965824, 1031360, 1555648, 1686720, 1752256],
  #[1817792, 1981632, 2014400, 2079936, 1690816, 1756352, 1821888, 1985728, 2018496, 2084032, 1791168, 1823936, 1889472, 1922240, 1955008, 2053312, 2086080, 777408, 908480, 974016, 1039552, 1825984, 1957056, 1989824, 2022592, 2088128, 2093248, 980160, 1012928, 1045696, 2028736, 2061504],
  #[2094272, 1047744, 2096320, 236992, 368064, 499136, 761280, 892352, 1023424, 1809856, 1940928, 2072000, 437696, 503232, 765376, 961984, 1027520, 1813952, 2010560, 2076096, 507328, 769472, 900544, 1031616, 1555904, 1818048, 1949120, 2080192, 1826240, 1957312, 2088384, 2026944],
  #[2092480, 1048000, 2096576, 507840, 1032128, 2080704, 2097088, 299144, 364680, 495752, 888968, 1020040, 2068616, 365704, 398472, 431240, 464008, 496776, 595080, 627848, 726152, 758920, 889992, 988296, 1021064, 1217672, 1283208, 1479816, 1545352, 1676424, 1807496, 2069640],
  #[367752, 433288, 466056, 498824, 826504, 892040, 924808, 957576, 1023112, 1285256, 1350792, 1416328, 1481864, 1514632, 1547400, 1875080, 1940616, 1973384, 2006152, 2071688, 599176, 631944, 730248, 763016, 894088, 1025160, 1352840, 1418376, 1483912, 1549448, 1942664, 2073736],
  #[437384, 502920, 633992, 732296, 765064, 830600, 896136, 961672, 1027208, 1420424, 1485960, 1551496, 1682568, 1780872, 1813640, 1879176, 1944712, 2010248, 2075784, 439432, 504968, 734344, 767112, 898184, 1029256, 1488008, 1553544, 1782920, 1815688, 1946760, 2077832, 507016],
  #[769160, 900232, 965768, 1031304, 1555592, 1817736, 1948808, 2014344, 2079880, 912520, 1043592, 1961096, 2092168, 1047688, 2096264, 399560, 432328, 465096, 497864, 694472, 727240, 760008, 825544, 891080, 956616, 989384, 1022152, 1284296, 1415368, 1480904, 1546440, 1677512],
  #[1808584, 2070728, 466120, 498888, 695496, 728264, 761032, 892104, 957640, 990408, 1023176, 1285320, 1416392, 1481928, 1547464, 1678536, 1809608, 2071752, 764104, 895176, 1026248, 1943752, 2074824, 732360, 765128, 863432, 896200, 961736, 994504, 1027272, 1420488, 1486024],
  #[1551560, 1682632, 1813704, 1944776, 2075848, 439496, 472264, 505032, 636104, 734408, 767176, 898248, 963784, 996552, 1029320, 1488072, 1520840, 1553608, 1684680, 1750216, 1782984, 1815752, 1881288, 1946824, 2012360, 2045128, 2077896, 473288, 506056, 637128, 702664, 768200],
  #[899272, 1030344, 1521864, 1554632, 1685704, 1751240, 1816776, 1947848, 2078920, 507080, 638152, 769224, 900296, 965832, 998600, 1031368, 1555656, 1686728, 1752264, 1817800, 1883336, 1948872, 2014408, 2047176, 2079944, 1690824, 1756360, 1821896, 1887432, 1952968, 2018504, 2084040],
  #[1823944, 2086088, 777416, 908488, 974024, 1039560, 1825992, 1957064, 2022600, 2088136, 912584, 1043656, 1961160, 2092232, 1047752, 2096328, 301448, 366984, 498056, 891272, 1022344, 1776008, 1808776, 2070920, 368008, 499080, 728456, 761224, 826760, 892296, 990600, 1023368],
  #[1285512, 1351048, 1416584, 1514888, 1547656, 1777032, 1809800, 1875336, 1940872, 2039176, 2071944, 730504, 763272, 1025416, 1353096, 1418632, 1549704, 1877384, 1942920, 2073992, 437640, 503176, 732552, 765320, 896392, 961928, 1027464, 1420680, 1486216, 1551752, 1781128, 1813896],
  #[1879432, 1944968, 2010504, 2076040, 507272, 736648, 769416, 834952, 900488, 1031560, 1555848, 1785224, 1817992, 1883528, 1949064, 2080136, 1792392, 1825160, 1890696, 1956232, 2087304, 777608, 843144, 908680, 1006984, 1039752, 1826184, 1891720, 1957256, 2055560, 2088328, 1041800],
  #[1893768, 1959304, 2090376, 912776, 978312, 1043848, 1961352, 2026888, 2092424, 1047944, 2096520, 466376, 499144, 761288, 892360, 990664, 1023432, 1809864, 1875400, 1940936, 2039240, 2072008, 437704, 470472, 503240, 765384, 896456, 961992, 994760, 1027528, 1420744, 1486280],
  #[1519048, 1551816, 1813960, 1879496, 1945032, 2010568, 2043336, 2076104, 506312, 768456, 1030600, 1817032, 1882568, 1948104, 2079176, 507336, 769480, 900552, 998856, 1031624, 1555912, 1818056, 1883592, 1949128, 2047432, 2080200, 1826248, 1891784, 1957320, 2055624, 2088392, 1041864],
  #[1893832, 1959368, 2090440, 912840, 978376, 1043912, 1961416, 2026952, 2059720, 2092488, 2095560, 1048008, 2096584, 1893960, 1959496, 2090568, 912968, 978504, 1044040, 1961544, 2027080, 2092616, 1048136, 2096712, 896712, 962248, 1027784, 1945288, 2010824, 2076360, 505544, 898760],
  #[1029832, 1947336, 2078408, 507592, 900808, 966344, 1031880, 1556168, 1949384, 2014920, 2080456, 1961672, 2027208, 2092744, 2094792, 1048264, 2096840, 507848, 1032136, 2080712, 2097096, 472280, 505048, 734424, 767192, 898264, 1029336, 1488088, 1520856, 1553624, 1783000, 1815768],
  #[1946840, 2077912, 507096, 769240, 900312, 965848, 1031384, 1555672, 1817816, 1948888, 2014424, 2079960, 912600, 1043672, 1961176, 2092248, 1047768, 2096344, 891224, 1022296, 2070872, 892248, 990552, 1023320, 1416536, 1547608, 2071896, 699736, 732504, 765272, 961880, 994648],
  #[1027416, 1420632, 1518936, 1551704, 1944920, 2010456, 2043224, 2075992, 768344, 899416, 1030488, 1554776, 1947992, 2013528, 2079064, 507224, 769368, 900440, 965976, 998744, 1031512, 1555800, 1817944, 1949016, 2014552, 2047320, 2080088, 978264, 1011032, 1043800, 1961304, 2026840],
  #[2059608, 2092376, 1046872, 2062680, 2095448, 1047896, 2096472, 957912, 1023448, 1809880, 2072024, 765400, 1027544, 1420760, 1486296, 1551832, 1945048, 2010584, 2076120, 767448, 1029592, 1521112, 1553880, 1947096, 2045400, 2078168, 507352, 769496, 900568, 966104, 1031640, 1555928],
  #[1818072, 1949144, 2014680, 2080216, 1826264, 1957336, 2022872, 2088408, 1043928, 1961432, 2026968, 2092504, 1045976, 2029016, 2061784, 2094552, 1048024, 2096600, 1961688, 2027224, 2092760, 2029272, 2062040, 2094808, 1048280, 2096856, 2095960, 1048408, 2096984, 507864, 1032152, 2080728],
  #[2097112, 2072056, 769528, 1031672, 1555960, 2080248, 1048056, 2096632, 2097144, 698706, 764242, 1026386, 2074962, 765266, 994642, 1027410, 1420626, 1551698, 2075986, 769362, 900434, 1031506, 1555794, 1752402, 1817938, 1949010, 2080082, 1758546, 1824082, 2086226, 974162, 1039698],
  #[1826130, 2022738, 2088274, 1047890, 2096466, 962002, 994770, 1027538, 1813970, 2076114, 767442, 1029586, 1816018, 1947090, 2078162, 769490, 900562, 966098, 1031634, 1555922, 1818066, 1949138, 2014674, 2080210, 1826258, 1957330, 2022866, 2088402, 2026962, 2092498, 2094546, 1048018],
  #[2096594, 1032146, 2080722, 2097106, 900506, 1031578, 1555866, 1818010, 1949082, 2080154, 1047962, 2096538, 1030618, 2079194, 998874, 1031642, 1555930, 1818074, 2080218, 1826266, 1957338, 2022874, 2088410, 1043930, 1961434, 2092506, 1048026, 2096602, 1961690, 2027226, 2092762, 2094810],
  #[1048282, 2096858, 1032154, 2080730, 2097114, 2029418, 2094954, 1048426, 2097002, 1032170, 2080746, 2097130, 2080250, 1048058, 2096634, 2097146, 2080734, 2097118, 2097150, 2097151]
]

set_option maxRecDepth 4096 in
private def values7 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0],
  #[0, 0, 0, 1, 2, 4, 0, 0, 0, 1, 3, 7, 0, 0, 0, 2, 4, 8, 0, 7, 15, 0, 8, 16, 31, 32, 0, 0, 0, 0, 0, 1],
  #[0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 0, 2, 4, 6, 0, 0, 0, 2, 4, 0, 0, 8, 0],
  #[0, 0, 1, 0, 3, 0, 0, 0, 0, 2, 6, 0, 0, 0, 2, 0, 4, 0, 0, 0, 2, 4, 8, 0, 3, 3, 7, 0, 0, 0, 2, 4],
  #[6, 10, 14, 0, 4, 4, 8, 0, 0, 0, 0, 4, 6, 8, 12, 16, 0, 7, 0, 2, 6, 14, 0, 8, 2, 4, 8, 16, 15, 6, 14, 22],
  #[30, 16, 4, 8, 16, 24, 32, 0, 0, 0, 6, 0, 0, 0, 4, 10, 0, 0, 0, 6, 12, 0, 10, 22, 0, 12, 24, 46, 48, 0, 3, 7],
  #[0, 0, 6, 10, 0, 0, 14, 0, 0, 1, 1, 3, 5, 9, 0, 0, 0, 2, 2, 4, 4, 6, 8, 12, 0, 0, 0, 4, 6, 8, 12, 16],
  #[0, 7, 3, 9, 17, 0, 0, 0, 6, 10, 10, 16, 24, 0, 10, 6, 12, 20, 0, 0, 0, 10, 14, 14, 20, 28, 9, 0, 4, 12, 4, 4],
  #[8, 16, 7, 13, 21, 4, 8, 12, 14, 20, 28, 8, 16, 24, 8, 8, 12, 16, 12, 16, 24, 32, 37, 10, 16, 24, 24, 36, 52, 40, 14, 20],
  #[28, 28, 40, 56, 0, 0, 0, 8, 12, 18, 0, 0, 6, 8, 12, 16, 24, 0, 14, 20, 32, 0, 18, 16, 24, 36, 32, 22, 28, 44, 24, 32],
  #[48, 68, 72, 0, 17, 31, 0, 24, 38, 0, 32, 46, 25, 41, 20, 32, 48, 28, 40, 56, 69, 38, 56, 84, 76, 46, 64, 92, 0, 36, 54, 48],
  #[72, 100, 108, 115, 130, 146, 162, 0, 0, 2, 0, 4, 8, 2, 0, 0, 4, 6, 0, 2, 2, 6, 4, 8, 12, 0, 4, 0, 8, 4, 8, 16],
  #[6, 6, 10, 14, 8, 12, 14, 20, 28, 8, 4, 8, 8, 12, 16, 12, 16, 18, 24, 32, 0, 0, 0, 4, 0, 8, 0, 0, 0, 6, 0, 12],
  #[4, 10, 0, 4, 12, 0, 0, 14, 20, 0, 6, 12, 0, 8, 16, 0, 0, 18, 24, 0, 10, 4, 12, 8, 20, 0, 12, 8, 16, 12, 24, 22],
  #[28, 20, 32, 44, 24, 32, 24, 36, 48, 0, 32, 0, 36, 68, 72, 6, 10, 12, 18, 8, 6, 12, 4, 8, 16, 18, 24, 12, 12, 16, 24, 8],
  #[16, 32, 26, 34, 16, 16, 24, 20, 32, 40, 48, 20, 20, 24, 40, 14, 28, 56, 14, 0, 22, 0, 30, 12, 20, 0, 0, 22, 26, 34, 0, 18],
  #[30, 0, 28, 0, 42, 10, 22, 30, 8, 16, 24, 16, 20, 32, 40, 12, 28, 36, 16, 16, 24, 32, 12, 24, 24, 40, 48, 24, 38, 14, 24, 36],
  #[22, 52, 28, 44, 22, 32, 44, 30, 60, 54, 20, 48, 34, 52, 60, 76, 60, 28, 40, 56, 30, 42, 60, 68, 84, 0, 12, 18, 0, 0, 24, 36],
  #[24, 48, 32, 28, 40, 64, 36, 36, 48, 72, 0, 46, 0, 54, 100, 108, 0, 6, 14, 12, 20, 0, 14, 28, 18, 34, 10, 24, 20, 32, 34, 48],
  #[20, 12, 24, 30, 40, 14, 28, 28, 40, 42, 56, 0, 8, 16, 0, 6, 18, 6, 12, 24, 18, 30, 8, 24, 20, 28, 40, 12, 24, 36, 16, 32],
  #[18, 24, 36, 48, 54, 20, 48, 34, 52, 76, 60, 28, 56, 42, 60, 84, 0, 18, 16, 24, 36, 32, 24, 40, 46, 64, 36, 32, 48, 54, 72, 40],
  #[12, 24, 48, 32, 40, 64, 36, 48, 72, 100, 108, 48, 62, 38, 48, 62, 76, 46, 44, 64, 78, 92, 34, 42, 58, 40, 34, 44, 52, 68, 30, 48],
  #[56, 72, 56, 30, 42, 60, 68, 84, 72, 58, 86, 74, 50, 72, 102, 100, 76, 80, 94, 122, 114, 92, 66, 96, 110, 138, 54, 48, 72, 90, 108, 56],
  #[18, 36, 72, 46, 56, 92, 54, 72, 84, 108, 126, 146, 162, 0, 0, 24, 0, 18, 42, 0, 24, 48, 90, 96, 0, 30, 48, 0, 42, 60, 50, 24],
  #[60, 36, 72, 86, 48, 72, 108, 96, 60, 84, 120, 0, 48, 72, 96, 132, 144, 146, 168, 192, 216, 34, 50, 38, 54, 28, 70, 36, 44, 60, 52, 68],
  #[42, 84, 74, 78, 46, 82, 106, 84, 92, 60, 96, 120, 0, 64, 0, 78, 142, 156, 30, 46, 62, 54, 66, 82, 42, 70, 98, 16, 28, 40, 32, 44],
  #[56, 18, 42, 54, 36, 48, 60, 72, 58, 50, 74, 66, 66, 60, 90, 78, 82, 74, 68, 86, 110, 90, 98, 90, 84, 102, 126, 56, 68, 92, 54, 72],
  #[84, 108, 110, 90, 126, 146, 162, 96, 124, 106, 152, 64, 92, 42, 78, 102, 60, 96, 120, 88, 116, 90, 120, 102, 114, 144, 138, 124, 110, 128, 170, 162],
  #[152, 138, 156, 198, 126, 120, 144, 180, 128, 78, 120, 156, 152, 126, 138, 180, 206, 234, 0, 72, 96, 96, 108, 144, 174, 192, 162, 192, 216, 184, 216, 252],
  #[288, 230, 184, 230, 222, 276, 284, 330, 384, 0, 12, 24, 36, 36, 48, 60, 24, 48, 72, 60, 72, 96, 72, 36, 72, 84, 108, 0, 24, 48, 60, 84],
  #[48, 72, 96, 132, 144, 78, 78, 102, 84, 126, 72, 108, 96, 102, 132, 96, 114, 120, 156, 144, 120, 138, 144, 180, 72, 108, 120, 144, 126, 162, 168, 192],
  #[216, 216, 252, 288, 120, 156, 132, 144, 150, 186, 210, 240, 162, 204, 174, 216, 204, 198, 258, 168, 180, 192, 240, 192, 156, 234, 270, 312, 96, 144, 192, 216],
  #[252, 288, 276, 330, 384, 0, 120, 216, 240, 264, 312, 360, 336, 348, 408, 480, 426, 504, 600, 720]
]

private def extensions7Page0 : Array (Array ℕ) := #[
  #[42798, 2139950, 2369326, 5847361, 2627374, 5814594, 5781834, 7981578, 2889006, 5810499, 5777739, 7948811, 5773651, 7916051, 7883347, 10113107, 3151086, 5809988, 5777228, 7944716, 5773140, 7911956, 7879252, 10080340, 5772636, 7907868, 7875164, 10047580, 7871132, 10014876, 9982620, 12223132],
  #[3413222, 5809925, 5777165, 7944205, 5773077, 7911445, 7878741, 10076245, 5772573, 7907357, 7874653, 10043485, 7870621, 10010781, 9978525, 12190365, 5772517, 7906853, 7874149, 10039397, 7870117, 10006693, 9974437, 12157605, 7869669, 10002661, 9970405, 12124901, 9966821, 12092645, 12063973, 14161125],
  #[2139957, 4237102, 14722862, 16820014, 14751534, 16848686, 20461653, 22722640, 14783790, 16880942, 20457565, 22718552, 20453533, 22714520, 24658589, 26919576, 14816494, 16913646, 20457061, 22718048, 20453029, 22714016, 24654501, 26915488, 20452581, 22713568, 24650469, 26911456, 24646885, 26907872, 28841189, 31102176],
  #[5547782, 31626470, 18130694, 35137293, 18159366, 35133205, 22558805, 37238869, 18191622, 35132701, 22554717, 37234781, 22550685, 37230749, 26755741, 39338653, 18224326, 35132645, 22554213, 37234277, 22550181, 37230245, 26751653, 39334565, 22549733, 37229797, 26747621, 39330533, 26744037, 39326949, 30938341, 41424101],
  #[5585281, 16820021, 17049397, 41985838, 20264974, 45561936, 45561873, 47888513, 20293646, 45557848, 45557785, 47884481, 49758291, 52085960, 52085953, 54183105, 20325902, 45557344, 45557281, 47884033, 49754196, 52081928, 52081921, 54179073, 49750108, 52078344, 52078337, 54175489, 56272641, 58369800, 58369793, 60466945],
  #[7682062, 34875150, 34907910, 62334721, 22362126, 64436304, 64436241, 66762881, 22390798, 64432216, 64432153, 66758849, 68632659, 70960328, 70960321, 73057473, 22423054, 64431712, 64431649, 66758401, 68628564, 70956296, 70956289, 73053441, 68624476, 70952712, 70952705, 73049857, 75147009, 77244168, 77244161, 79341313],
  #[7719946, 22493264, 22493201, 47659137, 22493194, 47659074, 47659018, 81213450, 24494166, 51856024, 51855513, 83313857, 51855450, 83313346, 83312842, 85640714, 24522838, 51851936, 51851425, 83309825, 51851362, 83309314, 83308810, 85637130, 56033948, 87495904, 87491809, 89831553, 87491298, 89831490, 89831434, 91928586],
  #[9814102, 36976726, 37009430, 66533505, 37042190, 66533442, 66533386, 93796362, 26591318, 70730392, 70729881, 95896769, 70729818, 95896258, 95895754, 98223626, 26619990, 70726304, 70725793, 95892737, 70725730, 95892226, 95891722, 98220042, 74908316, 100078816, 100074721, 102414465, 100074210, 102414402, 102414346, 104511498],
  #[9855059, 26690200, 26689689, 53953729, 26689626, 53953218, 53952714, 85411338, 26689619, 53953155, 53952651, 85410827, 53952595, 85410323, 85409875, 106381395, 28705438, 58135776, 58131681, 89597697, 58131170, 89593602, 89589514, 108476426, 58131107, 89593091, 89589003, 108472331, 89588499, 108468243, 108464211, 110805075],
  #[11928222, 39076510, 39108766, 72828097, 39141470, 72827586, 72827082, 97994250, 39174230, 72827523, 72827019, 97993739, 72826963, 97993235, 97992787, 112672851, 30802590, 77010144, 77006049, 102180609, 77005538, 102176514, 102172426, 114767882, 77005475, 102176003, 102171915, 114763787, 102171411, 114759699, 114755667, 117096531],
  #[11993756, 30872800, 30868705, 60237569, 30868194, 60233474, 60229386, 91699210, 30868131, 60232963, 60228875, 91695115, 60228371, 91691027, 91686995, 110575699, 30868124, 60232900, 60228812, 91694604, 60228308, 91690516, 91686484, 110571604, 60228252, 91690012, 91685980, 110567516, 91685532, 110563484, 110559900, 118948508],
  #[13898982, 41161958, 41190630, 79111937, 41222886, 79107842, 79103754, 104282122, 41255590, 79107331, 79103243, 104278027, 79102739, 104273939, 104269907, 116867155, 41288350, 79107268, 79103180, 104277516, 79102676, 104273428, 104269396, 116863060, 79102620, 104272924, 104268892, 116858972, 104268444, 116854940, 116851356, 121045660],
  #[14722981, 18917173, 19146612, 44082990, 121677614, 123774766, 124004198, 127555201, 121681198, 123778350, 124007782, 127554753, 129504485, 131646696, 131618017, 133846209, 19965493, 134268142, 45131310, 138052812, 124823086, 140019372, 127567500, 142247564, 124826670, 140018924, 127567052, 142247116, 131630316, 144213228, 133858508, 146441420],
  #[20194932, 45360742, 134501606, 138024133, 125052518, 127538821, 139990693, 142218885, 125056102, 127538373, 139990245, 142218437, 131601637, 133829829, 144184549, 146412741, 45262350, 137921772, 137893093, 148378853, 127407781, 142116524, 142087845, 150476453, 127407333, 142116076, 142087397, 150476005, 133698789, 146310380, 146281701, 152573157],
  #[16820133, 21014325, 44082997, 46180142, 123803445, 125871918, 153134894, 155232046, 123835701, 125875502, 153138478, 155235630, 158864613, 161137864, 163235016, 165332168, 45491824, 136365294, 165725422, 167822574, 154543686, 171624072, 173545125, 175818376, 154547270, 171623624, 173544677, 175817928, 163058917, 177915080, 179836133, 182109384],
  #[22423152, 64235110, 137761990, 183977160, 127280710, 185869926, 171447973, 188401288, 127284294, 185873510, 171447525, 188400840, 160961765, 190321893, 177738981, 192595144, 47588934, 182654181, 169219270, 194516197, 156640838, 188225189, 175642277, 196613797, 156644422, 188224741, 175641829, 196613349, 165156069, 192419045, 181933285, 198710501]
]

private def extensions7Page1 : Array (Array ℕ) := #[
  #[20200532, 49558182, 124004261, 153134901, 124262309, 153163573, 199559028, 203081296, 129249958, 158610086, 204932300, 207275656, 204931796, 207275600, 209356372, 211469904, 49689222, 211994198, 154183221, 215647884, 154211893, 215647828, 203064916, 217744980, 158741126, 219842132, 207259276, 221939340, 207259220, 221939284, 211453524, 224036436],
  #[24392372, 51655334, 139728550, 171185830, 139732582, 171189862, 225904212, 228247120, 131347110, 160707238, 230098124, 232441480, 230097620, 232441424, 234522196, 236635728, 51786374, 238716500, 171316870, 240813708, 171320902, 240813652, 228230740, 242910804, 160838278, 245007956, 232425100, 247105164, 232425044, 247105108, 236619348, 249202260],
  #[22428752, 68432550, 127297153, 155232053, 127297090, 155260725, 202851920, 251086416, 131449520, 160907928, 207045832, 253183176, 207045328, 253182672, 255510096, 257607248, 51786416, 237160022, 173414022, 259704456, 173418054, 259704400, 261555796, 263898704, 162935430, 265995856, 267846860, 270190216, 267846356, 270190160, 272287312, 274384464],
  #[26620592, 70529702, 141956742, 188171912, 141960774, 188171856, 228017744, 276252240, 133575302, 190067366, 232211656, 278349000, 232211152, 278348496, 280675920, 282773072, 53883526, 283297366, 175511174, 286967432, 175515206, 286967376, 288818772, 291161680, 165032582, 293258832, 295109836, 297453192, 295109332, 297453136, 299550288, 301647440],
  #[24404636, 55842022, 131359969, 163005640, 131359458, 163005136, 209126996, 255280720, 131359395, 163005080, 209126492, 255280216, 209126044, 255279768, 303497884, 305840792, 55973062, 306365086, 162989260, 310019276, 162988756, 310018772, 255264340, 312116820, 162988700, 310018716, 255263836, 312116316, 255263388, 312115868, 305824412, 314213020],
  #[28579060, 57939174, 143922406, 177476838, 143925990, 177480422, 234292820, 280446544, 143930022, 177484454, 234292316, 280446040, 234291868, 280445592, 316080796, 318423704, 58070214, 320504476, 177607878, 322602188, 177611462, 322601684, 280430164, 324699732, 177615494, 322601628, 280429660, 324699228, 280429212, 324698780, 318407324, 326795932],
  #[26632856, 74716390, 133588161, 165102792, 133587650, 165102288, 211240528, 257377872, 133587587, 165102232, 211240024, 257377368, 211239576, 257376920, 305611416, 328680088, 58070256, 318947998, 179705030, 331007176, 179708614, 331006672, 272041556, 333104720, 179712646, 331006616, 272041052, 333104216, 272040604, 333103768, 334955164, 337298072],
  #[30807280, 76813542, 146150598, 192365768, 146154182, 192365264, 236406352, 282543696, 146158214, 192365208, 236405848, 282543192, 236405400, 282542744, 318194328, 339165848, 60167366, 339919518, 181802182, 343590088, 181805766, 343589584, 299304532, 345687632, 181809798, 343589528, 299304028, 345687128, 299303580, 345686680, 347538076, 349880984],
  #[31593717, 33690869, 134268149, 136365301, 134300405, 136397557, 212026965, 237192789, 134333109, 136430261, 212026461, 237192285, 212026013, 237191837, 306397853, 318980765, 34608373, 60953838, 137397493, 182588654, 137429749, 182592238, 238224981, 283334228, 137462453, 182596270, 238224477, 283333724, 238224029, 283333276, 320012957, 339956380],
  #[34870516, 60986598, 137659636, 182621414, 137691892, 182624998, 238487124, 283330133, 137724596, 182629030, 238486620, 283329629, 238486172, 283329181, 320275100, 339952285, 62035142, 350376606, 183669958, 353912013, 183673542, 353911509, 284362325, 356009557, 183677574, 353911453, 284361821, 356009053, 284361373, 356008605, 340984477, 358105757],
  #[34875276, 64235124, 137823436, 167822581, 139789940, 171394640, 215418508, 259475080, 139822196, 171394136, 215418060, 259474632, 219611804, 265765528, 309789900, 330777800, 64366192, 182588661, 168854773, 360121548, 171378260, 362219092, 259458700, 364545676, 171377756, 362218588, 259458252, 364545228, 265749148, 366642380, 330761420, 368739532],
  #[36972148, 66332262, 148116710, 194254054, 141887092, 187967078, 240584332, 286738056, 141919348, 187970662, 240583884, 286737608, 244777628, 293028504, 322372812, 343360712, 66463302, 353649870, 194385094, 370607308, 188098118, 372704852, 286721676, 375031436, 188101702, 372704348, 286721228, 375030988, 293012124, 377128140, 343344332, 379225292],
  #[36977748, 70529716, 142018188, 175589000, 142018132, 175588944, 217515604, 263669328, 144016052, 177685144, 221709516, 269960392, 221709012, 269959888, 311887444, 332875344, 70660784, 283305556, 175572620, 364316300, 175572564, 364316244, 263652948, 381093460, 177668764, 366412444, 269944012, 383190220, 269943508, 383189716, 332858964, 385517140],
  #[39072436, 72626854, 150214310, 196351654, 150218342, 196355686, 242681428, 290932304, 146113204, 192164518, 246875340, 297223368, 246874836, 297222864, 324470356, 345458256, 72757894, 355747414, 196482694, 374802060, 196486726, 374802004, 290915924, 387384916, 192295558, 376898204, 297206988, 389481676, 297206484, 389481172, 345441876, 391808596],
  #[39084700, 76813556, 146212044, 181880008, 146211540, 181879504, 223807060, 274155088, 146211484, 181879448, 223806556, 274154584, 223806108, 274154136, 313983644, 337068696, 76944624, 339927708, 181863628, 368510156, 181863124, 368509652, 274138708, 385287764, 181863068, 368509596, 274138204, 385287260, 274137756, 385286812, 337052316, 393675420],
  #[41161972, 78910694, 152311014, 198448358, 152314598, 198451942, 248972884, 301418064, 152318630, 198455974, 248972380, 301417560, 248971932, 301417112, 326566556, 349651608, 79041734, 357843614, 198579398, 378995916, 198582982, 378995412, 301401684, 391579220, 198587014, 378995356, 301401180, 391578716, 301400732, 391578268, 349635228, 395772572]
]

private def extensions7Page2 : Array (Array ℕ) := #[
  #[41985957, 46180261, 46409637, 79734574, 199272238, 201369390, 201598766, 249603886, 199275822, 201372974, 201602350, 249607470, 397939941, 400184520, 400184513, 402281665, 47359873, 167830764, 168060140, 358663406, 202548750, 404260524, 404231852, 406505089, 202552334, 404260076, 404231404, 406504641, 400037100, 408454380, 408425708, 410698945],
  #[47589249, 167830757, 168060133, 358667494, 202778126, 404260517, 404231845, 406476417, 202781710, 404260069, 404231397, 406475969, 400037093, 408454373, 408425701, 410670273, 80913934, 359826638, 359830726, 412620005, 250783246, 406357669, 406328997, 414717605, 250786830, 406357221, 406328549, 414717157, 402134245, 410551525, 410522853, 416814309],
  #[45268048, 125872037, 153364389, 201369397, 153622444, 201398132, 417376046, 419473198, 204649094, 422765208, 425149633, 427476616, 424891074, 427447888, 429545040, 431642192, 51557264, 171107920, 215127686, 433251976, 173082229, 403768942, 435349002, 437962376, 206746246, 439542424, 442156680, 444253832, 445833754, 448448136, 450545288, 452642440],
  #[51787144, 171337352, 173311668, 403998374, 215361094, 433481296, 435578385, 437933648, 206976070, 439772248, 446063641, 448419408, 442127952, 444225104, 450516560, 452613712, 83014278, 361924182, 259167878, 454739592, 259401286, 454710864, 456808016, 458905168, 252883590, 461002320, 463128200, 465225352, 463099472, 465196624, 467293776, 469390928],
  #[47594625, 155232165, 155461541, 249603893, 202794506, 419473205, 419702581, 469804846, 209073166, 427246792, 427246785, 473384129, 475711105, 477808264, 477808257, 479905409, 83244417, 259188360, 259188353, 481486465, 261498382, 483583568, 483583505, 486196865, 255210510, 488294024, 488294017, 490391169, 492488321, 494585480, 494585473, 496682625],
  #[53884289, 175531656, 175531649, 406218369, 217458190, 437675600, 437675537, 498550401, 211170318, 448160856, 448160793, 500647105, 502974081, 505071240, 505071233, 507168385, 85341198, 364250766, 364254854, 509265537, 263595534, 511362696, 511362689, 513459841, 257307662, 515557000, 515556993, 517654145, 519751297, 521848456, 521848449, 523945601],
  #[49471571, 158602484, 158631156, 397677798, 158412917, 424862402, 424861898, 475481729, 158441589, 424862339, 424861835, 475481281, 397488238, 475222547, 475222099, 526012499, 55739283, 219316894, 219320478, 527623361, 162607221, 441639618, 441639114, 530237057, 162635893, 441639555, 441639051, 530236609, 399585390, 502485523, 502485075, 532333761],
  #[55977857, 162796788, 162825460, 399774950, 219555342, 441869904, 441869841, 502744705, 219558926, 441869400, 441869337, 502744257, 527851603, 530207251, 530206803, 532303955, 87196318, 265454238, 265457822, 534430913, 265692686, 536498714, 536498266, 538625665, 265696270, 536498707, 536498259, 538625217, 534401107, 538595859, 538595411, 540692563],
  #[51799240, 160851144, 162948289, 399926472, 206988866, 427189840, 429286929, 477578888, 206988355, 427189336, 429286425, 477578440, 475193875, 542590152, 544687297, 547013832, 87434864, 265478808, 309499078, 548594888, 267789894, 487776976, 550692362, 553305736, 267793478, 487776920, 550691851, 553305288, 491971091, 555402440, 557499592, 559596744],
  #[58075016, 177628360, 179602676, 408192230, 221652550, 443967056, 450258449, 504841864, 221656134, 443966552, 450257945, 504841416, 529949203, 561464520, 563561665, 565888200, 89531974, 366347470, 330470598, 567985352, 269887046, 570082952, 572180104, 574277256, 269890630, 570082504, 572179656, 574276808, 576373960, 578471112, 580568264, 582665416],
  #[53896385, 165045448, 165045441, 402023617, 211183114, 431384144, 431384081, 479676033, 211182603, 431383640, 431383577, 479675585, 525754451, 546784456, 546784449, 584533185, 89532289, 330491080, 330491073, 586343617, 271984142, 588441168, 588441105, 591054465, 271987726, 588440664, 588440601, 591054017, 592633939, 595248328, 595248321, 597345473],
  #[60172161, 181822664, 181822657, 410412225, 223749646, 452355664, 452355601, 506939009, 223753230, 452355160, 452355097, 506938561, 532045907, 565658824, 565658817, 599213249, 91629070, 368444622, 368448710, 601539777, 274081294, 603637384, 603637377, 605734529, 274084878, 603636936, 603636929, 605734081, 607831233, 609928392, 609928385, 612025537],
  #[62039937, 183690440, 183690433, 358663413, 225617422, 433280648, 433280641, 481515137, 225621006, 433280200, 433280193, 481514689, 527652033, 548623560, 548623553, 586372289, 66234241, 193991925, 194020597, 412095726, 227714574, 454252168, 454252161, 508778113, 227718158, 454251720, 454251713, 508777665, 533943489, 567497928, 567497921, 601052353],
  #[66463617, 194254068, 194282740, 412357862, 227943950, 454510216, 454510209, 509036161, 227947534, 454509768, 454509761, 509035713, 534201537, 567755976, 567755969, 601310401, 93496846, 370312398, 370316486, 613606593, 275949070, 616191624, 616191617, 618288769, 275952654, 616191176, 616191169, 618288321, 620385473, 622482632, 622482625, 624579777],
  #[64142416, 185607797, 171214516, 403998388, 170985077, 403768949, 435377730, 483612240, 229814918, 439571152, 441926849, 488064200, 441668290, 487805648, 550721090, 588469840, 70431632, 187704949, 240293510, 454223496, 175179381, 405866094, 456320522, 510875216, 231912070, 460513944, 536011801, 569595472, 462639810, 515068624, 571692610, 603149904],
  #[70661512, 187963060, 175408820, 406095526, 240526918, 454452816, 456549905, 511133320, 232141894, 460743768, 462898369, 515327176, 536240666, 569853576, 571950721, 603408008, 95597190, 372409942, 286430854, 615933576, 286664262, 615704144, 626189834, 628774480, 278049414, 630383256, 632767681, 635094664, 632509122, 635065936, 637163088, 639260240]
]

private def extensions7Page3 : Array (Array ℕ) := #[
  #[66468993, 188114568, 188114561, 406275713, 227960330, 437733000, 437732993, 485967489, 234238990, 444024008, 444024001, 490161345, 530007681, 553076360, 553076353, 590825089, 95827329, 286451336, 286451329, 508749441, 288761358, 510846544, 510846481, 641156737, 280376334, 569566296, 569566233, 643253441, 575856730, 645580424, 645580417, 647677569],
  #[72758657, 196351668, 196380340, 414455462, 242624014, 458647120, 458647057, 513230465, 236336142, 464995528, 464995521, 517424321, 538396289, 574047880, 574047873, 605505153, 97924110, 374736526, 374740614, 618030721, 290858510, 628516432, 628516369, 649545345, 282473486, 634864840, 634864833, 651642049, 653969025, 656066184, 656066177, 658163329],
  #[68345939, 160699636, 160728308, 399774964, 160510069, 445862426, 445861978, 492258945, 160538741, 445862419, 445861971, 492258497, 399585397, 491999763, 491999315, 592662611, 74613651, 244482718, 244486302, 533914817, 164704373, 462611138, 462610634, 575885402, 164733045, 462611075, 462610571, 575885395, 401682542, 519262739, 519262291, 607342675],
  #[74852225, 164893940, 164922612, 401872102, 244721166, 462841424, 462841361, 519521921, 244724750, 462840920, 462840857, 519521473, 534143059, 576144584, 576144577, 607601857, 99779230, 292717214, 292720798, 620127425, 292955662, 632480450, 632479946, 653739649, 292959246, 632480387, 632479883, 653739201, 619896915, 653480467, 653480019, 660230227],
  #[70673608, 190059764, 177505524, 408192244, 232154690, 448218760, 450315905, 494356104, 232154179, 448218312, 450315457, 494355656, 502456851, 555173064, 557270209, 595018952, 100017776, 292741784, 322081990, 567469256, 295052870, 515039952, 571663882, 645351048, 295056454, 515039896, 571663371, 645350600, 519234067, 662127816, 664224961, 666551496],
  #[76949384, 192156916, 181699828, 410289382, 246818374, 464938576, 467035665, 521619080, 246821958, 464938072, 467035161, 521618632, 538337811, 578241736, 580338881, 609699016, 102114886, 376833230, 343053510, 622224584, 297150022, 634807888, 636904977, 655836808, 297153606, 634807384, 636904473, 655836360, 653451795, 668419272, 670516417, 672842952],
  #[72770753, 192308424, 192308417, 410469569, 236348938, 452413064, 452413057, 496453249, 236348427, 452412616, 452412609, 496452801, 532104385, 559367368, 559367361, 597116097, 102115201, 343073992, 343073985, 601023681, 299247118, 603121232, 603121169, 647448193, 299250702, 603120728, 603120665, 647447745, 607314003, 666322120, 666322113, 674710721],
  #[79046529, 198448372, 198477044, 416552166, 248915470, 469132880, 469132817, 523716225, 248919054, 469132376, 469132313, 523715777, 540434515, 582436040, 582436033, 611796161, 104211982, 378930382, 378934470, 624321729, 301344270, 639002192, 639002129, 657933953, 301347854, 639001688, 639001625, 657933505, 659972179, 672613576, 672613569, 676807873],
  #[80919562, 250799696, 250799633, 469804965, 250799626, 469833637, 470091685, 677422894, 303214678, 542302872, 542302361, 681203329, 542302298, 681203266, 681203210, 683300362, 85113866, 263382608, 263382545, 485680769, 263382538, 485680706, 485680650, 684910090, 305311830, 554885784, 554885273, 687523457, 554885210, 687523394, 687523338, 689620490],
  #[85343242, 263611984, 263611921, 485910145, 263611914, 485910082, 485910026, 685139466, 305541206, 555115160, 555114649, 687494785, 555114586, 687494722, 687494666, 689591818, 106082390, 380798550, 380802582, 640870017, 380806670, 640869954, 640869898, 691688970, 328380502, 661840536, 661840025, 693786241, 661839962, 693786178, 693786122, 695883274],
  #[83027137, 252896456, 252896449, 473097409, 255223306, 477521488, 477521425, 680945281, 254993419, 477291608, 477291545, 680715457, 544399443, 697492120, 697491609, 700077249, 89304257, 269673672, 269673665, 489874625, 311600654, 552789584, 552789521, 701687425, 271770635, 494068824, 494068761, 687006913, 556982355, 703783576, 703783065, 706397825],
  #[89537665, 269903496, 269903489, 490104449, 272000522, 494298704, 494298641, 687236737, 311833614, 553018456, 553018393, 701916353, 557211738, 704013008, 704012497, 706368705, 108176910, 382895310, 382899398, 642966721, 332572174, 645293648, 645293585, 708494977, 332805134, 645063768, 645063705, 708465857, 663937107, 710563016, 710563009, 712660161],
  #[85353994, 257320528, 257320465, 479618689, 257320458, 479618626, 479618570, 683042314, 305553491, 546726552, 546726041, 699819201, 546725978, 699818690, 699818186, 714556938, 108411914, 332588624, 332588561, 590538369, 332588554, 590538306, 590538250, 716367370, 334901334, 594731672, 594731161, 718464193, 594731098, 718463682, 718463178, 721077770],
  #[91634698, 274097744, 274097681, 496395905, 274097674, 496395842, 496395786, 689333770, 313929814, 559309464, 559308953, 706110657, 559308890, 706110146, 706109642, 722945546, 110506070, 385222230, 385226262, 647390849, 385230350, 647390786, 647390730, 725272074, 336998486, 666264216, 666263705, 727369345, 666263642, 727369282, 727369226, 729466378],
  #[93502474, 275965520, 275965457, 498263681, 275965450, 498263618, 498263562, 684938762, 315797590, 561177240, 561176729, 701716097, 561176666, 701716034, 701715978, 716396042, 97696778, 290645584, 290645521, 512943745, 290645514, 512943682, 512943626, 691201546, 317894742, 577954456, 577953945, 708007553, 577953882, 708007490, 708007434, 724784650],
  #[97926154, 290874960, 290874897, 513173121, 290874890, 513173058, 513173002, 691430922, 318124118, 578183832, 578183321, 708265601, 578183258, 708265538, 708265482, 725042698, 112373846, 387090006, 387094038, 649258625, 387098126, 649258562, 649258506, 731047434, 338866262, 668131992, 668131481, 733632129, 668131418, 733632066, 733632010, 735729162]
]

private def extensions7Page4 : Array (Array ℕ) := #[
  #[95610049, 278062280, 278062273, 500360385, 280389130, 504784464, 504784401, 687294081, 280159243, 504554584, 504554521, 687035585, 563273811, 703812696, 703812633, 718492865, 101887169, 296936648, 296936641, 517137601, 324183566, 573761104, 573761041, 707978881, 299033611, 521331800, 521331737, 693298369, 580051027, 710075032, 710074521, 726881473],
  #[102120577, 297166472, 297166465, 517367425, 299263498, 521561680, 521561617, 693528193, 324416526, 573989976, 573989913, 708207809, 580280410, 710304464, 710303953, 727139969, 114468366, 389186766, 389190854, 651355329, 345155086, 655779408, 655779345, 733374081, 345388046, 655549528, 655549465, 733144257, 670228563, 737338008, 737337497, 739923137],
  #[97936906, 282486352, 282486289, 506881665, 282486282, 506881602, 506881546, 689391114, 318136403, 565600920, 565600409, 706168449, 565600346, 706168386, 706168330, 720848394, 114703370, 345171536, 345171473, 605218433, 345171466, 605218370, 605218314, 724755978, 347484246, 609411736, 609411225, 726852801, 609411162, 726852290, 726851786, 741819914],
  #[104217610, 301360720, 301360657, 523658881, 301360650, 523658818, 523658762, 695625226, 326512726, 582378136, 582377625, 712402113, 582377562, 712401602, 712401098, 729237002, 116797526, 391513686, 391517718, 657876609, 391521806, 657876546, 657876490, 735471114, 349581398, 672555672, 672555161, 739665089, 672555098, 739664578, 739664074, 743917066],
  #[106094675, 328393368, 328392857, 584246465, 328392794, 584245954, 584245450, 714270218, 328392787, 584245891, 584245387, 714269707, 584245331, 714269203, 714268755, 745726035, 110288979, 336781976, 336781465, 596829377, 336781402, 596828866, 596828362, 720561674, 336781395, 596828803, 596828299, 720561163, 596828243, 720560659, 720560211, 747823187],
  #[110518355, 337011352, 337010841, 597058753, 337010778, 597058242, 597057738, 720791050, 337010771, 597058179, 597057675, 720790539, 597057619, 720790035, 720789587, 748052563, 118653598, 393380510, 393384094, 674424001, 393388126, 674423490, 674422986, 741533194, 393392214, 674423427, 674422923, 741532683, 674422867, 741532179, 741531731, 750407763],
  #[112386131, 338879128, 338878617, 598926529, 338878554, 598926018, 598925514, 722658826, 338878547, 598925955, 598925451, 722658315, 598925395, 722657811, 722657363, 747851859, 116580435, 349364888, 349364377, 611509441, 349364314, 611508930, 611508426, 728950282, 349364307, 611508867, 611508363, 728949771, 611508307, 728949267, 728948819, 749920339],
  #[116809811, 349594264, 349593753, 611738817, 349593690, 611738306, 611737802, 729179658, 349593683, 611738243, 611737739, 729179147, 611737683, 729178643, 729178195, 750149715, 120750750, 395477662, 395481246, 676521153, 395485278, 676520642, 676520138, 743630346, 395489366, 676520579, 676520075, 743629835, 676520019, 743629331, 743628883, 752017491],
  #[121679077, 127969189, 128199069, 203466549, 128457628, 203495284, 203753843, 421570350, 128754085, 752920366, 204251445, 756629835, 204280180, 756601107, 422355246, 758796371, 128983965, 204481269, 753150190, 756626244, 204538739, 422585070, 756568788, 758764052, 204349557, 756617571, 756613980, 760808284, 422453358, 758812835, 758809244, 763003548],
  #[129242524, 204739828, 204768563, 422843622, 753408742, 756593925, 756565197, 758760461, 204378292, 756588843, 422482086, 758784107, 756581661, 760775965, 758776925, 762971229, 204636851, 422740638, 756556524, 758751788, 756552933, 758748197, 760747237, 762942501, 422465622, 758685995, 758653676, 762905436, 758650085, 762873117, 762844389, 764941541],
  #[123776229, 130066341, 157559197, 205563701, 203495340, 207689588, 423667502, 425764654, 204838276, 755017518, 424981766, 765503278, 767629158, 769726310, 773342413, 775603848, 158344093, 205661813, 776226037, 779785888, 423765614, 425862766, 781883040, 783980192, 425079878, 765601390, 781718757, 786077344, 773330149, 775591584, 788010213, 790271648],
  #[131380640, 229905652, 206878000, 439649566, 756331782, 792139424, 766817542, 794478216, 209032244, 790828261, 427078918, 794313933, 771068966, 796398821, 775439565, 798508237, 206976112, 439747678, 779621605, 800593125, 766915654, 794465952, 785913061, 802854560, 427177030, 794301669, 783815909, 802690277, 775427301, 798495973, 790107365, 804787429],
  #[127257729, 159426469, 159656349, 251701045, 421570357, 425764661, 425994485, 471901998, 206947713, 778089781, 446010406, 805349166, 773178382, 809158280, 811024523, 813352584, 206976392, 446039134, 778323189, 805578990, 773207110, 811020932, 809154689, 813348993, 429245454, 815449736, 815446145, 817543297, 819397276, 821741192, 821737601, 823834753],
  #[133547393, 232015089, 232043824, 460592358, 758498318, 794248840, 794245249, 825702529, 211141681, 826459790, 448107558, 830129800, 775275534, 832226952, 834093195, 836421256, 211170416, 448136286, 826718342, 830126209, 775304262, 834089604, 832223361, 836417665, 431342606, 838518408, 838514817, 840611969, 842465948, 844809864, 844806273, 846903425],
  #[134264229, 138458533, 211858741, 213955893, 752920373, 755017525, 775992622, 778089774, 139232677, 224499060, 214730037, 432059694, 755802421, 790730086, 778863918, 826493579, 211956853, 214054005, 847296686, 849393838, 776090734, 778187886, 853022373, 855218848, 214828149, 432157806, 850167982, 857378979, 778962030, 826481315, 855120547, 859476131],
  #[139756963, 224564468, 215254323, 432067870, 756326707, 790795494, 779388190, 826492557, 225350708, 859937446, 432854278, 863520397, 791581734, 865605285, 827277453, 867714701, 215352435, 432165982, 850692254, 857313445, 779486302, 826480293, 855119525, 859410597, 432952390, 863508133, 857216677, 869799589, 827265189, 867702437, 859313829, 871896741]
]

private def extensions7Page5 : Array (Array ℕ) := #[
  #[137758091, 169915813, 238322995, 257996085, 756367755, 765503285, 779552921, 805349173, 170689957, 432059701, 258770229, 480294190, 766288181, 874168459, 806134069, 876265611, 215352715, 435553374, 849626805, 876656814, 781583454, 815208096, 880459915, 882558600, 435565638, 884412579, 877430958, 886751371, 815206563, 888848523, 882557067, 890945675],
  #[141952395, 227820785, 240420147, 454329630, 758521971, 794051790, 800359710, 829900424, 227918897, 863258254, 454341894, 892813451, 794149902, 895139979, 829898891, 897237131, 217449587, 437650526, 857080478, 899102849, 783680606, 838276768, 901431435, 903530120, 437662790, 905384099, 899334283, 907722891, 838275235, 909820043, 903528587, 911917195],
  #[139758755, 229905820, 219448627, 441746718, 756343059, 769726373, 781650073, 808928904, 230004100, 790730149, 441758982, 873939083, 770511269, 913772707, 808927371, 916111499, 219546739, 441844830, 852789406, 880226948, 781648540, 808916640, 917963420, 920295072, 441857094, 873926819, 880214684, 922390691, 808915107, 916099235, 920293539, 924487843],
  #[143951267, 234099956, 221545779, 443843870, 760513822, 796136678, 785679646, 831997576, 234198068, 865343142, 443856134, 894910603, 796234790, 926355619, 831996043, 928694411, 221643891, 443941982, 854886558, 901198468, 785777758, 831985312, 930546332, 932877984, 443954246, 894898339, 901186204, 934973603, 831983779, 928682147, 932876451, 937070755],
  #[141954187, 232015257, 244614451, 462718238, 758538323, 775374472, 783747225, 813123208, 232113537, 826461323, 462730502, 876036235, 775372939, 915882123, 813121675, 938950795, 221644171, 450233438, 854985881, 882325633, 787874910, 821499552, 920062105, 941045889, 450245702, 888606883, 882313369, 943374475, 821498019, 945229987, 941277323, 947568779],
  #[146146699, 236209393, 246711603, 464815390, 762709086, 798246094, 802621593, 836191880, 236307505, 867452558, 464827654, 897007755, 798344206, 928465035, 836190347, 949436555, 223741043, 452330590, 859177630, 903297153, 789972062, 844568224, 932645017, 951531649, 452342854, 909578403, 903284889, 953860235, 844566691, 955715747, 951763083, 958054539],
  #[148116892, 240391580, 240420259, 456398054, 760546204, 785847968, 785844377, 817313921, 240489860, 857149603, 456496166, 886521995, 785846435, 922161315, 817315979, 943145099, 240518539, 456524894, 857146012, 886518404, 785842844, 817312388, 922157724, 943141508, 456508430, 886509731, 886506140, 959906460, 817300124, 943132835, 943129244, 962232988],
  #[150214044, 242488564, 242517299, 458495206, 762643356, 802428134, 802456862, 840382593, 242586676, 869537446, 458593318, 907493515, 802526246, 934744227, 840384651, 953630859, 242615411, 458622046, 869566622, 907489924, 802554974, 840381060, 934740636, 953627268, 458605582, 907481251, 907477660, 964100764, 840368796, 953618595, 953615004, 966427292],
  #[150215836, 246683036, 246711715, 466883814, 762774172, 790042272, 790038681, 823605377, 246781316, 859246755, 466981926, 890716299, 790040739, 924258467, 823607435, 947339403, 246809995, 467010654, 859243164, 890712708, 790037148, 823603844, 924254876, 947335812, 466994190, 890704035, 890700444, 962003612, 823591580, 947327139, 947323548, 968295068],
  #[152311196, 248780020, 248808755, 468980966, 764679398, 804525286, 804554014, 846674049, 248878132, 871634598, 469079078, 911687819, 804623398, 936841379, 846676107, 957825163, 248906867, 469107806, 871663774, 911684228, 804652126, 846672516, 936837788, 957821572, 469091342, 911675555, 911671964, 966197916, 846660252, 957812899, 957809308, 970392220],
  #[153136357, 161523621, 205794533, 253798197, 423696293, 427861813, 473999150, 476096302, 424594561, 780186933, 772025643, 807446318, 971024174, 973121326, 975518064, 979027592, 206748808, 440583857, 765734124, 872458478, 772879237, 980608592, 981813104, 985319048, 475411526, 985843342, 982619189, 989513352, 976331317, 991610504, 993531109, 995804808],
  #[162936200, 267654388, 441718004, 487855334, 781592176, 815011046, 986977510, 997901960, 429274224, 813876878, 980948197, 999999112, 974533702, 1001919717, 991433957, 1004193416, 255210608, 486721166, 873869958, 1006114021, 808858694, 999822565, 989336805, 1008387720, 477508678, 997725413, 985142501, 1008211173, 978851045, 1004016869, 995628261, 1010308325],
  #[155233509, 163620773, 251701157, 255895349, 425793445, 429958965, 476096309, 478193454, 427148680, 782284085, 809543470, 811640622, 975218478, 977315630, 1010870062, 1012967214, 253113736, 461555377, 805580012, 874555630, 810955846, 1016260176, 1018873480, 1020970632, 477508720, 996349157, 1018696933, 1023067784, 1012282438, 1025164936, 1027085541, 1029359240],
  #[165033352, 294917364, 462689524, 515118310, 783689328, 838079718, 997672584, 1031227016, 431371376, 836945550, 1016599781, 1033553544, 978728006, 1035474149, 1024988389, 1037747848, 257307760, 513984142, 875967110, 1039668453, 813052998, 1033376997, 1022891237, 1041942152, 479605830, 1029903589, 1020794085, 1041765605, 1014379590, 1037571301, 1029182693, 1043862757],
  #[165721509, 172012965, 172250531, 260093237, 767600437, 771794741, 772025139, 809543477, 172787116, 434156853, 260867444, 482391342, 772579700, 979416366, 810328436, 1015067950, 173118853, 435324019, 435262517, 882948270, 772907573, 980583518, 980522030, 1046071937, 261198901, 884052142, 483497006, 1048216220, 810656309, 1046119068, 1016173614, 1050313372],
  #[173282716, 261362932, 435426548, 483661030, 773071604, 810820340, 980686054, 1016337638, 435049521, 884217510, 883722918, 1048195717, 980309006, 1046098565, 1046106251, 1050292869, 261260403, 483558494, 884114078, 1048154284, 810721395, 1016235102, 1045960357, 1050251436, 483283982, 1048087203, 1048057509, 1052251813, 1015960590, 1050184355, 1050154661, 1054348965]
]

private def extensions7Page6 : Array (Array ℕ) := #[
  #[167818661, 174110117, 257996197, 262190389, 769697589, 773891893, 807446325, 811640629, 403473829, 436254005, 482391349, 484488494, 981513518, 983610670, 1017165102, 1019262254, 259405192, 455263473, 876897957, 885045422, 808855152, 998446757, 1056446117, 1058719368, 483800176, 1046526126, 1059109038, 1061206190, 1018573894, 1065010824, 1066931877, 1069205128],
  #[175519112, 288625908, 456398068, 510924006, 775300720, 833889012, 999769736, 1033324168, 437662832, 905189030, 1047933574, 1071072904, 985019462, 1073223333, 1064834725, 1075496584, 263599216, 509789390, 886452870, 1077417637, 813049456, 1032001189, 1058543269, 1079514789, 485897286, 1069749925, 1062613638, 1081611941, 1020671046, 1075320485, 1069029029, 1083709093],
  #[171326600, 230857884, 441746844, 502535398, 765532069, 773920677, 973121333, 977315637, 439759984, 792827301, 979416373, 983610677, 982320044, 1085752968, 1088079496, 1090176648, 265696368, 534955214, 880161414, 1091757704, 815146608, 998385269, 1094124188, 1096468104, 487994480, 1004680309, 1056322182, 1098565256, 1018626716, 1100662408, 1102759560, 1104856712],
  #[177616264, 280237300, 450135452, 504632550, 785786480, 831788262, 1001657574, 1035212006, 443954288, 894703270, 1045836422, 1072961190, 989213766, 1106724488, 1109051016, 1111148168, 269890672, 568509646, 882258566, 1113245320, 817247302, 1113769166, 1117192860, 1119536776, 490091590, 1120061070, 1058419334, 1123731080, 1022768198, 1125828232, 1127925384, 1130022536],
  #[173284508, 267654556, 445912308, 492049638, 773087956, 819205350, 975518120, 1010870069, 445537297, 813878411, 810328492, 1017165109, 976032172, 1087850120, 1131872924, 1134216840, 267553931, 550667379, 814910617, 1135797896, 819344454, 1137869918, 1087832732, 1140508296, 492188742, 1134748316, 1018270773, 1142588060, 1011982901, 1140490908, 1134199452, 1144685212],
  #[179574172, 271848692, 450106612, 494146790, 787751668, 821302502, 991171814, 1024726246, 450245744, 888411814, 1045848203, 1064572582, 991310918, 1108821640, 1146552988, 1148896904, 271987824, 588416094, 888550022, 1150994056, 821441606, 1153073820, 1108804252, 1155188360, 494285894, 1150976668, 1064710790, 1157268124, 1024865350, 1155170972, 1148879516, 1159365276],
  #[175520904, 294917532, 462718364, 519312614, 775317072, 842274022, 978798216, 1012967221, 448148592, 836947083, 1015067957, 1019262261, 993408070, 1089947272, 1133987464, 1161250440, 269890952, 570606833, 882261121, 1163060872, 821438064, 1151517902, 1102512796, 1165674120, 494285936, 1149428380, 1066807942, 1167771272, 1026962502, 1169868424, 1171718812, 1174062728],
  #[181810568, 299111668, 466883828, 521409766, 789980784, 844371174, 1003964040, 1037518472, 452342896, 909383334, 1050030726, 1075267208, 995505222, 1110918792, 1148667528, 1175930504, 274084976, 602064078, 890647174, 1178257032, 823538758, 1178780878, 1127678620, 1182451336, 496383046, 1182975630, 1068905094, 1186645640, 1029059654, 1188742792, 1190593180, 1192937096],
  #[183678344, 284169461, 360760565, 362857717, 791848560, 827335413, 872458485, 874555637, 433182088, 855685301, 882948277, 885045429, 986907293, 1091786376, 1135826568, 1163089544, 187872648, 286266613, 454038773, 508564718, 793945712, 829432565, 1005589742, 1039144174, 437376392, 898635438, 1047630005, 1076893358, 997372998, 1112757896, 1150506632, 1177769608],
  #[188102024, 286528756, 454300916, 508826854, 794175088, 829694708, 1005851878, 1039406310, 437634440, 898897574, 1047892148, 1077155494, 997602374, 1113015944, 1150764680, 1178027656, 275952752, 614618318, 892514950, 1194518152, 825406534, 1195529422, 1121125021, 1199199880, 498250822, 1199724174, 1070772870, 1203394184, 1030927430, 1205491336, 1184039581, 1207588488],
  #[185609309, 188884877, 439649692, 446748564, 439419805, 446777229, 980637264, 1016288848, 439473040, 799159413, 980616285, 998413990, 980877980, 998385262, 1137902685, 1151550669, 189801373, 277881589, 800068853, 829432558, 447808413, 500179694, 999301870, 1032856302, 447861648, 828515950, 999469702, 1113805524, 1016529564, 1031939694, 1152582749, 1178817236],
  #[190059932, 278140148, 448038300, 500438246, 800334580, 829691110, 999560422, 1033114854, 448120200, 828544678, 1016267869, 1031968422, 999699526, 1113801933, 1152844444, 1178813645, 278049456, 630358686, 829600390, 1195533517, 829830214, 1195565780, 1114834013, 1209685584, 500347526, 1196450909, 1033024134, 1209664605, 1033253958, 1209696924, 1179845725, 1211761757],
  #[188103816, 292820212, 460592372, 515118324, 794191440, 838083316, 985089672, 1020741256, 443925896, 900994726, 1045810305, 1058489992, 991363740, 1096238728, 1140278920, 1165444744, 278279560, 632571086, 829602945, 1039144181, 834024518, 1032856309, 1100415644, 1213679240, 504771696, 1111679644, 1064764060, 1216005768, 1024918172, 1217856156, 1169621660, 1220200072],
  #[192296328, 297014516, 464786676, 517215462, 802563696, 840176870, 1008158344, 1041712776, 452314504, 903091878, 1049989300, 1079252646, 1003893830, 1119307400, 1154958984, 1182221960, 282473584, 634668238, 896938630, 1198941832, 836121670, 1209427536, 1125581468, 1222067848, 506868806, 1205101212, 1075196550, 1224394376, 1037448262, 1226244764, 1188496028, 1228588680],
  #[194254236, 286528924, 454329756, 510924020, 796140276, 831791860, 989283976, 1022838408, 454411656, 897770140, 1047986844, 1061206197, 989266588, 1098335880, 1142358684, 1167541896, 286668168, 626394206, 899038337, 1076893365, 831923824, 1113776852, 1098318492, 1215776392, 511063152, 1075983029, 1062310069, 1230439068, 1022821020, 1215759004, 1167524508, 1232765596],
  #[196351388, 290723060, 458495220, 513021158, 798237428, 835986164, 1007949030, 1041503462, 458634352, 907286182, 1051989670, 1081349798, 1008088134, 1123501704, 1157038748, 1186416264, 290862192, 628491358, 907424390, 1203136136, 836118128, 1209402462, 1123484316, 1224165000, 513160262, 1203004060, 1081488006, 1234633372, 1041642566, 1224147612, 1186398876, 1236959900]
]

private def extensions7Page7 : Array (Array ℕ) := #[
  #[196353180, 297014684, 464815516, 521409780, 798253780, 844374772, 995575432, 1029129864, 464897416, 903093411, 1050083996, 1068975752, 995558044, 1104627336, 1144455836, 1173833352, 297153928, 636879966, 903232641, 1177740936, 844506736, 1178788564, 1104609948, 1219970696, 521548912, 1176691356, 1068958364, 1232536220, 1029112476, 1219953308, 1173815964, 1238827676],
  #[198448540, 301208820, 468980980, 523506918, 804528884, 846468326, 1010046182, 1043600614, 469120112, 911480486, 1054086822, 1083446950, 1010185286, 1129793160, 1159135900, 1192707720, 301347952, 638977118, 911618694, 1207330440, 846607430, 1211499614, 1129775772, 1228359304, 523646022, 1207198364, 1083585158, 1236730524, 1043739718, 1228341916, 1192690332, 1240924828],
  #[199560491, 396404645, 207949099, 473999269, 208178475, 474027941, 302319987, 541395294, 397189541, 1241556782, 474784165, 1245335691, 474812837, 1245335635, 541407558, 1247432787, 208833619, 474109834, 769985884, 981821280, 770215260, 982050656, 912591198, 1084557662, 474894730, 1245225315, 981819747, 1249448291, 982049123, 1249419619, 1084569926, 1251655763],
  #[209062995, 474138506, 769985821, 981821224, 770215197, 982050600, 912591646, 1084558110, 474923402, 1245225259, 981819691, 1249448235, 982049067, 1249419563, 1084570374, 1251627091, 303202995, 542278302, 913474206, 1085440670, 913474654, 1085441118, 1253613867, 1255712552, 542290566, 1247322411, 1085452934, 1251545387, 1085453382, 1251516715, 1255711019, 1257808171],
  #[202783824, 398501797, 425995493, 476096421, 426253541, 476125093, 541395357, 679520046, 474926090, 1243653934, 975506731, 1258333998, 975736107, 1258362670, 1130695979, 1262143056, 254983248, 490887050, 808631425, 1018357384, 808631362, 1018357328, 1263724112, 1266337360, 544617094, 1266832982, 1087779462, 1270531720, 1087779910, 1270531664, 1272628816, 1274725968],
  #[211172432, 501401482, 775306369, 985032328, 775306306, 985032272, 1084558621, 1276593744, 525742726, 1277347414, 993367092, 1281017480, 993370676, 1281017424, 1282883667, 1285211728, 305541808, 555090590, 915812998, 1100350110, 915813446, 1100350558, 1287308880, 1289406032, 546714246, 1291503184, 1089876614, 1293600392, 1089877062, 1293600336, 1295697488, 1297794640],
  #[211958869, 218250325, 775992748, 780187052, 776025004, 780219308, 1241556789, 1243653941, 219024469, 526529198, 780961196, 985819787, 780993452, 985819731, 1244438837, 1277381203, 306328245, 308425397, 852498101, 879761077, 852502133, 879765109, 1299211861, 1301924432, 309199541, 547500718, 879857845, 1090663086, 879861877, 1090663534, 1301826131, 1304084563],
  #[219548755, 526537374, 781485468, 985818765, 781517724, 985818709, 1244963123, 1277380181, 527323782, 1304545878, 986603661, 1308116621, 986603605, 1308116565, 1278165077, 1310213717, 309723827, 547508894, 879923379, 1090671262, 879927411, 1090671710, 1301825109, 1304019029, 548295302, 1312310869, 1091457670, 1314408077, 1091458118, 1314408021, 1303922261, 1316505173],
  #[215354507, 440556697, 779488409, 807446437, 781585498, 973150117, 1245077643, 1258334005, 441343105, 985816203, 808231333, 1262531956, 973935013, 1318535251, 1259118901, 1320861835, 309724555, 550896734, 879943819, 1055921845, 917898334, 1094059102, 1322442891, 1325057672, 550908998, 1134703285, 1056018613, 1327153291, 1094071366, 1329250443, 1325056139, 1331347595],
  #[221645963, 529925214, 785779865, 989226632, 787809180, 991323728, 1249186099, 1280788104, 529937478, 1307854478, 989225099, 1333215371, 991322195, 1335312467, 1280786571, 1337639051, 311821427, 552993886, 922092190, 1098252958, 919995486, 1096156254, 1339736203, 1341834888, 553006150, 1343930507, 1098265222, 1346027659, 1096168518, 1348124811, 1341833355, 1350221963],
  #[217451603, 501402826, 783682713, 978740872, 783682650, 978740816, 1247174739, 1261913680, 502189066, 1277348947, 978739339, 1320632459, 978739283, 1320632403, 1261912147, 1352089683, 311823443, 557187742, 919997593, 1102447262, 919997530, 1102447710, 1353900115, 1356514896, 557200006, 1358610515, 1102459526, 1360707723, 1102459974, 1360707667, 1356513363, 1362804819],
  #[223743059, 532021918, 789974169, 995518088, 789974106, 995518032, 1251369043, 1284982352, 532034182, 1309951574, 995516555, 1337409675, 995516499, 1337409619, 1284980819, 1364672595, 313918131, 559284894, 924189342, 1104544414, 924189790, 1104544862, 1366999123, 1369097808, 559297158, 1371193427, 1104556678, 1373290635, 1104557126, 1373290579, 1369096275, 1375387731],
  #[225610835, 527456138, 791841945, 986715381, 791841882, 986718965, 912591261, 1263752784, 527552906, 1299207766, 986813493, 1322471563, 986817077, 1322471507, 1263751251, 1353928787, 233999443, 529553290, 795903389, 988812533, 795935645, 988816117, 1253089651, 1286821456, 529650058, 1301304918, 988910645, 1339248779, 988914229, 1339248723, 1286819923, 1366511699],
  #[234228819, 529811338, 796165532, 989074676, 796197788, 989078260, 1253351731, 1287079504, 529908106, 1301562966, 989172788, 1339506827, 989176372, 1339506771, 1287077971, 1366769747, 315785907, 561152670, 926057118, 1106412190, 926057566, 1106412638, 1376968787, 1379554896, 561164934, 1381650515, 1106424454, 1383747723, 1106424902, 1383747667, 1379553363, 1385844819],
  #[227949648, 534005642, 794180737, 997615240, 794180674, 997615184, 1084557725, 1266107984, 529910794, 1301662800, 991269940, 1324828296, 991273524, 1324828240, 1272397907, 1356285520, 280149072, 576062110, 831700097, 1022366965, 831700034, 1022370549, 1286792784, 1387742800, 563491462, 1388467798, 1108750982, 1392166536, 1108751430, 1392166480, 1394032723, 1396360784],
  #[236338256, 538199946, 798274948, 1008101000, 798307204, 1008100944, 1255450416, 1289176656, 532005258, 1303756886, 995464244, 1341605512, 995467828, 1341605456, 1295466579, 1368868432, 318124720, 578159262, 928395910, 1125515934, 928396358, 1125516382, 1379296848, 1398228560, 565588614, 1400555088, 1110848134, 1402652296, 1110848582, 1402652240, 1404518483, 1406846544]
]

private def extensions7Page8 : Array (Array ℕ) := #[
  #[238423123, 264387669, 779388316, 813852301, 779420572, 813852245, 1244963235, 1266837077, 265161813, 547500725, 814637197, 1134703278, 814637141, 1134703726, 1267621973, 1358381139, 320209587, 329396917, 854595253, 881858229, 854599285, 881862261, 1301309013, 1388471893, 330171061, 585249454, 881954997, 1161966254, 881959029, 1161966702, 1389256789, 1408942163],
  #[244714579, 534119070, 783582620, 997463284, 783614876, 997466868, 1247060275, 1291273808, 534131334, 1312048726, 997561396, 1343701131, 997564980, 1343701075, 1291272275, 1370964051, 322306739, 567673502, 900894899, 1112933022, 900898931, 1112933470, 1381392467, 1400325712, 567685766, 1410809939, 1112945286, 1413136523, 1112945734, 1413136467, 1400324179, 1415233619],
  #[240520331, 536216691, 800359836, 999712392, 785712028, 1001661172, 1249186211, 1270302344, 536202257, 1090663093, 999710859, 1326923915, 1001759284, 1329021011, 1270300811, 1360478347, 322307467, 571868254, 900915339, 1058018997, 930481246, 1117127774, 1339220107, 1391937160, 571880518, 1161966261, 1058115765, 1417101451, 1117140038, 1419198547, 1391935627, 1421525131],
  #[246811787, 538313822, 802456988, 1007949044, 789906332, 1003758324, 1251283251, 1293371016, 538326086, 1314145934, 1008047156, 1345798283, 1003856436, 1347895379, 1293369483, 1373061259, 324404339, 573965406, 934675102, 1123418782, 932578398, 1119224926, 1383489675, 1402422920, 573977670, 1412907147, 1123431046, 1423392907, 1119237190, 1425490003, 1402421387, 1427816587],
  #[242617427, 538201290, 802557081, 1003906696, 802557018, 1003906640, 1251426387, 1274496592, 538299402, 1303855187, 1003905163, 1331118219, 1003905107, 1331118163, 1274495059, 1362575443, 324406355, 580256414, 932580505, 1127613086, 932580442, 1127613534, 1366483027, 1396131408, 580268678, 1408712787, 1127625350, 1421295755, 1127625798, 1421295699, 1396129875, 1429684307],
  #[248908883, 540410526, 804554140, 1010046196, 804586396, 1010049780, 1257546035, 1297565264, 540422790, 1316243030, 1010144308, 1349992587, 1010147892, 1349992531, 1297563731, 1375158355, 326501043, 582353566, 936772254, 1129710238, 936772702, 1129710686, 1385586771, 1406617168, 582365830, 1415004243, 1129722502, 1427587211, 1129722950, 1427587155, 1406615635, 1431781459],
  #[250788944, 400598949, 471902117, 478193573, 471930789, 478222245, 679520165, 681617198, 542290608, 1245751086, 1131590278, 1260431150, 1131590726, 1260459822, 1432397614, 1434494766, 257080400, 518150026, 812825729, 1020454536, 812825666, 1020454480, 1265821264, 1437787728, 546484912, 1289901654, 1133687430, 1440401032, 1133687878, 1440400976, 1442498128, 1444595280],
  #[257309776, 518178698, 813055105, 1020683912, 813055042, 1020683856, 1266050640, 1438017104, 546714288, 1289930326, 1133916806, 1440372360, 1133917254, 1440372304, 1442469456, 1444566608, 328381104, 661815966, 938652294, 1213392520, 938652742, 1213392464, 1387456080, 1446663760, 584233606, 1447188054, 1160950406, 1450858120, 1160950854, 1450858064, 1452955216, 1455052368],
  #[259406984, 461528217, 805349285, 811640741, 808871504, 977344421, 1258334117, 1260431157, 487480456, 996251052, 1017939372, 1264629108, 1087561811, 1456948816, 1458757771, 1461372552, 330708360, 570578329, 882042504, 1058203272, 919774832, 1095951952, 1324541576, 1462953608, 588657776, 1149383349, 1066504373, 1465566856, 1102241875, 1467664008, 1469243531, 1471858312],
  #[269892744, 574801809, 817249409, 1022781064, 821454416, 1024878160, 1270245000, 1440114312, 553006192, 1342359182, 1142305414, 1473726088, 1140208710, 1475823184, 1478149768, 1480246920, 332805232, 645039198, 943075974, 1215719048, 940979270, 1217561694, 1391879816, 1482344072, 590754886, 1482868366, 1167471238, 1486538376, 1165374534, 1488635528, 1490732680, 1492829832],
  #[261262419, 490917066, 810737803, 1010870181, 810737747, 1010898853, 1130695587, 1432397621, 491674634, 1266863187, 1011655084, 1458786443, 1011683756, 1458786387, 1433182580, 1494896723, 271748179, 556958387, 821202073, 1139992200, 821202010, 1139992144, 1272111187, 1496507984, 592851590, 1357795414, 1026659381, 1477660811, 1026662965, 1477660755, 1441980499, 1499121232],
  #[271989840, 592609950, 821443713, 1026823412, 821443650, 1026826996, 1272342096, 1442211408, 557200048, 1357039190, 1140220043, 1477920392, 1140219987, 1477920336, 1496735827, 1499091027, 334660275, 594707102, 944931486, 1169326750, 944931934, 1169327198, 1393746003, 1501218384, 594948742, 1503285331, 1169568390, 1505382539, 1169568838, 1505382483, 1501188179, 1507479635],
  #[263601232, 518180042, 813065864, 1012967333, 813065808, 1012996005, 1261856336, 1434494773, 555102896, 1289931859, 1133928587, 1461143176, 1133928531, 1461143120, 1494638675, 1509377616, 332807248, 664142494, 940981377, 1165158024, 940981314, 1165157968, 1355998800, 1511188048, 594948784, 1501742678, 1171665542, 1513801352, 1171665990, 1513801296, 1515380819, 1517995600],
  #[274086992, 606259082, 823540865, 1029072520, 823540802, 1029072464, 1274439248, 1444308560, 559297200, 1369622102, 1144402566, 1480017544, 1144403014, 1480017488, 1498832979, 1519863376, 336999088, 666239646, 947270278, 1219913352, 947270726, 1219913296, 1396074064, 1522189904, 597045894, 1522714198, 1173762694, 1526384264, 1173763142, 1526384208, 1528481360, 1530578512],
  #[275954768, 618813322, 825408641, 1030940296, 825408578, 1030940240, 1276307024, 1437816400, 561164976, 1380079190, 1146270342, 1462982280, 1146270790, 1462982224, 1496536656, 1511216720, 282246224, 652367754, 835894401, 1041426056, 835894338, 1041426000, 1288889936, 1446176336, 565359280, 1398953558, 1148367494, 1481856648, 1148367942, 1481856592, 1500730960, 1521702480],
  #[282475600, 652396426, 836123777, 1041655432, 836123714, 1041655376, 1289119312, 1446405712, 565588656, 1398982230, 1148596870, 1482114696, 1148597318, 1482114640, 1500989008, 1521960528, 338866864, 668107422, 949138054, 1221781128, 949138502, 1221781072, 1397941840, 1532159568, 598913670, 1533171286, 1175630470, 1536841352, 1175630918, 1536841296, 1538938448, 1541035600]
]

private def extensions7Page9 : Array (Array ℕ) := #[
  #[283262037, 291650645, 826435213, 836920973, 826435157, 836920917, 1277322837, 1289905749, 366052021, 566375093, 888246453, 1149383342, 888250485, 1149383790, 1357799509, 1501775445, 339882677, 341979829, 858886325, 902829749, 858890357, 902833781, 1303502933, 1398957653, 368149173, 599929518, 890343605, 1176646318, 890347637, 1176646766, 1408360533, 1542580816],
  #[292961360, 619729566, 838231688, 1029870836, 838231632, 1029874420, 1291216464, 1447192149, 567685808, 1409467990, 1150694022, 1482901133, 1150694470, 1482901077, 1503027283, 1522746965, 343290544, 621826718, 902993584, 1204834974, 902997616, 1204835422, 1400268368, 1533175381, 601240198, 1543685718, 1177956998, 1547191949, 1177957446, 1547191893, 1542997589, 1549289045],
  #[286669960, 632313227, 829843080, 1033266824, 831940176, 1035215604, 1280730760, 1440171656, 569783408, 1111634613, 1064407221, 1465337480, 1108533331, 1467434576, 1477632139, 1513571976, 343291272, 636650611, 903014024, 1078990517, 932357744, 1119020624, 1341318792, 1481827976, 603337840, 1176646325, 1068601525, 1551320712, 1127407699, 1553417808, 1490215051, 1555744392],
  #[297155720, 653427806, 840318081, 1041503476, 844523088, 1037312756, 1293313672, 1450600072, 573977712, 1412712078, 1156985478, 1486309000, 1154888774, 1488406096, 1505124491, 1526154888, 345388144, 655524958, 953561734, 1224107656, 951465030, 1225950302, 1402365576, 1536583304, 605434950, 1546929806, 1186345606, 1557612168, 1182151750, 1559709264, 1561518219, 1564133000],
  #[288525395, 575832755, 833806475, 1024726260, 833806419, 1024729844, 1282596947, 1442268752, 576074416, 1388498003, 1024562229, 1469272203, 1024565813, 1469272147, 1442009171, 1515409491, 299011155, 580027059, 844270745, 1154672264, 844270682, 1154672208, 1295179859, 1500702288, 607531654, 1408356438, 1028756533, 1490243723, 1028760117, 1490243667, 1452466259, 1527992403],
  #[299252816, 607290014, 844512385, 1028920564, 844512322, 1028924148, 1295410768, 1452697168, 580268720, 1408517718, 1154900107, 1490503304, 1154900051, 1490503248, 1500930131, 1528251984, 347243187, 609387166, 955417246, 1188201118, 955417694, 1188201566, 1404231763, 1538680400, 609628806, 1542735446, 1188442758, 1561546891, 1188443206, 1561546835, 1538449491, 1566199891],
  #[290864208, 652397770, 836134536, 1037461128, 836134480, 1037461072, 1284925008, 1444365904, 578171568, 1398983763, 1148608651, 1471628936, 1148608595, 1471628880, 1498891856, 1517766224, 345390160, 670433950, 951467137, 1181935240, 951467074, 1181935184, 1368581712, 1521673808, 609628848, 1542577232, 1190539910, 1555515016, 1190540358, 1555514960, 1527963731, 1568097872],
  #[301349968, 659948190, 846609537, 1043600628, 846609474, 1043604212, 1297507920, 1454794320, 582365872, 1414809174, 1159082630, 1492600456, 1159083078, 1492600400, 1507221587, 1530349136, 349582000, 672531102, 957756038, 1228301960, 957756486, 1228301904, 1406559824, 1540777552, 611725958, 1549026902, 1192637062, 1563903624, 1192637510, 1563903568, 1565941843, 1570195024],
  #[350339765, 352436917, 859936949, 862034101, 859940981, 862038133, 1304553557, 1310845013, 353125045, 369214133, 862722229, 891394229, 862726261, 891398261, 1311533141, 1409411157, 353383093, 369242805, 862983861, 891426485, 862987893, 891430517, 1311794773, 1409443413, 370016949, 612483758, 892211381, 1193394862, 892215413, 1193395310, 1410228309, 1543629396],
  #[353645236, 369275572, 863246004, 891459252, 863250036, 891463284, 1312056916, 1409476180, 370049716, 612487846, 892244148, 1193398950, 892248180, 1193399398, 1410261076, 1543628885, 370311859, 612520606, 892506291, 1193431710, 892510323, 1193432158, 1410523219, 1543661141, 613307014, 1570884182, 1194218118, 1574451341, 1194218566, 1574451285, 1544446037, 1576548437],
  #[353645964, 372520052, 863266444, 905189044, 865347188, 894707316, 1307862668, 1342367372, 372606068, 615789684, 905285812, 1069652149, 894804084, 1120069715, 1343152268, 1482877067, 372638835, 615793779, 905318579, 1069684405, 894836851, 1120069204, 1343414411, 1482876556, 615892080, 1193394869, 1070469301, 1578567308, 1120854100, 1580664404, 1483661452, 1582990988],
  #[355742836, 374617204, 869537460, 907286196, 867444340, 896804468, 1314154124, 1412720268, 374703220, 617886822, 907382964, 1202991782, 896901236, 1198797926, 1412817036, 1546938507, 374735987, 617890910, 907415731, 1202995870, 896934003, 1198802014, 1412849803, 1546937996, 617989190, 1574189198, 1203094150, 1584858764, 1198900294, 1586955860, 1547034764, 1589282444],
  #[355744852, 376713908, 867460748, 909383348, 867460692, 909387380, 1309959764, 1369630292, 376799924, 622080692, 909480116, 1182984331, 909484148, 1182984275, 1370415188, 1522722899, 376832691, 622084787, 909512883, 1182983820, 909516915, 1182983764, 1370677331, 1522722388, 622183088, 1543625812, 1183768716, 1582761612, 1183768660, 1582761556, 1523507284, 1591150164],
  #[357839540, 378811060, 871634612, 911480500, 871638644, 911484532, 1316251220, 1414817364, 378897076, 624177830, 911577268, 1207186086, 911581300, 1207186534, 1414914132, 1549035603, 378929843, 624181918, 911610035, 1207190174, 911614067, 1207190622, 1414946899, 1549035092, 624280198, 1576286294, 1207288454, 1589053068, 1207288902, 1589053012, 1549131860, 1593247316],
  #[359826827, 404796837, 480294309, 484488613, 913481843, 1085466192, 1262531886, 1264629038, 405570981, 497128869, 485262757, 683717934, 1085464659, 1275172142, 1265403182, 1436595502, 364021131, 509760907, 886235275, 1061207212, 915578995, 1100146256, 1326637195, 1465050760, 510547336, 1069653164, 1061981356, 1593882798, 1100144723, 1597685899, 1465049227, 1599783051],
  #[364250507, 509789579, 886464651, 1061207205, 915808371, 1100375632, 1326866571, 1465280136, 510576008, 1069653157, 1061981349, 1593883302, 1100374099, 1597657227, 1465278603, 1599754379, 380798067, 640844894, 959611550, 1230144158, 938647667, 1213367390, 1416814731, 1551033992, 640857158, 1578272398, 1230156422, 1601851531, 1213379654, 1603948683, 1551032459, 1606045835]
]

private def extensions7Page10 : Array (Array ℕ) := #[
  #[361925715, 459430995, 873881739, 983610789, 873652307, 983643052, 1318248531, 1456662096, 460217424, 824284581, 984384933, 1275172149, 984417196, 1275175796, 1456660563, 1608142931, 366117779, 568480659, 921866419, 1098049160, 888332371, 1064494672, 1328734291, 1467147856, 569267088, 1120033875, 1098047627, 1609752715, 1064493139, 1597169747, 1467146323, 1612365963],
  #[366347659, 568509835, 888561803, 1064724104, 922099827, 1098278480, 1328963723, 1467377288, 569296264, 1120062603, 1064722571, 1597399179, 1098276947, 1609982035, 1467375755, 1612337235, 382894771, 642941598, 942837939, 1215464094, 943071347, 1215693918, 1418911827, 1553131088, 642953862, 1580369494, 1215476358, 1614463115, 1215706182, 1614434387, 1553129555, 1616531539],
  #[364252299, 513985675, 875978891, 1019262373, 915824723, 1089889872, 1320575115, 1461085832, 514772104, 1029805477, 1020036517, 1436595509, 1089888339, 1607884883, 1461084299, 1618428043, 383124875, 645268595, 942858379, 1167255176, 945168499, 1169352272, 1360191627, 1513285256, 645280880, 1482841227, 1167253643, 1620238475, 1169350739, 1622335571, 1513283723, 1624948875],
  #[368444811, 602064267, 890658955, 1068918408, 924196979, 1104569936, 1331060875, 1471571592, 602850696, 1182977163, 1068916875, 1599496331, 1104568403, 1612079187, 1471570059, 1626816651, 385221747, 647365726, 961938078, 1232470686, 947265651, 1219888222, 1421238411, 1555457672, 647377990, 1582696078, 1232482950, 1629143179, 1219900486, 1631240331, 1555456139, 1633337483],
  #[370312587, 614618507, 892526731, 1070786184, 926064755, 1106437712, 1332928651, 1473439368, 615404936, 1200632501, 1070784651, 1593882805, 1106436179, 1609781387, 1473437835, 1620267147, 374506891, 628262003, 907206795, 1081087669, 928161907, 1125312080, 1345511563, 1486022280, 628274288, 1202729653, 1081184437, 1601364107, 1125310547, 1613975691, 1486020747, 1628655755],
  #[374736267, 628491379, 907436171, 1081349812, 928391283, 1125541456, 1345740939, 1486251656, 628503664, 1202991796, 1081446580, 1601593483, 1125539923, 1614233739, 1486250123, 1628913803, 387089523, 649233502, 963805854, 1234338462, 949133427, 1221755998, 1423106187, 1557325448, 649245766, 1584563854, 1234350726, 1634918539, 1221768262, 1637503115, 1557323915, 1639600267],
  #[372411475, 630358707, 894853259, 1072961204, 894623827, 1072703093, 1335025747, 1475536464, 630370992, 1196438645, 1073057972, 1597456523, 1072799861, 1597198419, 1475534931, 1622364243, 376603539, 634553011, 934449331, 1123214984, 909303891, 1074800245, 1347608659, 1488119376, 634565296, 1198535797, 1123213451, 1613947019, 1074897013, 1603461203, 1488117843, 1630752851],
  #[376833419, 634782835, 909533323, 1075058356, 934682739, 1123444304, 1347838091, 1488348808, 634795120, 1198797492, 1075155124, 1603690635, 1123442771, 1614176339, 1488347275, 1631010955, 389186227, 651330206, 953323699, 1223852702, 953557107, 1224082526, 1425203283, 1559422544, 651342470, 1586660950, 1223864966, 1637245067, 1224094790, 1637015635, 1559421011, 1641697363],
  #[374738059, 634668427, 896950411, 1075209864, 928407635, 1110861392, 1337352331, 1479960200, 634766728, 1205088948, 1075208331, 1599553675, 1110859859, 1612136587, 1479958667, 1624719499, 389416331, 655754355, 953344139, 1186129544, 955654259, 1188226640, 1372774539, 1525868168, 655766640, 1546673291, 1186128011, 1628627083, 1188225107, 1630724179, 1525866635, 1643593867],
  #[378930571, 638977139, 911630475, 1083446964, 936779891, 1129735760, 1349935243, 1492543112, 638989424, 1207186100, 1083543732, 1605787787, 1129734227, 1616273491, 1492541579, 1633108107, 391513203, 657851486, 966132382, 1236664990, 957751411, 1228276830, 1427529867, 1563846280, 657863750, 1588987534, 1236677254, 1639342219, 1228289094, 1641439315, 1563844747, 1645691019],
  #[380800083, 661815987, 938664075, 1160963720, 938664019, 1160963664, 1351802963, 1509090896, 661828272, 1447189587, 1160962187, 1618141323, 1160962131, 1618141267, 1509089363, 1647501395, 384994387, 666010291, 947052683, 1173546632, 947052627, 1173546576, 1362288723, 1517479504, 666022576, 1522687059, 1173545099, 1624432779, 1173545043, 1624432723, 1517477971, 1649598547],
  #[385223763, 666239667, 947282059, 1173776008, 947282003, 1173775952, 1362518099, 1517708880, 666251952, 1522715731, 1173774475, 1624662155, 1173774419, 1624662099, 1517707347, 1649827923, 393380531, 674398878, 968000158, 1238532766, 968000606, 1238533214, 1429397587, 1567811152, 674411142, 1590855254, 1238545030, 1643307147, 1238545478, 1643307091, 1567809619, 1652183123],
  #[387091539, 668107443, 949149835, 1175643784, 949149779, 1175643728, 1364385875, 1519576656, 668119728, 1533172819, 1175642251, 1626529931, 1175642195, 1626529875, 1519575123, 1649627219, 391285843, 672301747, 957538443, 1192421000, 957538387, 1192420944, 1374871635, 1530062416, 672314032, 1548770387, 1192419467, 1632821387, 1192419411, 1632821331, 1530060883, 1651695699],
  #[391515219, 672531123, 957767819, 1192650376, 957767763, 1192650320, 1375101011, 1530291792, 672543408, 1549028435, 1192648843, 1633050763, 1192648787, 1633050707, 1530290259, 1651925075, 395477683, 676496030, 970097310, 1240629918, 970097758, 1240630366, 1431494739, 1569908304, 676508294, 1592952406, 1240642182, 1645404299, 1240642630, 1645404243, 1569906771, 1653792851],
  #[403999907, 446749971, 487884195, 553703827, 981523738, 992009498, 1086596917, 1132504885, 447634512, 833364908, 999214209, 1098964243, 992805804, 1282155380, 1654695726, 1656792878, 487994760, 998415516, 1056214172, 1325455518, 1087479925, 1655578734, 1660355228, 1662699144, 554587024, 1099848784, 1326338694, 1664782499, 1133387893, 1657675886, 1662685347, 1666879651],
  #[408192419, 504632739, 494175651, 687113502, 1249150238, 1280578846, 1270121758, 1439991070, 504743304, 1072962723, 1064602787, 1597277862, 1280689222, 1668747427, 1670858369, 1673184904, 494286216, 1064713352, 1066699932, 1463867550, 1270232134, 1670844572, 1675035292, 1677379208, 687223878, 1597386894, 1464750726, 1679462563, 1440101446, 1673171107, 1677365411, 1681559715]
]

private def extensions7Page11 : Array (Array ℕ) := #[
  #[406207617, 515118499, 515147171, 660658579, 1084270389, 1088464693, 1088694069, 1159767861, 500548993, 1032768648, 1032768641, 1212200245, 1282786318, 1656792885, 1657022261, 1681958702, 490091905, 1058421896, 1058421889, 1415633054, 1272329230, 1662466184, 1662466177, 1685534849, 687224193, 1464753288, 1464753281, 1687864961, 1442198542, 1689718947, 1689715363, 1692059265],
  #[410400129, 521409955, 521438627, 693376286, 1251357710, 1293161758, 1293190430, 1450448158, 506840449, 1075170440, 1075170433, 1603540646, 1284883470, 1672955528, 1672955521, 1693927041, 496383361, 1068907656, 1068907649, 1549850782, 1274426382, 1677146248, 1677146241, 1696020609, 689320974, 1599484046, 1599484550, 1698350721, 1444295694, 1700204707, 1700201123, 1702545025],
  #[412358044, 508827036, 508855708, 639686044, 1253315814, 1286870246, 1286898918, 1386271974, 508937601, 1077157027, 1077185699, 1228978357, 1286980622, 1664553123, 1664549539, 1687635585, 508966273, 1077157020, 1077185692, 1228981941, 1287009294, 1664553116, 1664549532, 1687632001, 640570753, 1229849269, 1229852853, 1702934702, 1387156494, 1687621788, 1687618204, 1706721948],
  #[414455196, 513021340, 513050012, 691279078, 1255412966, 1288967398, 1288996070, 1446253798, 513131905, 1081351331, 1081380003, 1601443494, 1289077774, 1679233187, 1679229603, 1698121345, 513160577, 1081351324, 1081379996, 1601443998, 1289106446, 1679233180, 1679229596, 1698117761, 691389454, 1601552526, 1601553030, 1708589724, 1446364174, 1698107548, 1698103964, 1710916252],
  #[414456988, 517215644, 517244316, 693376412, 1255415010, 1295258854, 1295287526, 1452545254, 517326209, 1079254179, 1079282851, 1549851811, 1295369230, 1666650275, 1666646691, 1691829889, 517354881, 1079254172, 1079282844, 1549851804, 1295397902, 1666650268, 1666646684, 1691826305, 693486977, 1550736520, 1550736513, 1706492572, 1452655630, 1691816092, 1691812508, 1712784028],
  #[416552348, 523507100, 523535772, 695473382, 1257510118, 1297356006, 1297384678, 1454642406, 523617665, 1083448483, 1083477155, 1605637798, 1297466382, 1681330339, 1681326755, 1702315649, 523646337, 1083448476, 1083477148, 1605638302, 1297495054, 1681330332, 1681326748, 1702312065, 695583758, 1605746830, 1605747334, 1710686876, 1454752782, 1702301852, 1702298268, 1714881180],
  #[417377509, 427863269, 428092652, 543205285, 428350763, 543234461, 543493020, 696297262, 428760074, 973151531, 973409635, 1317054254, 818742181, 1086856491, 1086885219, 1455466286, 428989457, 973122796, 818972061, 1086598380, 973639004, 1317083374, 1086655836, 1455495406, 544100746, 1317949526, 1087495185, 1717113187, 1087265802, 1717084508, 1654984028, 1719318608],
  #[429247568, 819205532, 973352165, 1086368997, 973610269, 1086397725, 1317341926, 1455753958, 544129922, 1087753296, 1317978646, 1717109547, 1087294530, 1654725917, 1717052189, 1719286289, 544388481, 1087782024, 1087552641, 1654697189, 1318237198, 1717077228, 1717048549, 1719257610, 697192534, 1456361558, 1456390678, 1719206699, 1456649230, 1719174380, 1719145701, 1721242853],
  #[419474661, 429960421, 476327141, 545302437, 476585245, 545331613, 696297269, 698394414, 477023312, 977345835, 1258564907, 1319151406, 1011359019, 1132535083, 1457563438, 1459660590, 477281416, 977317100, 1011100908, 1132506348, 1258822892, 1319180526, 1457592558, 1459689710, 697680560, 1456364624, 1458946694, 1723516552, 1458975814, 1723512912, 1725437157, 1727707216],
  #[431344720, 842274204, 978730113, 1088466149, 978701378, 1088494877, 1455754469, 1606462182, 546685840, 1089850448, 1320534662, 1729635101, 1133890626, 1656823069, 1723343645, 1731905160, 546715016, 1089879176, 1133919361, 1656794341, 1320563782, 1729631461, 1723340005, 1731901520, 699777670, 1607843926, 1461043846, 1731732253, 1461072966, 1731728613, 1727534309, 1733825765],
  #[432954504, 827073445, 872687525, 914401189, 986514341, 1277961013, 1317054261, 1319151413, 443440264, 831267749, 988699777, 1286346100, 990708645, 1280058165, 1716323125, 1728848686, 548296072, 1091460232, 1135500417, 1325450933, 1322144838, 1735285840, 1737616001, 1740229256, 552490376, 1097751688, 1141772469, 1663963310, 1324241990, 1741577296, 1744488072, 1746585224],
  #[443956360, 831792035, 989215873, 1286870260, 991232931, 1280582451, 1716847411, 1729372958, 560907152, 1106168912, 1332658822, 1747897480, 1146003572, 1668194406, 1750715016, 1752812168, 553006472, 1098267784, 1142296755, 1664487582, 1324758086, 1742093392, 1744423560, 1746520712, 701387846, 1609453710, 1473168006, 1754909320, 1462654022, 1757006472, 1759103624, 1761200776],
  #[435051530, 815014819, 980311057, 1086367653, 814547877, 1267532597, 1086884771, 1457563445, 449731594, 1001137061, 990796817, 1716323118, 820839333, 1269629749, 1271730548, 1722614574, 550394890, 1093829299, 1137579061, 1660293278, 1093771829, 1737382978, 1659769902, 1763297802, 556683658, 1328435286, 1139676213, 1764646017, 1101945866, 1743674434, 1661867054, 1767556744],
  #[450247816, 821306275, 991313025, 1272190196, 1001718691, 1270096691, 1716790046, 1723081502, 563004290, 1108724816, 1334755862, 1750453384, 1108266050, 1670302786, 1749994506, 1769589258, 557200776, 1102462088, 1140199603, 1662390430, 1328952390, 1744190544, 1765394954, 1767492106, 703483990, 1466847318, 1475265046, 1771751048, 1467364422, 1773783562, 1771686410, 1775880714],
  #[437664904, 838083491, 985021569, 1088464805, 997575746, 1291068211, 1455466293, 1459660597, 504286288, 1034691493, 1280232577, 1728848693, 1024263077, 1439499061, 1722614581, 1777813128, 553008264, 1096170632, 1140210817, 1662401672, 1324760130, 1739996240, 1763064849, 1779906640, 704001136, 1466850384, 1477821062, 1782236808, 1469461574, 1784333960, 1786431112, 1788528264],
  #[452344968, 844374947, 995507329, 1295258868, 1003867202, 1293165363, 1719024657, 1731675784, 565560208, 1110821968, 1337311878, 1752550536, 1148570690, 1672858704, 1769327626, 1790396040, 559297928, 1104559240, 1144393907, 1666584734, 1331049542, 1746287696, 1767259153, 1792489552, 706098246, 1612066958, 1479918214, 1794819720, 1471558726, 1796916872, 1799014024, 1801111176]
]

private def extensions7Page12 : Array (Array ℕ) := #[
  #[454442120, 829694883, 1005880732, 1098958741, 989135779, 1280582563, 1716851107, 1723287176, 569756752, 1113703317, 1097732277, 1663963317, 1108254836, 1670750310, 1764649601, 1782007432, 567686536, 1112947848, 1150696577, 1463862965, 1339438150, 1742157904, 1743907457, 1784100944, 644994440, 1215169205, 1166938293, 1687031982, 1391580230, 1802394704, 1804724865, 1807402632],
  #[464927880, 835986339, 1007977884, 1288967412, 995427235, 1284776755, 1718944563, 1731470110, 578143120, 1125502032, 1345700486, 1754647688, 1148559476, 1672847462, 1771521672, 1794590344, 573977992, 1123433608, 1156976819, 1679167646, 1341535302, 1756773456, 1773550609, 1796683856, 708195398, 1614164110, 1486209670, 1809270408, 1482044486, 1811363920, 1813694088, 1815791240],
  #[456510544, 817108380, 999589276, 1270093212, 999621539, 1270096803, 1654983580, 1725175014, 571853904, 1116636276, 1095636021, 1744258696, 1152753780, 1674944614, 1661867061, 1786201736, 571882632, 1116897971, 1152782515, 1674973342, 1095868981, 1744255056, 1662100021, 1786198096, 663638410, 1418612822, 1164842037, 1804721281, 1165074997, 1804491842, 1684935726, 1817884752],
  #[466996304, 823399836, 1003783580, 1274287348, 1003815843, 1274290995, 1718883558, 1727272166, 580240272, 1127599184, 1347797638, 1758841992, 1154850932, 1677041766, 1771424778, 1798784648, 580269448, 1127627912, 1154879667, 1677070494, 1347826758, 1758870608, 1771453457, 1798781008, 710263430, 1552830550, 1488306822, 1813464712, 1488335942, 1813461072, 1819752528, 1822079056],
  #[458607696, 840177052, 1008090241, 1293161884, 1008061506, 1293165475, 1719089232, 1727477840, 573951056, 1119210576, 1341508737, 1746355848, 1154862146, 1677053008, 1767327368, 1788298888, 573979784, 1119239304, 1154890881, 1677081736, 1341537346, 1746352208, 1767323728, 1788295248, 710263472, 1552833616, 1490403974, 1807173256, 1490433094, 1807169616, 1817655376, 1823946832],
  #[469093456, 846468508, 1010075036, 1297356020, 1010107299, 1297359667, 1720980710, 1733563622, 582337424, 1129696336, 1349894790, 1760939144, 1159045236, 1681236070, 1775619082, 1800881800, 582366600, 1129725064, 1159073971, 1681264798, 1349923910, 1760967760, 1775647761, 1800878160, 712360582, 1616232534, 1492501126, 1815561864, 1492530246, 1815558224, 1821849680, 1826043984],
  #[469806309, 478194917, 478424293, 583051173, 680008933, 698394533, 698623909, 713074478, 680418433, 1260432683, 1260662059, 1350608686, 1432886571, 1493215022, 1493444398, 1507895086, 479378561, 1012968684, 1013198060, 1159769324, 1261616138, 1459690732, 1459948780, 1616947438, 699577729, 1460788360, 1460788353, 1776332124, 1494397966, 1828226284, 1828197612, 1830471297],
  #[479607937, 1012968677, 1013198053, 1159769317, 1261845514, 1459690725, 1459948773, 1616947942, 699807105, 1461046408, 1461046401, 1776332061, 1494627342, 1828226277, 1828197605, 1830442625, 584234369, 1160952968, 1160952961, 1681960165, 1351791630, 1777515600, 1777515537, 1832539777, 714257422, 1618129038, 1618129542, 1832391909, 1509078030, 1830323429, 1830294757, 1834489061],
  #[481188993, 874555301, 874784677, 937469861, 1263426570, 1319151525, 1319380901, 1350608693, 489577601, 1022254216, 1022254209, 1386263924, 1271815178, 1722706568, 1722706561, 1776330542, 586044801, 1162763400, 1162763393, 1415628469, 1353602062, 1739713160, 1739713153, 1836182145, 590239105, 1166957704, 1166957697, 1687051393, 1355699214, 1783520336, 1783520273, 1838859905],
  #[490093697, 1022770312, 1022770305, 1386271988, 1272331274, 1723229832, 1723229825, 1776331550, 701388161, 1473170568, 1473170561, 1840172161, 1496208398, 1842989704, 1842989697, 1845086849, 590755201, 1167473800, 1167473793, 1687567489, 1356215310, 1784036432, 1784036369, 1838795393, 716067854, 1619939470, 1619939974, 1847184001, 1510888462, 1849281160, 1849281153, 1851378305],
  #[483286096, 1015962704, 1018576001, 1132504997, 1018059842, 1132534691, 1457792933, 1493215029, 493771856, 1024351312, 1269718145, 1722702984, 1026360236, 1441596276, 1724711796, 1827472230, 588143696, 1151481229, 1102221491, 1662183048, 1102159989, 1662118480, 1762781762, 1852959312, 594432912, 1169054800, 1359893126, 1781423240, 1171366005, 1689362542, 1785617418, 1855637128],
  #[494288008, 1024867464, 1026852252, 1442088180, 1270234178, 1723219024, 1725203700, 1827964134, 703484816, 1475267664, 1477823617, 1842728072, 1477364802, 1842269264, 1856949258, 1859766864, 594949512, 1169570952, 1171427507, 1689424030, 1360409670, 1781939280, 1786133521, 1855572560, 718164614, 1622036566, 1512985222, 1861928584, 1513501766, 1861864016, 1863961168, 1866058320],
  #[485899393, 1020673160, 1020673153, 1159767973, 1266039818, 1459660709, 1459890085, 1507895093, 686709889, 1439587464, 1439587457, 1776330549, 1441684490, 1827472293, 1827475877, 1866508078, 590756993, 1165376648, 1165376641, 1685470337, 1356217354, 1779842128, 1779842065, 1869801089, 718681473, 1512987784, 1512987777, 1871600769, 1515598862, 1873697872, 1873697809, 1876608641],
  #[496385153, 1029061768, 1029061761, 1452545268, 1274428426, 1727413328, 1727413265, 1830184577, 706098561, 1479920776, 1479920769, 1844825217, 1498821646, 1859505232, 1859505169, 1878476417, 597046657, 1173765256, 1173765249, 1691761793, 1362506766, 1788230736, 1788230673, 1880802945, 720778254, 1624649870, 1624650374, 1882900097, 1517696014, 1884997256, 1884997249, 1887094401],
  #[498252929, 1030929544, 1030929537, 1448088821, 1276296202, 1606461685, 1606691061, 1616947445, 701619329, 1462885512, 1462885505, 1836178561, 1496439818, 1852955728, 1852955665, 1869829761, 506641537, 1037221000, 1037220993, 1450185973, 1284684810, 1731378256, 1731378193, 1832052353, 705813633, 1471274120, 1471274113, 1838275713, 1498536970, 1855052880, 1855052817, 1880315521],
  #[506870913, 1037450376, 1037450369, 1450448116, 1284914186, 1731607632, 1731607569, 1832281729, 706071681, 1471532168, 1471532161, 1838533761, 1498795018, 1855310928, 1855310865, 1880573569, 598914433, 1175633032, 1175633025, 1693629569, 1364374542, 1790098512, 1790098449, 1888675457, 722646030, 1626517646, 1626518150, 1891260033, 1519563790, 1893357192, 1893357185, 1895454337]
]

private def extensions7Page13 : Array (Array ℕ) := #[
  #[508968065, 1039406492, 1039435164, 1212208540, 1287011338, 1729373084, 1729405340, 1776331676, 642897281, 1215192200, 1215192193, 1687054977, 1393677326, 1781426824, 1781426817, 1871604353, 601240961, 1177959560, 1177959553, 1549846197, 1366701070, 1746004616, 1746004609, 1838279297, 647091585, 1232175797, 1232179381, 1706132142, 1395774478, 1806822024, 1806822017, 1896999553],
  #[517356673, 1041503644, 1041532316, 1446253812, 1295399946, 1731470236, 1731502492, 1832129766, 708195713, 1486212232, 1486212225, 1846922369, 1500918798, 1861699208, 1861699201, 1882670721, 605435265, 1186348168, 1186348161, 1698053249, 1368798222, 1796619344, 1796619281, 1891001985, 724972558, 1628844174, 1628844678, 1899447937, 1521890318, 1901774472, 1901774465, 1903871617],
  #[511065224, 1033115036, 1022657948, 1439991196, 1100062837, 1656822684, 1723113884, 1827964148, 644766800, 1217496181, 1391352961, 1783523920, 1169268853, 1689362549, 1785621058, 1873701456, 603339912, 1178744205, 1127387315, 1676863112, 1104257141, 1666293877, 1766976066, 1855056464, 665965456, 1219593333, 1420939910, 1806818440, 1173463157, 1691459694, 1817304074, 1905388112],
  #[521550984, 1037309340, 1028949404, 1444185332, 1293302850, 1731466484, 1727300852, 1830061286, 710292872, 1488309384, 1490406529, 1849019528, 1505113158, 1861602384, 1863699473, 1884767880, 609629576, 1188445320, 1190301875, 1699909790, 1372992582, 1794522192, 1798716433, 1893099144, 727069766, 1630941326, 1555157638, 1901545096, 1526084678, 1907836552, 1909933697, 1912260232],
  #[513162369, 1041644680, 1041644673, 1450448284, 1289108490, 1731618440, 1731618433, 1830241921, 708168833, 1482017928, 1482017921, 1838630529, 1500892170, 1855407752, 1855407745, 1876379265, 605437057, 1182153864, 1182153857, 1695956097, 1368800266, 1792425040, 1792424977, 1880286849, 727070081, 1555160200, 1555160193, 1896995969, 1528181774, 1905384528, 1905384465, 1914128001],
  #[523648129, 1043600796, 1043629468, 1454642420, 1297497098, 1733563636, 1733592308, 1834226918, 712390017, 1492503688, 1492503681, 1851116673, 1507210254, 1865796688, 1865796625, 1886865025, 611726721, 1192639624, 1192639617, 1702247553, 1375089678, 1800813648, 1800813585, 1895196289, 729166862, 1633038478, 1633038982, 1903642241, 1530278926, 1912030856, 1912030849, 1916225153],
  #[613307777, 1194220680, 1194220673, 1577105589, 1376670734, 1747872392, 1747872385, 1840147073, 617502081, 1202609288, 1202609281, 1600919733, 1378767886, 1754163848, 1754163841, 1846438529, 617731457, 1202838664, 1202838657, 1601181365, 1378997262, 1754393224, 1754393217, 1846667905, 648959361, 1234043573, 1234047157, 1707999918, 1397642254, 1808689800, 1808689793, 1898867329],
  #[617989505, 1203096712, 1203096705, 1601443508, 1379255310, 1754654856, 1754654849, 1846929537, 648988033, 1234076340, 1234079924, 1708032678, 1397670926, 1808722056, 1808722049, 1898899585, 649246081, 1234338483, 1234342067, 1708294814, 1397928974, 1808983688, 1808983681, 1899161217, 730747918, 1634619534, 1634620038, 1917738113, 1531859982, 1920584328, 1920584321, 1922681473],
  #[615894152, 1195492749, 1120833716, 1597277876, 1106124917, 1668161653, 1750460545, 1842735240, 634309768, 1208878197, 1122930868, 1678676148, 1110319221, 1672355957, 1770973313, 1861150856, 634567816, 1209107573, 1123193011, 1678938291, 1110548597, 1672585333, 1771234945, 1861412488, 667833232, 1221461109, 1422807686, 1808686216, 1175330933, 1693327470, 1819171850, 1907255888],
  #[622183816, 1205193864, 1183748276, 1599375028, 1383449670, 1756752008, 1758849153, 1849026696, 655738248, 1223590580, 1185845428, 1697550502, 1402324038, 1810811984, 1813375105, 1901455496, 655766920, 1223852723, 1186107571, 1697812638, 1402352710, 1811070032, 1813407361, 1901487752, 733332550, 1637204110, 1557025414, 1920322696, 1536541766, 1924029520, 1926707329, 1929033864],
  #[617991297, 1198902408, 1198902401, 1603540660, 1379257354, 1752557704, 1752557697, 1844832385, 651543937, 1223609480, 1223609473, 1697572993, 1404421134, 1794041992, 1794041985, 1882122369, 651572609, 1223867528, 1223867521, 1697834625, 1404449806, 1794303624, 1794303617, 1882384001, 733332865, 1557027976, 1557027969, 1898863745, 1538638862, 1907252304, 1907252241, 1930901633],
  #[624280961, 1207291016, 1207291009, 1605637812, 1385546766, 1760946312, 1760946305, 1851123841, 657835393, 1236632244, 1236635828, 1710588582, 1406518286, 1815472264, 1815472257, 1903552641, 657864065, 1236665011, 1236668595, 1710621342, 1406546958, 1815504520, 1815504513, 1903584897, 735429646, 1639301262, 1639301766, 1922419841, 1540736014, 1928804488, 1928804481, 1932998785],
  #[625892362, 1114539124, 1114510389, 1670571649, 1114743349, 1670309954, 1670277642, 1856924170, 636378122, 1118733428, 1118704693, 1773038097, 1179755061, 1676575860, 1676547125, 1863215626, 636607505, 1118995123, 1179522101, 1676837555, 1118937653, 1773267466, 1676780085, 1863445009, 669929866, 1424904278, 1181619253, 1813109889, 1181852213, 1812880450, 1695421486, 1909352970],
  #[636865616, 1179550836, 1119228083, 1677070515, 1119199348, 1677041780, 1773529154, 1863706704, 669959042, 1181647988, 1424933398, 1813367944, 1182113908, 1695450214, 1812909066, 1909385282, 670217601, 1181909683, 1182142643, 1695711902, 1425191950, 1813396560, 1813167121, 1909646977, 737038422, 1559122006, 1559151126, 1926413441, 1559409678, 1926155330, 1926126602, 1935264266],
  #[628477008, 1209388112, 1125519539, 1672898184, 1125490804, 1672865872, 1769334850, 1859512400, 655281232, 1226146932, 1401867393, 1796139088, 1188405364, 1700110452, 1798236226, 1884219472, 655539336, 1226179251, 1188434099, 1700139187, 1402125378, 1796400776, 1798497921, 1884481160, 737526448, 1559125072, 1561707142, 1901190280, 1561736262, 1900960848, 1909349386, 1937193040],
  #[638962768, 1211466868, 1129713843, 1681264819, 1129685108, 1681236084, 1775626306, 1865803856, 672514960, 1228244084, 1427489414, 1815465096, 1192599668, 1702207590, 1821756426, 1911941200, 672544136, 1228276403, 1192628403, 1702236318, 1427518534, 1815493712, 1821785105, 1911973512, 739623558, 1641398358, 1563804294, 1928739976, 1563833414, 1928711248, 1935002634, 1939290192]
]

private def extensions7Page14 : Array (Array ℕ) := #[
  #[640859265, 1213381768, 1213381761, 1681958821, 1387445258, 1777526408, 1777526401, 1866508197, 693001345, 1450073224, 1450073217, 1831605669, 1452170250, 1829569445, 1829573029, 1941104257, 647150721, 1219673224, 1219673217, 1691543169, 1395833866, 1788012168, 1788012161, 1876092545, 726555777, 1525570696, 1525570689, 1882086529, 1527667722, 1884183632, 1884183569, 1943201409],
  #[647380097, 1219902600, 1219902593, 1691772545, 1396063242, 1788241544, 1788241537, 1876321921, 726584449, 1525599368, 1525599361, 1882115201, 1527696394, 1884212304, 1884212241, 1943430785, 674411905, 1238532787, 1238536371, 1712489118, 1429386254, 1823652944, 1823652881, 1913841281, 741520398, 1643294862, 1643295366, 1930607745, 1567798286, 1936899152, 1936899089, 1945785985],
  #[649247873, 1221770376, 1221770369, 1693640321, 1397931018, 1790109320, 1790109313, 1878189697, 732847233, 1536056456, 1536056449, 1890475137, 1538153482, 1892572240, 1892572177, 1943230081, 657636481, 1228061832, 1228061825, 1702028929, 1406319626, 1800595080, 1800595073, 1886578305, 739423617, 1563548808, 1563548801, 1903287425, 1565701134, 1911675984, 1911675921, 1945298561],
  #[657865857, 1228291208, 1228291201, 1702258305, 1406549002, 1800824456, 1800824449, 1886807681, 739652993, 1563806856, 1563806849, 1903545473, 1565930510, 1911934032, 1911933969, 1945527937, 676509057, 1240629939, 1240633523, 1714586270, 1431483406, 1825750096, 1825750033, 1915938433, 743617550, 1645392014, 1645392518, 1932704897, 1569895438, 1938996304, 1938996241, 1947395713],
  #[677424357, 681618661, 681848037, 713075941, 682106085, 713104613, 713362661, 744531758, 682515466, 1434496299, 1434725675, 1507896619, 1434983723, 1507925291, 1508183339, 1646307118, 682744842, 1434496236, 1434725612, 1507896556, 1434983660, 1507925228, 1508183276, 1646307566, 713972746, 1508793424, 1508793361, 1866509660, 1508793354, 1866538332, 1866796380, 1939909980],
  #[683002890, 1434496229, 1434725605, 1507896549, 1434983653, 1507925221, 1508183269, 1646308070, 714001418, 1508822096, 1508822033, 1866509597, 1508822026, 1866538269, 1866796317, 1939909917, 714259466, 1509080144, 1509080081, 1866509541, 1509080074, 1866538213, 1866796261, 1939909861, 745427030, 1647202390, 1647202838, 1940806785, 1647203342, 1940806722, 1940806666, 1949832421],
  #[684612618, 1437490256, 1437490193, 1616947109, 1437490186, 1616975781, 1617233829, 1646307125, 688806922, 1443781712, 1443781649, 1829657729, 1443781642, 1829657666, 1829657610, 1939908398, 716069898, 1510890576, 1510890513, 1869503617, 1510890506, 1869503554, 1869503498, 1951292426, 720264202, 1517182032, 1517181969, 1875795073, 1517181962, 1875795010, 1875794954, 1953389578],
  #[689323018, 1444297808, 1444297745, 1830173825, 1444297738, 1830173762, 1830173706, 1939909406, 722390026, 1519307856, 1519307793, 1877920897, 1519307786, 1877920834, 1877920778, 1955515402, 720780298, 1517698128, 1517698065, 1876311169, 1517698058, 1876311106, 1876311050, 1953905674, 747524182, 1649299542, 1649299990, 1942903937, 1649300494, 1942903874, 1942903818, 1958332938],
  #[691391498, 1446366288, 1446366225, 1832242305, 1446366218, 1832242242, 1832242186, 1939909532, 724945930, 1521863760, 1521863697, 1880476801, 1521863690, 1880476738, 1880476682, 1953393162, 724974602, 1521892432, 1521892369, 1880505473, 1521892362, 1880505410, 1880505354, 1953622538, 741235722, 1567513680, 1567513617, 1913543809, 1567513610, 1913543746, 1913543690, 1959681034],
  #[695585802, 1454754896, 1454754833, 1834227100, 1454754826, 1834230684, 1834262940, 1949570278, 729140234, 1530252368, 1530252305, 1886768257, 1530252298, 1886768194, 1886768138, 1958071306, 729168906, 1530281040, 1530280977, 1886796929, 1530280970, 1886796866, 1886796810, 1958099978, 750108758, 1651884118, 1651884566, 1945488513, 1651885070, 1945488450, 1945488394, 1962358794],
  #[730749962, 1531862096, 1531862033, 1888377985, 1531862026, 1888377922, 1888377866, 1955490314, 734944266, 1540250704, 1540250641, 1894669441, 1540250634, 1894669378, 1894669322, 1957587466, 735173642, 1540480080, 1540480017, 1894898817, 1540480010, 1894898754, 1894898698, 1957816842, 743332874, 1569610832, 1569610769, 1915640961, 1569610762, 1915640898, 1915640842, 1961778186],
  #[735431690, 1540738128, 1540738065, 1895156865, 1540738058, 1895156802, 1895156746, 1958078474, 743361546, 1569639504, 1569639441, 1915669633, 1569639434, 1915669570, 1915669514, 1961806858, 743619594, 1569897552, 1569897489, 1915927681, 1569897482, 1915927618, 1915927562, 1962064906, 751718486, 1653493846, 1653494294, 1947098241, 1653494798, 1947098178, 1947098122, 1963875338],
  #[847292325, 851486629, 851719596, 916498341, 852002725, 1298179893, 917014437, 1321248565, 852235692, 916562853, 1298412916, 1321481588, 917078949, 1321313077, 1321546100, 1734387502, 852526997, 1298187957, 917538709, 1321256629, 1298712117, 1965074222, 1321780789, 1968802444, 917603221, 1321321141, 1321611634, 1734395566, 1321845301, 1968736924, 1734919726, 1970963100],
  #[852759964, 917771676, 1298420980, 1321489652, 917836188, 1321378611, 1321554164, 1734628582, 1298945140, 1322013812, 1965307238, 1968773317, 1322078324, 1735152742, 1968707797, 1970933973, 917668755, 1321386675, 1321619698, 1734396574, 1321910835, 1968735916, 1734920734, 1970897580, 1322143858, 1735153750, 1968706789, 1970868453, 1734986254, 1970833068, 1970803941, 1972901093],
  #[849389477, 853583781, 878982572, 918595493, 879412099, 1300277045, 1093175205, 1323345717, 879498668, 918660005, 1321481644, 1352938868, 1093239717, 1323410229, 1736484654, 1738581806, 879928195, 1300285109, 1093699477, 1323353781, 1321911171, 1967171374, 1737824454, 1973462830, 1093763989, 1323418293, 1736492718, 1738589870, 1737832518, 1973527342, 1977095397, 1979360024],
  #[854923672, 930354588, 1301616880, 1339299060, 919935384, 1338155827, 1324685552, 1742016742, 1301624944, 1339307124, 1968511174, 1981227800, 1324693616, 1742024806, 1974802630, 1983562392, 919999896, 1338163891, 1324750064, 1740688030, 1353368115, 1979913445, 1739921606, 1983394917, 1324758128, 1742090326, 1974867142, 1983554328, 1739929670, 1983386853, 1979192549, 1985484005]
]

private def extensions7Page15 : Array (Array ℕ) := #[
  #[857084314, 899859347, 1090561957, 1094756261, 900383619, 1381245747, 1095272357, 1461757749, 1090626469, 1094820773, 1734387509, 1738581813, 1095336869, 1461822261, 1739097909, 1835050798, 922096026, 1338164115, 1328943346, 1744179414, 1338688387, 1979783413, 1744180422, 1987757578, 1328951410, 1744187478, 1976963286, 1989616408, 1744188486, 1987756570, 1989608218, 1991950874],
  #[859181466, 932452762, 1303777522, 1341397234, 932518296, 1383342899, 1341462768, 1756632294, 1303785586, 1341405298, 1970671830, 1983333016, 1341470832, 1756640358, 1983332890, 1993818650, 924193178, 1365426867, 1331040498, 1746276566, 1365951027, 1994572446, 1746277574, 1998243338, 1331048562, 1746284630, 1979060438, 2000102168, 1746285638, 1998242330, 2000093978, 2002436634],
  #[859904413, 864098717, 1304500469, 1306597621, 864557469, 924916125, 1307056373, 1331763445, 1304508533, 1306605685, 1965074229, 1967171381, 1307064437, 1331771509, 1967687477, 1979783406, 865080733, 924980637, 1307579637, 1331827957, 925503901, 1375814515, 1332351221, 1746999534, 1307587701, 1331836021, 1968211637, 1979847918, 1332359285, 1747007598, 1980371182, 1994609308],
  #[865342876, 925013404, 1307841780, 1331860724, 925536668, 1375818547, 1332383988, 1747000038, 1307849844, 1331868788, 1968473780, 1979880678, 1332392052, 1747008102, 1980403942, 1994605213, 926060954, 1375883955, 1332908274, 1747065558, 1376408115, 2002862942, 1747589830, 2006460173, 1332916338, 1747073622, 1980928214, 1994597149, 1747597894, 2006459165, 1995113245, 2008556317],
  #[863253900, 893564300, 1312036084, 1343493364, 894087564, 1105271197, 1343557876, 1472272629, 1307850124, 1335112820, 1968540812, 1973462837, 1335177332, 1750348902, 1973978933, 1987528202, 894611850, 1105335709, 1343623410, 1472337141, 1105858973, 1746999541, 1472860405, 1839274222, 1335242866, 1750349910, 1974503093, 1987520012, 1750415430, 2010579612, 1987511948, 2012907148],
  #[867448204, 928265612, 1314133236, 1345590516, 928330124, 1379149617, 1345655028, 1754535142, 1309946996, 1337209972, 1970635444, 1983132774, 1337274484, 1752446054, 1983197286, 1998013962, 928395658, 1379157681, 1345720562, 1754536150, 1379223089, 2006198030, 1754601670, 2014774924, 1337340018, 1752447062, 1983262806, 1998005772, 1752512582, 2016871068, 1997997708, 2019198604],
  #[869537180, 934548892, 1314133404, 1347687668, 934613404, 1383343011, 1347752180, 1758729446, 1314141580, 1347695732, 1970733724, 1979130648, 1347760244, 1758737510, 1979122458, 1991721498, 934678938, 1383351187, 1347817714, 1758730454, 1383416707, 1994580636, 1758795974, 2012677772, 1347825778, 1758738518, 1979122332, 1991713308, 1758804038, 2012676764, 1991705244, 2021065372],
  #[871634332, 936646044, 1316230388, 1349784820, 936710556, 1385440051, 1349849332, 1760826598, 1316238452, 1349792884, 1972638950, 1985221862, 1349857396, 1760834662, 1985286374, 2002207258, 936776090, 1385448115, 1349914866, 1760827606, 1385513523, 2008294174, 1760893126, 2018969228, 1349922930, 1760835670, 1985351894, 2002199068, 1760901190, 2018968220, 2002191004, 2023162524],
  #[876652453, 880846757, 881079724, 939567013, 1055426469, 1323345829, 1101355416, 1354802997, 1055659436, 1101122449, 1323578796, 1355036020, 1659470757, 1761650478, 1761883494, 1778427694, 882026369, 1388594869, 1116768149, 1390692021, 1324525441, 1973462956, 1743083760, 1986045742, 1102152597, 1469153973, 1743880885, 1782856022, 1762829838, 2024899246, 2027427045, 2029700744],
  #[882259336, 1117001116, 1388369140, 1390466292, 1102385564, 1744113908, 1469386996, 1782623006, 1324758408, 1742850737, 1973695909, 1986278758, 1763062854, 2027456172, 2025132262, 2029671617, 940746625, 1391855281, 1391629552, 1801505438, 1355982385, 1987225102, 1783800350, 2031650476, 1356215408, 1784033366, 1987458118, 2031621349, 1779607054, 2029553324, 2029524197, 2033718501],
  #[884117914, 1044424613, 1134602149, 1138796453, 1044940709, 1145117603, 1139312549, 1495312181, 1134666668, 1138860972, 1736717733, 1761650485, 1139377068, 1495376756, 1762166581, 1851828014, 888312218, 1108358541, 1328714138, 1764921558, 1108423053, 1750086773, 1764922566, 2034280238, 1358311538, 1477457013, 1976664757, 2026996405, 1477521525, 1842361454, 2027004469, 2038089226],
  #[888549770, 1108612508, 1358074098, 1477711092, 1108677020, 1750340852, 1477775604, 1842615526, 1328951690, 1765158998, 1976862388, 2027194036, 1765160006, 2034344806, 2027202100, 2038059546, 944935322, 1393722035, 1360171250, 1781698774, 1393730099, 2010284702, 1781699782, 2040186378, 1360408690, 1781936214, 1989316822, 2042253976, 1781937222, 2040156698, 2042253850, 2044351002],
  #[886452618, 1057007525, 1161865125, 1163962277, 1057523621, 1461757861, 1164478373, 1509992245, 1326854538, 1661051813, 1738814885, 1778427701, 1661567909, 1851828021, 1778943797, 1868605230, 943075722, 1391855505, 1419120882, 1804996822, 1391863681, 1987241482, 1804997830, 2044765998, 1360408970, 1786130518, 1989554577, 2048058561, 1786131526, 2050155034, 2048574986, 2052769290],
  #[890646922, 1127486876, 1408635122, 1490294004, 1127551388, 1758729460, 1490358516, 1848906982, 1331048842, 1767256150, 1979068817, 2029413569, 1767257158, 2037801498, 2029412561, 2054637066, 947270026, 1396049585, 1421218034, 1807093974, 1396057649, 2012612238, 1807094982, 2056963594, 1362505842, 1788227670, 1991651414, 2059060872, 1788228678, 2061157898, 2059060746, 2063255050],
  #[892514698, 1120933277, 1410502898, 1483740405, 1120997789, 1608558837, 1483804917, 1619044597, 1332916618, 1749171089, 1980936593, 1986045749, 1749695361, 2034280245, 1986561845, 2044766005, 896709002, 1125127581, 1412600050, 1485837557, 1125192093, 1754273013, 1485902069, 1846547694, 1337110922, 1769123926, 1983033745, 2031126197, 1769124934, 2039698954, 2031134261, 2056476170],
  #[896938378, 1125389724, 1412829426, 1486099700, 1125454236, 1754535156, 1486164212, 1846809830, 1337340298, 1769353302, 1983263121, 2031388340, 1769354310, 2039957002, 2031396404, 2056734218, 949137802, 1397917361, 1423085810, 1808961750, 1397925425, 2014480014, 1808962758, 2064836106, 1364373618, 1790095446, 1993519190, 2067420808, 1790096454, 2069517834, 2067420682, 2071614986]
]

private def extensions7Page16 : Array (Array ℕ) := #[
  #[898803585, 1112806812, 1112573845, 1216628629, 1098191260, 1742016756, 1467289844, 1782623132, 1097958293, 1467056821, 1741783733, 1782856085, 1765095809, 2026996398, 2027229414, 2048087233, 902997889, 1400243889, 1118865301, 1481672373, 1341302657, 1982870645, 1773314590, 2031126190, 1104249749, 1471251125, 1745978037, 1838252718, 1766960008, 2029093550, 2041766097, 2058572993],
  #[903230856, 1119098268, 1400018160, 1481905396, 1104482716, 1746211060, 1471484148, 1838485734, 1341535624, 1773547606, 1983161908, 2031359206, 1767192961, 2041995928, 2029326566, 2058831496, 951232385, 1402341041, 1402115312, 1811055262, 1368565297, 1997710862, 1796383262, 2067162760, 1368798320, 1796616278, 1997943878, 2066932929, 1792189966, 2073223832, 2073452753, 2075808961],
  #[905089434, 1071789453, 1343394202, 1475613940, 1072312717, 1667316109, 1475678452, 1842615540, 1343631754, 1475359861, 1974570125, 2024899253, 1475424373, 1842361461, 2024907317, 2050183706, 909283738, 1110455693, 1347588506, 1771213014, 1110520205, 1752183925, 1771214022, 2039670282, 1370894450, 1479554165, 1978761909, 2029093557, 1479618677, 1844458606, 2029101621, 2060669466],
  #[909521290, 1110709660, 1370657010, 1479808244, 1110774172, 1752438004, 1479872756, 1844712678, 1347826058, 1771450454, 1978959540, 2029291188, 1771451462, 2039898650, 2029299252, 2060928522, 955421082, 1404207795, 1372754162, 1794281686, 1404215859, 2016576158, 1794282694, 2069259786, 1372991602, 1794519126, 1999802582, 2073252504, 1794520134, 2069029402, 2073252378, 2077905434],
  #[907424138, 1123292572, 1412829594, 1488196852, 1123357084, 1756632308, 1488261364, 1848906996, 1345728906, 1771321745, 1983275217, 2029471368, 1771387265, 2037859850, 2029471242, 2052539914, 953561482, 1402341265, 1425412338, 1813385430, 1402349441, 1997727242, 1813386438, 2056447498, 1372991882, 1798713430, 2000040337, 2058544321, 1798714438, 2060640794, 2058543313, 2079802890],
  #[911618442, 1129584028, 1414926578, 1492391156, 1129648540, 1760826612, 1492455668, 1851004134, 1349923210, 1775644758, 1985250996, 2033456358, 1775645766, 2044092954, 2033520870, 2063025674, 957755786, 1406535345, 1427509490, 1815482582, 1406543409, 2018903694, 1815483590, 2071356938, 1375088754, 1800810582, 2002137174, 2075550913, 1800811590, 2077647386, 2075608586, 2081900042],
  #[959611795, 1416790931, 1416794522, 1684055973, 1416799107, 1835050917, 1684572069, 1868605349, 1416802698, 1684805029, 1835283877, 1868838309, 1684636581, 1868669861, 1868902821, 1950394158, 961708947, 1420985235, 1420988826, 1817346718, 1420993411, 1991434778, 1817354782, 2052253194, 1420997002, 1817358422, 1991434323, 2052252739, 1817355790, 2052252186, 2052251731, 2083709011],
  #[961938323, 1421214611, 1421218202, 1817576094, 1421222787, 1991664154, 1817584158, 2052482570, 1421226378, 1817587798, 1991663699, 2052482115, 1817585166, 2052481562, 2052481107, 2083938387, 968000403, 1429373619, 1429377266, 1823638174, 1429381683, 2020770462, 1823646238, 2079516170, 1429385330, 1823649878, 2020774102, 2079515715, 1823647246, 2079515162, 2079514707, 2086293587],
  #[963806099, 1423082387, 1423085978, 1819443870, 1423090563, 1993531930, 1819451934, 2054350346, 1423094154, 1819455574, 1993531475, 2054349891, 1819452942, 2054349338, 2054348883, 2083737683, 965903251, 1427276691, 1427280282, 1821541022, 1427284867, 2001920538, 1821549086, 2062738954, 1427288458, 1821552726, 2001920083, 2062738499, 1821550094, 2062737946, 2062737491, 2085806163],
  #[966132627, 1427506067, 1427509658, 1821770398, 1427514243, 2002149914, 1821778462, 2062968330, 1427517834, 1821782102, 2002149459, 2062967875, 1821779470, 2062967322, 2062966867, 2086035539, 970097555, 1431470771, 1431474418, 1825735326, 1431478835, 2022867614, 1825743390, 2081613322, 1431482482, 1825747030, 2022871254, 2081612867, 1825744398, 2081612314, 2081611859, 2087903315],
  #[1047921555, 1063298981, 1150585242, 1168156581, 1150630273, 1465952165, 1502941491, 1512089397, 1064112549, 1670138762, 1466765733, 1780524853, 1168970149, 1781338421, 1512902965, 1870702382, 1142293395, 1476577169, 1743014810, 1784957850, 1743375233, 2025891756, 1988659445, 2046863150, 1477362058, 1857405014, 2026705324, 2088806190, 1785318273, 2089619758, 2047676718, 2092613715],
  #[1050018707, 1148471185, 1154779546, 1500809458, 1154824577, 1771376947, 1505038643, 1861554462, 1148567946, 1769324658, 1771349808, 2039777494, 1500854321, 2039822350, 1861527302, 2094481491, 1144390547, 1498809011, 1767244467, 1855324830, 1767257200, 2037777054, 2041909534, 2096576522, 1498821744, 1859502166, 2037789766, 2098669313, 1855337542, 2098905171, 2096808019, 2101002323],
  #[1051989404, 1156847004, 1156876698, 1504974236, 1156911523, 1773409524, 1505038755, 1863587046, 1156948868, 1773518962, 1773511220, 2041845155, 1505076100, 2041947040, 1863688742, 2092384339, 1156973459, 1505100691, 1773535923, 1863713438, 1773484081, 2041971610, 2041909660, 2092381252, 1505083786, 1863696470, 2041954705, 2092376611, 1863661582, 2092372250, 2092368540, 2102854300],
  #[1054086556, 1158944156, 1158973850, 1507071220, 1159008675, 1775506676, 1507135795, 1865684198, 1159046020, 1775616114, 1775608372, 2043942118, 1507172916, 2044043814, 1865785894, 2100772947, 1159070611, 1507197619, 1775633075, 1865810590, 1775581233, 2044068510, 2044006686, 2100769860, 1507180658, 1865793622, 2044051542, 2100765219, 1865758734, 2100760858, 2100757148, 2104951452],
  #[1059104677, 1065396133, 1065638298, 1170253733, 1065913251, 1468049317, 1170770851, 1514186549, 1066209708, 1673634725, 1468862892, 1784719157, 1171067308, 1785532788, 1515000180, 1872799534, 1066509189, 1469219731, 1674618757, 1784961266, 1469162373, 2023794604, 1785018736, 2048960302, 1171366789, 1785614450, 1785831989, 2089049244, 1515299381, 2050073134, 1873912366, 2107277980],
  #[1066669468, 1171527068, 1469322652, 1515459828, 1674908060, 1785992436, 1785236275, 1874072806, 1468944778, 1784858289, 2024608165, 2050233574, 1785317937, 2089405509, 2049773926, 2107257925, 1171424147, 1515356851, 1785889459, 1873969822, 1786131568, 2050130590, 2089323749, 2107220524, 1515081842, 1873694806, 2049855574, 2107183459, 1873398286, 2107149082, 2107118821, 2109215973]
]

private def extensions7Page17 : Array (Array ℕ) := #[
  #[1061201829, 1067493285, 1166059429, 1172350885, 1463855013, 1470146469, 1512089509, 1516283701, 1465267592, 1675731877, 1782622005, 1786816309, 1689063845, 1853925173, 1872799541, 1874896686, 1167472008, 1489160081, 1804767635, 1816189170, 1784034416, 2027988908, 2047380709, 2051057454, 1513502088, 1862452913, 2048275841, 2090903342, 1874211952, 2105583406, 2109777710, 2111874862],
  #[1068905864, 1190401436, 1490294172, 1528042740, 1677015432, 1798575348, 1863587060, 1884558566, 1471559048, 1797441201, 2029401473, 2060719334, 1855337584, 2097335379, 2106995782, 2115454600, 1173763464, 1526908593, 1817576115, 1905656478, 1788228720, 2059585166, 2092315718, 2117781128, 1517696112, 1883424398, 2052469830, 2117604581, 1876309062, 2114131173, 2113287238, 2119701733],
  #[1070773640, 1183847837, 1483740573, 1523586293, 1596492189, 1610655989, 1621141749, 1623238901, 1473426824, 1757559697, 1986047261, 1990240053, 1841970056, 2036377397, 2048960309, 2051057461, 1074967944, 1188042141, 1487934877, 1525683445, 1672559496, 1794118901, 1861227765, 1882199278, 1479718280, 1797405585, 2029116552, 2058360046, 1859302512, 2098205934, 2106696245, 2117293704],
  #[1075197320, 1188304284, 1488197020, 1525945588, 1672821128, 1794381044, 1861489908, 1882461414, 1479947656, 1797437841, 2029374600, 2058622182, 1859531888, 2098468070, 2106958388, 2117551752, 1175631240, 1537365681, 1819443891, 1907524254, 1790096496, 2067945102, 2094183494, 2121459336, 1519563888, 1891784334, 2054337606, 2124043912, 1878176838, 2124568206, 2115155014, 2128238216],
  #[1077155228, 1177818524, 1214305692, 1218499996, 1664422300, 1744874396, 1780525980, 1786817436, 1215419784, 1553040053, 1801504437, 1805698741, 1781640072, 2040673397, 2089052828, 2090903349, 1177957768, 1541457589, 1551943349, 1554040501, 1745988488, 1999639797, 2041582837, 2058360053, 1219614088, 1555137205, 1806795445, 1895876270, 1787931528, 2057450613, 2092016181, 2128660142],
  #[1079252380, 1182012828, 1481905564, 1521751284, 1666519452, 1792283892, 1855263132, 1880364262, 1482044808, 1812121265, 2031359395, 2056525030, 1855273352, 2096370918, 2106921379, 2117342438, 1182152072, 1561494195, 1813152435, 1901232798, 1792423024, 2073199262, 2096510022, 2123785864, 1521890416, 1900201614, 2056664134, 2132214428, 1880503366, 2123653788, 2117481542, 2134540956],
  #[1081349532, 1186207132, 1486099868, 1525945756, 1679102364, 1796478196, 1861554588, 1884558580, 1486239112, 1812117905, 2031389852, 2058622371, 1861564808, 2095243932, 2107048604, 2111874869, 1186346376, 1561494419, 1813156243, 1909850782, 1796617328, 2073199514, 2096512010, 2117265032, 1526085000, 1909737102, 2058761601, 2128660149, 1884697712, 2116215452, 2112987701, 2136408732],
  #[1083446684, 1192498588, 1492391324, 1530139892, 1681199516, 1800672500, 1865684212, 1886655718, 1492530568, 1821656753, 2033487004, 2062816486, 1865823344, 2100565222, 2108953830, 2119439590, 1192637832, 1565917875, 1821770419, 1911947934, 1800811632, 2077622942, 2100704326, 2127980168, 1530279024, 1911834254, 2062955590, 2134311580, 1886794822, 2127848092, 2119578694, 2138505884],
  #[1194218888, 1544422069, 1579202741, 1581299893, 1747856264, 1995183413, 2009118005, 2011215157, 1198413192, 1546519221, 1613502645, 1628182709, 1752050568, 1997280565, 2039223605, 2056000821, 1198642568, 1546748597, 1613764277, 1628444341, 1752279944, 1997542645, 2039485685, 2056262901, 1221481864, 1557004981, 1808663221, 1898840750, 1789799304, 2065810549, 2093883957, 2131624622],
  #[1198900616, 1547010740, 1614026420, 1628706484, 1752541576, 1997804788, 2039747828, 2056525044, 1221510536, 1557037748, 1808695988, 1898873510, 1789831560, 2065814644, 2093916724, 2131657382, 1221768584, 1557299891, 1808958131, 1899135646, 1790093192, 2065847411, 2094178867, 2131919518, 1531860080, 1919011470, 2064536646, 2140036232, 1888375878, 2141309582, 2121159750, 2144979592],
  #[1199687053, 1203881357, 1608570772, 1610667924, 1609384333, 1755425165, 2035108877, 2036391124, 1204573076, 1224852877, 1756109716, 1795955604, 1611481485, 1795271053, 2037206029, 2095846709, 1204835219, 1224881549, 1756371859, 1796217747, 1611739533, 1795303309, 2037464077, 2096108789, 1533133941, 1535231093, 1993220661, 2065810542, 1626218613, 1889649774, 2054038069, 2122433646],
  #[1205192072, 1533825716, 1611958164, 1625462452, 1756735880, 1992463604, 2037681364, 2053281012, 1225687956, 1535922868, 1796116884, 1890341542, 1796581768, 2066502310, 2096472628, 2123125414, 1225950099, 1536185011, 1796379027, 1890603678, 1796614024, 2066764446, 2096505395, 2123387550, 1536541808, 1924008534, 2067121222, 2141310093, 1890960454, 2142002260, 2123744326, 2146973837],
  #[1203094920, 1547010964, 1614055316, 1630803636, 1754638728, 1997806804, 2039778516, 2060719348, 1224066440, 1559593652, 1811251892, 1901429428, 1794484616, 2073310324, 2098571649, 2116818229, 1224095112, 1559626419, 1811284659, 1901462195, 1794516872, 2073314419, 2098603905, 2117080309, 1536542088, 1926510734, 2067121537, 2131624629, 1893057648, 2122433653, 2114855477, 2149005448],
  #[1207289224, 1549107892, 1616123572, 1632900788, 1760930184, 2001999092, 2043942132, 2062816500, 1228260744, 1563787956, 1815446196, 1903526566, 1800776072, 2075493030, 2100666932, 2134213286, 1228289416, 1563820723, 1815478963, 1903559326, 1800808328, 2075525790, 2100699699, 2134246046, 1540736112, 1928607886, 2071315526, 2144717960, 1895154758, 2146711694, 2127938630, 2151102600],
  #[1230144403, 1551008659, 1686153125, 1690347429, 1686966693, 1837148069, 1870702501, 1874896805, 1551021448, 1695290789, 1837961637, 1879840165, 1691160997, 1879155621, 1875710373, 1952491310, 1232241555, 1555202963, 1806864787, 1905427123, 1806870408, 2057460819, 2092097619, 2111874988, 1555215752, 1909214090, 2058247304, 2116818348, 1905439856, 2116133804, 2112688556, 2152915027],
  #[1232470931, 1555432339, 1807094163, 1905656499, 1807099784, 2057489491, 2092326995, 2111874981, 1555445128, 1909217674, 2058275976, 2116818341, 1905669232, 2116133797, 2112688549, 2153144403, 1238533011, 1567785651, 1823638195, 1913815710, 1823650928, 2079490718, 2102559390, 2136113822, 1567798384, 1936896086, 2079503430, 2148711560, 1913828422, 2148699219, 2136126534, 2155499603]
]

private def extensions7Page18 : Array (Array ℕ) := #[
  #[1234338707, 1557300115, 1808961939, 1907524275, 1808967560, 2065849427, 2094194771, 2115167880, 1557312904, 1925991306, 2066635912, 2123259016, 1907537008, 2122472531, 2115166291, 2152943699, 1236435859, 1563591571, 1815253395, 1911718579, 1815259016, 2075155539, 2100486227, 2119177461, 1563604360, 1934798934, 2075309441, 2133951157, 1911731312, 2133865589, 2119279157, 2155012179],
  #[1236665235, 1563820947, 1815482771, 1911947955, 1815488392, 2075413587, 2100715603, 2119439604, 1563833736, 1935028310, 2075538817, 2134213300, 1911960688, 2134127732, 2119541300, 2155241555, 1240630163, 1569882803, 1825735347, 1915912862, 1825748080, 2081587870, 2104656542, 2138210974, 1569895536, 1938993238, 2081600582, 2150808712, 1915925574, 2150796371, 2138223686, 2157109331],
  #[1570846837, 1572943989, 2002858805, 2004955957, 1573402741, 1583429749, 2005414709, 2013344565, 1573660789, 1583458421, 2005672757, 2013373237, 1583974517, 1633761397, 2013889333, 2063676213, 1573922421, 1583490677, 2005934837, 2013405941, 1584006773, 1633764981, 2013922037, 2063680245, 1584268405, 1633797237, 2014184117, 2063712949, 1634320501, 1916876910, 2064237109, 2139175022],
  #[1574184564, 1583523444, 2006196980, 2013438708, 1584039540, 1633769076, 2013954804, 2063684340, 1584301172, 1633801332, 2014216884, 2063717044, 1634324596, 1916877414, 2064241204, 2139175526, 1584563315, 1633834099, 2014479027, 2063749811, 1634357363, 1916881502, 2064273971, 2139179614, 1634619506, 1916914262, 2064536114, 2139212374, 1917438534, 2158049614, 2139736646, 2161649421],
  #[1574184844, 1586767476, 2006199500, 2016682740, 1586824820, 1637099124, 2016740084, 2069111540, 1586857076, 1637102708, 2016772788, 2069115572, 1637167220, 1920214644, 2069180980, 2120299317, 1586889843, 1637106803, 2016805555, 2069119667, 1637171315, 1920215155, 2069185075, 2120303349, 1637204082, 1920219250, 2069217842, 2120336053, 1920284784, 2139175029, 2120860213, 2163672268],
  #[1576281716, 1588864628, 2008294132, 2018779892, 1588921972, 1639196276, 2018837236, 2071208692, 1588954228, 1639199860, 2018869940, 2071212724, 1639264372, 1922311782, 2071278132, 2144609894, 1588986995, 1639203955, 2018902707, 2071216819, 1639268467, 1922312286, 2071282227, 2144610398, 1639301234, 1922316374, 2071314994, 2144614486, 1922381894, 2161387278, 2144680006, 2165769420],
  #[1578272139, 1602377099, 1839273893, 1843468197, 1602900363, 1692473253, 1843926949, 1877022629, 1603162506, 1692505509, 1844188581, 1877054885, 1693028773, 1887515557, 1877578149, 1954617134, 1582466443, 1629640075, 2012384395, 2059558027, 1630163339, 1906396043, 2060082187, 2114000812, 1630425482, 1906428810, 2060344330, 2114033068, 1906953096, 2120299436, 2114556332, 2167595147],
  #[1582695819, 1629668747, 2012613771, 2059586699, 1630192011, 1906399627, 2060110859, 2114000805, 1630454154, 1906432394, 2060373002, 2114033061, 1906956680, 2120299429, 2114556325, 2167824523, 1590854771, 1643283571, 2020770483, 2079490739, 1643290739, 1930593374, 2079498803, 2148697182, 1643294834, 1930593878, 2079502898, 2148697686, 1930602054, 2163377358, 2148705862, 2170179723],
  #[1584563595, 1635931531, 2014481547, 2067946635, 1636454795, 1924301939, 2068470795, 2125472501, 1636716938, 1924302450, 2068732938, 2125476533, 1924310640, 2142250613, 2125541941, 2167623819, 1588757899, 1641186419, 2018675851, 2077393587, 1641193587, 1928496243, 2077401651, 2127569653, 1641197682, 1928496754, 2077405746, 2127573685, 1928504944, 2144347765, 2127639093, 2169692299],
  #[1588987275, 1641415795, 2018905227, 2077622963, 1641422963, 1928725619, 2077631027, 2127831796, 1641427058, 1928726130, 2077635122, 2127835828, 1928734320, 2144609908, 2127901236, 2169921675, 1592951923, 1645380723, 2022867635, 2081587891, 1645387891, 1932690526, 2081595955, 2150794334, 1645391986, 1932691030, 2081600050, 2150794838, 1932699206, 2165474510, 2150803014, 2171789451],
  #[1593878437, 1598072741, 1619044261, 1623238565, 1598588837, 1625364389, 1623754661, 1648404277, 1598968202, 1699485093, 1848382885, 1884034469, 1699549605, 1892426661, 1884098981, 1942005550, 1619939722, 1847708554, 2044767461, 2051058917, 1848232840, 2053184741, 2051575013, 2082514734, 1624134026, 1883360138, 2051955722, 2111876451, 1883884424, 2114002275, 2112392547, 2151720750],
  #[1599484298, 1700009379, 1848907171, 1884558755, 1700073891, 1892950947, 1884623267, 1942006558, 1626259850, 1891752330, 2054081546, 2114899080, 1892276616, 2125210533, 2114898954, 2166400870, 1624650122, 1883424650, 2052471818, 2111876325, 1883948936, 2114002149, 2112392421, 2151721758, 1649299570, 1942900822, 2083410006, 2152616022, 1942901830, 2167296142, 2152617030, 2174227685],
  #[1601552778, 1697912220, 1846810012, 1882461596, 1697976732, 1890853788, 1882526108, 1942006684, 1628815754, 1900198282, 2056637450, 2117454984, 1900722568, 2123637667, 2117454858, 2151720757, 1628844426, 1900201866, 2056666122, 2117483656, 1900726152, 2123637660, 2117483530, 2151721205, 1643008394, 1936609394, 2079218698, 2135818933, 1936610416, 2148402293, 2135826997, 2175687690],
  #[1605747082, 1702106524, 1851004316, 1886655900, 1702171036, 1895048092, 1886720412, 1957958886, 1633010058, 1911830922, 2062928906, 2119439779, 1911896456, 2127831971, 2119504291, 2173965542, 1633038730, 1911834506, 2062957578, 2119439772, 1911900040, 2127831964, 2119504284, 2173965598, 1651884146, 1945485398, 2085994582, 2155200598, 1945486406, 2169880718, 2155201606, 2178365450],
  #[1634619786, 1919011722, 2064538634, 2121161864, 1919536008, 2141309834, 2121161738, 2166400821, 1638814090, 1928088458, 2070830090, 2127453320, 1928153992, 2146305141, 2127453194, 2173441333, 1639043466, 1928346506, 2071059466, 2127682696, 1928412040, 2146534517, 2127682570, 2173703413, 1645105546, 1938706546, 2081315850, 2137916085, 1938707568, 2150499445, 2137924149, 2177784842],
  #[1639301514, 1928608138, 2071317514, 2127940744, 1928673672, 2146796660, 2127940618, 2173965556, 1645134218, 1938735218, 2081344522, 2137948852, 1938736240, 2150532212, 2137956916, 2177813514, 1645392266, 1938993266, 2081602570, 2138210995, 1938994288, 2150794355, 2138219059, 2178071562, 1653493874, 1947095126, 2087604310, 2156810326, 1947096134, 2171490446, 2156811334, 2179881994]
]

private def extensions7Page19 : Array (Array ℕ) := #[
  #[1702930341, 1705027493, 1705256869, 1711318949, 1705608101, 1895868325, 1896097701, 1912645541, 1705837477, 1895871909, 1896101285, 1912649125, 1711899557, 1913226149, 1913229733, 1958782766, 1706197907, 1895877523, 1896106899, 1912654739, 1896467329, 2128652204, 2128881580, 2134943660, 1896696705, 2128655788, 2128885164, 2134947244, 1913244545, 2135524268, 2135527852, 2174789422],
  #[1706427283, 1895881107, 1896110483, 1912658323, 1896470913, 2128652197, 2128881573, 2134943653, 1896700289, 2128655781, 2128885157, 2134947237, 1913248129, 2135524261, 2135527845, 2174789478, 1712489363, 1913815955, 1913819539, 1958791838, 1913825153, 2136114074, 2136117658, 2174798494, 1913828737, 2136114067, 2136117651, 2174798550, 1959381518, 2175388174, 2175388230, 2182616293],
  #[1708295059, 1899135891, 1899139475, 1929431955, 1899145089, 2131919770, 2131923354, 2147535770, 1899148673, 2131919763, 2131923347, 2147535763, 1930021761, 2148125576, 2148125569, 2174789429, 1710392211, 1903330195, 1903333779, 1945115539, 1903339393, 2134016922, 2134020506, 2154829045, 1903342977, 2134016915, 2134020499, 2154829493, 1945189249, 2154901621, 2154902069, 2182092014],
  #[1710621587, 1903559571, 1903563155, 1945377171, 1903568769, 2134246298, 2134249882, 2155091188, 1903572353, 2134246291, 2134249875, 2155091636, 1945450881, 2155163764, 2155164212, 2182354150, 1714586515, 1915913107, 1915916691, 1962050206, 1915922305, 2138211226, 2138214810, 2178056862, 1915925889, 2138211219, 2138214803, 2178056918, 1962059278, 2178065934, 2178065990, 2184372307],
  #[1917438849, 2139736968, 2139736961, 2162206517, 1921633153, 2143931272, 2143931265, 2168985397, 1921862529, 2144160648, 2144160641, 2169247029, 1932118913, 2150222728, 2150222721, 2177467189, 1922120577, 2144418696, 2144418689, 2169509109, 1932147585, 2150251400, 2150251393, 2177499893, 1932405633, 2150509448, 2150509441, 2177761973, 1946798977, 2156511349, 2156511797, 2183774318],
  #[1922382209, 2144680328, 2144680321, 2169771252, 1932179841, 2150283656, 2150283649, 2177532660, 1932437889, 2150541704, 2150541697, 2177794740, 1946802561, 2156515444, 2156515892, 2183778406, 1932699521, 2150803336, 2150803329, 2178056883, 1946834817, 2156548211, 2156548659, 2183811166, 1947096449, 2156810354, 2156810802, 2184073302, 1963575822, 2179582478, 2179582534, 2185874305],
  #[2158012213, 2160109365, 2160338741, 2164303669, 2160596789, 2164332341, 2164590389, 2170595125, 2160858421, 2164364597, 2164622645, 2170598709, 2164884277, 2170630965, 2170892597, 2178983733, 2161120501, 2164397301, 2164655349, 2170602741, 2164916981, 2170634997, 2170896629, 2178984181, 2165179061, 2170667701, 2170929333, 2178988213, 2171191413, 2179020917, 2179282997, 2185275182],
  #[2161382644, 2164430068, 2164688116, 2170606836, 2164949748, 2170639092, 2170900724, 2178984692, 2165211828, 2170671796, 2170933428, 2178988724, 2171195508, 2179021428, 2179283508, 2185275238, 2165473971, 2170704563, 2170966195, 2178992819, 2171228275, 2179025523, 2179287603, 2185275742, 2171490418, 2179058290, 2179320370, 2185279830, 2179582513, 2185312590, 2185574726, 2187372334]
]

private def extensions7 : Array (Array (Array ℕ)) := #[extensions7Page0, extensions7Page1, extensions7Page2, extensions7Page3, extensions7Page4, extensions7Page5, extensions7Page6, extensions7Page7, extensions7Page8, extensions7Page9, extensions7Page10, extensions7Page11, extensions7Page12, extensions7Page13, extensions7Page14, extensions7Page15, extensions7Page16, extensions7Page17, extensions7Page18, extensions7Page19]

private def mask7 (i : Fin 1044) : ℕ := arrayAt masks7 i.val
private def value7 (i : Fin 1044) : ℤ := arrayAt values7 i.val
private def extensionCode7 (i : Fin 156) (s : Fin 64) : ℕ :=
  arrayAtLarge extensions7 (i.val * 64 + s.val)
private def extensionTarget7 (i : Fin 156) (s : Fin 64) : Fin 1044 :=
  certificateIndex 1044 (extensionCode7 i s / 2097152)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedExtension7 (i : Fin 156) : ∀ s : Fin 64,
    ExtensionCheck 6 (mask6 i) s.val (mask7 (extensionTarget7 i s))
      (extensionCode7 i s % 2097152) := by
  fin_cases i <;> decide +kernel

private theorem cover7 (G : SimpleGraph (Fin 7)) :
    ∃ i, Nonempty (G ≃g graph (decodeEdges 7 (mask7 i))) :=
  cover_next mask6 mask7 cover6
    (fun i s => ⟨extensionTarget7 i s, extension_of_certificate (checkedExtension7 i s)⟩) G

set_option maxRecDepth 4096 in
private def rows7 : Array (Array CertificateRow) := #[
  #[⟨0,1,1,0,80241,42797⟩, ⟨0,1,2,1,80206,42797⟩, ⟨0,1,15,1,42798,42797⟩, ⟨0,1,16,2,1587537,1390601⟩, ⟨0,1,17,3,1591961,1425490⟩, ⟨0,1,18,4,1594593,1442459⟩, ⟨0,1,19,5,1582889,1316068⟩, ⟨0,1,8,2,206633,42797⟩, ⟨0,1,16,2,42798,42797⟩, ⟨0,1,21,7,1587369,42797⟩, ⟨0,1,30,7,1587369,42797⟩, ⟨0,1,24,9,1590505,1454720⟩, ⟨0,1,33,9,1590505,1454720⟩, ⟨0,1,27,11,1582889,1447104⟩, ⟨0,1,36,11,1582889,1447104⟩, ⟨0,1,16,12,173838,136429⟩, ⟨0,1,29,12,206605,136429⟩, ⟨0,1,31,13,1587341,1320548⟩, ⟨0,1,34,14,1590477,1323684⟩, ⟨0,1,37,15,1582861,1316068⟩, ⟨0,1,29,2,42798,42797⟩, ⟨0,1,65,7,71477,42797⟩, ⟨0,1,87,7,42798,42797⟩, ⟨0,1,101,8,202909,1323684⟩, ⟨0,1,113,9,202909,1454720⟩, ⟨0,1,135,9,219289,1454720⟩, ⟨0,1,146,10,201957,1316068⟩, ⟨0,1,152,11,201957,1447104⟩, ⟨0,1,162,11,218337,1447104⟩, ⟨0,1,167,12,54502,136429⟩, ⟨0,1,87,13,173838,1320548⟩, ⟨0,1,168,13,1578773,1320548⟩],
  #[⟨0,1,113,9,1509529,1323684⟩, ⟨0,1,135,14,202909,1323684⟩, ⟨0,1,169,14,1579165,1323684⟩, ⟨0,1,152,11,1508577,1316068⟩, ⟨0,1,162,15,201957,1316068⟩, ⟨0,1,170,15,1578213,1316068⟩, ⟨0,1,171,16,1509137,42797⟩, ⟨0,1,172,17,1509529,1225344⟩, ⟨0,1,173,18,1738961,1455113⟩, ⟨0,1,126,20,1512672,1451584⟩, ⟨0,1,174,20,1738513,1451584⟩, ⟨0,1,175,21,1738513,1451529⟩, ⟨0,1,176,22,1509137,1222153⟩, ⟨0,1,177,23,1509529,1225344⟩, ⟨0,1,178,24,1738961,1455113⟩, ⟨0,1,139,26,1512672,1451584⟩, ⟨0,1,179,26,1738513,1451584⟩, ⟨0,1,180,27,1738513,1451529⟩, ⟨0,1,181,28,1509529,1224786⟩, ⟨0,1,182,29,1509137,1222153⟩, ⟨0,1,183,30,1738905,1454162⟩, ⟨0,1,184,31,1509529,1224786⟩, ⟨0,1,185,32,1509137,1222153⟩, ⟨0,1,186,33,1738905,1454162⟩, ⟨0,1,187,34,1508577,1213083⟩, ⟨0,1,188,35,1508577,1213083⟩, ⟨0,1,59,8,87857,42797⟩, ⟨0,1,60,9,173838,42797⟩, ⟨0,1,88,9,42798,42797⟩, ⟨0,1,75,19,1594593,1316068⟩, ⟨0,1,76,25,1623272,1316068⟩, ⟨0,1,90,25,1594593,1316068⟩],
  #[⟨0,1,65,13,181454,50413⟩, ⟨0,1,87,13,218337,50413⟩, ⟨0,1,81,23,1623720,1345188⟩, ⟨0,1,89,23,1595041,1345188⟩, ⟨0,1,84,26,1623272,1344740⟩, ⟨0,1,91,26,1594593,1344740⟩, ⟨0,1,92,22,1594593,1053933⟩, ⟨0,1,93,24,1595041,1316516⟩, ⟨0,1,94,27,1594593,1316068⟩, ⟨0,1,81,9,218897,42797⟩, ⟨0,1,89,9,42798,42797⟩, ⟨0,1,104,19,202909,1316068⟩, ⟨0,1,116,25,202909,1316068⟩, ⟨0,1,126,25,219289,1316068⟩, ⟨0,1,139,25,219289,1316068⟩, ⟨0,1,80,13,218337,50413⟩, ⟨0,1,92,13,50414,50413⟩, ⟨0,1,114,23,202405,1345188⟩, ⟨0,1,123,23,218785,1345188⟩, ⟨0,1,136,23,218785,1345188⟩, ⟨0,1,153,26,201957,1344740⟩, ⟨0,1,157,26,218337,1344740⟩, ⟨0,1,163,26,218337,1344740⟩, ⟨0,1,168,13,54502,136429⟩, ⟨0,1,89,23,173838,1316516⟩, ⟨0,1,177,23,1578661,1316516⟩, ⟨0,1,139,26,202909,1316068⟩, ⟨0,1,179,26,1578213,1316068⟩, ⟨0,1,176,22,201957,1053933⟩, ⟨0,1,178,24,1578661,1316516⟩, ⟨0,1,180,27,1578213,1316068⟩, ⟨0,1,96,18,345968,42797⟩],
  #[⟨0,1,192,18,71470,42797⟩, ⟨0,1,201,38,1508577,42797⟩, ⟨0,1,209,38,1738401,42797⟩, ⟨0,1,203,46,1595153,42797⟩, ⟨0,1,213,46,1738401,42797⟩, ⟨0,1,102,40,181902,46381⟩, ⟨0,1,206,40,190113,46381⟩, ⟨0,1,208,48,1738401,46381⟩, ⟨0,1,210,49,1738401,1455168⟩, ⟨0,1,211,49,1738401,1455168⟩, ⟨0,1,215,51,1738401,1455168⟩, ⟨0,1,206,52,1337105,1225792⟩, ⟨0,1,216,52,1595153,1225792⟩, ⟨0,1,209,53,1336601,169636⟩, ⟨0,1,219,53,1738401,169636⟩, ⟨0,1,211,54,1595153,1455168⟩, ⟨0,1,221,54,1595153,1455168⟩, ⟨0,1,123,52,181902,1053933⟩, ⟨0,1,216,52,1738401,1053933⟩, ⟨0,1,218,55,1738401,1316068⟩, ⟨0,1,220,54,1738401,1316068⟩, ⟨0,1,221,54,1738401,1316068⟩, ⟨0,1,223,56,1738401,1316068⟩, ⟨0,1,193,18,71470,42797⟩, ⟨0,1,219,38,190617,42797⟩, ⟨0,1,232,46,219345,42797⟩, ⟨0,1,245,46,219345,42797⟩, ⟨0,1,216,40,190113,46381⟩, ⟨0,1,230,48,1509025,46381⟩, ⟨0,1,243,48,218897,46381⟩, ⟨0,1,255,49,189532,1455168⟩, ⟨0,1,232,49,1508577,1455168⟩],
  #[⟨0,1,271,49,218897,1455168⟩, ⟨0,1,280,51,1509025,1455168⟩, ⟨0,1,287,51,218897,1455168⟩, ⟨0,1,293,52,190225,1225792⟩, ⟨0,1,300,53,1508577,169636⟩, ⟨0,1,271,54,1509025,1455168⟩, ⟨0,1,302,54,1595153,1455168⟩, ⟨0,1,136,52,181902,1053933⟩, ⟨0,1,293,52,1336993,1053933⟩, ⟨0,1,243,55,1509025,1316068⟩, ⟨0,1,299,55,1738401,1316068⟩, ⟨0,1,301,54,1508556,1316068⟩, ⟨0,1,245,54,1508577,1316068⟩, ⟨0,1,302,54,1738401,1316068⟩, ⟨0,1,287,56,1509025,1316068⟩, ⟨0,1,304,56,1738401,1316068⟩, ⟨0,1,258,67,1508577,1225344⟩, ⟨0,1,264,67,1737953,1225344⟩, ⟨0,1,147,64,181454,144045⟩, ⟨0,1,261,64,189665,144045⟩, ⟨0,1,263,68,1738401,1455168⟩, ⟨0,1,266,70,1737953,1454720⟩, ⟨0,1,267,71,1508577,1225344⟩, ⟨0,1,275,71,1737953,1225344⟩, ⟨0,1,157,72,181454,144045⟩, ⟨0,1,270,72,1737953,144045⟩, ⟨0,1,273,73,1738401,1455168⟩, ⟨0,1,277,75,1737953,1454720⟩, ⟨0,1,315,67,1508577,1225344⟩, ⟨0,1,270,64,189665,144045⟩, ⟨0,1,307,68,1509025,1455168⟩, ⟨0,1,283,70,1508577,1454720⟩],
  #[⟨0,1,317,70,1737953,1454720⟩, ⟨0,1,318,71,1508577,1225344⟩, ⟨0,1,163,72,181454,144045⟩, ⟨0,1,296,72,1336545,144045⟩, ⟨0,1,312,73,1509025,1455168⟩, ⟨0,1,290,75,1508577,1454720⟩, ⟨0,1,320,75,1737953,1454720⟩, ⟨0,1,168,76,152782,115373⟩, ⟨0,1,176,76,214221,115373⟩, ⟨0,1,178,77,1590925,1324132⟩, ⟨0,1,180,78,1590477,1323684⟩, ⟨0,1,196,22,50414,50413⟩, ⟨0,1,216,52,218764,50413⟩, ⟨0,1,242,52,218764,50413⟩, ⟨0,1,270,72,218316,1147565⟩, ⟨0,1,286,72,218316,1147565⟩, ⟨0,1,292,76,189644,115373⟩, ⟨0,1,293,77,1595020,1324132⟩, ⟨0,1,294,77,1595020,1324132⟩, ⟨0,1,296,78,1594572,1323684⟩, ⟨0,1,297,78,1594572,1323684⟩, ⟨0,1,305,79,1509004,1213531⟩, ⟨0,1,306,80,1508556,1213083⟩, ⟨0,1,308,81,1738380,1442907⟩, ⟨0,1,309,82,1509004,1213531⟩, ⟨0,1,310,83,1508556,1213083⟩, ⟨0,1,313,84,1738380,1442907⟩, ⟨0,1,321,85,1508556,1213083⟩, ⟨0,1,322,86,1508556,1213083⟩, ⟨0,1,251,19,201957,1316068⟩, ⟨0,1,254,25,201957,1316068⟩, ⟨0,1,295,25,1578213,1316068⟩],
  #[⟨0,1,216,23,202412,1345188⟩, ⟨0,1,293,23,1578668,1345188⟩, ⟨0,1,270,26,201964,1344740⟩, ⟨0,1,296,26,1578220,1344740⟩, ⟨0,1,292,22,58597,1053933⟩, ⟨0,1,294,24,1578661,1316516⟩, ⟨0,1,297,27,1578213,1316068⟩, ⟨0,1,207,18,71526,42797⟩, ⟨0,1,208,18,71526,42797⟩, ⟨0,1,361,38,78708,42797⟩, ⟨0,1,365,38,207081,42797⟩, ⟨0,1,378,38,42798,42797⟩, ⟨0,1,388,46,219345,42797⟩, ⟨0,1,399,46,219345,42797⟩, ⟨0,1,411,40,43246,46381⟩, ⟨0,1,421,48,1581804,46381⟩, ⟨0,1,431,48,1581804,46381⟩, ⟨0,1,378,49,140910,1455168⟩, ⟨0,1,416,49,1581804,1455168⟩, ⟨0,1,426,49,1581804,1455168⟩, ⟨0,1,388,50,217812,1316068⟩, ⟨0,1,399,51,217812,1455168⟩, ⟨0,1,423,51,1581804,1455168⟩, ⟨0,1,433,51,1581804,1455168⟩, ⟨0,1,425,52,205548,1053933⟩, ⟨0,1,422,55,1581804,1316068⟩, ⟨0,1,432,55,1581804,1316068⟩, ⟨0,1,395,54,205548,1316068⟩, ⟨0,1,417,54,1581804,1316068⟩, ⟨0,1,427,54,1581804,1316068⟩, ⟨0,1,424,56,1581804,1316068⟩, ⟨0,1,434,56,1581804,1316068⟩],
  #[⟨0,1,237,18,42798,42797⟩, ⟨0,1,393,38,42798,42797⟩, ⟨0,1,470,45,219345,42797⟩, ⟨0,1,475,46,42798,42797⟩, ⟨0,1,491,46,42798,42797⟩, ⟨0,1,425,40,43246,46381⟩, ⟨0,1,499,48,72940,46381⟩, ⟨0,1,510,48,43246,46381⟩, ⟨0,1,479,49,181902,1455168⟩, ⟨0,1,534,49,219345,1455168⟩, ⟨0,1,541,50,201957,1316068⟩, ⟨0,1,548,51,201957,1455168⟩, ⟨0,1,564,51,219345,1455168⟩, ⟨0,1,572,52,1316070,1225792⟩, ⟨0,1,570,53,1316518,169636⟩, ⟨0,1,520,49,201957,1316068⟩, ⟨0,1,530,54,201957,1455168⟩, ⟨0,1,574,54,1578213,1455168⟩, ⟨0,1,569,52,58597,1053933⟩, ⟨0,1,513,55,181454,1316068⟩, ⟨0,1,573,55,1578213,1316068⟩, ⟨0,1,495,54,181902,1316068⟩, ⟨0,1,571,54,1578213,1316068⟩, ⟨0,1,554,51,201957,1316068⟩, ⟨0,1,561,56,201957,1316068⟩, ⟨0,1,575,56,1578213,1316068⟩, ⟨0,1,609,58,219289,1454720⟩, ⟨0,1,622,59,55454,144045⟩, ⟨0,1,623,60,1594068,1442907⟩, ⟨0,1,624,61,1594012,1442459⟩, ⟨0,1,625,64,1594012,1442459⟩, ⟨0,1,520,65,181454,1442907⟩],
  #[⟨0,1,626,65,1594068,1442907⟩, ⟨0,1,627,66,1594012,1442459⟩, ⟨0,1,594,67,78708,1225344⟩, ⟨0,1,604,67,219289,1225344⟩, ⟨0,1,615,67,219289,1225344⟩, ⟨0,1,625,64,55454,144045⟩, ⟨0,1,541,68,443590,1455168⟩, ⟨0,1,640,68,217812,1455168⟩, ⟨0,1,615,70,217756,1454720⟩, ⟨0,1,647,70,217756,1454720⟩, ⟨0,1,653,70,217756,1454720⟩, ⟨0,1,658,71,189084,1225344⟩, ⟨0,1,662,71,219289,1225344⟩, ⟨0,1,667,71,219289,1225344⟩, ⟨0,1,672,72,217756,144045⟩, ⟨0,1,530,73,181454,1455168⟩, ⟨0,1,554,73,443590,1455168⟩, ⟨0,1,673,73,1594068,1455168⟩, ⟨0,1,662,74,217756,1213083⟩, ⟨0,1,667,75,217756,1454720⟩, ⟨0,1,671,75,1594012,1454720⟩, ⟨0,1,674,75,1594012,1454720⟩, ⟨0,1,690,67,190617,1225344⟩, ⟨0,1,672,64,55454,144045⟩, ⟨0,1,548,68,181454,1455168⟩, ⟨0,1,707,68,219345,1455168⟩, ⟨0,1,647,69,1237145,1213083⟩, ⟨0,1,716,70,189084,1454720⟩, ⟨0,1,726,70,219289,1454720⟩, ⟨0,1,731,71,190617,1225344⟩, ⟨0,1,736,72,55454,144045⟩, ⟨0,1,561,73,181454,1455168⟩],
  #[⟨0,1,737,73,1595601,1455168⟩, ⟨0,1,671,74,1466521,1213083⟩, ⟨0,1,735,75,1628312,1454720⟩, ⟨0,1,738,75,1595545,1454720⟩, ⟨0,1,749,76,51870,115373⟩, ⟨0,1,569,77,152782,1324132⟩, ⟨0,1,750,77,1579221,1324132⟩, ⟨0,1,672,72,1237145,1069723⟩, ⟨0,1,736,78,156317,1323684⟩, ⟨0,1,751,78,1579165,1323684⟩, ⟨0,1,513,82,1217734,1213531⟩, ⟨0,1,573,82,1590477,1213531⟩, ⟨0,1,570,83,1328782,1213083⟩, ⟨0,1,495,83,1218182,1213083⟩, ⟨0,1,571,83,1590477,1213083⟩, ⟨0,1,561,84,1246413,1442907⟩, ⟨0,1,575,84,1590477,1442907⟩, ⟨0,1,752,79,1508052,1213531⟩, ⟨0,1,753,80,1507996,1213083⟩, ⟨0,1,707,81,189140,1442907⟩, ⟨0,1,754,81,1737428,1442907⟩, ⟨0,1,755,82,1508052,1213531⟩, ⟨0,1,756,83,1507996,1213083⟩, ⟨0,1,673,73,1466577,1213531⟩, ⟨0,1,737,84,1336020,1442907⟩, ⟨0,1,757,84,1737428,1442907⟩, ⟨0,1,674,75,1724569,1442459⟩, ⟨0,1,690,85,189084,1213083⟩, ⟨0,1,716,85,1237145,1213083⟩, ⟨0,1,726,85,217756,1213083⟩, ⟨0,1,731,86,189084,1213083⟩, ⟨0,1,735,86,1594012,1213083⟩],
  #[⟨0,1,738,86,1594012,1213083⟩, ⟨0,1,758,85,1507996,1213083⟩, ⟨0,1,759,86,1507996,1213083⟩, ⟨0,1,326,28,71470,42797⟩, ⟨0,1,608,58,42798,42797⟩, ⟨0,1,685,67,71470,42797⟩, ⟨0,1,760,79,71918,46381⟩, ⟨0,1,761,87,1753297,1344795⟩, ⟨0,1,762,88,1753297,1455113⟩, ⟨0,1,763,89,1724625,1316068⟩, ⟨0,1,764,88,1724625,1316123⟩, ⟨0,1,765,90,1724625,1316068⟩, ⟨0,1,694,92,1237656,42797⟩, ⟨0,1,766,92,1724569,42797⟩, ⟨0,1,767,93,1237201,939072⟩, ⟨0,1,699,95,1237656,1455168⟩, ⟨0,1,768,95,1753297,1455168⟩, ⟨0,1,769,96,1753297,1455168⟩, ⟨0,1,740,98,1237656,1426048⟩, ⟨0,1,770,98,1724569,1426048⟩, ⟨0,1,771,99,1523921,42797⟩, ⟨0,1,772,100,1237201,939017⟩, ⟨0,1,773,101,1237145,938624⟩, ⟨0,1,774,102,1753297,1455113⟩, ⟨0,1,775,103,1523921,1225737⟩, ⟨0,1,776,104,1753297,1455113⟩, ⟨0,1,777,105,1753297,1455168⟩, ⟨0,1,778,106,1753297,1455113⟩, ⟨0,1,779,107,1237201,939017⟩, ⟨0,1,780,108,1724625,1426496⟩, ⟨0,1,781,109,1724625,1426441⟩, ⟨0,1,743,111,1237656,1426048⟩],
  #[⟨0,1,782,111,1724569,1426048⟩, ⟨0,1,783,112,1523921,1225737⟩, ⟨0,1,784,113,1523921,1225737⟩, ⟨0,1,785,114,1237145,42797⟩, ⟨0,1,786,115,1237145,938066⟩, ⟨0,1,787,116,1724569,1425490⟩, ⟨0,1,788,117,1237145,938066⟩, ⟨0,1,360,41,83790,42797⟩, ⟨0,1,377,41,207081,42797⟩, ⟨0,1,378,49,1595601,42797⟩, ⟨0,1,379,62,1583337,1053933⟩, ⟨0,1,380,63,1595601,1414180⟩, ⟨0,1,383,66,1583337,1316068⟩, ⟨0,1,378,42,207081,42797⟩, ⟨0,1,368,50,83790,42797⟩, ⟨0,1,369,51,83790,42797⟩, ⟨0,1,386,51,1590477,42797⟩, ⟨0,1,397,51,1590477,42797⟩, ⟨0,1,371,42,444080,46381⟩, ⟨0,1,394,42,272622,46381⟩, ⟨0,1,388,51,1583337,46381⟩, ⟨0,1,399,51,1583337,46381⟩, ⟨0,1,396,63,1583337,1053933⟩, ⟨0,1,391,74,1583337,1316068⟩, ⟨0,1,402,74,1583337,1316068⟩, ⟨0,1,394,72,1328334,169188⟩, ⟨0,1,395,72,1590477,169188⟩, ⟨0,1,396,73,1590477,1319652⟩, ⟨0,1,398,73,1590477,1319652⟩, ⟨0,1,395,54,1583337,1053933⟩, ⟨0,1,400,73,1590477,1316068⟩, ⟨0,1,403,75,1590477,1316068⟩],
  #[⟨0,1,395,42,42798,42797⟩, ⟨0,1,476,51,42798,42797⟩, ⟨0,1,484,51,1509529,42797⟩, ⟨0,1,492,51,42798,42797⟩, ⟨0,1,476,63,181902,1053933⟩, ⟨0,1,531,63,219345,1053933⟩, ⟨0,1,542,69,201957,1316068⟩, ⟨0,1,549,74,201957,1316068⟩, ⟨0,1,562,74,219345,1316068⟩, ⟨0,1,570,72,190673,169188⟩, ⟨0,1,395,54,181902,1057517⟩, ⟨0,1,570,54,288029,1057517⟩, ⟨0,1,531,73,201957,1319652⟩, ⟨0,1,492,73,1357062,1319652⟩, ⟨0,1,576,73,1738905,1319652⟩, ⟨0,1,492,71,181902,1053933⟩, ⟨0,1,576,71,1578213,1053933⟩, ⟨0,1,549,70,1509529,1316068⟩, ⟨0,1,562,75,201957,1316068⟩, ⟨0,1,577,75,1578213,1316068⟩, ⟨0,1,405,43,146601,47277⟩, ⟨0,1,408,43,144046,47277⟩, ⟨0,1,419,65,1590925,1054381⟩, ⟨0,1,429,65,1590925,1054381⟩, ⟨0,1,428,55,1591947,47277⟩, ⟨0,1,430,73,1591947,1151149⟩, ⟨0,1,411,77,117390,104621⟩, ⟨0,1,425,77,214669,104621⟩, ⟨0,1,426,83,1590925,1316516⟩, ⟨0,1,427,83,1590925,1316516⟩, ⟨0,1,432,82,1590925,1054381⟩, ⟨0,1,434,84,1590925,1316516⟩],
  #[⟨0,1,479,54,46382,43245⟩, ⟨0,1,495,54,46382,43245⟩, ⟨0,1,428,43,47278,47277⟩, ⟨0,1,520,65,219289,1054381⟩, ⟨0,1,530,65,219289,1054381⟩, ⟨0,1,499,55,144053,47277⟩, ⟨0,1,513,55,47278,47277⟩, ⟨0,1,548,73,219289,1151149⟩, ⟨0,1,561,73,219289,1151149⟩, ⟨0,1,569,77,190617,104621⟩, ⟨0,1,534,83,202405,1316516⟩, ⟨0,1,571,83,1595545,1316516⟩, ⟨0,1,572,55,284830,144045⟩, ⟨0,1,530,73,1509529,1054381⟩, ⟨0,1,574,73,1595545,1054381⟩, ⟨0,1,510,82,181902,1054381⟩, ⟨0,1,573,82,1595545,1054381⟩, ⟨0,1,564,84,202405,1316516⟩, ⟨0,1,575,84,1595545,1316516⟩, ⟨0,1,517,88,1513120,42797⟩, ⟨0,1,524,88,1742496,42797⟩, ⟨0,1,521,97,1509529,922669⟩, ⟨0,1,522,97,1742496,922669⟩, ⟨0,1,523,96,1742496,921773⟩, ⟨0,1,526,105,1742496,1155181⟩, ⟨0,1,527,108,1513120,925805⟩, ⟨0,1,536,108,1742496,925805⟩, ⟨0,1,532,110,1509529,1213083⟩, ⟨0,1,533,110,1742496,1213083⟩, ⟨0,1,535,108,1742496,954532⟩, ⟨0,1,538,111,1742496,1446043⟩, ⟨0,1,578,88,1509529,42797⟩],
  #[⟨0,1,580,97,1738905,922669⟩, ⟨0,1,579,96,1738905,921773⟩, ⟨0,1,557,105,1513120,1155181⟩, ⟨0,1,581,105,1738905,1155181⟩, ⟨0,1,582,108,1509529,925805⟩, ⟨0,1,584,110,1738905,1213083⟩, ⟨0,1,583,108,1738905,954532⟩, ⟨0,1,566,111,1513120,1446043⟩, ⟨0,1,585,111,1738905,1446043⟩, ⟨0,1,586,89,1509529,47277⟩, ⟨0,1,587,104,1738905,1147565⟩, ⟨0,1,588,107,1509529,918189⟩, ⟨0,1,589,109,1738905,1409700⟩, ⟨0,1,590,112,1509529,1213083⟩, ⟨0,1,591,113,1509529,1213083⟩, ⟨0,1,464,50,219345,42797⟩, ⟨0,1,477,51,42798,42797⟩, ⟨0,1,466,51,342384,42797⟩, ⟨0,1,493,51,42798,42797⟩, ⟨0,1,498,51,181454,46381⟩, ⟨0,1,469,51,345968,46381⟩, ⟨0,1,511,51,43246,46381⟩, ⟨0,1,471,63,181902,1053933⟩, ⟨0,1,527,63,219345,1053933⟩, ⟨0,1,528,74,1595601,1316068⟩, ⟨0,1,519,74,1595601,1316068⟩, ⟨0,1,529,74,1595601,1316068⟩, ⟨0,1,530,72,1595601,169188⟩, ⟨0,1,531,54,284438,1057517⟩, ⟨0,1,532,73,201957,1319652⟩, ⟨0,1,533,73,1595601,1319652⟩, ⟨0,1,534,54,284886,1053933⟩],
  #[⟨0,1,535,73,1595601,1316068⟩, ⟨0,1,538,75,1595601,1316068⟩, ⟨0,1,488,51,219345,42797⟩, ⟨0,1,494,51,42798,42797⟩, ⟨0,1,500,51,72940,46381⟩, ⟨0,1,507,51,219345,46381⟩, ⟨0,1,512,51,43246,46381⟩, ⟨0,1,536,63,219345,1053933⟩, ⟨0,1,550,74,201957,1316068⟩, ⟨0,1,557,74,219345,1316068⟩, ⟨0,1,566,74,219345,1316068⟩, ⟨0,1,574,72,190673,169188⟩, ⟨0,1,576,54,201957,1057517⟩, ⟨0,1,533,73,201957,1319652⟩, ⟨0,1,584,73,1578213,1319652⟩, ⟨0,1,571,54,58597,1053933⟩, ⟨0,1,583,73,1578213,1316068⟩, ⟨0,1,585,75,1578213,1316068⟩, ⟨0,1,511,65,1595545,1054381⟩, ⟨0,1,510,55,219289,47277⟩, ⟨0,1,512,73,1595545,1151149⟩, ⟨0,1,515,82,1595545,1054381⟩, ⟨0,1,516,84,1595545,1316516⟩, ⟨0,1,523,65,219289,1054381⟩, ⟨0,1,535,65,219289,1054381⟩, ⟨0,1,506,55,219289,47277⟩, ⟨0,1,515,55,47278,47277⟩, ⟨0,1,551,73,202405,1151149⟩, ⟨0,1,556,73,219289,1151149⟩, ⟨0,1,565,73,219289,1151149⟩, ⟨0,1,573,77,190617,104621⟩, ⟨0,1,535,83,202405,1316516⟩],
  #[⟨0,1,583,83,219289,1316516⟩, ⟨0,1,573,55,59045,144045⟩, ⟨0,1,583,73,202405,1054381⟩, ⟨0,1,588,82,202405,1054381⟩, ⟨0,1,589,84,1578661,1316516⟩, ⟨0,1,596,88,78708,42797⟩, ⟨0,1,605,88,219289,42797⟩, ⟨0,1,616,88,219289,42797⟩, ⟨0,1,626,65,55454,144045⟩, ⟨0,1,633,97,217812,922669⟩, ⟨0,1,642,97,217812,922669⟩, ⟨0,1,641,96,217756,921773⟩, ⟨0,1,616,105,217756,1155181⟩, ⟨0,1,648,105,217756,1155181⟩, ⟨0,1,654,105,217756,1155181⟩, ⟨0,1,659,108,189084,925805⟩, ⟨0,1,663,108,219289,925805⟩, ⟨0,1,668,108,219289,925805⟩, ⟨0,1,673,73,217756,144045⟩, ⟨0,1,533,110,181454,1213083⟩, ⟨0,1,676,110,1594012,1213083⟩, ⟨0,1,679,110,1594012,1213083⟩, ⟨0,1,535,108,181902,954532⟩, ⟨0,1,678,108,217756,954532⟩, ⟨0,1,668,111,217756,1446043⟩, ⟨0,1,677,111,1594012,1446043⟩, ⟨0,1,680,111,1594012,1446043⟩, ⟨0,1,601,88,371056,42797⟩, ⟨0,1,686,88,190617,42797⟩, ⟨0,1,640,65,284830,144045⟩, ⟨0,1,543,97,181454,922669⟩, ⟨0,1,703,97,1595545,922669⟩],
  #[⟨0,1,702,96,219289,921773⟩, ⟨0,1,705,105,1595545,1155181⟩, ⟨0,1,697,108,1337497,925805⟩, ⟨0,1,706,108,1595545,925805⟩, ⟨0,1,707,73,284830,144045⟩, ⟨0,1,555,110,181454,1213083⟩, ⟨0,1,709,110,1595545,1213083⟩, ⟨0,1,708,108,1595545,954532⟩, ⟨0,1,711,111,1595545,1446043⟩, ⟨0,1,691,88,190617,42797⟩, ⟨0,1,673,65,55454,144045⟩, ⟨0,1,709,97,219345,922669⟩, ⟨0,1,708,96,219289,921773⟩, ⟨0,1,717,105,189084,1155181⟩, ⟨0,1,721,105,219289,1155181⟩, ⟨0,1,727,105,219289,1155181⟩, ⟨0,1,732,108,190617,925805⟩, ⟨0,1,737,73,55454,144045⟩, ⟨0,1,563,110,181454,1213083⟩, ⟨0,1,743,110,1595545,1213083⟩, ⟨0,1,565,108,181902,954532⟩, ⟨0,1,742,108,219289,954532⟩, ⟨0,1,744,111,1335964,1446043⟩, ⟨0,1,741,111,1595545,1446043⟩, ⟨0,1,745,111,1595545,1446043⟩, ⟨0,1,750,77,51870,115373⟩, ⟨0,1,571,83,152782,1323684⟩, ⟨0,1,756,83,1579165,1323684⟩, ⟨0,1,573,82,153230,1061549⟩, ⟨0,1,755,82,202909,1061549⟩, ⟨0,1,737,84,156317,1323684⟩, ⟨0,1,757,84,1579165,1323684⟩],
  #[⟨0,1,583,108,1590477,918637⟩, ⟨0,1,585,111,1590477,1442459⟩, ⟨0,1,764,88,189140,46381⟩, ⟨0,1,769,96,189084,918189⟩, ⟨0,1,709,105,189140,1148013⟩, ⟨0,1,777,105,217812,1148013⟩, ⟨0,1,780,108,189140,918637⟩, ⟨0,1,780,108,1335964,950948⟩, ⟨0,1,743,111,1335964,1442459⟩, ⟨0,1,782,111,1737372,1442459⟩, ⟨0,1,763,89,189084,47277⟩, ⟨0,1,776,104,217756,1147565⟩, ⟨0,1,779,107,189084,918189⟩, ⟨0,1,781,109,1594012,1409700⟩, ⟨0,1,783,112,1507996,1213083⟩, ⟨0,1,784,113,1507996,1213083⟩, ⟨0,1,593,61,153230,42797⟩, ⟨0,1,609,61,42798,42797⟩, ⟨0,1,615,70,1615656,42797⟩, ⟨0,1,610,95,1615712,852781⟩, ⟨0,1,616,105,1615712,1344740⟩, ⟨0,1,613,104,1615656,1316068⟩, ⟨0,1,614,104,1615656,1316068⟩, ⟨0,1,618,106,1615656,1316068⟩, ⟨0,1,610,61,42798,42797⟩, ⟨0,1,686,70,71470,42797⟩, ⟨0,1,632,81,329966,46381⟩, ⟨0,1,698,81,329966,46381⟩, ⟨0,1,605,95,153230,852781⟩, ⟨0,1,796,95,1581797,852781⟩, ⟨0,1,792,105,1592017,1344740⟩, ⟨0,1,799,105,1592017,1344740⟩],
  #[⟨0,1,761,81,72422,103725⟩, ⟨0,1,610,95,181902,795437⟩, ⟨0,1,795,95,205541,795437⟩, ⟨0,1,790,105,342790,1316068⟩, ⟨0,1,797,105,1592017,1316068⟩, ⟨0,1,793,104,1581797,1316068⟩, ⟨0,1,800,104,1581797,1316068⟩, ⟨0,1,686,103,153230,1053933⟩, ⟨0,1,797,103,1581797,1053933⟩, ⟨0,1,794,106,1581797,1316068⟩, ⟨0,1,801,106,1581797,1316068⟩, ⟨0,1,630,120,1074829,42797⟩, ⟨0,1,638,120,1590925,42797⟩, ⟨0,1,639,128,1591947,1147565⟩, ⟨0,1,623,122,117390,71917⟩, ⟨0,1,635,122,214669,71917⟩, ⟨0,1,637,129,1590925,1316068⟩, ⟨0,1,640,127,1590925,1053933⟩, ⟨0,1,641,127,1590925,1053933⟩, ⟨0,1,643,130,1590925,1316068⟩, ⟨0,1,818,95,71477,42797⟩, ⟨0,1,824,95,42798,42797⟩, ⟨0,1,827,120,1075865,42797⟩, ⟨0,1,830,120,1753241,42797⟩, ⟨0,1,793,96,144046,50861⟩, ⟨0,1,831,128,1753241,1147565⟩, ⟨0,1,832,128,1753241,1147565⟩, ⟨0,1,833,122,183449,71917⟩, ⟨0,1,834,129,1591961,1316068⟩, ⟨0,1,835,129,1591961,1316068⟩, ⟨0,1,830,128,1591961,1316068⟩, ⟨0,1,837,128,1591961,1316068⟩],
  #[⟨0,1,702,127,181902,1053933⟩, ⟨0,1,836,127,1591961,1053933⟩, ⟨0,1,838,130,1591961,1316068⟩, ⟨0,1,839,130,1591961,1316068⟩, ⟨0,1,847,102,1523865,42797⟩, ⟨0,1,829,126,1445073,42797⟩, ⟨0,1,850,126,1753241,42797⟩, ⟨0,1,704,133,1328782,42797⟩, ⟨0,1,849,133,1753241,42797⟩, ⟨0,1,852,136,1753241,42797⟩, ⟨0,1,853,137,1523865,1225792⟩, ⟨0,1,832,138,1445073,1316068⟩, ⟨0,1,856,138,1753241,1316068⟩, ⟨0,1,705,137,1328782,1053933⟩, ⟨0,1,855,137,1753241,1053933⟩, ⟨0,1,858,139,1753241,1316068⟩, ⟨0,1,833,140,1215697,939072⟩, ⟨0,1,836,140,1706705,939072⟩, ⟨0,1,697,141,1070734,115821⟩, ⟨0,1,837,141,1706705,115821⟩, ⟨0,1,839,142,1706705,1426496⟩, ⟨0,1,804,104,1057518,54500⟩, ⟨0,1,663,128,153230,54500⟩, ⟨0,1,859,128,1072281,54500⟩, ⟨0,1,849,138,1509585,54500⟩, ⟨0,1,861,138,1738961,54500⟩, ⟨0,1,862,140,1509585,939072⟩, ⟨0,1,706,141,1328782,115821⟩, ⟨0,1,863,141,1523865,115821⟩, ⟨0,1,855,142,1509585,1426496⟩, ⟨0,1,865,142,1738961,1426496⟩, ⟨0,1,710,138,1590925,50861⟩],
  #[⟨0,1,707,140,1328782,918189⟩, ⟨0,1,708,140,1590925,918189⟩, ⟨0,1,711,142,1590925,1409700⟩, ⟨0,1,804,104,144046,50861⟩, ⟨0,1,860,138,1075851,50861⟩, ⟨0,1,861,138,1753241,50861⟩, ⟨0,1,862,140,1523865,918189⟩, ⟨0,1,864,142,1753241,1409700⟩, ⟨0,1,865,142,1753241,1409700⟩, ⟨0,1,869,143,1523865,1213083⟩, ⟨0,1,870,144,1523865,1213083⟩, ⟨0,1,687,70,71470,42797⟩, ⟨0,1,688,70,71470,42797⟩, ⟨0,1,762,81,71918,46381⟩, ⟨0,1,797,95,205548,852781⟩, ⟨0,1,805,105,1581804,1344740⟩, ⟨0,1,810,105,1581804,1344740⟩, ⟨0,1,809,104,1581797,1316068⟩, ⟨0,1,691,103,153230,1053933⟩, ⟨0,1,807,103,205541,1053933⟩, ⟨0,1,806,106,1581797,1316068⟩, ⟨0,1,811,106,1581797,1316068⟩, ⟨0,1,819,95,71477,42797⟩, ⟨0,1,821,95,215705,42797⟩, ⟨0,1,825,95,42798,42797⟩, ⟨0,1,837,120,154833,42797⟩, ⟨0,1,800,96,144046,50861⟩, ⟨0,1,845,128,154707,1147565⟩, ⟨0,1,850,128,219345,1147565⟩, ⟨0,1,856,128,219345,1147565⟩, ⟨0,1,836,122,183449,71917⟩, ⟨0,1,844,129,215705,1316068⟩],
  #[⟨0,1,849,129,215705,1316068⟩, ⟨0,1,855,129,215705,1316068⟩, ⟨0,1,863,128,1591961,1316068⟩, ⟨0,1,708,127,181902,1053933⟩, ⟨0,1,862,127,215705,1053933⟩, ⟨0,1,864,130,1591961,1316068⟩, ⟨0,1,861,130,1591961,1316068⟩, ⟨0,1,865,130,1591961,1316068⟩, ⟨0,1,871,102,71470,42797⟩, ⟨0,1,878,126,154833,42797⟩, ⟨0,1,886,136,1724569,42797⟩, ⟨0,1,887,138,1595601,1316068⟩, ⟨0,1,721,137,181902,1053933⟩, ⟨0,1,887,137,1724569,1053933⟩, ⟨0,1,889,139,1724569,1316068⟩, ⟨0,1,872,102,71470,42797⟩, ⟨0,1,881,126,154833,42797⟩, ⟨0,1,887,133,154777,42797⟩, ⟨0,1,893,136,1237145,42797⟩, ⟨0,1,898,136,219345,42797⟩, ⟨0,1,902,137,190673,1225792⟩, ⟨0,1,906,138,219345,1316068⟩, ⟨0,1,727,137,181902,1053933⟩, ⟨0,1,909,137,219345,1053933⟩, ⟨0,1,908,139,1466521,1316068⟩, ⟨0,1,911,139,1595601,1316068⟩, ⟨0,1,915,140,154833,939072⟩, ⟨0,1,732,141,153230,115821⟩, ⟨0,1,917,141,1215641,115821⟩, ⟨0,1,909,142,1237145,1426496⟩, ⟨0,1,919,142,1592017,1426496⟩, ⟨0,1,744,138,1590925,50861⟩],
  #[⟨0,1,737,140,181902,918189⟩, ⟨0,1,742,140,214669,918189⟩, ⟨0,1,745,142,1590925,1409700⟩, ⟨0,1,809,104,144046,50861⟩, ⟨0,1,864,138,1075851,50861⟩, ⟨0,1,906,138,1075865,50861⟩, ⟨0,1,915,140,1072281,918189⟩, ⟨0,1,918,142,1247883,1409700⟩, ⟨0,1,906,142,1237145,1409700⟩, ⟨0,1,919,142,1706649,1409700⟩, ⟨0,1,911,144,1724569,1213083⟩, ⟨0,1,923,143,1523865,1213083⟩, ⟨0,1,924,144,1523865,1213083⟩, ⟨0,1,750,145,117390,79981⟩, ⟨0,1,755,145,211085,79981⟩, ⟨0,1,757,146,1587341,1320548⟩, ⟨0,1,763,107,190092,47277⟩, ⟨0,1,769,140,218764,47277⟩, ⟨0,1,776,140,218764,47277⟩, ⟨0,1,779,145,190092,79981⟩, ⟨0,1,780,146,1595020,1320548⟩, ⟨0,1,781,146,1595020,1320548⟩, ⟨0,1,783,147,1509004,1213531⟩, ⟨0,1,784,148,1509004,1213531⟩, ⟨0,1,763,82,47278,47277⟩, ⟨0,1,800,108,202412,1345188⟩, ⟨0,1,809,108,219275,1345188⟩, ⟨0,1,814,107,202405,792749⟩, ⟨0,1,809,109,202405,1316516⟩, ⟨0,1,815,109,1578661,1316516⟩, ⟨0,1,825,103,107366,43245⟩, ⟨0,1,836,127,154763,43245⟩],
  #[⟨0,1,855,137,219275,43245⟩, ⟨0,1,862,140,219275,792749⟩, ⟨0,1,865,142,1595531,1316516⟩, ⟨0,1,873,103,46382,43245⟩, ⟨0,1,880,127,154763,43245⟩, ⟨0,1,887,137,219275,43245⟩, ⟨0,1,897,137,219275,43245⟩, ⟨0,1,901,141,190603,169636⟩, ⟨0,1,905,140,219275,792749⟩, ⟨0,1,906,142,1595531,1316516⟩, ⟨0,1,907,142,1595531,1316516⟩, ⟨0,1,914,145,154763,79981⟩, ⟨0,1,915,146,1591947,1320548⟩, ⟨0,1,916,146,1591947,1320548⟩, ⟨0,1,919,148,1738891,1213531⟩, ⟨0,1,920,147,1509515,1213531⟩, ⟨0,1,921,148,1509515,1213531⟩, ⟨0,1,925,115,1237131,42797⟩, ⟨0,1,926,149,1237131,42797⟩, ⟨0,1,927,150,1724555,1425490⟩, ⟨0,1,928,151,1237131,938066⟩, ⟨0,1,796,88,42798,42797⟩, ⟨0,1,797,88,42798,42797⟩, ⟨0,1,841,97,450716,922669⟩, ⟨0,1,844,97,217763,922669⟩, ⟨0,1,836,96,56483,921773⟩, ⟨0,1,855,105,217763,1155181⟩, ⟨0,1,837,108,171283,925805⟩, ⟨0,1,859,108,1594019,925805⟩, ⟨0,1,863,108,1594019,925805⟩, ⟨0,1,860,110,1368220,1213083⟩, ⟨0,1,864,110,1594019,1213083⟩],
  #[⟨0,1,862,108,217763,954532⟩, ⟨0,1,865,111,1594019,1446043⟩, ⟨0,1,807,88,42798,42797⟩, ⟨0,1,867,97,56546,922669⟩, ⟨0,1,862,96,56483,921773⟩, ⟨0,1,887,105,189091,1155181⟩, ⟨0,1,909,105,60179,1155181⟩, ⟨0,1,917,108,1508003,925805⟩, ⟨0,1,918,110,1507996,1213083⟩, ⟨0,1,915,108,1318051,954532⟩, ⟨0,1,906,111,1335971,1446043⟩, ⟨0,1,919,111,1737379,1446043⟩, ⟨0,1,814,89,47278,47277⟩, ⟨0,1,905,104,60060,1147565⟩, ⟨0,1,914,107,56476,918189⟩, ⟨0,1,916,109,1579676,1409700⟩, ⟨0,1,920,112,1507996,1213083⟩, ⟨0,1,921,113,1507996,1213083⟩, ⟨0,1,834,95,273756,852781⟩, ⟨0,1,844,105,1614172,1344740⟩, ⟨0,1,846,106,1581853,1316068⟩, ⟨0,1,843,95,205597,852781⟩, ⟨0,1,851,105,1581853,1344740⟩, ⟨0,1,857,105,1581853,1344740⟩, ⟨0,1,835,95,44317,795437⟩, ⟨0,1,855,105,1581853,1316068⟩, ⟨0,1,858,106,1581853,1316068⟩, ⟨0,1,939,120,71925,42797⟩, ⟨0,1,941,120,210273,42797⟩, ⟨0,1,945,120,42798,42797⟩, ⟨0,1,945,128,107310,1147565⟩, ⟨0,1,947,128,218211,1147565⟩],
  #[⟨0,1,952,128,218211,1147565⟩, ⟨0,1,956,122,46438,71917⟩, ⟨0,1,958,129,1578213,1316068⟩, ⟨0,1,961,129,1578213,1316068⟩, ⟨0,1,960,127,201957,1053933⟩, ⟨0,1,952,130,201957,1316068⟩, ⟨0,1,959,130,1578213,1316068⟩, ⟨0,1,962,130,1578213,1316068⟩, ⟨0,1,966,126,71925,42797⟩, ⟨0,1,970,133,406574,42797⟩, ⟨0,1,971,136,1737827,42797⟩, ⟨0,1,972,137,1595475,1225792⟩, ⟨0,1,972,137,1737827,1053933⟩, ⟨0,1,973,139,1737827,1316068⟩, ⟨0,1,974,139,1737827,1316068⟩, ⟨0,1,879,102,42798,42797⟩, ⟨0,1,967,126,71925,42797⟩, ⟨0,1,972,133,189539,42797⟩, ⟨0,1,967,136,79989,42797⟩, ⟨0,1,977,136,1508451,42797⟩, ⟨0,1,982,136,219219,42797⟩, ⟨0,1,986,137,190547,1225792⟩, ⟨0,1,988,138,1508577,1316068⟩, ⟨0,1,986,137,1336419,1053933⟩, ⟨0,1,988,139,1508451,1316068⟩, ⟨0,1,982,139,1508451,1316068⟩, ⟨0,1,990,139,1737827,1316068⟩, ⟨0,1,968,138,144501,50861⟩, ⟨0,1,975,138,406581,50861⟩, ⟨0,1,980,138,218211,50861⟩, ⟨0,1,984,140,189539,918189⟩, ⟨0,1,985,142,1594467,1409700⟩],
  #[⟨0,1,980,142,1508451,1409700⟩, ⟨0,1,987,142,1594467,1409700⟩, ⟨0,1,978,143,1737827,1213083⟩, ⟨0,1,979,144,1508451,1213083⟩, ⟨0,1,983,144,1737827,1213083⟩, ⟨0,1,991,143,1508451,1213083⟩, ⟨0,1,992,144,1508451,1213083⟩, ⟨0,1,884,105,73052,1344740⟩, ⟨0,1,902,105,1578220,1344740⟩, ⟨0,1,901,104,1578213,1316068⟩, ⟨0,1,903,106,1578213,1316068⟩, ⟨0,1,950,120,42798,42797⟩, ⟨0,1,985,128,1578339,1147565⟩, ⟨0,1,960,122,46438,71917⟩, ⟨0,1,972,129,201957,1316068⟩, ⟨0,1,986,129,1578213,1316068⟩, ⟨0,1,984,127,58597,1053933⟩, ⟨0,1,980,130,201957,1316068⟩, ⟨0,1,987,130,1578213,1316068⟩, ⟨0,1,971,126,72478,42797⟩, ⟨0,1,1000,136,217756,42797⟩, ⟨0,1,996,137,444038,1225792⟩, ⟨0,1,1000,137,214669,1225792⟩, ⟨0,1,998,137,205667,1053933⟩, ⟨0,1,997,139,1581923,1316068⟩, ⟨0,1,1001,139,1581923,1316068⟩, ⟨0,1,895,102,42798,42797⟩, ⟨0,1,979,126,42798,42797⟩, ⟨0,1,998,133,42798,42797⟩, ⟨0,1,1004,136,73059,42797⟩, ⟨0,1,1008,136,42798,42797⟩, ⟨0,1,1013,137,1316070,1225792⟩],
  #[⟨0,1,1012,138,1578213,1316068⟩, ⟨0,1,1011,137,58597,1053933⟩, ⟨0,1,1009,139,201957,1316068⟩, ⟨0,1,1014,139,1578213,1316068⟩, ⟨0,1,1021,140,154833,939072⟩, ⟨0,1,1021,141,1055901,115821⟩, ⟨0,1,1012,142,153230,1426496⟩, ⟨0,1,1023,142,1704605,1426496⟩, ⟨0,1,1016,138,50862,50861⟩, ⟨0,1,1020,140,56476,918189⟩, ⟨0,1,1016,142,181902,1409700⟩, ⟨0,1,1022,142,1579676,1409700⟩, ⟨0,1,1009,143,144494,1213083⟩, ⟨0,1,1012,144,189084,1213083⟩, ⟨0,1,1015,144,1361542,1213083⟩, ⟨0,1,1017,144,1590925,1213083⟩, ⟨0,1,1024,143,1507996,1213083⟩, ⟨0,1,1025,144,1507996,1213083⟩, ⟨0,1,1029,145,47446,79981⟩, ⟨0,1,1020,146,117390,1320548⟩, ⟨0,1,1030,146,1578773,1320548⟩, ⟨0,1,1021,148,1325198,1213531⟩, ⟨0,1,1016,148,938630,1213531⟩, ⟨0,1,1022,148,1587341,1213531⟩, ⟨0,1,1031,147,1508052,1213531⟩, ⟨0,1,1032,148,1508052,1213531⟩, ⟨0,1,1017,151,1688197,938066⟩, ⟨0,1,1024,150,1509004,938066⟩, ⟨0,1,1025,151,1509004,938066⟩, ⟨0,1,932,115,42798,42797⟩, ⟨0,1,1033,149,1237075,42797⟩, ⟨0,1,1034,150,1724499,1425490⟩],
  #[⟨0,1,1035,151,1237075,938066⟩, ⟨0,1,933,116,1581797,1316068⟩, ⟨0,1,993,131,71470,42797⟩, ⟨0,1,1026,143,71470,42797⟩, ⟨0,1,1033,147,71526,71469⟩, ⟨0,1,1036,150,1581797,1316068⟩, ⟨0,1,1037,152,941073,42797⟩, ⟨0,1,1038,153,1521681,1213083⟩, ⟨0,1,1039,154,941073,641545⟩, ⟨0,1,938,123,109326,42797⟩, ⟨0,1,944,123,210273,42797⟩, ⟨0,1,945,130,1594593,1147565⟩, ⟨0,1,946,132,1586529,1053933⟩, ⟨0,1,945,123,210273,42797⟩, ⟨0,1,948,130,1586529,1147565⟩, ⟨0,1,953,130,1586529,1147565⟩, ⟨0,1,951,123,275814,71917⟩, ⟨0,1,952,130,1587285,1061997⟩, ⟨0,1,954,132,1586277,1053933⟩, ⟨0,1,968,130,42798,42797⟩, ⟨0,1,973,134,189665,42797⟩, ⟨0,1,981,139,219345,42797⟩, ⟨0,1,985,142,190673,926253⟩, ⟨0,1,952,142,181902,791853⟩, ⟨0,1,985,142,1337098,791853⟩, ⟨0,1,988,139,1336545,144493⟩, ⟨0,1,989,144,1738506,1053933⟩, ⟨0,1,956,146,83790,78637⟩, ⟨0,1,960,146,206605,78637⟩, ⟨0,1,962,148,1582861,1057517⟩, ⟨0,1,972,142,218764,46381⟩, ⟨0,1,980,142,218764,46381⟩],
  #[⟨0,1,984,146,190092,78637⟩, ⟨0,1,986,148,1595020,1057517⟩, ⟨0,1,987,148,1595020,1057517⟩, ⟨0,1,991,150,1509004,918189⟩, ⟨0,1,992,151,1509004,918189⟩, ⟨0,1,967,130,117390,1147565⟩, ⟨0,1,973,130,460460,1147565⟩, ⟨0,1,988,130,1607340,1147565⟩, ⟨0,1,985,130,288428,1083053⟩, ⟨0,1,989,132,1578213,1053933⟩, ⟨0,1,972,130,42798,42797⟩, ⟨0,1,1000,139,1587530,42797⟩, ⟨0,1,998,142,210028,791853⟩, ⟨0,1,999,139,1586284,144493⟩, ⟨0,1,1001,144,1586284,1053933⟩, ⟨0,1,980,130,42798,42797⟩, ⟨0,1,999,134,42798,42797⟩, ⟨0,1,1004,139,107436,42797⟩, ⟨0,1,1009,139,42798,42797⟩, ⟨0,1,1012,142,190673,926253⟩, ⟨0,1,1016,142,201957,791853⟩, ⟨0,1,1012,139,58597,144493⟩, ⟨0,1,1009,144,181902,1053933⟩, ⟨0,1,1017,144,1578213,1053933⟩, ⟨0,1,1020,146,154833,78637⟩, ⟨0,1,1021,142,281302,115821⟩, ⟨0,1,1011,148,153230,1057517⟩, ⟨0,1,1022,148,1592017,1057517⟩, ⟨0,1,1012,144,1328782,1061997⟩, ⟨0,1,1023,144,1607893,1061997⟩, ⟨0,1,1014,151,1590925,918189⟩, ⟨0,1,1024,150,1509585,918189⟩],
  #[⟨0,1,1025,151,1509585,918189⟩, ⟨0,1,1026,150,1237201,42797⟩, ⟨0,1,1027,153,1724625,1053933⟩, ⟨0,1,1028,154,1237201,639085⟩, ⟨0,1,1000,134,42798,42797⟩, ⟨0,1,1009,139,219345,42797⟩, ⟨0,1,1011,142,190673,926253⟩, ⟨0,1,1012,142,1595601,791853⟩, ⟨0,1,1013,139,284886,144493⟩, ⟨0,1,1014,144,1595601,1053933⟩, ⟨0,1,1018,150,1509585,918189⟩, ⟨0,1,1019,151,1509585,918189⟩, ⟨0,1,1008,139,219345,42797⟩, ⟨0,1,1010,144,1595601,1053933⟩, ⟨0,1,1007,139,219345,42797⟩, ⟨0,1,1010,139,42798,42797⟩, ⟨0,1,1014,142,190673,926253⟩, ⟨0,1,1017,142,201957,791853⟩, ⟨0,1,1019,144,201957,1053933⟩, ⟨0,1,1022,146,154833,78637⟩, ⟨0,1,1023,142,51926,115821⟩, ⟨0,1,1014,148,153230,1057517⟩, ⟨0,1,1025,148,215761,1057517⟩, ⟨0,1,1017,139,50862,50861⟩, ⟨0,1,1022,142,56476,918189⟩, ⟨0,1,1025,144,203420,1061997⟩, ⟨0,1,1027,150,189084,918189⟩, ⟨0,1,1028,151,189084,918189⟩, ⟨0,1,1030,146,47446,79981⟩, ⟨0,1,1022,148,117390,1058413⟩, ⟨0,1,1032,148,202517,1058413⟩, ⟨0,1,1025,151,211085,918637⟩],
  #[⟨0,1,1034,150,189140,918637⟩, ⟨0,1,1035,151,189140,918637⟩, ⟨0,1,1036,150,42798,42797⟩, ⟨0,1,1038,153,215635,1053933⟩, ⟨0,1,1039,154,154707,639085⟩, ⟨0,1,1030,155,80206,42797⟩, ⟨0,1,1032,155,206605,42797⟩, ⟨0,1,1034,154,189644,42797⟩, ⟨0,1,1035,155,189644,42797⟩, ⟨0,1,1036,151,71470,42797⟩, ⟨0,1,1038,154,215691,530221⟩, ⟨0,1,1039,155,154763,42797⟩, ⟨0,1,1038,151,201957,791853⟩, ⟨0,1,1040,153,42798,42797⟩, ⟨0,1,1041,154,189084,623405⟩, ⟨0,1,1042,155,117642,42797⟩, ⟨0,1,1041,153,58597,1053933⟩, ⟨0,1,1042,154,52115,639085⟩, ⟨0,1,1043,155,42798,42797⟩, ⟨0,0,0,0,0,0⟩]
]

private def row7 (i : Fin 1044) : CertificateRow := arrayAt rows7 i.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checkedRows7 (block : Fin 131) : ∀ j : Fin 8,
    let i := certificateIndex 1044 (8 * block.val + j.val)
    certificateCheck (n := 6) mask6 mask7 value6 value7 (row7 i) i := by
  fin_cases block <;> decide +kernel

private theorem coeff7 (i : Fin 1044) :
    (chromaticPolynomial (decodeEdges 7 (mask7 i))).coeff 1 = value7 i :=
  verify_checked_level mask6 mask7 value6 value7 row7 coeff6
    (check_chunked _ checkedRows7) i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count0 : classCount 0 = 1 := by
  rw [classCount_eq_table mask0 value0 cover0 coeff0]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count1 : classCount 1 = 1 := by
  rw [classCount_eq_table mask1 value1 cover1 coeff1]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count2 : classCount 2 = 2 := by
  rw [classCount_eq_table mask2 value2 cover2 coeff2]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count3 : classCount 3 = 3 := by
  rw [classCount_eq_table mask3 value3 cover3 coeff3]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count4 : classCount 4 = 6 := by
  rw [classCount_eq_table mask4 value4 cover4 coeff4]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count5 : classCount 5 = 13 := by
  rw [classCount_eq_table mask5 value5 cover5 coeff5]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count6 : classCount 6 = 38 := by
  rw [classCount_eq_table mask6 value6 cover6 coeff6]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem count7 : classCount 7 = 122 := by
  rw [classCount_eq_table mask7 value7 cover7 coeff7]
  decide +kernel

theorem counts : (List.range 8).map classCount = [1, 1, 2, 3, 6, 13, 38, 122] := by
  change [classCount 0, classCount 1, classCount 2, classCount 3, classCount 4,
    classCount 5, classCount 6, classCount 7] = _
  rw [count0, count1, count2, count3, count4, count5, count6, count7]

end MO339464
theorem OMA.solution : type_of% @OMA.S_mo_339464.main := ⟨MO339464.eval_eq_colorings, MO339464.counts⟩
