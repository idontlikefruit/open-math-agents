import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1

open scoped BigOperators

namespace SquareFlow

def IsConservative {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e

theorem liftTwoCirculations {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (removed : E) (x y : E → ℤ)
    (hx : IsConservative src tgt x) (hy : IsConservative src tgt y)
    (bounds : ∀ e, |x e| ≤ 1 ∧ |y e| ≤ 1)
    (support : ∀ e, (x e = 0 ∧ y e = 0) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f := by
  let f (e : E) := x e + 2 * y e
  have zero_iff (e : E) : f e = 0 ↔ e = removed := by
    rw [← support e]
    obtain ⟨hb₁,hb₂⟩ := bounds e
    rw [abs_le] at hb₁ hb₂
    dsimp only [f]
    omega
  refine ⟨f, (zero_iff removed).2 rfl, ?_, ?_⟩
  · intro e he
    have hn : f e ≠ 0 := fun h => he ((zero_iff e).1 h)
    refine ⟨abs_pos.mpr hn, ?_⟩
    obtain ⟨hb₁,hb₂⟩ := bounds e
    rw [abs_le] at hb₁ hb₂
    rw [abs_lt]
    dsimp only [f]
    omega
  · intro v
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, hx v, hy v]

/-- Edge-disjoint unit circulations give a unit circulation on their union. -/
theorem sumDisjointCirculations {V E I : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (cycles : Finset I) (f : I → E → ℤ)
    (conservative : ∀ i ∈ cycles, IsConservative src tgt (f i))
    (bound : ∀ i ∈ cycles, ∀ e, f i e ≠ 0 → |f i e| = 1)
    (disjoint : ∀ i ∈ cycles, ∀ j ∈ cycles, ∀ e, f i e ≠ 0 → f j e ≠ 0 → i = j) :
    let g (e : E) := ∑ i ∈ cycles, f i e
    IsConservative src tgt g ∧
      ∀ e, (g e ≠ 0 ↔ ∃ i ∈ cycles, f i e ≠ 0) ∧ (g e ≠ 0 → |g e| = 1) := by
  dsimp only
  constructor
  · intro v
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun e => src e = v))]
    exact Finset.sum_congr rfl fun i hi => conservative i hi v
  · intro e
    by_cases h : ∃ i ∈ cycles, f i e ≠ 0
    · obtain ⟨i, hi, hne⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji =>
        by by_contra hn; exact hji (disjoint j hj i hi e hn hne))]
      exact ⟨⟨fun _ => ⟨i, hi, hne⟩, fun _ => hne⟩, bound i hi e⟩
    · have hzero : (∑ i ∈ cycles, f i e) = 0 :=
        Finset.sum_eq_zero fun i hi => by by_contra hn; exact h ⟨i, hi, hn⟩
      simp [hzero, h]


def LocalColors (a b c : ℤ) : Prop :=
    (a % 4 = 2 ∧ b % 4 = c % 4) ∨
    (b % 4 = 2 ∧ a % 4 = c % 4) ∨
    (c % 4 = 2 ∧ a % 4 = b % 4)

private instance (a b c : ℤ) : Decidable (LocalColors a b c) := by
  unfold LocalColors
  infer_instance

private theorem residueTable : ∀ a b c : Fin 7,
    (a : ℤ) ≠ 3 → (b : ℤ) ≠ 3 → (c : ℤ) ≠ 3 →
    (a : ℤ) + (b : ℤ) + (c : ℤ) = 9 →
    LocalColors ((a : ℤ) - 3) ((b : ℤ) - 3) ((c : ℤ) - 3) := by decide +kernel

theorem signedBounds {a b c : ℤ} (ha : 0 < |a| ∧ |a| < 4)
    (hb : 0 < |b| ∧ |b| < 4) (hc : 0 < |c| ∧ |c| < 4)
    (h : a + b + c = 0) : LocalColors a b c := by
  rcases ha with ⟨ha',ha⟩
  rcases hb with ⟨hb',hb⟩
  rcases hc with ⟨hc',hc⟩
  rw [abs_lt] at ha hb hc
  rw [abs_pos] at ha' hb' hc'
  let a' : Fin 7 := ⟨(a+3).toNat, by omega⟩
  let b' : Fin 7 := ⟨(b+3).toNat, by omega⟩
  let c' : Fin 7 := ⟨(c+3).toNat, by omega⟩
  have ea : (a' : ℤ) = a + 3 := by change (Int.toNat (a+3) : ℤ) = _; omega
  have eb : (b' : ℤ) = b + 3 := by change (Int.toNat (b+3) : ℤ) = _; omega
  have ec : (c' : ℤ) = c + 3 := by change (Int.toNat (c+3) : ℤ) = _; omega
  have good := residueTable a' b' c'
  rw [ea,eb,ec,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at good
  exact good (by omega) (by omega) (by omega) (by omega)

end SquareFlow

namespace SquareFlow

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {G : SimpleGraph V} (src tgt : E → V) (identify : G.Dart → E)

def dartValue (d : G.Dart) (e : E) : ℤ :=
  if e = identify d then (if src e = d.fst then 1 else -1) else 0

def walkValue {a b : V} (w : G.Walk a b) (e : E) : ℤ :=
  (w.darts.map (fun d => dartValue src identify d e)).sum

private theorem dartNet
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (d : G.Dart) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), dartValue src identify d e) -
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), dartValue src identify d e) =
    (if d.snd = v then (1 : ℤ) else 0) - (if d.fst = v then 1 else 0) := by
  have hn := d.adj.ne
  simp only [Finset.sum_filter, dartValue]
  have eval (endpt : E → V) :
      (∑ e : E, if endpt e = v then
        if e = identify d then (if src e = d.fst then (1 : ℤ) else -1) else 0 else 0) =
      if endpt (identify d) = v then (if src (identify d) = d.fst then 1 else -1) else 0 := by
    calc
      _ = ∑ e : E, if e = identify d then
          (if endpt (identify d) = v then (if src (identify d) = d.fst then 1 else -1) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e = identify d
        · subst e; simp
        · simp [he]
      _ = _ := by simp
  rw [eval, eval]
  rcases orient d with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · simp [hs, ht]
  · simp only [hs, ht, hn.symm, if_false]
    split_ifs <;> omega

theorem walkNet
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    {a b : V} (w : G.Walk a b) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), walkValue src identify w e) -
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), walkValue src identify w e) =
    (if b = v then (1 : ℤ) else 0) - (if a = v then 1 else 0) := by
  induction w with
  | nil => simp [walkValue]
  | @cons a b c h w ih =>
    let d : G.Dart := ⟨(a,b),h⟩
    have hh := dartNet src tgt identify orient d v
    change _ = (if b = v then (1 : ℤ) else 0) - (if a = v then 1 else 0) at hh
    simp only [walkValue, SimpleGraph.Walk.darts_cons, List.map_cons,
      List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    change (_ + _) - (_ + _) = _
    linarith only [ih, hh]

omit [Fintype E] in
private theorem listSupport (l : List G.Dart) (hn : (l.map identify).Nodup) (e : E) :
    let v := (l.map (fun d => dartValue src identify d e)).sum
    (e ∉ l.map identify → v = 0) ∧ (e ∈ l.map identify → |v| = 1) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h0,h1⟩ := ih hn.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases h : e = identify d
    · subst e
      rw [h0 hn.1]
      simp only [dartValue, if_true, add_zero, true_or, not_true_eq_false,
        false_implies, true_and, true_implies]
      split_ifs <;> decide
    · have hzero : dartValue src identify d e = 0 := by simp [dartValue, h]
      simpa only [hzero, zero_add, h, false_or] using And.intro h0 h1

theorem cycleCirculation
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    {a : V} (w : G.Walk a a) (hn : (w.darts.map identify).Nodup) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      (∀ e, e ∉ w.darts.map identify → f e = 0) ∧
      (∀ e, e ∈ w.darts.map identify → |f e| = 1) := by
  refine ⟨walkValue src identify w, ?_, ?_, ?_⟩
  · intro v
    exact sub_eq_zero.mp (by simpa using walkNet src tgt identify orient w v)
  · intro e
    exact (listSupport src identify w.darts hn e).1
  · intro e
    exact (listSupport src identify w.darts hn e).2

end SquareFlow
namespace SquareFlow

open SimpleGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Orient the edges of a single component of a graph of disjoint cycles. -/
theorem componentCirculation (G : SimpleGraph V) (hG : G.IsCycles)
    (src tgt : E → V) (identify : G.Dart → E)
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (c : G.ConnectedComponent) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ G.Adj (src e) (tgt e) ∧ src e ∈ c.supp) ∧ (f e ≠ 0 → |f e| = 1) := by
  classical
  let key (e : E) := s(src e, tgt e)
  have key_dart (d : G.Dart) : key (identify d) = d.edge := by
    rcases orient d with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · simp [key, Dart.edge, hs, ht]
    · simp [key, Dart.edge, hs, ht, Sym2.eq_swap]
  by_cases active : ∃ v ∈ c.supp, (G.neighborSet v).Nonempty
  · obtain ⟨v,hv,hn⟩ := active
    obtain ⟨w, hw, hverts⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
    have mapping : (w.darts.map identify).map key = w.edges := by
      rw [List.map_map, Walk.edges_eq_map_darts]
      exact List.map_congr_left (fun d _ => key_dart d)
    have hd : (w.darts.map identify).Nodup :=
      List.Nodup.of_map key (by rw [mapping]; exact hw.isTrail.edges_nodup)
    obtain ⟨f, hf, hz, hu⟩ := cycleCirculation src tgt identify orient w hd
    refine ⟨f, hf, fun e => ⟨?_, ?_⟩⟩
    have hm : e ∈ w.darts.map identify ↔ key e ∈ w.edges := by
      rw [← mapping]
      constructor
      · intro h
        exact List.mem_map.mpr ⟨e,h,rfl⟩
      · intro h
        obtain ⟨e',h',he⟩ := List.mem_map.mp h
        exact unique he ▸ h'
    have adj : key e ∈ w.edges ↔ w.toSubgraph.Adj (src e) (tgt e) :=
      w.mem_edges_toSubgraph.symm
    constructor
    · intro nonzero
      have hmem : e ∈ w.darts.map identify := by by_contra h; exact nonzero (hz e h)
      have hadj := adj.mp (hm.mp hmem)
      exact ⟨w.toSubgraph.adj_sub hadj, hverts ▸ w.toSubgraph.edge_vert hadj⟩
    · rintro ⟨hadj, hs⟩ hz'
      have hv' : src e ∈ w.toSubgraph.verts := hverts.symm ▸ hs
      have hadj' := (hw.adj_toSubgraph_iff_of_isCycles hG hv' (tgt e)).2 hadj
      have unit := hu e (hm.mpr (adj.mpr hadj'))
      simp [hz'] at unit
    · intro h
      by_cases hm' : e ∈ w.darts.map identify
      · exact hu e hm'
      · exact (h (hz e hm')).elim
  · refine ⟨fun _ => 0, by simp [IsConservative], ?_⟩
    intro e
    simp only [ne_eq, not_true_eq_false, false_iff, false_implies, and_true]
    rintro ⟨ha, hs⟩
    exact active ⟨src e, hs, ⟨tgt e, ha⟩⟩

/-- Orient the cycles of a finite simple graph on the edges allowed by its adjacency relation. -/
theorem graphCirculation (G : SimpleGraph V) (hG : G.IsCycles)
    (src tgt : E → V) (identify : G.Dart → E)
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ G.Adj (src e) (tgt e)) ∧ (f e ≠ 0 → |f e| = 1) := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose f hf using componentCirculation G hG src tgt identify orient unique
  have hh := sumDisjointCirculations src tgt Finset.univ f
    (fun c _ => (hf c).1) (fun c _ e => ((hf c).2 e).2)
    (by
      intro i _ j _ e hi hj
      have h₁ := (((hf i).2 e).1.mp hi).2
      have h₂ := (((hf j).2 e).1.mp hj).2
      rw [ConnectedComponent.mem_supp_iff] at h₁ h₂
      exact h₁.symm.trans h₂)
  refine ⟨_, hh.1, fun e => ⟨?_, (hh.2 e).2⟩⟩
  rw [(hh.2 e).1]
  constructor
  · rintro ⟨c, _, hc⟩
    exact (((hf c).2 e).1.mp hc).1
  · intro ha
    refine ⟨G.connectedComponentMk (src e), Finset.mem_univ _, ((hf _).2 e).1.mpr ⟨ha, ?_⟩⟩
    simp

end SquareFlow
namespace SquareFlow

open SimpleGraph

variable {V E : Type*}

def supportGraph (src tgt : E → V) (P : E → Prop) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e, P e ∧ s(src e, tgt e) = s(a,b)
  symm := by
    constructor
    intro a b h
    obtain ⟨hne,e,he,hkey⟩ := h
    exact ⟨hne.symm,e,he,hkey.trans Sym2.eq_swap⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

noncomputable def dartIndex (src tgt : E → V) (P : E → Prop)
    (d : (supportGraph src tgt P).Dart) : E :=
  Classical.choose d.adj.2

theorem dartIndex_support (src tgt : E → V) (P : E → Prop)
    (d : (supportGraph src tgt P).Dart) :
    P (dartIndex src tgt P d) ∧ s(src (dartIndex src tgt P d), tgt (dartIndex src tgt P d)) = d.edge :=
  Classical.choose_spec d.adj.2

theorem dartIndex_orient (src tgt : E → V) (P : E → Prop)
    (d : (supportGraph src tgt P).Dart) :
    (src (dartIndex src tgt P d) = d.fst ∧ tgt (dartIndex src tgt P d) = d.snd) ∨
    (src (dartIndex src tgt P d) = d.snd ∧ tgt (dartIndex src tgt P d) = d.fst) :=
  Sym2.eq_iff.mp (dartIndex_support src tgt P d).2

theorem supportAdj (src tgt : E → V) (P : E → Prop) (e : E)
    (loopless : src e ≠ tgt e)
    (unique : Function.Injective (fun i => s(src i, tgt i))) :
    (supportGraph src tgt P).Adj (src e) (tgt e) ↔ P e := by
  constructor
  · rintro ⟨_,i,hi,hkey⟩
    exact unique hkey ▸ hi
  · intro h
    exact ⟨loopless,e,h,rfl⟩

theorem supportCirculation [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (P : E → Prop) (hG : (supportGraph src tgt P).IsCycles)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ P e) ∧ (f e ≠ 0 → |f e| = 1) := by
  classical
  obtain ⟨f, hf, he⟩ := graphCirculation (supportGraph src tgt P) hG src tgt
    (dartIndex src tgt P) (dartIndex_orient src tgt P) unique
  exact ⟨f,hf,fun e => ⟨(he e).1.trans (supportAdj src tgt P e (loopless e) unique),(he e).2⟩⟩

theorem cardNeighbors (src tgt : E → V) (P : E → Prop) (v : V)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ((supportGraph src tgt P).neighborSet v).ncard =
      Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)} := by
  classical
  let adj := (supportGraph src tgt P).neighborSet v
  let inc := {e : E // P e ∧ (src e = v ∨ tgt e = v)}
  let other (e : E) := if src e = v then tgt e else src e
  have pair (e : inc) : s(src e, tgt e) = s(v,other e) := by
    rcases e.prop.2 with hs | ht
    · simp [other,hs]
    · have hne : src (e : E) ≠ v := by simpa only [ht] using loopless e
      simp [other, hne, ht, Sym2.eq_swap]
  let neighbor (e : inc) : adj := ⟨other e, by
    have ne : v ≠ other e := by
      rcases e.prop.2 with hs | ht
      · simpa [other,hs] using loopless e
      · have hne : src (e : E) ≠ v := by simpa only [ht] using loopless e
        simpa [other,hne,ht] using (loopless e).symm
    exact ⟨ne,e,e.prop.1,pair e⟩⟩
  have bij : Function.Bijective neighbor := by
    constructor
    · intro e f h
      apply Subtype.ext
      apply unique
      change s(src e,tgt e) = s(src f,tgt f)
      rw [pair e,pair f,show other e = other f from congrArg Subtype.val h]
    · intro w
      have hw : v ≠ w ∧ ∃ e, P e ∧ s(src e, tgt e) = s(v, (w : V)) := w.prop
      obtain ⟨_,e,hP,he⟩ := hw
      obtain ⟨hs,ht⟩ | ⟨hs,ht⟩ := Sym2.eq_iff.mp he
      · refine ⟨⟨e,hP,Or.inl hs⟩,Subtype.ext ?_⟩
        change other e = _
        simp [other,hs,ht]
      · refine ⟨⟨e,hP,Or.inr ht⟩,Subtype.ext ?_⟩
        change other e = _
        have hn : src e ≠ v := ht ▸ loopless e
        simp only [other,if_neg hn,hs]
  exact (Nat.card_congr (Equiv.ofBijective neighbor bij)).symm

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- A binary-coordinate support with even incidence is a union of cycles in a cubic graph. -/
theorem evenSupportIsCycles (src tgt : E → V) (P : E → Prop)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (even : ∀ v, Even (Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)})) :
    (supportGraph src tgt P).IsCycles := by
  intro v hv
  have pos := (Set.ncard_pos (s := (supportGraph src tgt P).neighborSet v)).2 hv
  rw [cardNeighbors src tgt P v loopless unique] at pos ⊢
  let incl : {e : E // P e ∧ (src e = v ∨ tgt e = v)} →
      {e : E // src e = v ∨ tgt e = v} := fun e => ⟨e, e.prop.2⟩
  have hb := Nat.card_le_card_of_injective incl (by
    intro x y he
    exact Subtype.ext (congrArg (fun z : {e : E // src e = v ∨ tgt e = v} => (z : E)) he))
  obtain ⟨k,hk⟩ := even v
  have hc := degree v
  omega

theorem liftEvenSupports (src tgt : E → V) (removed : E) (P Q : E → Prop)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (evenP : ∀ v, Even (Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)}))
    (evenQ : ∀ v, Even (Nat.card {e : E // Q e ∧ (src e = v ∨ tgt e = v)}))
    (support : ∀ e, (¬ P e ∧ ¬ Q e) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f := by
  obtain ⟨x,hx,hx'⟩ := supportCirculation src tgt P
    (evenSupportIsCycles src tgt P loopless unique degree evenP) loopless unique
  obtain ⟨y,hy,hy'⟩ := supportCirculation src tgt Q
    (evenSupportIsCycles src tgt Q loopless unique degree evenQ) loopless unique
  apply liftTwoCirculations src tgt removed x y hx hy
  · intro e
    constructor
    · by_cases h : x e = 0
      · simp [h]
      · simp [(hx' e).2 h]
    · by_cases h : y e = 0
      · simp [h]
      · simp [(hy' e).2 h]
  · intro e
    have hx0 := not_congr (hx' e).1
    have hy0 := not_congr (hy' e).1
    simp only [not_not] at hx0 hy0
    rw [hx0,hy0,support]

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

def ModTwoConservative (src tgt : E → V) (x : E → ZMod 2) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), x e =
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), x e

theorem ModTwoConservative.cast {src tgt : E → V} {f : E → ℤ}
    (h : IsConservative src tgt f) : ModTwoConservative src tgt (fun e => f e) := by
  intro v
  have hv := congrArg (fun z : ℤ => (z : ZMod 2)) (h v)
  simpa only [Int.cast_sum] using hv

theorem ModTwoConservative.add {src tgt : E → V} {x y : E → ZMod 2}
    (hx : ModTwoConservative src tgt x) (hy : ModTwoConservative src tgt y) :
    ModTwoConservative src tgt (fun e => x e + y e) := by
  intro v
  simp only [Finset.sum_add_distrib, hx v, hy v]

theorem ModTwoConservative.evenSupport {src tgt : E → V} {x : E → ZMod 2}
    (h : ModTwoConservative src tgt x) (loopless : ∀ e, src e ≠ tgt e) :
    ∀ v, Even (Nat.card {e : E // x e ≠ 0 ∧ (src e = v ∨ tgt e = v)}) := by
  classical
  intro v
  let incoming := Finset.univ.filter (fun e : E => tgt e = v)
  let outgoing := Finset.univ.filter (fun e : E => src e = v)
  let A := incoming.filter (fun e => x e ≠ 0)
  let B := outgoing.filter (fun e => x e ≠ 0)
  have hc (S : Finset E) : (∑ e ∈ S, x e) = ((S.filter (fun e => x e ≠ 0)).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    have hx : ∀ z : ZMod 2, z = (if z ≠ 0 then 1 else 0) := by decide
    exact hx (x e)
  have he : (A.card : ZMod 2) = B.card :=
    (hc incoming).symm.trans ((h v).trans (hc outgoing))
  have hm : A.card % 2 = B.card % 2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro e ha hb
    have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact loopless e (hs.trans ht.symm))
  have hunion : (Finset.univ.filter (fun e : E => x e ≠ 0 ∧ (src e = v ∨ tgt e = v))) =
      A ∪ B := by
    ext e
    simp only [A, B, incoming, outgoing, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hd]
  exact ⟨(A.card + B.card) / 2, by omega⟩

end SquareFlow

namespace SquareFlow

theorem liftModTwo {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (removed : E) (x y : E → ZMod 2)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (hx : ModTwoConservative src tgt x) (hy : ModTwoConservative src tgt y)
    (support : ∀ e, (x e = 0 ∧ y e = 0) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f :=
  liftEvenSupports src tgt removed (fun e => x e ≠ 0) (fun e => y e ≠ 0)
    loopless unique degree (hx.evenSupport loopless) (hy.evenSupport loopless)
    (by simpa only [not_not] using support)

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

def incident (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => src e = v ∨ tgt e = v)

def outward (src : E → V) (v : V) (f : E → ℤ) (e : E) : ℤ :=
  if src e = v then f e else -f e

private theorem incidentUnion [DecidableEq E] (src tgt : E → V) (v : V) :
    incident src tgt v =
      (Finset.univ.filter fun e => src e = v) ∪ (Finset.univ.filter fun e => tgt e = v) := by
  ext e
  simp [incident]

private theorem endpointDisjoint [DecidableEq E] (src tgt : E → V) (v : V)
    (loopless : ∀ e, src e ≠ tgt e) :
    Disjoint (Finset.univ.filter fun e => src e = v) (Finset.univ.filter fun e => tgt e = v) := by
  refine Finset.disjoint_left.mpr fun e hs ht => loopless e ?_
  exact (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm

theorem cubicIncident [DecidableEq E] (src tgt : E → V) (v : V)
    (loopless : ∀ e, src e ≠ tgt e)
    (degree : (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) :
    (incident src tgt v).card = 3 := by
  rwa [incidentUnion, Finset.card_union_of_disjoint (endpointDisjoint src tgt v loopless)]

theorem signedIncidentSum [DecidableEq E] {src tgt : E → V} {f : E → ℤ}
    (loopless : ∀ e, src e ≠ tgt e) (hf : IsConservative src tgt f) (v : V) :
    ∑ e ∈ incident src tgt v, outward src v f e = 0 := by
  rw [incidentUnion, Finset.sum_union (endpointDisjoint src tgt v loopless)]
  have hs : (∑ e ∈ Finset.univ.filter (fun e => src e = v), outward src v f e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e := by
    apply Finset.sum_congr rfl
    intro e he
    simp [outward,(Finset.mem_filter.mp he).2]
  have ht : (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), outward src v f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), -f e := by
    apply Finset.sum_congr rfl
    intro e he
    have hne : src e ≠ v := by
      have hh := (Finset.mem_filter.mp he).2
      simpa only [hh] using loopless e
    simp [outward,hne]
  rw [hs,ht,Finset.sum_neg_distrib,hf v,add_neg_cancel]

end SquareFlow
namespace SquareFlow

abbrev Color := ZMod 2 × ZMod 2

def edgeColor (f g : ℤ) : Color :=
  if (f : ZMod 2) = 0 then (0,1)
  else if (f : ZMod 4) = (g : ZMod 4) then (1,0) else (1,1)

theorem edgeColor_neg (f g : ℤ) : edgeColor (-f) (-g) = edgeColor f g := by
  simp [edgeColor]

theorem edgeColor_ne_zero (f g : ℤ) : edgeColor f g ≠ 0 := by
  unfold edgeColor
  split_ifs <;> decide

def GoodTriple (a b c : Color) : Prop :=
  a + b + c = 0 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a

private instance (a b c : Color) : Decidable (GoodTriple a b c) := by
  unfold GoodTriple
  infer_instance

private theorem GoodTriple.rotate {a b c : Color} (h : GoodTriple a b c) :
    GoodTriple b c a := by
  obtain ⟨hs,hab,hbc,hca⟩ := h
  exact ⟨by rw [show b + c + a = a + b + c by abel, hs], hbc,hca,hab⟩

private theorem canonicalColors {a b c x y z : ℤ}
    (ha : (a : ZMod 2) = 0) (hb : (b : ZMod 2) ≠ 0) (hc : (c : ZMod 2) ≠ 0)
    (hbc : (b : ZMod 4) = (c : ZMod 4))
    (hy : |y| = 1) (hz : z = -y) :
    GoodTriple (edgeColor a x) (edgeColor b y) (edgeColor c z) := by
  have hn : (y : ZMod 4) ≠ (-y : ℤ) := by
    have hh : y = 1 ∨ y = -1 := by rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hy; exact hy
    rcases hh with rfl | rfl <;> decide
  unfold edgeColor
  rw [if_pos ha,if_neg hb,if_neg hc,← hbc,hz]
  split_ifs with h1 h2 h2
  · exact (hn (h1.symm.trans h2)).elim
  · decide
  · decide
  · exfalso
    have h3 : (b : ZMod 4) = 1 ∨ (b : ZMod 4) = -1 := by
      have hh : ∀ k : ZMod 4, k.val % 2 = 1 → k = 1 ∨ k = -1 := by decide
      apply hh
      have hb' : b % 2 ≠ 0 := by
        intro h
        apply hb
        exact (ZMod.intCast_eq_intCast_iff' b 0 2).2 (by simpa using h)
      have hval := ZMod.val_intCast (n := 4) b
      omega
    have hh : y = 1 ∨ y = -1 := by rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hy; exact hy
    rcases hh with rfl | rfl <;> rcases h3 with h3 | h3 <;> first | exact h1 h3 | exact h2 h3

private theorem localColorTriple {a b c x y z : ℤ}
    (ha : 0 < |a| ∧ |a| < 4) (hb : 0 < |b| ∧ |b| < 4) (hc : 0 < |c| ∧ |c| < 4)
    (sum : a + b + c = 0) (sum' : x + y + z = 0)
    (sx : if (a : ZMod 2) = 0 then x = 0 else |x| = 1)
    (sy : if (b : ZMod 2) = 0 then y = 0 else |y| = 1)
    (sz : if (c : ZMod 2) = 0 then z = 0 else |z| = 1) :
    GoodTriple (edgeColor a x) (edgeColor b y) (edgeColor c z) := by
  have residues := signedBounds ha hb hc sum
  have hb₁ := abs_lt.mp hb.2
  have hc₁ := abs_lt.mp hc.2
  have ha₁ := abs_lt.mp ha.2
  have ha₀ := abs_pos.mp ha.1
  have hb₀ := abs_pos.mp hb.1
  have hc₀ := abs_pos.mp hc.1
  have cast_zero (w : ℤ) : (w : ZMod 2) = 0 ↔ w % 2 = 0 := by
    simpa using ZMod.intCast_eq_intCast_iff' w 0 2
  rw [LocalColors] at residues
  rcases residues with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have ea : (a : ZMod 2) = 0 := (cast_zero a).2 (by omega)
    have eb : (b : ZMod 2) ≠ 0 := (cast_zero b).not.mpr (by omega)
    have ec : (c : ZMod 2) ≠ 0 := (cast_zero c).not.mpr (by omega)
    rw [if_pos ea] at sx
    rw [if_neg eb] at sy
    exact canonicalColors ea eb ec ((ZMod.intCast_eq_intCast_iff' b c 4).2 h2) sy (by omega)
  · have ea : (a : ZMod 2) ≠ 0 := (cast_zero a).not.mpr (by omega)
    have eb : (b : ZMod 2) = 0 := (cast_zero b).2 (by omega)
    have ec : (c : ZMod 2) ≠ 0 := (cast_zero c).not.mpr (by omega)
    rw [if_pos eb] at sy
    rw [if_neg ec] at sz
    exact (canonicalColors eb ec ea ((ZMod.intCast_eq_intCast_iff' a c 4).2 h2).symm sz (by omega)).rotate.rotate
  · have ea : (a : ZMod 2) ≠ 0 := (cast_zero a).not.mpr (by omega)
    have eb : (b : ZMod 2) ≠ 0 := (cast_zero b).not.mpr (by omega)
    have ec : (c : ZMod 2) = 0 := (cast_zero c).2 (by omega)
    rw [if_pos ec] at sz
    rw [if_neg ea] at sx
    exact (canonicalColors ec ea eb ((ZMod.intCast_eq_intCast_iff' a b 4).2 h2) sx (by omega)).rotate

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

theorem cubicDegree (src tgt : E → V)
    (loopless : ∀ e, src e ≠ tgt e)
    (degree : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) :
    ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3 := by
  intro v
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (cubicIncident src tgt v loopless (degree v)).le

omit [Fintype E] [DecidableEq E] in
private theorem colorOutward (src : E → V) (v : V) (f g : E → ℤ) (e : E) :
    edgeColor (outward src v f e) (outward src v g e) = edgeColor (f e) (g e) := by
  by_cases h : src e = v <;> simp [outward,h,edgeColor_neg]

private theorem modTwoOfIncidentSum {src tgt : E → V} (loopless : ∀ e, src e ≠ tgt e)
    {x : E → ZMod 2} (hx : ∀ v, ∑ e ∈ incident src tgt v, x e = 0) :
    ModTwoConservative src tgt x := by
  intro v
  have hh := hx v
  rw [incidentUnion, Finset.sum_union (endpointDisjoint src tgt v loopless)] at hh
  exact (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide) _ _ hh

/-- A proper nonzero binary edge coloring together with its two conserved coordinates. -/
structure ProperColoring (src tgt : E → V) (c : E → Color) : Prop where
  nonzero : ∀ e, c e ≠ 0
  distinct : ∀ v e e', e ∈ incident src tgt v → e' ∈ incident src tgt v → e ≠ e' → c e ≠ c e'
  firstConservative : ModTwoConservative src tgt (fun e => (c e).1)
  secondConservative : ModTwoConservative src tgt (fun e => (c e).2)

theorem properOfConservative {src tgt : E → V} (c : E → Color)
    (loopless : ∀ e, src e ≠ tgt e)
    (degree : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (h₁ : ModTwoConservative src tgt (fun e => (c e).1))
    (h₂ : ModTwoConservative src tgt (fun e => (c e).2))
    (nonzero : ∀ e, c e ≠ 0) : ProperColoring src tgt c := by
  refine ⟨nonzero, ?_, h₁, h₂⟩
  intro v e e' he he' hne
  obtain ⟨a,b,d,hab,had,hbd,hset⟩ :=
    Finset.card_eq_three.mp (cubicIncident src tgt v loopless (degree v))
  have z (x : E → ZMod 2) (hx : ModTwoConservative src tgt x) :
      x a + x b + x d = 0 := by
    have hh : ∑ i ∈ incident src tgt v, x i = 0 := by
      rw [incidentUnion, Finset.sum_union (endpointDisjoint src tgt v loopless), hx v]
      exact (show ∀ x : ZMod 2, x+x=0 by decide) _
    rw [hset] at hh
    simpa [hab,had,hbd,add_assoc] using hh
  have zero : c a + c b + c d = 0 :=
    Prod.ext (z _ h₁) (z _ h₂)
  have check : ∀ A B D : Color, A ≠ 0 → B ≠ 0 → D ≠ 0 → A+B+D=0 →
      GoodTriple A B D := by decide +kernel
  obtain ⟨_, hca,hcb,hcd⟩ := check (c a) (c b) (c d) (nonzero a) (nonzero b) (nonzero d) zero
  rw [hset] at he he'
  simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;> aesop

theorem initialColoring [Fintype V] (src tgt : E → V)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (f : E → ℤ) (hf : IsConservative src tgt f) (bounds : ∀ e, 0 < |f e| ∧ |f e| < 4) :
    ∃ c : E → Color, ProperColoring src tgt c := by
  classical
  let P (e : E) := (f e : ZMod 2) ≠ 0
  have parity := (ModTwoConservative.cast hf).evenSupport loopless
  obtain ⟨g,hg,hgu⟩ := supportCirculation src tgt P
    (evenSupportIsCycles src tgt P loopless unique (cubicDegree src tgt loopless degree) parity)
    loopless unique
  let c (e : E) := edgeColor (f e) (g e)
  have triple (v : V) :
      ∃ a b d : E, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ incident src tgt v = {a,b,d} ∧
        GoodTriple (c a) (c b) (c d) := by
    obtain ⟨a,b,d,hab,had,hbd,hset⟩ :=
      Finset.card_eq_three.mp (cubicIncident src tgt v loopless (degree v))
    refine ⟨a,b,d,hab,had,hbd,hset,?_⟩
    have trip {u : E → ℤ} (hu : IsConservative src tgt u) :
        outward src v u a + outward src v u b + outward src v u d = 0 := by
      have hh := signedIncidentSum loopless hu v
      rw [hset] at hh
      simpa [hab,had,hbd,add_assoc] using hh
    have localBounds (e : E) :
        0 < |outward src v f e| ∧ |outward src v f e| < 4 := by
      by_cases h : src e = v <;> simpa [outward,h] using bounds e
    have unit (e : E) :
        if (outward src v f e : ZMod 2) = 0 then outward src v g e = 0
        else |outward src v g e| = 1 := by
      have hzero : (g e = 0) ↔ (f e : ZMod 2) = 0 := by
        simpa [P] using not_congr (hgu e).1
      have ht : (if (f e : ZMod 2) = 0 then g e = 0 else |g e| = 1) := by
        split_ifs with h
        · exact hzero.mpr h
        · exact (hgu e).2 (fun hn => h (hzero.mp hn))
      by_cases he : src e = v <;> simpa [outward,he] using ht
    simpa only [colorOutward] using
      localColorTriple (localBounds a) (localBounds b) (localBounds d)
        (trip hf) (trip hg) (unit a) (unit b) (unit d)
  have coords (v : V) :
      (∑ e ∈ incident src tgt v, (c e).1) = 0 ∧
        (∑ e ∈ incident src tgt v, (c e).2) = 0 := by
    obtain ⟨a,b,d,hab,had,hbd,hset,h⟩ := triple v
    rw [hset]
    have h₁ := congrArg Prod.fst h.1
    have h₂ := congrArg Prod.snd h.1
    exact ⟨by simpa [hab,had,hbd,add_assoc] using h₁,
      by simpa [hab,had,hbd,add_assoc] using h₂⟩
  exact ⟨c, properOfConservative c loopless degree
    (modTwoOfIncidentSum loopless (fun v => (coords v).1))
    (modTwoOfIncidentSum loopless (fun v => (coords v).2))
    (fun e => edgeColor_ne_zero _ _)⟩

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem ModTwoConservative.scale {src tgt : E → V} {x : E → ZMod 2}
    (hx : ModTwoConservative src tgt x) (a : ZMod 2) :
    ModTwoConservative src tgt (fun e => a * x e) := by
  intro v
  simp only [← Finset.mul_sum, hx v]

def shiftColors (c : E → Color) (f : E → ℤ) (k : Color) (e : E) : Color :=
  c e + (k.1 * (f e : ZMod 2), k.2 * (f e : ZMod 2))

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem shiftColors_apply (c : E → Color) (f : E → ℤ) (k : Color) (e : E)
    (bound : f e ≠ 0 → |f e| = 1) :
    shiftColors c f k e = if f e = 0 then c e else c e + k := by
  by_cases h : f e = 0
  · simp [shiftColors,h]
  · have hh := bound h
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hh
    rcases hh with hh | hh
    · simp [shiftColors,hh]
    · have hcast : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      simp [shiftColors,hh,hcast]

omit [DecidableEq E] in
theorem shiftColors_conservative {src tgt : E → V} {c : E → Color} {f : E → ℤ}
    (hc₁ : ModTwoConservative src tgt (fun e => (c e).1))
    (hc₂ : ModTwoConservative src tgt (fun e => (c e).2))
    (hf : IsConservative src tgt f) (k : Color) :
    ModTwoConservative src tgt (fun e => (shiftColors c f k e).1) ∧
      ModTwoConservative src tgt (fun e => (shiftColors c f k e).2) := by
  exact ⟨hc₁.add ((ModTwoConservative.cast hf).scale k.1),
    hc₂.add ((ModTwoConservative.cast hf).scale k.2)⟩

private theorem color_add_zero : ∀ a b : Color, a + b = 0 ↔ a = b := by decide +kernel

/-- Shift the colors around a unit circulation that contains the removed color exactly once. -/
theorem removeWithCirculation [Fintype V] {src tgt : E → V} {c : E → Color}
    (hc : ProperColoring src tgt c) (removed : E) {f : E → ℤ}
    (hf : IsConservative src tgt f)
    (bound : ∀ e, f e ≠ 0 → |f e| = 1)
    (once : ∀ e, f e ≠ 0 ∧ c e = c removed ↔ e = removed)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3) :
    ∃ g : E → ℤ, g removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |g e| ∧ |g e| < 4) ∧ IsConservative src tgt g := by
  let c' := shiftColors c f (c removed)
  have he (e : E) : c' e = 0 ↔ e = removed := by
    change shiftColors c f (c removed) e = 0 ↔ _
    rw [shiftColors_apply c f (c removed) e (bound e), ← once e]
    by_cases h : f e = 0
    · simp [h,hc.nonzero e]
    · simp [h,color_add_zero]
  have hs := shiftColors_conservative hc.firstConservative hc.secondConservative hf (c removed)
  exact liftModTwo src tgt removed (fun e => (c' e).1) (fun e => (c' e).2)
    loopless unique degree hs.1 hs.2
    (fun e => (Prod.ext_iff (x := c' e) (y := 0)).symm.trans (he e))

end SquareFlow
namespace SquareFlow

open SimpleGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Orient a square with four distinct vertices in either direction. -/
theorem squareCirculation (G : SimpleGraph V) (src tgt : E → V) (identify : G.Dart → E)
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    let e₁ := identify ⟨(a,b),hab⟩
    let e₂ := identify ⟨(b,c),hbc⟩
    let e₃ := identify ⟨(c,d),hcd⟩
    let e₄ := identify ⟨(d,a),hda⟩
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ e ∈ [e₁,e₂,e₃,e₄]) ∧ (f e ≠ 0 → |f e| = 1) := by
  dsimp only
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have key_dart (x : G.Dart) : s(src (identify x),tgt (identify x)) = x.edge :=
    Sym2.eq_iff.mpr (orient x)
  have mapping : (w.darts.map identify).map (fun e => s(src e,tgt e)) = w.edges := by
    rw [List.map_map, Walk.edges_eq_map_darts]
    exact List.map_congr_left (fun x _ => key_dart x)
  have hnodup : (w.darts.map identify).Nodup := by
    apply List.Nodup.of_map (fun e => s(src e,tgt e))
    rw [mapping]
    simp [w, List.nodup_cons, hac, hac.symm, hbd,
      hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm]
  obtain ⟨f,hf,hz,hu⟩ := cycleCirculation src tgt identify orient w hnodup
  refine ⟨f,hf,fun e => ?_⟩
  change (f e ≠ 0 ↔ e ∈ w.darts.map identify) ∧ (f e ≠ 0 → |f e| = 1)
  by_cases hm : e ∈ w.darts.map identify
  · have hb := hu e hm
    have hn : f e ≠ 0 := by intro h; simp [h] at hb
    simp [hm, hn, hb]
  · simp [hm, hz e hm]

theorem removeFromThreeColorSquare [Fintype V] {src tgt : E → V} {c : E → Color}
    (hc : ProperColoring src tgt c) (a b d e : E) {f : E → ℤ}
    (hf : IsConservative src tgt f)
    (hmask : ∀ i, (f i ≠ 0 ↔ i ∈ [a,b,d,e]) ∧ (f i ≠ 0 → |f i| = 1))
    (hab : c a ≠ c b) (hbd : c b ≠ c d) (hde : c d ≠ c e) (hea : c e ≠ c a)
    (three : c a ≠ c d ∨ c b ≠ c e)
    (loopless : ∀ i, src i ≠ tgt i)
    (unique : Function.Injective (fun i => s(src i, tgt i)))
    (degree : ∀ v, Nat.card {i : E // src i = v ∨ tgt i = v} ≤ 3) :
    ∃ removed : E, ∃ g : E → ℤ, g removed = 0 ∧
      (∀ i, i ≠ removed → 0 < |g i| ∧ |g i| < 4) ∧ IsConservative src tgt g := by
  rcases three with hd | he
  · refine ⟨a, removeWithCirculation hc a hf (fun i => (hmask i).2) ?_ loopless unique degree⟩
    intro i
    rw [(hmask i).1]
    constructor
    · rintro ⟨hi,hcolor⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rfl
      · exact (hab hcolor.symm).elim
      · exact (hd hcolor.symm).elim
      · exact (hea hcolor).elim
    · rintro rfl
      simp
  · refine ⟨b, removeWithCirculation hc b hf (fun i => (hmask i).2) ?_ loopless unique degree⟩
    intro i
    rw [(hmask i).1]
    constructor
    · rintro ⟨hi,hcolor⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hab hcolor).elim
      · rfl
      · exact (hbd hcolor.symm).elim
      · exact (he hcolor.symm).elim
    · rintro rfl
      simp

end SquareFlow

namespace SquareFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private def colorProjection (k c : Color) : ZMod 2 := k.1 * c.2 + k.2 * c.1

private theorem colorProjection_support :
    ∀ k c : Color, k ≠ 0 → c ≠ 0 → (colorProjection k c ≠ 0 ↔ c ≠ k) := by
  unfold colorProjection
  decide +kernel

omit [DecidableEq E] in
/-- Keeping the two colors different from k gives a graph of cycles. -/
theorem bicolorCycles {src tgt : E → V} {c : E → Color} (hc : ProperColoring src tgt c)
    (k : Color) (hk : k ≠ 0) (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {i : E // src i = v ∨ tgt i = v} ≤ 3) :
    (supportGraph src tgt (fun e => c e ≠ k)).IsCycles := by
  have conserve : ModTwoConservative src tgt (fun e => colorProjection k (c e)) :=
    (hc.secondConservative.scale k.1).add (hc.firstConservative.scale k.2)
  have he := conserve.evenSupport loopless
  simp only [colorProjection_support k _ hk (hc.nonzero _)] at he
  exact evenSupportIsCycles src tgt _ loopless unique degree he

end SquareFlow

namespace SquareFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Swap the two allowed colors on just one connected component. -/
theorem swapBicolorComponent {src tgt : E → V} {c : E → Color}
    (hc : ProperColoring src tgt c) (k : Color) (hk : k ≠ 0)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (C : (supportGraph src tgt (fun e => c e ≠ k)).ConnectedComponent) :
    ∃ c' : E → Color, ProperColoring src tgt c' ∧
      ∀ e, ((c e ≠ k ∧ src e ∈ C.supp) → c' e = c e + k) ∧
        (¬ (c e ≠ k ∧ src e ∈ C.supp) → c' e = c e) := by
  let P (e : E) := c e ≠ k
  let G := supportGraph src tgt P
  have hG : G.IsCycles :=
    bicolorCycles hc k hk loopless unique (cubicDegree src tgt loopless degree)
  obtain ⟨f,hf,hunit⟩ := componentCirculation G hG src tgt (dartIndex src tgt P)
    (dartIndex_orient src tgt P) unique C
  have support (e : E) : f e ≠ 0 ↔ c e ≠ k ∧ src e ∈ C.supp := by
    exact (hunit e).1.trans (and_congr_left' (supportAdj src tgt P e (loopless e) unique))
  let c' := shiftColors c f k
  have he (e : E) : c' e = if f e = 0 then c e else c e + k :=
    shiftColors_apply c f k e (hunit e).2
  have hne (e : E) : c' e ≠ 0 := by
    by_cases h : f e = 0
    · simpa [he,h] using hc.nonzero e
    · simpa [he,h,color_add_zero] using ((support e).1 h).1
  obtain ⟨h₁,h₂⟩ := shiftColors_conservative hc.firstConservative hc.secondConservative hf k
  refine ⟨c',properOfConservative c' loopless degree h₁ h₂ hne,fun e => ⟨?_,?_⟩⟩
  · intro h
    simp [he,(support e).2 h]
  · intro h
    have hz : f e = 0 := by
      by_contra hn
      exact h ((support e).1 hn)
    simp [he,hz]

end SquareFlow

namespace SquareFlow

open SimpleGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A forbidden-color edge with endpoints connected by allowed colors is removable. -/
theorem removeChord {src tgt : E → V} {c : E → Color}
    (hc : ProperColoring src tgt c) (chord : E)
    (reachable : (supportGraph src tgt (fun e => c e ≠ c chord)).Reachable (tgt chord) (src chord))
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun i => s(src i, tgt i)))
    (degree : ∀ v, Nat.card {i : E // src i = v ∨ tgt i = v} ≤ 3) :
    ∃ f : E → ℤ, f chord = 0 ∧
      (∀ i, i ≠ chord → 0 < |f i| ∧ |f i| < 4) ∧ IsConservative src tgt f := by
  let P (e : E) := c e ≠ c chord
  let B := supportGraph src tgt P
  let ix := dartIndex src tgt P
  obtain ⟨p,hp⟩ := reachable.exists_isPath
  have mapped : (p.darts.map ix).map (fun i => s(src i,tgt i)) = p.edges := by
    rw [List.map_map, Walk.edges_eq_map_darts]
    exact List.map_congr_left (fun d _ => (dartIndex_support src tgt P d).2)
  have hn : (p.darts.map ix).Nodup :=
    List.Nodup.of_map _ (mapped.symm ▸ hp.isTrail.edges_nodup)
  have kept (i : E) (hi : i ∈ p.darts.map ix) : c i ≠ c chord := by
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hi
    exact (dartIndex_support src tgt P d).1
  let g (i : E) : ℤ := walkValue src ix p i + if i = chord then 1 else 0
  have hz : walkValue src ix p chord = 0 :=
    (listSupport src ix p.darts hn chord).1 (fun hi => kept chord hi rfl)
  have hunit (i : E) : g i ≠ 0 → |g i| = 1 := by
    by_cases h : i = chord
    · subst i
      simp [g,hz]
    · have hval : g i = walkValue src ix p i := by simp [g,h]
      intro hne
      rw [hval] at hne ⊢
      have hm : i ∈ p.darts.map ix := by
        by_contra hi
        exact hne ((listSupport src ix p.darts hn i).1 hi)
      exact (listSupport src ix p.darts hn i).2 hm
  have cons : IsConservative src tgt g := by
    intro v
    have hh := walkNet src tgt ix (dartIndex_orient src tgt P) p v
    simp only [g,Finset.sum_add_distrib]
    have delta (endpt : E → V) :
        (∑ i ∈ Finset.univ.filter (fun i => endpt i = v), if i = chord then (1 : ℤ) else 0) =
          if endpt chord = v then 1 else 0 := by
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [delta,delta]
    linarith only [hh]
  apply removeWithCirculation hc chord cons hunit _ loopless unique degree
  intro i
  constructor
  · rintro ⟨hg,hc'⟩
    by_contra hne
    have hval : g i = walkValue src ix p i := by simp [g,hne]
    have hm : i ∈ p.darts.map ix := by
      by_contra hi
      exact hg (hval.trans ((listSupport src ix p.darts hn i).1 hi))
    exact kept i hm hc'
  · rintro rfl
    simp [g,hz]

end SquareFlow

namespace SquareFlow

open SimpleGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem squareRemoval (src tgt : E → V)
    (loopless : ∀ i, src i ≠ tgt i)
    (unique : Function.Injective (fun i => s(src i, tgt i)))
    (degree : ∀ v, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    {c : E → Color} (hc : ProperColoring src tgt c)
    (a b d e : V)
    (hab : (supportGraph src tgt (fun _ => True)).Adj a b)
    (hbd : (supportGraph src tgt (fun _ => True)).Adj b d)
    (hde : (supportGraph src tgt (fun _ => True)).Adj d e)
    (hea : (supportGraph src tgt (fun _ => True)).Adj e a)
    (had : a ≠ d) (hbe : b ≠ e) :
    ∃ removed : E, ∃ f : E → ℤ, f removed = 0 ∧
      (∀ i, i ≠ removed → 0 < |f i| ∧ |f i| < 4) ∧ IsConservative src tgt f := by
  let G := supportGraph src tgt (fun _ => True)
  let ix := dartIndex src tgt (fun _ => True)
  let i₁ := ix ⟨(a,b),hab⟩
  let i₂ := ix ⟨(b,d),hbd⟩
  let i₃ := ix ⟨(d,e),hde⟩
  let i₄ := ix ⟨(e,a),hea⟩
  let key (i : E) := s(src i,tgt i)
  have k₁ : key i₁ = s(a,b) := (dartIndex_support src tgt _ _).2
  have k₂ : key i₂ = s(b,d) := (dartIndex_support src tgt _ _).2
  have k₃ : key i₃ = s(d,e) := (dartIndex_support src tgt _ _).2
  have k₄ : key i₄ = s(e,a) := (dartIndex_support src tgt _ _).2
  have adjacent {col : E → Color} (hcol : ProperColoring src tgt col)
      {u v w : V} {i j : E} (kᵢ : key i = s(u,v)) (kⱼ : key j = s(v,w))
      (huv : u ≠ v) (huw : u ≠ w) : col i ≠ col j := by
    have him : i ∈ incident src tgt v := by
      rcases Sym2.eq_iff.mp kᵢ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [incident,h₁,h₂]
    have hjm : j ∈ incident src tgt v := by
      rcases Sym2.eq_iff.mp kⱼ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [incident,h₁,h₂]
    apply hcol.distinct v i j him hjm
    intro h
    rcases Sym2.eq_iff.mp (kᵢ.symm.trans ((congrArg key h).trans kⱼ)) with h' | h'
    · exact huv h'.1
    · exact huw h'.1
  obtain ⟨g,hg,hunit⟩ := squareCirculation G src tgt ix
    (dartIndex_orient src tgt _) a b d e hab hbd hde hea had hbe
  have deg := cubicDegree src tgt loopless degree
  have useThree {col : E → Color} (hcol : ProperColoring src tgt col)
      (three : col i₁ ≠ col i₃ ∨ col i₂ ≠ col i₄) : _ :=
    removeFromThreeColorSquare hcol i₁ i₂ i₃ i₄ hg hunit
      (adjacent hcol k₁ k₂ hab.ne had)
      (adjacent hcol k₂ k₃ hbd.ne hbe)
      (adjacent hcol k₃ k₄ hde.ne had.symm)
      (adjacent hcol k₄ k₁ hea.ne hbe.symm)
      three loopless unique deg
  by_cases three : c i₁ ≠ c i₃ ∨ c i₂ ≠ c i₄
  · exact useThree hc three
  · push Not at three
    let B := supportGraph src tgt (fun i => c i ≠ c i₂)
    have h₁ : c i₁ ≠ c i₂ := adjacent hc k₁ k₂ hab.ne had
    have h₃ : c i₃ ≠ c i₂ := three.1 ▸ h₁
    have b₁ : B.Adj a b := ⟨hab.ne,i₁,h₁,k₁⟩
    have b₃ : B.Adj d e := ⟨hde.ne,i₃,h₃,k₃⟩
    by_cases hr : B.Reachable b d
    · refine ⟨i₂,removeChord hc i₂ ?_ loopless unique deg⟩
      rcases Sym2.eq_iff.mp k₂ with ⟨hs,ht⟩ | ⟨hs,ht⟩
      · simpa only [hs,ht] using hr.symm
      · simpa only [hs,ht] using hr
    · let C := B.connectedComponentMk b
      have hb : b ∈ C.supp := rfl
      have ha : a ∈ C.supp := (C.mem_supp_congr_adj b₁).2 hb
      have hd : d ∉ C.supp := by
        intro h
        exact hr (ConnectedComponent.exact h.symm)
      have he : e ∉ C.supp := fun h => hd ((C.mem_supp_congr_adj b₃).2 h)
      have hs₁ : src i₁ ∈ C.supp := by
        rcases Sym2.eq_iff.mp k₁ with ⟨hs,_⟩ | ⟨hs,_⟩
        · exact hs ▸ ha
        · exact hs ▸ hb
      have hs₃ : src i₃ ∉ C.supp := by
        rcases Sym2.eq_iff.mp k₃ with ⟨hs,_⟩ | ⟨hs,_⟩
        · exact hs ▸ hd
        · exact hs ▸ he
      obtain ⟨c',hc',hchange⟩ :=
        swapBicolorComponent hc (c i₂) (hc.nonzero i₂) loopless unique degree C
      apply useThree hc'
      left
      rw [(hchange i₁).1 ⟨h₁,hs₁⟩, (hchange i₃).2 (fun h => hs₃ h.2), ← three.1]
      intro h
      exact hc.nonzero i₂ (add_left_cancel (h.trans (add_zero _).symm))

end SquareFlow

open OMA.S_opg_3_edge_coloring_conjecture

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.H1 := by
  classical
  intro V E _ _ _ src tgt _ _ degree parallel _ square initial
  obtain ⟨f, bound, conserve⟩ := initial
  have loops := OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1.no_loops
    V E src tgt degree f bound conserve
  have unique : Function.Injective (fun i => s(src i, tgt i)) := by
    intro i j h
    by_contra hn
    exact parallel ⟨i,j,hn,loops i,Sym2.eq_iff.mp h.symm⟩
  have adj {a b : V} (h : (underlying src tgt).Adj a b) :
      (SquareFlow.supportGraph src tgt (fun _ => True)).Adj a b := by
    rcases (SimpleGraph.fromRel_adj _ a b).mp h with ⟨hne, ⟨i,hi⟩ | ⟨i,hi⟩⟩
    · exact ⟨hne,i,trivial,Sym2.eq_iff.mpr (Or.inl hi)⟩
    · exact ⟨hne,i,trivial,Sym2.eq_iff.mpr (Or.inr hi)⟩
  obtain ⟨c,hc⟩ := SquareFlow.initialColoring src tgt loops unique degree f conserve bound
  obtain ⟨a,b,d,e,had,hbe,hab,hbd,hde,hea⟩ := square
  exact SquareFlow.squareRemoval src tgt loops unique degree hc a b d e
    (adj hab) (adj hbd) (adj hde) (adj hea) had hbe
