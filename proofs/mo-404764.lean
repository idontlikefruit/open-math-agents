import OMAStatements.S_mo_404764
import Mathlib

namespace OMA.P404764

open OMA.S_mo_404764

/-! ## From `S` to `M` -/

theorem M_rot {x : F} {l : List F} (h : M (x :: l)) : M (l ++ [x]) :=
  M.ex (List.perm_append_singleton x l).symm h

theorem M_unrot {x : F} {l : List F} (h : M (l ++ [x])) : M (x :: l) :=
  M.ex (List.perm_append_singleton x l) h

theorem M_swap {x y : F} (h : M [x, y]) : M [y, x] := M_rot h

theorem M_unpack : ∀ g : List F, M (neg (pack g) :: g)
  | [] => M.unit
  | a :: g => M.tensor (a := neg a) (b := neg (pack g)) (g := [a]) (d := g) M.id (M_unpack g)

theorem M_pack : ∀ (g d : List F), M (g ++ d) → M (pack g :: d)
  | [], d, h => M.bottom h
  | a :: g, d, h => by
      apply M.parr
      have h1 : M (g ++ (a :: d)) := M.ex List.perm_middle.symm h
      exact M.ex (List.Perm.swap a (pack g) d) (M_pack g (a :: d) h1)

theorem M_pack0 {l : List F} (h : M l) : M [pack l] :=
  M_pack l [] (by rw [List.append_nil]; exact h)

theorem M_to_pack {X : F} {h : List F} (H : M (X :: h)) : M [X, pack h] :=
  M_swap (M_pack h [X] (M_rot H))

theorem perm_tc (t x y : F) (g d : List F) :
    (t :: ((g ++ [x]) ++ (d ++ [y]))).Perm (x :: y :: t :: (g ++ d)) := by
  classical
  rw [List.perm_iff_count]
  intro z
  simp only [List.count_cons, List.count_append, List.count_singleton, List.count_nil]
  omega

theorem perm_c (x y : F) (g d : List F) :
    ((g ++ [x]) ++ (d ++ [y])).Perm (x :: y :: (g ++ d)) := by
  classical
  rw [List.perm_iff_count]
  intro z
  simp only [List.count_cons, List.count_append, List.count_singleton, List.count_nil]
  omega

theorem M_edge {a b : F} (h : Edge a b) : M [neg a, b] := by
  induction h with
  | id => exact M.bottom (M_pack0 M.id)
  | unit => exact M.bottom (M_pack0 M.unit)
  | truth => exact M.bottom (M_pack0 M.truth)
  | @bottom g =>
    apply M_to_pack
    exact M.ex (List.Perm.swap _ _ _) (M.bottom (M_unpack g))
  | @ex g d p =>
    apply M_to_pack
    exact M.ex (p.cons _) (M_unpack g)
  | @parr a b g =>
    apply M_to_pack
    exact M_unrot (M.parr (g := g ++ [neg (pack (a :: b :: g))]) (M_rot (M_unpack (a :: b :: g))))
  | @left a b g =>
    apply M_to_pack
    exact M_unrot (M.left (b := b) (g := g ++ [neg (pack (a :: g))]) (M_rot (M_unpack (a :: g))))
  | @right a b g =>
    apply M_to_pack
    exact M_unrot (M.right (a := a) (g := g ++ [neg (pack (b :: g))]) (M_rot (M_unpack (b :: g))))
  | @both a b g =>
    apply M_to_pack
    have h1 : M (F.plus (neg (pack (a :: g))) (neg (pack (b :: g))) :: a :: g) :=
      M.left (M_unpack (a :: g))
    have h2 : M (F.plus (neg (pack (a :: g))) (neg (pack (b :: g))) :: b :: g) :=
      M.right (M_unpack (b :: g))
    exact M_unrot (M.both (M_rot h1) (M_rot h2))
  | @tensor a b g d =>
    apply M_to_pack
    apply M.parr
    exact M.ex (perm_tc _ _ _ _ _)
      (M.tensor (M_rot (M_unpack (a :: g))) (M_rot (M_unpack (b :: d))))
  | @cut a g d =>
    apply M_to_pack
    apply M.parr
    exact M.ex (perm_c _ _ _ _)
      (M.cut (M_rot (M_unpack (a :: g))) (M_rot (M_unpack (neg a :: d))))
  | forkT => exact M.bottom (M.tensor (g := []) (d := []) M.unit M.unit)
  | forkW => exact M.bottom (M.both (g := []) M.unit M.unit)
  | @tl a b c _ ih =>
    apply M.parr
    exact M_rot (M.tensor (g := [neg a]) (d := [neg c]) (M_swap ih) (M_swap M.id))
  | @tr a b c _ ih =>
    apply M.parr
    exact M_rot (M.tensor (g := [neg c]) (d := [neg a]) (M_swap M.id) (M_swap ih))
  | @wl a b c _ ih =>
    exact M_swap (M.both (g := [F.plus (neg a) (neg c)])
      (M_swap (M.left (g := [b]) ih)) (M_swap (M.right (g := [c]) M.id)))
  | @wr a b c _ ih =>
    exact M_swap (M.both (g := [F.plus (neg c) (neg a)])
      (M_swap (M.left (g := [c]) M.id)) (M_swap (M.right (g := [b]) ih)))

theorem M_of_S {g : List F} (h : S g) : M g := by
  induction h with
  | id => exact M.id
  | seed => exact M.unit
  | edge h => exact M_edge h
  | unpack => exact M_unpack _
  | cut _ _ ih1 ih2 => exact M.cut ih1 ih2
  | ex p _ ih => exact M.ex p ih

/-! ## From `M` to `S` -/

abbrev R := Relation.ReflTransGen Edge

theorem S_of_chain {X : F} (h : R F.one X) : S [X] := by
  induction h with
  | refl => exact S.seed
  | tail _ hbc ih => exact S.cut (g := []) (d := [_]) ih (S.edge hbc)

theorem chain_ten {P1 P2 : F} (h1 : R F.one P1) (h2 : R F.one P2) : R F.one (F.ten P1 P2) := by
  have a : R F.one (F.ten F.one F.one) := Relation.ReflTransGen.single Edge.forkT
  have b : R (F.ten F.one F.one) (F.ten P1 F.one) :=
    h1.lift (fun x => F.ten x F.one) (fun _ _ h => Edge.tl h)
  have c : R (F.ten P1 F.one) (F.ten P1 P2) :=
    h2.lift (fun x => F.ten P1 x) (fun _ _ h => Edge.tr h)
  exact a.trans (b.trans c)

theorem chain_conj {P1 P2 : F} (h1 : R F.one P1) (h2 : R F.one P2) : R F.one (F.conj P1 P2) := by
  have a : R F.one (F.conj F.one F.one) := Relation.ReflTransGen.single Edge.forkW
  have b : R (F.conj F.one F.one) (F.conj P1 F.one) :=
    h1.lift (fun x => F.conj x F.one) (fun _ _ h => Edge.wl h)
  have c : R (F.conj P1 F.one) (F.conj P1 P2) :=
    h2.lift (fun x => F.conj P1 x) (fun _ _ h => Edge.wr h)
  exact a.trans (b.trans c)

theorem chain_of_M {g : List F} (h : M g) : R F.one (pack g) := by
  induction h with
  | id => exact Relation.ReflTransGen.single Edge.id
  | cut _ _ ih1 ih2 => exact (chain_ten ih1 ih2).tail Edge.cut
  | ex p _ ih => exact ih.tail (Edge.ex p)
  | unit => exact Relation.ReflTransGen.single Edge.unit
  | bottom _ ih => exact ih.tail Edge.bottom
  | truth => exact Relation.ReflTransGen.single Edge.truth
  | tensor _ _ ih1 ih2 => exact (chain_ten ih1 ih2).tail Edge.tensor
  | parr _ ih => exact ih.tail Edge.parr
  | left _ ih => exact ih.tail Edge.left
  | right _ ih => exact ih.tail Edge.right
  | both _ _ ih1 ih2 => exact (chain_conj ih1 ih2).tail Edge.both

theorem S_of_M {g : List F} (h : M g) : S g :=
  S.cut (g := []) (d := g) (S_of_chain (chain_of_M h)) S.unpack

end OMA.P404764

open OMA.P404764 in
theorem OMA.solution : type_of% @OMA.S_mo_404764.main := fun _ => ⟨S_of_M, M_of_S⟩
