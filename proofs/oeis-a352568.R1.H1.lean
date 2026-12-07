import OMAReductions.R_oeis_a352568_R1
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic

open OMA.S_oeis_a352568

private def dsOK (n : ℕ) (l : List ℕ) : Bool :=
  (List.range (n+1)).all fun d =>
    if 0 < d ∧ d ∣ n then decide ((l.filter (fun s => decide (d ∣ s))).length ≤ n-d) else true

private theorem dsOK_iff {n : ℕ} (hn : 0 < n) (l : List ℕ) :
    dsOK n l = true ↔ divisorCondition n (l : Multiset ℕ) := by
  unfold dsOK divisorCondition
  rw [List.all_eq_true]
  constructor
  · intro h d hd hdiv
    have hr : d ∈ List.range (n+1) := List.mem_range.mpr (by have := Nat.le_of_dvd hn hdiv; omega)
    simpa [hd, hdiv] using h d hr
  · intro h d _
    by_cases hd : 0 < d ∧ d ∣ n
    · simpa [hd] using h d hd.1 hd.2
    · simp [hd]

private def rows (hi : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k+1, lo => (List.range' lo (hi+1-lo)).flatMap fun a => (rows hi k a).map (a :: ·)

private theorem rows_complete {hi k lo : ℕ} {l : List ℕ} (hlen : l.length = k)
    (hs : l.Pairwise (· ≤ ·)) (hr : ∀ a ∈ l, lo ≤ a ∧ a ≤ hi) : l ∈ rows hi k lo := by
  induction l generalizing k lo with
  | nil => subst k; simp [rows]
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have ha := hr a (by simp)
      simp only [rows, List.mem_flatMap, List.mem_map]
      refine ⟨a, List.mem_range'_1.mpr (by have := ha.1; have := ha.2; omega), t, ?_, rfl⟩
      exact ih (by simpa using hlen) (List.pairwise_cons.mp hs).2
        (fun b hb => ⟨(List.pairwise_cons.mp hs).1 _ hb, (hr _ (by simp [hb])).2⟩)

private def permCheck : List ℕ → List ℕ → Bool
  | [], ys => ys.isEmpty
  | a::xs, ys => ys.contains a && permCheck xs (ys.erase a)

private theorem permCheck_sound {xs ys : List ℕ} (h : permCheck xs ys = true) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons y t => simp [permCheck] at h
  | cons a xs ih =>
    simp only [permCheck, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ((ih h.2).cons a).trans (List.perm_cons_erase h.1).symm

private def goodWitness (n : ℕ) (lw : List ℕ × List ℕ) : Bool :=
    permCheck lw.2 (List.range n) && permCheck (steps n lw.2) lw.1

private theorem goodWitness_sound {n : ℕ} {l w : List ℕ} (h : goodWitness n (l,w) = true) :
    realizable n (l : Multiset ℕ) := by
  simp only [goodWitness, Bool.and_eq_true] at h
  exact ⟨w, permCheck_sound h.1, Multiset.coe_eq_coe.mpr (permCheck_sound h.2)⟩

private def verifyRows (n : ℕ) (W : List (List ℕ × List ℕ)) : Bool :=
  W.all (goodWitness n) &&
    (rows (n/2) (n-1) 1).all fun l => !dsOK n l || (W.map Prod.fst).contains l

private theorem verifyRows_sound {n : ℕ} {W : List (List ℕ × List ℕ)} (hn : 0 < n)
    (h : verifyRows n W = true) (L : Multiset ℕ) (hc : L.card = n-1)
    (ht : ∀ s ∈ L, 1 ≤ s ∧ s ≤ n/2) : divisorCondition n L → realizable n L := by
  intro hcond
  let l := L.sort (· ≤ ·)
  have hL : (l : Multiset ℕ) = L := Multiset.sort_eq _ _
  have hl : l ∈ rows (n/2) (n-1) 1 :=
    rows_complete (by simpa [l] using hc) (Multiset.pairwise_sort _ _)
      (fun a ha => ht a (by simpa [l] using ha))
  have hd : dsOK n l = true := (dsOK_iff hn l).mpr (hL ▸ hcond)
  have hh := Bool.and_eq_true_iff.mp h
  have hb := List.all_eq_true.mp hh.2 l hl
  simp [hd] at hb
  obtain ⟨w, hw⟩ := hb
  rw [← hL]
  exact goodWitness_sound (List.all_eq_true.mp hh.1 _ hw)

private def pathOK (n : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, w, _ => dsOK n (steps n w.reverse)
  | k+1, w, rem => rem.all fun v => pathOK n k (v :: w) (rem.erase v)

private theorem pathOK_sound {n : ℕ} {w rem t : List ℕ} (ht : t.Perm rem)
    (h : pathOK n t.length w rem = true) : dsOK n (steps n (w.reverse ++ t)) = true := by
  induction t generalizing w rem with
  | nil => simpa [pathOK] using h
  | cons v t ih =>
    have hv : v ∈ rem := ht.mem_iff.mp (by simp)
    have hr : t.Perm (rem.erase v) := List.Perm.cons_inv (ht.trans (List.perm_cons_erase hv))
    have hk : pathOK n t.length (v :: w) (rem.erase v) = true := List.all_eq_true.mp h v hv
    simpa [List.append_assoc] using ih hr hk

private def rot (n a u : ℕ) : ℕ := if a ≤ u then u-a else n+u-a

private def rotOK (n : ℕ) : Bool :=
  (List.range n).all fun a =>
    permCheck ((List.range n).map (rot n a)) (List.range n) &&
      (List.range n).all fun u => (List.range n).all fun v =>
        decide (edgeType n (rot n a u) (rot n a v) = edgeType n u v)

private theorem steps_map {n a : ℕ} (h : ∀ u v, u < n → v < n →
    edgeType n (rot n a u) (rot n a v) = edgeType n u v) (w : List ℕ)
    (hw : ∀ u ∈ w, u < n) : steps n (w.map (rot n a)) = steps n w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    cases w with
    | nil => rfl
    | cons v t =>
      have hu := hw u (by simp)
      have hv := hw v (by simp)
      have ht := ih (fun i hi => hw i (by simp [hi]))
      simpa only [List.map_cons, steps, h u v hu hv] using
        congrArg (fun l => edgeType n u v :: l) ht

private theorem pathOK_imp {n : ℕ} (hn : 0 < n) (hrot : rotOK n = true)
    (hpath : pathOK n (n-1) [0] ((List.range n).erase 0) = true) (L : Multiset ℕ) :
    realizable n L → divisorCondition n L := by
  rintro ⟨w, hw, hL⟩
  cases w with
  | nil => have := hw.length_eq; simp at this; omega
  | cons a t =>
    have hb (u : ℕ) (hu : u ∈ a :: t) : u < n := List.mem_range.mp (hw.mem_iff.mp hu)
    have hr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrot a (List.mem_range.mpr (hb _ (by simp))))
    have hmap := (hw.map (rot n a)).trans (permCheck_sound hr.1)
    have hzero : (0 : ℕ) ∈ List.range n := List.mem_range.mpr hn
    have he : (0 :: t.map (rot n a)).Perm (List.range n) := by simpa [rot] using hmap
    have ht := List.Perm.cons_inv (he.trans (List.perm_cons_erase hzero))
    have hlen : (t.map (rot n a)).length = n-1 := by
      have hh := hw.length_eq
      simp at hh ⊢
      omega
    have hg := pathOK_sound (w := [0]) ht (by simpa [hlen] using hpath)
    have hs := steps_map (a:=a) (n:=n) (fun u v hu hv => of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hr.2 u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv))) (a::t) hb
    have hh : steps n (0::t.map (rot n a)) = steps n (a::t) := by simpa [rot] using hs
    rw [← hL]
    apply (dsOK_iff hn _).mp
    simpa [hh] using hg

private def w1 : List (List ℕ × List ℕ) := [
([],[0])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w1_ok : verifyRows 1 w1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path1_0 : pathOK 1 0 [0] ((List.range 1).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot1 : rotOK 1 = true := by decide +kernel
private def w2 : List (List ℕ × List ℕ) := [
([1],[0,1])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w2_ok : verifyRows 2 w2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path2_0 : pathOK 2 1 [0] ((List.range 2).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot2 : rotOK 2 = true := by decide +kernel
private def w3 : List (List ℕ × List ℕ) := [
([1,1],[0,1,2])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w3_ok : verifyRows 3 w3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path3_0 : pathOK 3 2 [0] ((List.range 3).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot3 : rotOK 3 = true := by decide +kernel
private def w4 : List (List ℕ × List ℕ) := [
([1,1,1],[0,1,2,3]),
([1,1,2],[0,1,3,2]),
([1,2,2],[0,2,1,3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w4_ok : verifyRows 4 w4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path4_0 : pathOK 4 3 [0] ((List.range 4).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot4 : rotOK 4 = true := by decide +kernel
private def w5 : List (List ℕ × List ℕ) := [
([1,1,1,1],[0,1,2,3,4]),
([1,1,1,2],[0,1,2,4,3]),
([1,1,2,2],[0,1,3,2,4]),
([1,2,2,2],[0,2,3,1,4]),
([2,2,2,2],[0,2,4,1,3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w5_ok : verifyRows 5 w5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path5_0 : pathOK 5 4 [0] ((List.range 5).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot5 : rotOK 5 = true := by decide +kernel
private def w6 : List (List ℕ × List ℕ) := [
([1,1,1,1,1],[0,1,2,3,4,5]),
([1,1,1,1,2],[0,1,2,3,5,4]),
([1,1,1,1,3],[0,1,2,5,4,3]),
([1,1,1,2,2],[0,1,2,4,3,5]),
([1,1,1,2,3],[0,1,2,5,3,4]),
([1,1,1,3,3],[0,1,4,3,2,5]),
([1,1,2,2,2],[0,1,3,5,4,2]),
([1,1,2,2,3],[0,1,3,4,2,5]),
([1,1,2,3,3],[0,1,4,3,5,2]),
([1,1,3,3,3],[0,3,2,5,4,1]),
([1,2,2,2,2],[0,2,4,3,1,5]),
([1,2,2,2,3],[0,1,3,5,2,4]),
([1,2,2,3,3],[0,1,4,2,5,3]),
([1,2,3,3,3],[0,3,1,4,5,2]),
([2,2,2,2,3],[0,2,4,1,3,5]),
([2,2,2,3,3],[0,2,5,3,1,4]),
([2,2,3,3,3],[0,3,1,4,2,5])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w6_ok : verifyRows 6 w6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path6_0 : pathOK 6 5 [0] ((List.range 6).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot6 : rotOK 6 = true := by decide +kernel
private def w7 : List (List ℕ × List ℕ) := [
([1,1,1,1,1,1],[0,1,2,3,4,5,6]),
([1,1,1,1,1,2],[0,1,2,3,4,6,5]),
([1,1,1,1,1,3],[0,1,2,3,6,5,4]),
([1,1,1,1,2,2],[0,1,2,3,5,4,6]),
([1,1,1,1,2,3],[0,1,2,3,6,4,5]),
([1,1,1,1,3,3],[0,1,2,5,4,3,6]),
([1,1,1,2,2,2],[0,1,2,4,6,5,3]),
([1,1,1,2,2,3],[0,1,2,4,5,3,6]),
([1,1,1,2,3,3],[0,1,2,5,4,6,3]),
([1,1,1,3,3,3],[0,1,4,3,6,5,2]),
([1,1,2,2,2,2],[0,1,3,5,6,4,2]),
([1,1,2,2,2,3],[0,1,2,4,6,3,5]),
([1,1,2,2,3,3],[0,1,2,5,3,6,4]),
([1,1,2,3,3,3],[0,1,3,6,2,5,4]),
([1,1,3,3,3,3],[0,1,4,3,6,2,5]),
([1,2,2,2,2,2],[0,2,4,5,3,1,6]),
([1,2,2,2,2,3],[0,1,3,5,2,4,6]),
([1,2,2,2,3,3],[0,1,3,5,2,6,4]),
([1,2,2,3,3,3],[0,1,4,2,5,3,6]),
([1,2,3,3,3,3],[0,2,5,1,4,3,6]),
([1,3,3,3,3,3],[0,3,4,1,5,2,6]),
([2,2,2,2,2,2],[0,2,4,6,1,3,5]),
([2,2,2,2,2,3],[0,2,4,6,1,5,3]),
([2,2,2,2,3,3],[0,2,4,1,6,3,5]),
([2,2,2,3,3,3],[0,2,4,1,5,3,6]),
([2,2,3,3,3,3],[0,2,5,1,4,6,3]),
([2,3,3,3,3,3],[0,3,6,2,4,1,5]),
([3,3,3,3,3,3],[0,3,6,2,5,1,4])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w7_ok : verifyRows 7 w7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path7_0 : pathOK 7 6 [0] ((List.range 7).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot7 : rotOK 7 = true := by decide +kernel
private def w8 : List (List ℕ × List ℕ) := [
([1,1,1,1,1,1,1],[0,1,2,3,4,5,6,7]),
([1,1,1,1,1,1,2],[0,1,2,3,4,5,7,6]),
([1,1,1,1,1,1,3],[0,1,2,3,4,7,6,5]),
([1,1,1,1,1,1,4],[0,1,2,3,7,6,5,4]),
([1,1,1,1,1,2,2],[0,1,2,3,4,6,5,7]),
([1,1,1,1,1,2,3],[0,1,2,3,4,7,5,6]),
([1,1,1,1,1,2,4],[0,1,2,3,7,6,4,5]),
([1,1,1,1,1,3,3],[0,1,2,3,6,5,4,7]),
([1,1,1,1,1,3,4],[0,1,2,3,7,4,5,6]),
([1,1,1,1,1,4,4],[0,1,2,6,5,4,3,7]),
([1,1,1,1,2,2,2],[0,1,2,3,5,7,6,4]),
([1,1,1,1,2,2,3],[0,1,2,3,5,6,4,7]),
([1,1,1,1,2,2,4],[0,1,2,3,7,5,4,6]),
([1,1,1,1,2,3,3],[0,1,2,3,6,5,7,4]),
([1,1,1,1,2,3,4],[0,1,2,3,7,4,6,5]),
([1,1,1,1,2,4,4],[0,1,2,6,5,7,3,4]),
([1,1,1,1,3,3,3],[0,1,2,5,4,7,6,3]),
([1,1,1,1,3,3,4],[0,1,2,7,3,6,5,4]),
([1,1,1,1,3,4,4],[0,1,2,6,5,4,7,3]),
([1,1,1,1,4,4,4],[0,1,5,4,3,7,6,2]),
([1,1,1,2,2,2,2],[0,1,2,4,6,7,5,3]),
([1,1,1,2,2,2,3],[0,1,2,3,5,7,4,6]),
([1,1,1,2,2,2,4],[0,1,2,4,6,5,3,7]),
([1,1,1,2,2,3,3],[0,1,2,3,6,4,7,5]),
([1,1,1,2,2,3,4],[0,1,2,4,5,7,3,6]),
([1,1,1,2,2,4,4],[0,1,2,6,4,3,7,5]),
([1,1,1,2,3,3,3],[0,1,2,5,3,6,7,4]),
([1,1,1,2,3,3,4],[0,1,2,4,7,3,6,5]),
([1,1,1,2,3,4,4],[0,1,2,6,3,7,5,4]),
([1,1,1,2,4,4,4],[0,1,5,4,2,6,7,3]),
([1,1,1,3,3,3,3],[0,1,4,3,6,5,2,7]),
([1,1,1,3,3,3,4],[0,1,2,5,4,7,3,6]),
([1,1,1,3,3,4,4],[0,1,2,6,3,7,4,5]),
([1,1,1,3,4,4,4],[0,1,5,2,6,7,3,4]),
([1,1,1,4,4,4,4],[0,4,3,7,6,2,1,5]),
([1,1,2,2,2,2,2],[0,1,3,5,7,6,4,2]),
([1,1,2,2,2,2,3],[0,1,2,4,6,3,5,7]),
([1,1,2,2,2,2,4],[0,1,3,5,7,6,2,4]),
([1,1,2,2,2,3,3],[0,1,2,4,7,5,3,6]),
([1,1,2,2,2,3,4],[0,1,2,4,6,3,7,5]),
([1,1,2,2,2,4,4],[0,1,3,7,5,4,2,6]),
([1,1,2,2,3,3,3],[0,1,2,5,3,6,4,7]),
([1,1,2,2,3,3,4],[0,1,2,5,3,7,4,6]),
([1,1,2,2,3,4,4],[0,1,2,6,4,7,3,5]),
([1,1,2,2,4,4,4],[0,1,5,3,7,6,2,4]),
([1,1,2,3,3,3,3],[0,1,3,6,5,2,7,4]),
([1,1,2,3,3,3,4],[0,1,3,6,2,5,4,7]),
([1,1,2,3,3,4,4],[0,1,3,7,4,5,2,6]),
([1,1,2,3,4,4,4],[0,1,5,2,6,4,3,7]),
([1,1,2,4,4,4,4],[0,4,3,7,1,5,6,2]),
([1,1,3,3,3,3,3],[0,1,4,7,2,5,6,3]),
([1,1,3,3,3,3,4],[0,1,4,5,2,7,3,6]),
([1,1,3,3,3,4,4],[0,1,4,5,2,6,3,7]),
([1,1,3,3,4,4,4],[0,1,5,4,7,3,6,2]),
([1,1,3,4,4,4,4],[0,4,1,5,6,2,3,7]),
([1,2,2,2,2,2,2],[0,2,4,6,5,3,1,7]),
([1,2,2,2,2,2,3],[0,1,3,5,7,2,4,6]),
([1,2,2,2,2,2,4],[0,2,4,6,5,3,7,1]),
([1,2,2,2,2,3,3],[0,1,3,6,4,2,5,7]),
([1,2,2,2,2,3,4],[0,1,3,5,7,2,6,4]),
([1,2,2,2,2,4,4],[0,2,4,6,5,1,3,7]),
([1,2,2,2,3,3,3],[0,1,3,5,2,7,4,6]),
([1,2,2,2,3,3,4],[0,1,3,5,2,6,4,7]),
([1,2,2,2,3,4,4],[0,1,3,7,5,2,6,4]),
([1,2,2,2,4,4,4],[0,2,6,4,3,7,1,5]),
([1,2,2,3,3,3,3],[0,1,3,6,4,7,2,5]),
([1,2,2,3,3,3,4],[0,1,3,6,2,5,7,4]),
([1,2,2,3,3,4,4],[0,1,3,7,4,6,2,5]),
([1,2,2,3,4,4,4],[0,1,5,3,7,2,6,4]),
([1,2,2,4,4,4,4],[0,4,2,6,5,1,3,7]),
([1,2,3,3,3,3,3],[0,1,4,7,2,5,3,6]),
([1,2,3,3,3,3,4],[0,1,4,6,3,7,2,5]),
([1,2,3,3,3,4,4],[0,1,4,7,3,5,2,6]),
([1,2,3,3,4,4,4],[0,1,5,2,6,4,7,3]),
([1,2,3,4,4,4,4],[0,4,1,5,3,7,6,2]),
([1,3,3,3,3,3,3],[0,3,6,1,4,5,2,7]),
([1,3,3,3,3,3,4],[0,3,4,7,2,5,1,6]),
([1,3,3,3,3,4,4],[0,1,4,7,3,6,2,5]),
([1,3,3,3,4,4,4],[0,1,5,2,6,3,7,4]),
([1,3,3,4,4,4,4],[0,4,1,5,2,6,7,3]),
([2,2,2,2,2,2,3],[0,2,4,6,1,3,5,7]),
([2,2,2,2,2,3,3],[0,2,4,1,7,5,3,6]),
([2,2,2,2,2,3,4],[0,2,4,6,1,3,7,5]),
([2,2,2,2,3,3,3],[0,2,4,1,6,3,5,7]),
([2,2,2,2,3,3,4],[0,2,4,7,1,5,3,6]),
([2,2,2,2,3,4,4],[0,2,4,6,1,5,3,7]),
([2,2,2,3,3,3,3],[0,2,5,3,6,1,7,4]),
([2,2,2,3,3,3,4],[0,2,4,1,6,3,7,5]),
([2,2,2,3,3,4,4],[0,2,4,1,5,7,3,6]),
([2,2,2,3,4,4,4],[0,2,6,4,1,5,3,7]),
([2,2,3,3,3,3,3],[0,2,5,3,6,1,4,7]),
([2,2,3,3,3,3,4],[0,2,5,3,7,4,1,6]),
([2,2,3,3,3,4,4],[0,2,4,7,3,6,1,5]),
([2,2,3,3,4,4,4],[0,2,6,1,5,3,7,4]),
([2,2,3,4,4,4,4],[0,4,2,6,1,5,3,7]),
([2,3,3,3,3,3,3],[0,3,5,2,7,4,1,6]),
([2,3,3,3,3,3,4],[0,3,5,2,6,1,4,7]),
([2,3,3,3,3,4,4],[0,2,5,1,4,7,3,6]),
([2,3,3,3,4,4,4],[0,2,6,3,7,4,1,5]),
([2,3,3,4,4,4,4],[0,4,1,5,3,7,2,6]),
([3,3,3,3,3,3,3],[0,3,6,1,4,7,2,5]),
([3,3,3,3,3,3,4],[0,3,6,1,5,2,7,4]),
([3,3,3,3,3,4,4],[0,3,6,2,5,1,4,7]),
([3,3,3,3,4,4,4],[0,3,7,4,1,5,2,6]),
([3,3,3,4,4,4,4],[0,4,1,5,2,6,3,7])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem w8_ok : verifyRows 8 w8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem path8_0 : pathOK 8 7 [0] ((List.range 8).erase 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rot8 : rotOK 8 = true := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a352568_R1.H1 := by
  intro n hn hb L hc ht
  have halts : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  rcases halts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pathOK_imp hn rot1 path1_0 L, verifyRows_sound hn w1_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot2 path2_0 L, verifyRows_sound hn w2_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot3 path3_0 L, verifyRows_sound hn w3_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot4 path4_0 L, verifyRows_sound hn w4_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot5 path5_0 L, verifyRows_sound hn w5_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot6 path6_0 L, verifyRows_sound hn w6_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot7 path7_0 L, verifyRows_sound hn w7_ok L hc ht⟩
  · exact ⟨pathOK_imp hn rot8 path8_0 L, verifyRows_sound hn w8_ok L hc ht⟩
