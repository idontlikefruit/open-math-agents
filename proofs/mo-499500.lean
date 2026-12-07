import OMAStatements.S_mo_499500
import Mathlib

/-!
# Disproof of MO 499500 Question 1

We refute the existence of a greatest one-variable ring sentence forcing commutativity.
For any candidate sentence `p`, choose a prime `r` strictly larger than `2`, the absolute
leading coefficients of all polynomials in `p`, and the sum of their degrees.
The sentence `q_r` asserting `r = 0` and `∀ x, x ^ r = x` forces commutativity by an
elementary idempotent decomposition, hence holds in `ZMod r` and implies `p` in `ZMod r`.
However, every sentence using only polynomials of `p` holds in `ZMod r` iff it holds in
the noncommutative ring `MonoidAlgebra (ZMod r) (FreeMonoid Bool)`, contradicting that `p`
forces commutativity.
-/

namespace OMA.P_mo_499500

open OMA.S_mo_499500
open Polynomial

/-- Collect all integer polynomials appearing in a formula. -/
def polysOf : Formula → List (Polynomial ℤ)
  | .falsum => []
  | .vanishes f => [f]
  | .implies l r => polysOf l ++ polysOf r
  | .forallX b => polysOf b

/-- One-variable sentence expressing `(r : R) = 0 ∧ ∀ x : R, x ^ r = x`. -/
noncomputable def qFormula (r : ℕ) : Formula :=
  let a := Formula.vanishes (C (r : ℤ))
  let b := Formula.forallX (Formula.vanishes (X ^ r - X))
  Formula.implies (Formula.implies a (Formula.implies b Formula.falsum)) Formula.falsum

lemma qFormula_isClosed (r : ℕ) : (qFormula r).IsClosed := by
  refine ⟨⟨?_, ⟨trivial, trivial⟩⟩, trivial⟩
  intro n hn
  simp [hn.ne']

noncomputable def qSentence (r : ℕ) : Sentence :=
  ⟨qFormula r, qFormula_isClosed r⟩

lemma qSentence_holds_iff {R : Type} [Ring R] (r : ℕ) :
    (qSentence r).val.Holds (0 : R) ↔ ((r : R) = 0 ∧ ∀ x : R, x ^ r = x) := by
  simp only [qSentence, qFormula, Formula.Holds, eval₂_C, eval₂_sub, eval₂_X_pow, eval₂_X,
    sub_eq_zero]
  have hcast : Int.castRingHom R (r : ℤ) = (r : R) := by simp
  rw [hcast]
  constructor
  · intro h
    by_contra hnot
    apply h
    intro h1 h2
    exact hnot ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ h3
    exact h3 h1 h2

lemma qSentence_holds_zmod (r : ℕ) (hr : r.Prime) :
    (qSentence r).val.Holds (0 : ZMod r) := by
  rw [qSentence_holds_iff]
  have : Fact r.Prime := ⟨hr⟩
  refine ⟨by simp, fun x => ZMod.pow_card x⟩

lemma idempotent_central {R : Type} [Ring R] (hred : ∀ a : R, a ^ 2 = 0 → a = 0)
    (e y : R) (he : e * e = e) : e * y = y * e := by
  have h1sq : (e * y * (1 - e)) ^ 2 = 0 := by
    calc (e * y * (1 - e)) ^ 2
        = e * y * ((1 - e) * e) * y * (1 - e) := by noncomm_ring
      _ = 0 := by rw [sub_mul, one_mul, he, sub_self, mul_zero, zero_mul, zero_mul]
  have h1 : e * y * (1 - e) = 0 := hred _ h1sq
  have h1' : e * y = e * y * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1
    exact h1
  have h2sq : ((1 - e) * y * e) ^ 2 = 0 := by
    calc ((1 - e) * y * e) ^ 2
        = (1 - e) * y * (e * (1 - e)) * y * e := by noncomm_ring
      _ = 0 := by rw [mul_sub, mul_one, he, sub_self, mul_zero, zero_mul, zero_mul]
  have h2 : (1 - e) * y * e = 0 := hred _ h2sq
  have h2' : y * e = e * y * e := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2
    exact h2
  exact h1'.trans h2'.symm

lemma list_mul_fixed_prod {R : Type} [Ring R] {α : Type*} (d : R) (g : α → R) :
    ∀ l : List α, (∀ c ∈ l, d * g c = d) → d * (l.map g).prod = d
  | [], _ => by simp
  | c :: cs, hc => by
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [hc c (by simp)]
    exact list_mul_fixed_prod d g cs (fun c' hc' => hc c' (by simp [hc']))

lemma list_prod_pow_comm {R : Type} [Ring R] (k : ℕ) {α : Type*} (g : α → R) :
    ∀ l : List α, (∀ a b, Commute (g a) (g b)) →
      (l.map (fun c => g c ^ k)).prod = ((l.map g).prod) ^ k
  | [], _ => by simp
  | c :: cs, hcomm => by
    simp only [List.map_cons, List.prod_cons]
    have hcs := list_prod_pow_comm k g cs hcomm
    have hc_prod : Commute (g c) (cs.map g).prod := by
      clear hcs
      induction cs with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact (hcomm c b).mul_right ih
    rw [hcs, hc_prod.mul_pow]

lemma zmod_list_prod_X_sub_C (r : ℕ) (hr : r.Prime) :
    letI : NeZero r := ⟨hr.ne_zero⟩
    (Finset.univ.toList.map (fun c : ZMod r => Polynomial.X - Polynomial.C c)).prod =
      Polynomial.X ^ r - Polynomial.X := by
  have : Fact r.Prime := ⟨hr⟩
  have h_dvd : ∀ c : ZMod r, Polynomial.X - Polynomial.C c ∣ Polynomial.X ^ r - Polynomial.X := by
    intro c
    exact Polynomial.dvd_iff_isRoot.mpr (by simp [ZMod.pow_card])
  have h_cop : Pairwise (fun a b : ZMod r =>
      IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b)) := by
    intro a b hab
    refine ⟨-Polynomial.C ((a - b)⁻¹), Polynomial.C ((a - b)⁻¹), ?_⟩
    have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
    calc -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
          Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
        = Polynomial.C (a - b)⁻¹ * (Polynomial.C a - Polynomial.C b) := by ring
      _ = Polynomial.C ((a - b)⁻¹ * (a - b)) := by rw [← Polynomial.C_sub, ← Polynomial.C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne]; simp
  have hprod_dvd : (∏ c : ZMod r, (Polynomial.X - Polynomial.C c)) ∣
      Polynomial.X ^ r - Polynomial.X :=
    Finset.prod_dvd_of_coprime (h_cop.set_pairwise _) (fun c _ => h_dvd c)
  have hmon_lhs : (∏ c : ZMod r, (Polynomial.X - Polynomial.C c)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)
  have hdeg_lhs : (∏ c : ZMod r, (Polynomial.X - Polynomial.C c)).natDegree = r := by
    rw [Polynomial.natDegree_prod _ _ (fun c _ => Polynomial.X_sub_C_ne_zero c)]
    simp [ZMod.card]
  have hr2 : 2 ≤ r := hr.two_le
  have hdeg_lt : (Polynomial.X : Polynomial (ZMod r)).natDegree <
      (Polynomial.X ^ r : Polynomial (ZMod r)).natDegree := by
    simp; omega
  have hmon_rhs : (Polynomial.X ^ r - Polynomial.X : Polynomial (ZMod r)).Monic :=
    (Polynomial.monic_X_pow r).sub_of_left (Polynomial.degree_lt_degree hdeg_lt)
  have hdeg_rhs : (Polynomial.X ^ r - Polynomial.X : Polynomial (ZMod r)).natDegree = r := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  obtain ⟨q, hq⟩ := hprod_dvd
  have hne_rhs : (Polynomial.X ^ r - Polynomial.X : Polynomial (ZMod r)) ≠ 0 := hmon_rhs.ne_zero
  have hq_ne : q ≠ 0 := fun h0 => hne_rhs (by rw [hq, h0, mul_zero])
  have hdeg_q : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hmon_lhs.ne_zero hq_ne
    rw [← hq, hdeg_rhs, hdeg_lhs] at hmul
    omega
  have hq_mon : q.Monic := by
    have hm : ((∏ c : ZMod r, (Polynomial.X - Polynomial.C c)) * q).Monic := hq ▸ hmon_rhs
    have hlc := hm.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hmon_lhs.leadingCoeff, one_mul] at hlc
    exact hlc
  have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg_q
  have hprod : (∏ c : ZMod r, (Polynomial.X - Polynomial.C c)) =
      Polynomial.X ^ r - Polynomial.X := by
    rw [hq, hq1, mul_one]
  rw [← hprod, Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe,
    Multiset.prod_coe]

lemma forcesCommutativity_qSentence (r : ℕ) (hr : r.Prime) :
    ForcesCommutativity (qSentence r) := by
  intro R _ hq x y
  rw [qSentence_holds_iff] at hq
  rcases hq with ⟨hchar, hpow⟩
  have hr2 : 2 ≤ r := hr.two_le
  have hred : ∀ a : R, a ^ 2 = 0 → a = 0 := by
    intro a ha
    rw [← hpow a, show r = 2 + (r - 2) by omega, pow_add, ha, zero_mul]
  let d : R := x * y - y * x
  suffices hd : d = 0 from sub_eq_zero.mp hd
  have : NeZero r := ⟨hr.ne_zero⟩
  have hfixed : ∀ c : ZMod r, d * (x - ((c.val : ℕ) : R)) ^ (r - 1) = d := by
    intro c
    let z : R := x - ((c.val : ℕ) : R)
    let e : R := 1 - z ^ (r - 1)
    have hz_idem : z ^ (r - 1) * z ^ (r - 1) = z ^ (r - 1) := by
      calc z ^ (r - 1) * z ^ (r - 1)
          = z ^ ((r - 1) + (r - 1)) := (pow_add z (r - 1) (r - 1)).symm
        _ = z ^ (r + (r - 2)) := by congr 1; omega
        _ = z ^ r * z ^ (r - 2) := pow_add z r (r - 2)
        _ = z * z ^ (r - 2) := by rw [hpow z]
        _ = z ^ 1 * z ^ (r - 2) := by rw [pow_one]
        _ = z ^ (1 + (r - 2)) := (pow_add z 1 (r - 2)).symm
        _ = z ^ (r - 1) := by congr 1; omega
    have he_idem : e * e = e := by
      calc (1 - z ^ (r - 1)) * (1 - z ^ (r - 1))
          = 1 - z ^ (r - 1) - z ^ (r - 1) + z ^ (r - 1) * z ^ (r - 1) := by noncomm_ring
        _ = 1 - z ^ (r - 1) := by rw [hz_idem]; noncomm_ring
    have hz_e : z * e = 0 := by
      change z * (1 - z ^ (r - 1)) = 0
      rw [mul_sub, mul_one, ← pow_succ', show r - 1 + 1 = r by omega, hpow z, sub_self]
    have hx_e : x * e = ((c.val : ℕ) : R) * e := by
      dsimp [z] at hz_e
      rw [sub_mul] at hz_e
      exact sub_eq_zero.mp hz_e
    have he_y : e * y = y * e := idempotent_central hred e y he_idem
    have hde : d * e = 0 := by
      calc d * e = (x * y - y * x) * e := rfl
        _ = x * (y * e) - y * (x * e) := by noncomm_ring
        _ = x * (e * y) - y * (((c.val : ℕ) : R) * e) := by rw [he_y, hx_e]
        _ = (x * e) * y - ((c.val : ℕ) : R) * (y * e) := by
          rw [mul_assoc, (Nat.cast_commute c.val y).left_comm]
        _ = ((c.val : ℕ) : R) * (e * y) - ((c.val : ℕ) : R) * (e * y) := by
          rw [hx_e, mul_assoc, he_y]
        _ = 0 := sub_self _
    change d * z ^ (r - 1) = d
    calc d * z ^ (r - 1)
        = d - d * (1 - z ^ (r - 1)) := by noncomm_ring
      _ = d - d * e := rfl
      _ = d := by rw [hde, sub_zero]
  let l : List (ZMod r) := Finset.univ.toList
  have hl1 : d * (l.map (fun c : ZMod r => (x - ((c.val : ℕ) : R)) ^ (r - 1))).prod = d :=
    list_mul_fixed_prod d _ l (fun c _ => hfixed c)
  have hcomm : ∀ a b : ZMod r, Commute (x - ((a.val : ℕ) : R)) (x - ((b.val : ℕ) : R)) := by
    intro a b
    exact ((Commute.refl x).sub_right (Nat.cast_commute b.val x).symm).sub_left
      ((Nat.cast_commute a.val x).sub_right (Nat.cast_commute a.val ((b.val : ℕ) : R)))
  have hl2 : (l.map (fun c : ZMod r => (x - ((c.val : ℕ) : R)) ^ (r - 1))).prod =
      ((l.map (fun c : ZMod r => x - ((c.val : ℕ) : R))).prod) ^ (r - 1) :=
    list_prod_pow_comm (r - 1) (fun c : ZMod r => x - ((c.val : ℕ) : R)) l hcomm
  have cast_mod : ∀ n : ℕ, ((n % r : ℕ) : R) = ((n : ℕ) : R) := by
    intro n
    have hdiv := Nat.div_add_mod n r
    calc ((n % r : ℕ) : R)
        = ((r : ℕ) : R) * ((n / r : ℕ) : R) + ((n % r : ℕ) : R) := by
            rw [hchar, zero_mul, zero_add]
      _ = ((r * (n / r) + n % r : ℕ) : R) := by push_cast; rfl
      _ = ((n : ℕ) : R) := by rw [hdiv]
  have : Fact (1 < r) := ⟨by omega⟩
  let f : ZMod r →+* R :=
    { toFun := fun c => ((c.val : ℕ) : R)
      map_one' := by simp [ZMod.val_one]
      map_mul' := fun a b => by rw [ZMod.val_mul, cast_mod]; push_cast; rfl
      map_zero' := by simp
      map_add' := fun a b => by rw [ZMod.val_add, cast_mod]; push_cast; rfl }
  have hf_val : ∀ c : ZMod r, f c = ((c.val : ℕ) : R) := fun _ => rfl
  have hf_comm : ∀ c : ZMod r, Commute (f c) x := fun c => by
    rw [hf_val]
    exact Nat.cast_commute c.val x
  let ev : Polynomial (ZMod r) →+* R := eval₂RingHom' f x hf_comm
  have hpoly := congr_arg ev (zmod_list_prod_X_sub_C r hr)
  have hev_lhs : ev (l.map (fun c : ZMod r => Polynomial.X - Polynomial.C c)).prod =
      (l.map (fun c : ZMod r => x - ((c.val : ℕ) : R))).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    ext c
    simp [ev, eval₂RingHom', eval₂_sub, eval₂_X, eval₂_C, hf_val]
  have hev_rhs : ev (Polynomial.X ^ r - Polynomial.X) = 0 := by
    simp [ev, eval₂RingHom', eval₂_sub, eval₂_X_pow, eval₂_X, hpow x]
  dsimp [l] at hl1 hl2 hev_lhs
  rw [hev_lhs, hev_rhs] at hpoly
  rw [← hl1, hl2, hpoly, zero_pow (by omega : r - 1 ≠ 0), mul_zero]

noncomputable abbrev FreeR (r : ℕ) : Type := MonoidAlgebra (ZMod r) (FreeMonoid Bool)

lemma freeR_noncomm (r : ℕ) (hr : 2 < r) :
    ∃ x y : FreeR r, x * y ≠ y * x := by
  let x : FreeR r := MonoidAlgebra.single (FreeMonoid.of true) 1
  let y : FreeR r := MonoidAlgebra.single (FreeMonoid.of false) 1
  refine ⟨x, y, fun h => ?_⟩
  have hc := congr_arg (fun z : FreeR r =>
    MonoidAlgebra.coeff z (FreeMonoid.of true * FreeMonoid.of false)) h
  have h1 : MonoidAlgebra.coeff (x * y) (FreeMonoid.of true * FreeMonoid.of false) =
      (1 : ZMod r) := by
    simp [x, y, MonoidAlgebra.single_mul_single]
  have h2 : MonoidAlgebra.coeff (y * x) (FreeMonoid.of true * FreeMonoid.of false) =
      (0 : ZMod r) := by
    have hmul : y * x = MonoidAlgebra.single (FreeMonoid.of false * FreeMonoid.of true) (1 : ZMod r) := by
      simp [x, y, MonoidAlgebra.single_mul_single]
    have hne : FreeMonoid.of false * FreeMonoid.of true ≠
        FreeMonoid.of true * FreeMonoid.of false := by
      intro heq
      have := congr_arg List.head? (congr_arg FreeMonoid.toList heq)
      simp at this
    rw [hmul, MonoidAlgebra.coeff_single]
    change Finsupp.single (FreeMonoid.of false * FreeMonoid.of true) (1 : ZMod r)
      (FreeMonoid.of true * FreeMonoid.of false) = 0
    simp [hne.symm]
  rw [h1, h2] at hc
  have : NeZero r := ⟨by omega⟩
  have : Fact (1 < r) := ⟨by omega⟩
  have h10 : (1 : ZMod r) ≠ 0 := by
    intro h0
    have hv := congr_arg ZMod.val h0
    rw [ZMod.val_one, ZMod.val_zero] at hv
    exact one_ne_zero hv
  exact h10 hc

local instance : DecidableEq (FreeMonoid Bool) :=
  fun a b => decidable_of_iff (FreeMonoid.toList a = FreeMonoid.toList b)
    FreeMonoid.toList.injective.eq_iff

private noncomputable abbrev suppR {r : ℕ} (x : FreeR r) : Finset (FreeMonoid Bool) :=
  x.coeff.support

private lemma coeff_one_eq {r : ℕ} (u : FreeMonoid Bool) :
    (1 : FreeR r).coeff u = if u = 1 then 1 else 0 := by
  rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  change Finsupp.single (1 : FreeMonoid Bool) (1 : ZMod r) u = _
  by_cases hu : u = 1
  · subst hu; simp
  · simp [hu]

def repWord : ℕ → List Bool → FreeMonoid Bool
  | 0, _ => 1
  | k + 1, w => FreeMonoid.ofList w * repWord k w

lemma repWord_length (k : ℕ) (w : List Bool) :
    (FreeMonoid.toList (repWord k w)).length = k * w.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih =>
    simp [repWord, FreeMonoid.toList_mul, List.length_append, ih, Nat.succ_mul, add_comm]

lemma support_pow_length_le {r : ℕ} (x : FreeR r) (M : ℕ)
    (hM : ∀ u ∈ suppR x, (FreeMonoid.toList u).length ≤ M) :
    ∀ k : ℕ, ∀ v ∈ suppR (x ^ k), (FreeMonoid.toList v).length ≤ k * M
  | 0, v, hv => by
    rw [pow_zero] at hv
    have hv1 : v = 1 := by
      by_contra hne
      rw [suppR, Finsupp.mem_support_iff] at hv
      have h0 : (1 : FreeR r).coeff v = 0 := by
        simp [coeff_one_eq, hne]
      exact hv h0
    subst hv1
    simp
  | k + 1, v, hv => by
    rw [pow_succ'] at hv
    rw [suppR, Finsupp.mem_support_iff] at hv
    change (x * x ^ k).coeff v ≠ 0 at hv
    rw [MonoidAlgebra.coeff_mul] at hv
    simp only [Finsupp.sum] at hv
    have hex : ∃ a ∈ suppR x, ∃ b ∈ suppR (x ^ k), a * b = v := by
      by_contra hnone
      apply hv
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      rw [if_neg]
      intro hab
      exact hnone ⟨a, ha, b, hb, hab⟩
    rcases hex with ⟨u, hu, w, hw, rfl⟩
    have h1 := hM u hu
    have h2 := support_pow_length_le x M hM k w hw
    simp only [FreeMonoid.toList_mul, List.length_append, Nat.succ_mul]
    omega

lemma pow_coeff_repWord {r : ℕ} [Fact r.Prime] (x : FreeR r) (w₀ : FreeMonoid Bool)
    (hw₀ : w₀ ∈ suppR x)
    (hM : ∀ u ∈ suppR x, (FreeMonoid.toList u).length ≤ (FreeMonoid.toList w₀).length) :
    ∀ k : ℕ, (x ^ k).coeff (repWord k (FreeMonoid.toList w₀)) = (x.coeff w₀) ^ k
  | 0 => by simp [repWord]
  | k + 1 => by
    rw [pow_succ', pow_succ']
    have ih := pow_coeff_repWord x w₀ hw₀ hM k
    rw [MonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hsum : (∑ a ∈ suppR x, ∑ b ∈ suppR (x ^ k),
        if a * b = repWord (k + 1) (FreeMonoid.toList w₀)
        then x.coeff a * (x ^ k).coeff b else 0) =
        x.coeff w₀ * (x ^ k).coeff (repWord k (FreeMonoid.toList w₀)) := by
      have hkmem : repWord k (FreeMonoid.toList w₀) ∈ suppR (x ^ k) := by
        rw [suppR, Finsupp.mem_support_iff]
        rw [ih]
        exact pow_ne_zero k (Finsupp.mem_support_iff.mp hw₀)
      rw [Finset.sum_eq_single w₀]
      · rw [Finset.sum_eq_single (repWord k (FreeMonoid.toList w₀))]
        · simp [repWord]
        · intro b hb hne
          rw [if_neg]
          intro heq
          have heq' : FreeMonoid.ofList (FreeMonoid.toList w₀) * b =
              FreeMonoid.ofList (FreeMonoid.toList w₀) * repWord k (FreeMonoid.toList w₀) := by
            simpa [repWord] using heq
          exact hne (mul_left_cancel heq')
        · intro hnot; exact absurd hkmem hnot
      · intro a ha hne
        apply Finset.sum_eq_zero
        intro b hb
        rw [if_neg]
        intro heq
        have hlen := congr_arg (fun z => (FreeMonoid.toList z).length) heq
        simp only [FreeMonoid.toList_mul, List.length_append, repWord_length, Nat.succ_mul] at hlen
        have ha_le := hM a ha
        have hb_le := support_pow_length_le x (FreeMonoid.toList w₀).length hM k b hb
        have ha_eq : (FreeMonoid.toList a).length = (FreeMonoid.toList w₀).length := by omega
        have hlist := congr_arg FreeMonoid.toList heq
        simp only [FreeMonoid.toList_mul, repWord, FreeMonoid.toList_ofList] at hlist
        have htake := congr_arg (List.take (FreeMonoid.toList w₀).length) hlist
        rw [List.take_left' ha_eq, List.take_left] at htake
        exact hne (FreeMonoid.toList.injective htake)
      · intro hnot; exact absurd hw₀ hnot
    simpa [suppR, Finsupp.sum, ih] using hsum

lemma freeR_transcendental {r : ℕ} [Fact r.Prime] (x : FreeR r)
    (hx : x ∉ Set.range (algebraMap (ZMod r) (FreeR r)))
    (g : Polynomial (ZMod r)) (hg : g ≠ 0) :
    g.eval₂ (algebraMap (ZMod r) (FreeR r)) x ≠ 0 := by
  have hnonempty : ∃ u ∈ suppR x, (FreeMonoid.toList u).length > 0 := by
    by_contra hnone
    push Not at hnone
    apply hx
    refine ⟨x.coeff 1, ?_⟩
    ext u
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, coeff_one_eq]
    by_cases hu : u = 1
    · subst hu; simp
    · have hnotin : u ∉ suppR x := by
        intro hmem
        have hlen := hnone u hmem
        have : FreeMonoid.toList u = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact hu (FreeMonoid.toList.injective (by simpa using this))
      have hx0 : x.coeff u = 0 := by
        by_contra hne0
        exact hnotin (Finsupp.mem_support_iff.mpr hne0)
      simp [hu, hx0]
  rcases hnonempty with ⟨u₀, hu₀, hlen₀⟩
  have hxne : (suppR x).Nonempty := ⟨u₀, hu₀⟩
  obtain ⟨w₀, hw₀, hmax⟩ :=
    Finset.exists_mem_eq_sup _ hxne (fun u => (FreeMonoid.toList u).length)
  have hM : ∀ u ∈ suppR x,
      (FreeMonoid.toList u).length ≤ (FreeMonoid.toList w₀).length := by
    intro u hu
    rw [← hmax]
    exact Finset.le_sup hu
  have hw₀_pos : 0 < (FreeMonoid.toList w₀).length := lt_of_lt_of_le hlen₀ (hM u₀ hu₀)
  by_cases hd0 : g.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd0
    have hc : c ≠ 0 := by simpa using hg
    simp only [eval₂_C]
    intro h0
    have hcoeff := congr_arg (fun z : FreeR r => z.coeff 1) h0
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.coeff_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, coeff_one_eq, MonoidAlgebra.coeff_zero] at hcoeff
    simp [hc] at hcoeff
  · let d := g.natDegree
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    intro heval
    have hcoeff := congr_arg
      (fun z : FreeR r => z.coeff (repWord d (FreeMonoid.toList w₀))) heval
    rw [eval₂_eq_sum_range, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
      Finset.sum_apply] at hcoeff
    have hsum : (∑ k ∈ Finset.range (d + 1),
        (algebraMap (ZMod r) (FreeR r) (g.coeff k) * x ^ k).coeff
          (repWord d (FreeMonoid.toList w₀))) =
        g.leadingCoeff * (x.coeff w₀) ^ d := by
      rw [Finset.sum_eq_single d]
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          pow_coeff_repWord x w₀ hw₀ hM d, Polynomial.leadingCoeff]
      · intro k hk hne
        have hkd : k < d := by rw [Finset.mem_range] at hk; omega
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        suffices h0 : (x ^ k).coeff (repWord d (FreeMonoid.toList w₀)) = 0 by
          rw [h0, mul_zero]
        by_contra hne0
        have hmem : repWord d (FreeMonoid.toList w₀) ∈ suppR (x ^ k) :=
          Finsupp.mem_support_iff.mpr hne0
        have hle := support_pow_length_le x (FreeMonoid.toList w₀).length hM k _ hmem
        rw [repWord_length] at hle
        nlinarith
      · intro hnot; simp at hnot
    rw [hsum, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
    have hxw : x.coeff w₀ ≠ 0 := Finsupp.mem_support_iff.mp hw₀
    exact (mul_ne_zero hlc (pow_ne_zero d hxw)) hcoeff

lemma holds_equiv {r : ℕ} [Fact r.Prime]
    (polys : List (Polynomial ℤ))
    (hle_lc : ∀ f ∈ polys, f ≠ 0 → f.leadingCoeff.natAbs < r)
    (x₀ : ZMod r)
    (hx₀ : ∀ f ∈ polys, f ≠ 0 → f.eval₂ (Int.castRingHom (ZMod r)) x₀ ≠ 0) :
    ∀ φ : Formula, (∀ f ∈ polysOf φ, f ∈ polys) →
      (∀ c : ZMod r, φ.Holds c ↔ φ.Holds (algebraMap (ZMod r) (FreeR r) c)) ∧
      (∀ x : FreeR r, x ∉ Set.range (algebraMap (ZMod r) (FreeR r)) →
        (φ.Holds x₀ ↔ φ.Holds x)) := by
  intro φ hsub
  induction φ with
  | falsum =>
    exact ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | vanishes f =>
    have hf : f ∈ polys := hsub f (by simp [polysOf])
    have hinj : Function.Injective (algebraMap (ZMod r) (FreeR r)) := by
      intro a b hab
      have hc := congr_arg (fun z : FreeR r => z.coeff 1) hab
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, coeff_one_eq] at hc
      simpa using hc
    have hcomp : Int.castRingHom (FreeR r) =
        (algebraMap (ZMod r) (FreeR r)).comp (Int.castRingHom (ZMod r)) :=
      RingHom.ext_int _ _
    constructor
    · intro c
      simp only [Formula.Holds]
      rw [hcomp, ← Polynomial.hom_eval₂]
      exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by simpa using h)⟩
    · intro x hx
      simp only [Formula.Holds]
      by_cases hf0 : f = 0
      · subst hf0; simp
      · have hne_mod : f.map (Int.castRingHom (ZMod r)) ≠ 0 := by
          intro hm
          have hlc0 : (f.map (Int.castRingHom (ZMod r))).coeff f.natDegree = 0 := by rw [hm]; simp
          rw [Polynomial.coeff_map] at hlc0
          have hdvd : (r : ℤ) ∣ f.leadingCoeff := by
            change ((f.leadingCoeff : ℤ) : ZMod r) = 0 at hlc0
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff r).mp hlc0
          have hnat : r ∣ f.leadingCoeff.natAbs := Int.natCast_dvd.mp hdvd
          have hpos : 0 < f.leadingCoeff.natAbs :=
            Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
          have hle := Nat.le_of_dvd hpos hnat
          exact absurd hle (not_le.mpr (hle_lc f hf hf0))
        have hLHS : f.eval₂ (Int.castRingHom (ZMod r)) x₀ ≠ 0 := hx₀ f hf hf0
        have hRHS : f.eval₂ (Int.castRingHom (FreeR r)) x ≠ 0 := by
          rw [hcomp, ← Polynomial.eval₂_map]
          exact freeR_transcendental x hx _ hne_mod
        exact iff_of_false hLHS hRHS
  | implies l r ih1 ih2 =>
    have hl := ih1 (fun f hf => hsub f (by simp [polysOf, hf]))
    have hr := ih2 (fun f hf => hsub f (by simp [polysOf, hf]))
    exact ⟨fun c => imp_congr (hl.1 c) (hr.1 c), fun x hx => imp_congr (hl.2 x hx) (hr.2 x hx)⟩
  | forallX b ih =>
    have hb := ih (fun f hf => hsub f (by simp [polysOf, hf]))
    have hall : (∀ c : ZMod r, b.Holds c) ↔ (∀ x : FreeR r, b.Holds x) := by
      constructor
      · intro hc x
        by_cases hx : x ∈ Set.range (algebraMap (ZMod r) (FreeR r))
        · rcases hx with ⟨c, rfl⟩
          exact (hb.1 c).mp (hc c)
        · exact (hb.2 x hx).mp (hc x₀)
      · intro hx c
        exact (hb.1 c).mpr (hx (algebraMap (ZMod r) (FreeR r) c))
    exact ⟨fun _ => hall, fun _ _ => hall⟩

lemma mem_le_sum_deg_lc (f : Polynomial ℤ) :
    ∀ l : List (Polynomial ℤ), f ∈ l →
      f.natDegree + f.leadingCoeff.natAbs ≤
        (l.map (fun g => g.natDegree + g.leadingCoeff.natAbs)).sum
  | [], hf => by simp at hf
  | g :: gs, hf => by
    simp only [List.mem_cons] at hf
    simp only [List.map_cons, List.sum_cons]
    rcases hf with rfl | hgs
    · omega
    · have := mem_le_sum_deg_lc f gs hgs
      omega

lemma sum_deg_le_sum_deg_lc :
    ∀ l : List (Polynomial ℤ),
      (l.map (fun g => g.natDegree)).sum ≤
        (l.map (fun g => g.natDegree + g.leadingCoeff.natAbs)).sum
  | [] => by simp
  | g :: gs => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_deg_le_sum_deg_lc gs
    omega

lemma mem_foldr_bad (r : ℕ) (bad : Polynomial ℤ → Finset (ZMod r)) :
    ∀ (l : List (Polynomial ℤ)) (f : Polynomial ℤ),
      f ∈ l → bad f ⊆ l.foldr (fun g s => bad g ∪ s) ∅
  | [], f, hf => by simp at hf
  | g :: gs, f, hf => by
    simp only [List.mem_cons] at hf
    simp only [List.foldr_cons]
    rcases hf with rfl | hgs
    · exact Finset.subset_union_left
    · exact (mem_foldr_bad r bad gs f hgs).trans Finset.subset_union_right

theorem disproof : ¬ type_of% @OMA.S_mo_499500.main := by
  rintro ⟨p, hp_comm, hp_max⟩
  let polys := polysOf p.val
  let N : ℕ := 2 + (polys.map (fun f => f.natDegree + f.leadingCoeff.natAbs)).sum
  obtain ⟨r, hr_gt, hr_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have hr2 : 2 < r := by omega
  have : Fact r.Prime := ⟨hr_prime⟩
  have hle_lc : ∀ f ∈ polys, f ≠ 0 → f.leadingCoeff.natAbs < r := by
    intro f hf _
    have h1 := mem_le_sum_deg_lc f polys hf
    omega
  let bad : Polynomial ℤ → Finset (ZMod r) := fun f =>
    (f.map (Int.castRingHom (ZMod r))).roots.toFinset
  have hbad_card : ∀ f : Polynomial ℤ, (bad f).card ≤ f.natDegree := by
    intro f
    by_cases hf0 : f.map (Int.castRingHom (ZMod r)) = 0
    · simp [bad, hf0]
    · calc (bad f).card
          ≤ (f.map (Int.castRingHom (ZMod r))).roots.card := Multiset.toFinset_card_le _
        _ ≤ (f.map (Int.castRingHom (ZMod r))).natDegree := Polynomial.card_roots' _
        _ ≤ f.natDegree := Polynomial.natDegree_map_le
  let allBad : Finset (ZMod r) := polys.foldr (fun f s => bad f ∪ s) ∅
  have hallBad_card : allBad.card ≤ (polys.map (fun f => f.natDegree)).sum := by
    dsimp [allBad]
    clear hle_lc
    induction polys with
    | nil => simp
    | cons f fs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hbad_card f) ih)
  have hlt_card : allBad.card < Fintype.card (ZMod r) := by
    rw [ZMod.card]
    have h1 := sum_deg_le_sum_deg_lc polys
    omega
  have hex : ∃ x₀ : ZMod r, x₀ ∉ allBad := by
    by_contra hnone
    push Not at hnone
    have huniv : Finset.univ ⊆ allBad := fun x _ => hnone x
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ] at hle
    omega
  rcases hex with ⟨x₀, hx₀_not⟩
  have hmem_allBad : ∀ f : Polynomial ℤ, f ∈ polys → bad f ⊆ allBad :=
    fun f hf => mem_foldr_bad r bad polys f hf
  have hx₀ : ∀ f ∈ polys, f ≠ 0 → f.eval₂ (Int.castRingHom (ZMod r)) x₀ ≠ 0 := by
    intro f hf hf0 hev
    have hne_mod : f.map (Int.castRingHom (ZMod r)) ≠ 0 := by
      intro hm
      have hlc0 : (f.map (Int.castRingHom (ZMod r))).coeff f.natDegree = 0 := by rw [hm]; simp
      rw [Polynomial.coeff_map] at hlc0
      have hdvd : (r : ℤ) ∣ f.leadingCoeff := by
        change ((f.leadingCoeff : ℤ) : ZMod r) = 0 at hlc0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd f.leadingCoeff r).mp hlc0
      have hnat : r ∣ f.leadingCoeff.natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < f.leadingCoeff.natAbs :=
        Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)
      have hle := Nat.le_of_dvd hpos hnat
      exact absurd hle (not_le.mpr (hle_lc f hf hf0))
    have hroot : Polynomial.IsRoot (f.map (Int.castRingHom (ZMod r))) x₀ := by
      simpa [Polynomial.IsRoot, Polynomial.eval_map] using hev
    have hmem : x₀ ∈ bad f := by
      dsimp [bad]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_mod]
      exact hroot
    exact hx₀_not (hmem_allBad f hf hmem)
  have hq_comm : ForcesCommutativity (qSentence r) := forcesCommutativity_qSentence r hr_prime
  have hp_zmod : p.val.Holds (0 : ZMod r) :=
    hp_max (qSentence r) hq_comm (ZMod r) (qSentence_holds_zmod r hr_prime)
  have heq := holds_equiv polys hle_lc x₀ hx₀ p.val (fun _ hf => hf)
  have hp_free : p.val.Holds (0 : FreeR r) := by
    have h0 : (0 : FreeR r) = algebraMap (ZMod r) (FreeR r) (0 : ZMod r) := by
      rw [map_zero]
    rw [h0]
    exact (heq.1 0).mp hp_zmod
  obtain ⟨x, y, hne⟩ := freeR_noncomm r hr2
  exact hne (hp_comm (FreeR r) hp_free x y)

end OMA.P_mo_499500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := OMA.P_mo_499500.disproof
