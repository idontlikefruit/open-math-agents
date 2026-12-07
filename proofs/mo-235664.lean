import OMAStatements.S_mo_235664

open OMA.S_mo_235664

namespace ProofMo235664

section Helpers

private lemma lie_der_apply {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D E : LieDerivation K L L) (x : L) :
    ⁅D, E⁆ x = D (E x) - E (D x) := rfl

private lemma deriv_lie {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (a b : L) :
    D ⁅a, b⁆ = ⁅a, D b⁆ - ⁅b, D a⁆ :=
  D.leibniz' a b

private def adDeriv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    LieDerivation K L L where
  toLinearMap := LieAlgebra.ad K L x
  leibniz' a b := by
    simp only [LieAlgebra.ad_apply]
    rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
    abel

@[simp]
private lemma adDeriv_apply (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (x y : L) :
    adDeriv K L x y = ⁅x, y⁆ := rfl

private lemma adDeriv_lie (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (x y : L) :
    adDeriv K L ⁅x, y⁆ = ⁅adDeriv K L x, adDeriv K L y⁆ := by
  ext z
  rw [adDeriv_apply, lie_der_apply]
  simp only [adDeriv_apply]
  rw [lie_lie]

private lemma deriv_bracket_adDeriv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (x : L) :
    ⁅D, adDeriv K L x⁆ = adDeriv K L (D x) := by
  ext y
  rw [lie_der_apply, adDeriv_apply, adDeriv_apply, deriv_lie D x y]
  calc
    ⁅x, D y⁆ - ⁅y, D x⁆ - ⁅x, D y⁆ = -⁅y, D x⁆ := by abel
    _ = ⁅D x, y⁆ := by rw [← lie_skew (D x) y]

private lemma iterate_bracket_adDeriv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) (x : L) : ∀ k : ℕ,
    (fun E : LieDerivation K L L => ⁅D, E⁆)^[k] (adDeriv K L x) =
      adDeriv K L ((D.toLinearMap ^ k) x)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_bracket_adDeriv K L D x k, deriv_bracket_adDeriv,
      pow_succ', Module.End.mul_apply]
    rfl

private lemma iterate_bracket_mem_lcs {G : Type*} [LieRing G]
    (D E : G) : ∀ k : ℕ,
    (fun y => ⁅D, y⁆)^[k] E ∈ LieModule.lowerCentralSeries ℤ G G k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial (iterate_bracket_mem_lcs D E k)

private def pullbackIdeal (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (S : LieSubmodule ℤ (LieDerivation K L L) (LieDerivation K L L)) :
    LieSubmodule ℤ L L where
  carrier := {y : L | adDeriv K L y ∈ S}
  zero_mem' := by
    have h0 : adDeriv K L (0 : L) = 0 := by ext z; simp
    change adDeriv K L 0 ∈ S
    rw [h0]
    exact S.zero_mem
  add_mem' {x y} hx hy := by
    have hadd : adDeriv K L (x + y) = adDeriv K L x + adDeriv K L y := by
      ext z; simp [add_lie]
    change adDeriv K L (x + y) ∈ S
    rw [hadd]
    exact S.add_mem hx hy
  smul_mem' r {x} hx := by
    have hsmul : adDeriv K L (r • x) = r • adDeriv K L x := by
      ext z; simp
    change adDeriv K L (r • x) ∈ S
    rw [hsmul]
    exact S.smul_mem r hx
  lie_mem {x m} hm := by
    change adDeriv K L ⁅x, m⁆ ∈ S
    rw [adDeriv_lie]
    exact S.lie_mem hm

private lemma lcs_le_pullbackIdeal (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ∀ k : ℕ,
      LieModule.lowerCentralSeries ℤ L L k ≤
        pullbackIdeal K L (LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) k)
  | 0 => fun _ _ => trivial
  | k + 1 => by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_succ]
    have ih := lcs_le_pullbackIdeal K L k
    rw [LieSubmodule.lie_le_iff]
    intro x _ y hy
    change adDeriv K L ⁅x, y⁆ ∈
      ⁅(⊤ : LieIdeal ℤ (LieDerivation K L L)),
        LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) k⁆
    rw [adDeriv_lie]
    exact LieSubmodule.lie_mem_lie trivial (ih hy)

private lemma lie_nilpotent_of_der_nilpotent (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hder : LieRing.IsNilpotent (LieDerivation K L L)) :
    LieRing.IsNilpotent L := by
  obtain ⟨c, hc⟩ := hder.nilpotent_int
  refine LieModule.IsNilpotent.mk_int ⟨c + 1, ?_⟩
  rw [LieModule.lowerCentralSeries_succ, eq_bot_iff, LieSubmodule.lie_le_iff]
  intro x _ y hy
  have had : adDeriv K L y ∈ LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) c :=
    lcs_le_pullbackIdeal K L c hy
  rw [hc] at had
  have had0 : adDeriv K L y = 0 := had
  have hyx : ⁅y, x⁆ = 0 := by
    have h0 := congrArg (fun D : LieDerivation K L L => D x) had0
    simpa using h0
  change ⁅x, y⁆ = 0
  rw [← lie_skew x y, hyx, neg_zero]

private def smulIdeal (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (r : K) (S : LieSubmodule ℤ L L) : LieSubmodule ℤ L L where
  carrier := {u : L | r • u ∈ S}
  zero_mem' := by
    change r • (0 : L) ∈ S
    rw [smul_zero]
    exact S.zero_mem
  add_mem' {x y} hx hy := by
    change r • (x + y) ∈ S
    rw [smul_add]
    exact S.add_mem hx hy
  smul_mem' m {x} hx := by
    change r • (m • x) ∈ S
    rw [smul_comm r m x]
    exact S.smul_mem m hx
  lie_mem {x m} hm := by
    change r • ⁅x, m⁆ ∈ S
    rw [← lie_smul]
    exact S.lie_mem hm

private lemma lcs_int_smul (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    ∀ k : ℕ, ∀ (r : K) {u : L},
      u ∈ LieModule.lowerCentralSeries ℤ L L k → r • u ∈ LieModule.lowerCentralSeries ℤ L L k
  | 0, _, _, _ => trivial
  | k + 1, r, u, hu => by
    have hle :
        LieModule.lowerCentralSeries ℤ L L (k + 1) ≤
          smulIdeal K L r (LieModule.lowerCentralSeries ℤ L L (k + 1)) := by
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
      intro x _ y hy
      change r • ⁅x, y⁆ ∈ ⁅(⊤ : LieIdeal ℤ L), LieModule.lowerCentralSeries ℤ L L k⁆
      rw [← smul_lie]
      exact LieSubmodule.lie_mem_lie trivial hy
    exact hle hu

private def comm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] : Submodule K L :=
  Submodule.span K {w : L | ∃ a b : L, ⁅a, b⁆ = w}

private lemma lie_mem_comm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] (a b : L) :
    ⁅a, b⁆ ∈ comm K L :=
  Submodule.subset_span ⟨a, b, rfl⟩

private lemma deriv_mem_comm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (D : LieDerivation K L L) {w : L} (hw : w ∈ comm K L) :
    D w ∈ comm K L := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨a, b, rfl⟩
    rw [deriv_lie D a b]
    exact sub_mem (lie_mem_comm K L a (D b)) (lie_mem_comm K L b (D a))
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

private lemma exists_not_mem_span_add_comm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hinf : ¬ Module.Finite K L) (hnil : LieRing.IsNilpotent L) (e : L) :
    ∃ y : L, ∀ r : K, y - r • e ∉ comm K L := by
  by_contra h
  push Not at h
  have hmem : ∀ m : ℕ, ∀ w ∈ comm K L, w ∈ LieModule.lowerCentralSeries ℤ L L (m + 1) := by
    intro m
    induction m with
    | zero =>
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, b, rfl⟩
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie trivial trivial
      | zero => exact (LieModule.lowerCentralSeries ℤ L L 1).zero_mem
      | add x y _ _ hx hy => exact (LieModule.lowerCentralSeries ℤ L L 1).add_mem hx hy
      | smul r x _ hx => exact lcs_int_smul K L 1 r hx
    | succ m ih =>
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, b, rfl⟩
        obtain ⟨r1, hw1⟩ := h a
        obtain ⟨r2, hw2⟩ := h b
        set w1 := a - r1 • e
        set w2 := b - r2 • e
        have ha : a = r1 • e + w1 := by simp [w1]
        have hb : b = r2 • e + w2 := by simp [w2]
        rw [ha, hb, add_lie, lie_add, lie_add]
        have h0 : ⁅r1 • e, r2 • e⁆ = 0 := by simp [smul_lie, lie_smul]
        have h1 : ⁅r1 • e, w2⁆ ∈ LieModule.lowerCentralSeries ℤ L L (m + 2) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial (ih w2 hw2)
        have h2 : ⁅w1, r2 • e⁆ ∈ LieModule.lowerCentralSeries ℤ L L (m + 2) := by
          rw [← lie_skew w1 (r2 • e)]
          refine (LieModule.lowerCentralSeries ℤ L L (m + 2)).neg_mem ?_
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial (ih w1 hw1)
        have h3 : ⁅w1, w2⁆ ∈ LieModule.lowerCentralSeries ℤ L L (m + 2) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial (ih w2 hw2)
        rw [h0, zero_add]
        exact (LieModule.lowerCentralSeries ℤ L L (m + 2)).add_mem h1
          ((LieModule.lowerCentralSeries ℤ L L (m + 2)).add_mem h2 h3)
      | zero => exact (LieModule.lowerCentralSeries ℤ L L (m + 2)).zero_mem
      | add x y _ _ hx hy => exact (LieModule.lowerCentralSeries ℤ L L (m + 2)).add_mem hx hy
      | smul r x _ hx => exact lcs_int_smul K L (m + 2) r hx
  obtain ⟨k, hk⟩ := hnil.nilpotent_int
  cases k with
  | zero =>
    have hbot : (⊤ : LieSubmodule ℤ L L) = ⊥ := hk
    have hzero : ∀ a : L, a = 0 := fun a => by
      have ha : a ∈ (⊥ : LieSubmodule ℤ L L) := hbot ▸ (trivial : a ∈ (⊤ : LieSubmodule ℤ L L))
      exact ha
    have htop : (⊤ : Submodule K L) = Submodule.span K (∅ : Set L) := by
      ext u
      simp [hzero u]
    exact hinf ((Module.finite_def).2 (htop ▸ Submodule.fg_span Set.finite_empty))
  | succ k' =>
    have hcomm_bot : comm K L = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have := hmem k' w hw
      rw [hk] at this
      exact this
    have hspan : (⊤ : Submodule K L) = Submodule.span K {e} := by
      refine le_antisymm ?_ le_top
      intro u _
      obtain ⟨r, hr⟩ := h u
      rw [hcomm_bot, Submodule.mem_bot, sub_eq_zero] at hr
      rw [hr]
      exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
    exact hinf ((Module.finite_def).2 (hspan ▸ Submodule.fg_span (Set.finite_singleton e)))

private lemma exists_dual_eq_one_on_ker_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : Submodule K V} {v : V} (hv : v ∉ S) :
    ∃ φ : V →ₗ[K] K, φ v = 1 ∧ ∀ w ∈ S, φ w = 0 := by
  let Q := V ⧸ S
  let q : Q := Submodule.mkQ S v
  have hq : q ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero S).1 h0)
  let b := Module.Free.chooseBasis K Q
  have hrepr : b.repr q ≠ 0 := by
    intro h0
    apply hq
    apply b.repr.injective
    simpa using h0
  have hex : ∃ i, b.repr q i ≠ 0 := by
    by_contra hi
    push Not at hi
    apply hrepr
    ext i
    exact hi i
  obtain ⟨i, hi⟩ := hex
  let g : Q →ₗ[K] K := (b.repr q i)⁻¹ • b.coord i
  refine ⟨g.comp (Submodule.mkQ S), ?_, ?_⟩
  · change (b.repr q i)⁻¹ * b.coord i q = 1
    exact inv_mul_cancel₀ hi
  · intro w hw
    change ((b.repr q i)⁻¹ • b.coord i) (Submodule.mkQ S w) = 0
    have hw0 : Submodule.mkQ S w = 0 := (Submodule.Quotient.mk_eq_zero S).2 hw
    rw [hw0, map_zero]

private def centralDeriv (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (ψ : L →ₗ[K] K) (hψ : ∀ a b : L, ψ ⁅a, b⁆ = 0)
    (z : L) (hz : ∀ a : L, ⁅z, a⁆ = 0) :
    LieDerivation K L L where
  toLinearMap := ψ.smulRight z
  leibniz' a b := by
    simp only [LinearMap.smulRight_apply]
    rw [hψ a b, zero_smul, lie_smul, lie_smul]
    have ha : ⁅a, z⁆ = 0 := by rw [← lie_skew a z, hz a, neg_zero]
    have hb : ⁅b, z⁆ = 0 := by rw [← lie_skew b z, hz b, neg_zero]
    rw [ha, hb, smul_zero, smul_zero, sub_self]

@[simp]
private lemma centralDeriv_apply (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (ψ : L →ₗ[K] K) (hψ : ∀ a b : L, ψ ⁅a, b⁆ = 0)
    (z : L) (hz : ∀ a : L, ⁅z, a⁆ = 0) (u : L) :
    centralDeriv K L ψ hψ z hz u = ψ u • z := rfl

private lemma iterate_bracket_fixed {G : Type*} [LieRing G] {S T : G}
    (hST : ⁅S, T⁆ = T) : ∀ k : ℕ, (fun E => ⁅S, E⁆)^[k] T = T
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_bracket_fixed hST k, hST]

private lemma center_le_comm (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hinf : ¬ Module.Finite K L) (hder : LieRing.IsNilpotent (LieDerivation K L L))
    (hnil : LieRing.IsNilpotent L)
    {z : L} (hz : ∀ a : L, ⁅z, a⁆ = 0) :
    z ∈ comm K L := by
  by_contra hz_not
  obtain ⟨y, hy⟩ := exists_not_mem_span_add_comm K L hinf hnil z
  let V := L ⧸ comm K L
  let π : L →ₗ[K] V := Submodule.mkQ (comm K L)
  have hz_not_mem : π z ∉ Submodule.span K ({π y} : Set V) := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    by_cases hr0 : r = 0
    · rw [hr0, zero_smul] at hr
      exact hz_not ((Submodule.Quotient.mk_eq_zero (comm K L)).1 hr.symm)
    · have hyz : π (y - r⁻¹ • z) = 0 := by
        rw [map_sub, map_smul, ← hr, smul_smul, inv_mul_cancel₀ hr0, one_smul, sub_self]
      exact hy r⁻¹ ((Submodule.Quotient.mk_eq_zero (comm K L)).1 hyz)
  have hy_not_mem : π y ∉ Submodule.span K ({π z} : Set V) := by
    intro hmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    have hyz : π (y - r • z) = 0 := by
      rw [map_sub, map_smul, hr, sub_self]
    exact hy r ((Submodule.Quotient.mk_eq_zero (comm K L)).1 hyz)
  obtain ⟨φ, hφz, hφy_span⟩ := exists_dual_eq_one_on_ker_sub hz_not_mem
  obtain ⟨ψ, hψy, hψz_span⟩ := exists_dual_eq_one_on_ker_sub hy_not_mem
  have hφy : φ (π y) = 0 := hφy_span (π y) (Submodule.subset_span rfl)
  have hψz : ψ (π z) = 0 := hψz_span (π z) (Submodule.subset_span rfl)
  have hcomm_vanish : ∀ (f : V →ₗ[K] K) (a b : L), (f.comp π) ⁅a, b⁆ = 0 := by
    intro f a b
    have hm : π ⁅a, b⁆ = 0 := (Submodule.Quotient.mk_eq_zero (comm K L)).2 (lie_mem_comm K L a b)
    change f (π ⁅a, b⁆) = 0
    rw [hm, map_zero]
  let Sder := centralDeriv K L (φ.comp π) (hcomm_vanish φ) z hz
  let Tder := centralDeriv K L (ψ.comp π) (hcomm_vanish ψ) z hz
  have hST : ⁅Sder, Tder⁆ = Tder := by
    ext u
    rw [lie_der_apply, centralDeriv_apply, centralDeriv_apply, centralDeriv_apply,
      centralDeriv_apply]
    change (φ (π (ψ (π u) • z))) • z - (ψ (π (φ (π u) • z))) • z = ψ (π u) • z
    rw [map_smul, map_smul, map_smul, map_smul, hφz, hψz]
    simp
  obtain ⟨c, hc⟩ := hder.nilpotent_int
  have hTmem : Tder ∈ LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) c := by
    rw [← iterate_bracket_fixed hST c]
    exact iterate_bracket_mem_lcs Sder Tder c
  rw [hc] at hTmem
  have hT0 : Tder = 0 := hTmem
  have hz0 : z = 0 := by
    have h0 := congrArg (fun E : LieDerivation K L L => E y) hT0
    change ψ (π y) • z = 0 at h0
    rwa [hψy, one_smul] at h0
  rw [hz0] at hz_not
  exact hz_not (comm K L).zero_mem

private lemma iterate_adDeriv_pow_eq_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D T : LieDerivation K L L) (x : L)
    (hvan : ∀ j : ℕ, 1 ≤ j → T ((D.toLinearMap ^ j) x) = 0) :
    ∀ k i : ℕ, 1 ≤ i →
      ((fun E : LieDerivation K L L => ⁅D, E⁆)^[k] T) ((D.toLinearMap ^ i) x) = 0
  | 0, i, hi => hvan i hi
  | k + 1, i, hi => by
    rw [Function.iterate_succ_apply', lie_der_apply]
    have h1 := iterate_adDeriv_pow_eq_zero D T x hvan k i hi
    have h2 := iterate_adDeriv_pow_eq_zero D T x hvan k (i + 1) (by omega)
    have hstep : D ((D.toLinearMap ^ i) x) = (D.toLinearMap ^ (i + 1)) x := by
      rw [pow_succ', Module.End.mul_apply]
      rfl
    rw [h1, hstep, h2, map_zero, sub_zero]

private lemma iterate_adDeriv_zero {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (D T : LieDerivation K L L) (x : L)
    (hvan : ∀ j : ℕ, 1 ≤ j → T ((D.toLinearMap ^ j) x) = 0) :
    ∀ k : ℕ, ((fun E : LieDerivation K L L => ⁅D, E⁆)^[k] T) x = (D.toLinearMap ^ k) (T x)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', lie_der_apply, iterate_adDeriv_zero D T x hvan k]
    have h1 : D x = (D.toLinearMap ^ 1) x := by simp
    rw [h1, iterate_adDeriv_pow_eq_zero D T x hvan k 1 le_rfl, sub_zero, pow_succ',
      Module.End.mul_apply]
    rfl

private lemma deriv_isNilpotent (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    (hinf : ¬ Module.Finite K L) (hder : LieRing.IsNilpotent (LieDerivation K L L))
    (hnil : LieRing.IsNilpotent L) (D : LieDerivation K L L) :
    IsNilpotent D.toLinearMap := by
  obtain ⟨c, hc⟩ := hder.nilpotent_int
  have hDc_center : ∀ u a : L, ⁅(D.toLinearMap ^ c) u, a⁆ = 0 := by
    intro u a
    have hmem :
        adDeriv K L ((D.toLinearMap ^ c) u) ∈
          LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) c := by
      rw [← iterate_bracket_adDeriv K L D u c]
      exact iterate_bracket_mem_lcs D (adDeriv K L u) c
    rw [hc] at hmem
    have h0 : adDeriv K L ((D.toLinearMap ^ c) u) = 0 := hmem
    have ha := congrArg (fun E : LieDerivation K L L => E a) h0
    simpa using ha
  have hDc_comm : ∀ u : L, (D.toLinearMap ^ c) u ∈ comm K L :=
    fun u => center_le_comm K L hinf hder hnil (hDc_center u)
  let V := L ⧸ comm K L
  let π : L →ₗ[K] V := Submodule.mkQ (comm K L)
  let Dbar : V →ₗ[K] V :=
    Submodule.liftQ (comm K L) (π.comp D.toLinearMap) (by
      intro w hw
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact (Submodule.Quotient.mk_eq_zero (comm K L)).2 (deriv_mem_comm K L D hw))
  have hDbar_apply : ∀ u : L, Dbar (π u) = π (D u) := fun _ => rfl
  have hDbar_pow : ∀ j : ℕ, ∀ u : L, (Dbar ^ j) (π u) = π ((D.toLinearMap ^ j) u) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u
      rw [pow_succ', Module.End.mul_apply, ih, hDbar_apply, pow_succ', Module.End.mul_apply]
      rfl
  obtain ⟨x, hx_not⟩ := exists_not_mem_span_add_comm K L hinf hnil 0
  have hx : x ∉ comm K L := by simpa using hx_not 0
  have hπx : π x ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero (comm K L)).1 h0)
  have hDbar_c : (Dbar ^ c) (π x) = 0 := by
    rw [hDbar_pow]
    exact (Submodule.Quotient.mk_eq_zero (comm K L)).2 (hDc_comm x)
  classical
  have hex_m : ∃ k : ℕ, (Dbar ^ k) (π x) = 0 := ⟨c, hDbar_c⟩
  let m := Nat.find hex_m
  have hm_zero : (Dbar ^ m) (π x) = 0 := Nat.find_spec hex_m
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, pow_zero, Module.End.one_apply] at hm_zero
    exact hπx hm_zero
  have hm_prev : (Dbar ^ (m - 1)) (π x) ≠ 0 :=
    Nat.find_min hex_m (by omega)
  let S : Submodule K V :=
    Submodule.span K {w : V | ∃ j : ℕ, 1 ≤ j ∧ w = π ((D.toLinearMap ^ j) x)}
  have hx_not_S : π x ∉ S := by
    intro hmem
    have hkill : ∀ w ∈ S, (Dbar ^ (m - 1)) w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨j, hj, rfl⟩
        rw [← hDbar_pow]
        have hdecomp : m - 1 + j = (j - 1) + m := by omega
        calc
          (Dbar ^ (m - 1)) ((Dbar ^ j) (π x)) = (Dbar ^ (m - 1 + j)) (π x) := by
            rw [← Module.End.mul_apply, ← pow_add]
          _ = (Dbar ^ ((j - 1) + m)) (π x) := by rw [hdecomp]
          _ = (Dbar ^ (j - 1)) ((Dbar ^ m) (π x)) := by
            rw [pow_add, Module.End.mul_apply]
          _ = 0 := by rw [hm_zero, map_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    exact hm_prev (hkill (π x) hmem)
  obtain ⟨φ, hφx, hφS⟩ := exists_dual_eq_one_on_ker_sub hx_not_S
  let ψ : L →ₗ[K] K := φ.comp π
  have hψ_comm : ∀ a b : L, ψ ⁅a, b⁆ = 0 := by
    intro a b
    have hm : π ⁅a, b⁆ = 0 := (Submodule.Quotient.mk_eq_zero (comm K L)).2 (lie_mem_comm K L a b)
    change φ (π ⁅a, b⁆) = 0
    rw [hm, map_zero]
  have hψx : ψ x = 1 := hφx
  have hψ_pow : ∀ j : ℕ, 1 ≤ j → ψ ((D.toLinearMap ^ j) x) = 0 := by
    intro j hj
    exact hφS _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hDc_z : ∀ z : L, (∀ a : L, ⁅z, a⁆ = 0) → (D.toLinearMap ^ c) z = 0 := by
    intro z hz
    let T := centralDeriv K L ψ hψ_comm z hz
    have hvan : ∀ j : ℕ, 1 ≤ j → T ((D.toLinearMap ^ j) x) = 0 := by
      intro j hj
      rw [centralDeriv_apply, hψ_pow j hj, zero_smul]
    have hTmem :
        ((fun E : LieDerivation K L L => ⁅D, E⁆)^[c] T) ∈
          LieModule.lowerCentralSeries ℤ (LieDerivation K L L) (LieDerivation K L L) c :=
      iterate_bracket_mem_lcs D T c
    rw [hc] at hTmem
    have hT0 : ((fun E : LieDerivation K L L => ⁅D, E⁆)^[c] T) = 0 := hTmem
    have hx0 := congrArg (fun E : LieDerivation K L L => E x) hT0
    rw [iterate_adDeriv_zero D T x hvan c, centralDeriv_apply, hψx, one_smul] at hx0
    exact hx0
  refine ⟨2 * c, ?_⟩
  ext u
  rw [two_mul, pow_add, Module.End.mul_apply, LinearMap.zero_apply]
  exact hDc_z ((D.toLinearMap ^ c) u) (hDc_center u)

end Helpers

end ProofMo235664

theorem OMA.solution : type_of% @OMA.S_mo_235664.main := by
  intro K L _ _ _ hinf hder
  have hnil : LieRing.IsNilpotent L := ProofMo235664.lie_nilpotent_of_der_nilpotent K L hder
  exact ⟨hnil, fun D => ProofMo235664.deriv_isNilpotent K L hinf hder hnil D⟩
