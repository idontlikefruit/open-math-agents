import OMAStatements.S_mo_476201
import Mathlib

universe u

open OMA.S_mo_476201

namespace OMA

noncomputable def mkPt (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i = 1) : JoinPoint PUnit.{u+1} :=
  chartMap s (⟨fun j => f j.val, fun j => h0 j.val, by
    rw [Finset.sum_coe_sort s f]; exact h1⟩, fun _ => PUnit.unit)

lemma mkPt_w (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i = 1) (hs : ∀ i, i ∉ s → f i = 0) (i : ℕ) :
    (mkPt.{u} s f h0 h1).val.1 i = f i := by
  by_cases hi : i ∈ s
  · simp [mkPt, chartMap, chartPoint, hi]
  · simp [mkPt, chartMap, chartPoint, hi, hs i hi]

lemma mkPt_l (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i = 1) (i : ℕ) :
    (mkPt.{u} s f h0 h1).val.2 i = if i ∈ s ∧ f i ≠ 0 then some PUnit.unit else none := by
  by_cases hi : i ∈ s
  · by_cases hf : f i = 0
    · simp [mkPt, chartMap, chartPoint, hi, hf]
    · simp [mkPt, chartMap, chartPoint, hi, hf]
  · simp [mkPt, chartMap, chartPoint, hi]

def Uset : Set (JoinPoint PUnit.{u+1}) := {p | ∀ i : ℕ, (i:ℝ) * p.val.1 i < 1}

lemma Uset_open : @IsOpen _ (realizationTopology PUnit.{u+1}) Uset.{u} := by
  unfold realizationTopology
  rw [isOpen_iSup_iff]
  intro s
  rw [isOpen_coinduced]
  have : chartMap s ⁻¹' Uset.{u} =
      ⋂ j : ↥s, {q : JoinChart PUnit.{u+1} s | ((j:ℕ):ℝ) * q.1.val j < 1} := by
    ext q
    simp only [Set.mem_preimage, Uset, Set.mem_setOf_eq, Set.mem_iInter, chartMap, chartPoint]
    constructor
    · intro h j
      have := h j.val
      simpa [j.2] using this
    · intro h i
      by_cases hi : i ∈ s
      · simpa [hi] using h ⟨i, hi⟩
      · simp [hi]
  rw [this]
  apply isOpen_iInter_of_finite
  intro j
  exact isOpen_lt (continuous_const.mul
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))) continuous_const

noncomputable def e0 : JoinPoint PUnit.{u+1} :=
  mkPt {0} (fun i => if i = 0 then 1 else 0)
    (fun i => by split_ifs <;> norm_num) (by simp)

noncomputable def wt (n : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 1 - 2 / ((n:ℝ) + 3) else if i = n + 3 then 2 / ((n:ℝ) + 3) else 0

lemma wt_nonneg (n i : ℕ) : 0 ≤ wt n i := by
  have hpos : (0:ℝ) < (n:ℝ) + 3 := by positivity
  have hle : 2 / ((n:ℝ) + 3) ≤ 1 := by
    rw [div_le_one hpos]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  unfold wt
  split_ifs
  · linarith
  · positivity
  · exact le_refl 0

lemma wt_sum (n : ℕ) : ∑ i ∈ ({0, n+3} : Finset ℕ), wt n i = 1 := by
  rw [Finset.sum_pair (by omega)]
  simp [wt]

noncomputable def xs (n : ℕ) : JoinPoint PUnit.{u+1} :=
  mkPt {0, n+3} (wt n) (wt_nonneg n) (wt_sum n)

lemma xs_w (n i : ℕ) : (xs.{u} n).val.1 i = wt n i := by
  apply mkPt_w
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  simp [wt, hj.1, hj.2]

lemma e0_w (i : ℕ) : (e0.{u}).val.1 i = if i = 0 then 1 else 0 := by
  apply mkPt_w
  intro j hj
  simp only [Finset.mem_singleton] at hj
  simp [hj]

lemma xs_not_mem (n : ℕ) : xs.{u} n ∉ Uset.{u} := by
  intro h
  have := h (n+3)
  rw [xs_w] at this
  have hpos : (0:ℝ) < (n:ℝ) + 3 := by positivity
  simp only [wt, if_neg (show n + 3 ≠ 0 by omega), if_true] at this
  push_cast at this
  rw [mul_div_cancel₀ _ hpos.ne'] at this
  norm_num at this

lemma e0_mem : e0.{u} ∈ Uset.{u} := by
  intro i
  rw [e0_w]
  split_ifs with h
  · subst h; norm_num
  · norm_num

lemma tend_w : Filter.Tendsto (fun n => (xs.{u} n).val.1) Filter.atTop (nhds (e0.{u}).val.1) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [xs_w, e0_w]
  by_cases hi : i = 0
  · subst hi
    simp only [wt, if_true]
    have h3 : Filter.Tendsto (fun n : ℕ => (n:ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => 2 / ((n:ℝ) + 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h3
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h2
  · simp only [hi, if_false]
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨i, fun n hn => ?_⟩
    simp [wt, hi, show i ≠ n + 3 by omega]

lemma xs_l0 (n : ℕ) : (xs.{u} n).val.2 0 = some PUnit.unit := by
  rw [xs, mkPt_l, if_pos]
  refine ⟨by simp, ?_⟩
  have hpos : (0:ℝ) < (n:ℝ) + 3 := by positivity
  have h2 : 2 / ((n:ℝ) + 3) < 1 := by
    rw [div_lt_one hpos]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  simp only [wt, if_true]
  exact (sub_pos.2 h2).ne'

lemma e0_l0 : (e0.{u}).val.2 0 = some PUnit.unit := by
  rw [e0, mkPt_l, if_pos]
  simp

lemma e0_l (i : ℕ) (hi : i ≠ 0) : (e0.{u}).val.2 i = none := by
  rw [e0, mkPt_l, if_neg]
  simp [hi]

lemma not_open : ¬ @IsOpen _ (strongTopology PUnit.{u+1}) Uset.{u} := by
  intro hU
  have hmem : Uset.{u} ∈ @nhds _ (strongTopology PUnit.{u+1}) e0.{u} :=
    @IsOpen.mem_nhds _ (strongTopology PUnit.{u+1}) _ _ hU e0_mem
  have ht : Filter.Tendsto xs.{u} Filter.atTop (@nhds _ (strongTopology PUnit.{u+1}) e0.{u}) := by
    unfold strongTopology
    rw [nhds_inf]
    refine Filter.tendsto_inf.2 ⟨?_, ?_⟩
    · rw [nhds_induced, Filter.tendsto_comap_iff]
      exact tend_w
    · rw [TopologicalSpace.nhds_generateFrom, Filter.tendsto_iInf]
      intro S
      rw [Filter.tendsto_iInf]
      rintro ⟨he0, i, V, hV, rfl⟩
      rw [Filter.tendsto_principal]
      refine Filter.Eventually.of_forall fun n => ?_
      by_cases hi : i = 0
      · subst hi
        have h' : (e0.{u}).val.2 0 ∈ Option.some '' V := he0
        rw [e0_l0] at h'
        show (xs.{u} n).val.2 0 ∈ Option.some '' V
        rw [xs_l0]
        exact h'
      · exfalso
        have h' : (e0.{u}).val.2 i ∈ Option.some '' V := he0
        rw [e0_l i hi] at h'
        simp at h'
  obtain ⟨n, hn⟩ := (ht.eventually_mem hmem).exists
  exact xs_not_mem n hn

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476201.main) := by
  intro h
  have h1 := h PUnit
  have h2 := OMA.Uset_open
  rw [h1] at h2
  exact OMA.not_open h2
