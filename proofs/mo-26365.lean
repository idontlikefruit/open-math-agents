import OMAStatements.S_mo_26365
import Mathlib
open Filter Topology

namespace MO26365D

def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 4, 4; 2, 1, -4; 2, 4, 1]
def b : Fin 3 → ℝ := ![-3, -3, 1]

noncomputable def J : (Fin 3 → ℝ) → Fin 3 → ℝ := OMA.S_mo_26365.jacobi A b

lemma hJ (x : Fin 3 → ℝ) :
    J x = ![-3 - 4 * x 1 - 4 * x 2, -3 - 2 * x 0 + 4 * x 2, 1 - 2 * x 0 - 4 * x 1] := by
  funext i
  fin_cases i <;>
  · simp [J, OMA.S_mo_26365.jacobi, A, b, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
    ring

def y : Fin 3 → ℝ := ![-107, 63, -37]

lemma J3 (x : Fin 3 → ℝ) : J^[3] x = y := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [hJ x, hJ, hJ]
  funext i
  fin_cases i <;> · simp [y]; ring

lemma Jy : J y = y := by
  rw [hJ]; funext i; fin_cases i <;> · simp [y]; norm_num

lemma conv (x : Fin 3 → ℝ) : OMA.S_mo_26365.convergesFrom J x := by
  refine ⟨y, tendsto_atTop_of_eventually_const (i₀ := 3) (fun k hk => ?_)⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, J3]
  exact Function.iterate_fixed Jy m

noncomputable def P : (Fin 3 → ℝ) → Fin 3 → ℝ := OMA.S_mo_26365.projection ∘ J

def p0 : Fin 3 → ℝ := 0
def p1 : Fin 3 → ℝ := ![0, 0, 1]
def p2 : Fin 3 → ℝ := ![0, 1, 1]
def p3 : Fin 3 → ℝ := ![0, 1, 0]

lemma P0 : P p0 = p1 := by
  funext i; fin_cases i <;> · simp [P, OMA.S_mo_26365.projection, hJ, p0, p1]
lemma P1 : P p1 = p2 := by
  funext i; fin_cases i <;> · simp [P, OMA.S_mo_26365.projection, hJ, p1, p2]; try norm_num
lemma P2 : P p2 = p3 := by
  funext i; fin_cases i <;> · simp [P, OMA.S_mo_26365.projection, hJ, p2, p3]; try norm_num
lemma P3 : P p3 = p0 := by
  funext i; fin_cases i <;> · simp [P, OMA.S_mo_26365.projection, hJ, p3, p0]; try norm_num

lemma P4 : P^[4] p0 = p0 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [P0, P1, P2, P3]

lemma p1_ne : p1 ≠ p0 := by
  intro h
  have := congrFun h 2
  simp [p1, p0] at this

lemma not_conv : ¬ OMA.S_mo_26365.convergesFrom P p0 := by
  rintro ⟨z, hz⟩
  have hmul : Tendsto (fun k : ℕ => 4 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun a ha => by omega⟩
  have hmul1 : Tendsto (fun k : ℕ => 4 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun a ha => by omega⟩
  have e0 : ∀ k : ℕ, P^[4 * k] p0 = p0 := by
    intro k; rw [Function.iterate_mul]; exact Function.iterate_fixed P4 k
  have e1 : ∀ k : ℕ, P^[4 * k + 1] p0 = p1 := by
    intro k; rw [Function.iterate_succ_apply', e0]; exact P0
  have h0 := hz.comp hmul
  have h1 := hz.comp hmul1
  have c0 : (fun k : ℕ => P^[k] p0) ∘ (fun k : ℕ => 4 * k) = fun _ => p0 := by
    funext k; exact e0 k
  have c1 : (fun k : ℕ => P^[k] p0) ∘ (fun k : ℕ => 4 * k + 1) = fun _ => p1 := by
    funext k; exact e1 k
  rw [c0] at h0
  rw [c1] at h1
  have := tendsto_nhds_unique (tendsto_const_nhds (x := p0)) h0
  have := tendsto_nhds_unique (tendsto_const_nhds (x := p1)) h1
  exact p1_ne (by simp_all)

end MO26365D

open MO26365D in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main) := by
  intro h
  have hd : ∀ i, A i i ≠ 0 := by
    intro i; fin_cases i <;> simp [A]
  have := h 3 A b hd conv p0 (fun i => by simp [p0])
  exact not_conv this
