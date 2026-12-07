import OMAStatements.S_mo_215363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215363.main := by
  intro V _ _ _ _ _ _ _ κ ⟨D, hD, hκ⟩
  have hex : ∀ v : V, ∃ x : ℕ → D,
      Filter.Tendsto (fun n => (x n : V)) Filter.atTop (nhds v) := by
    intro v
    have hv : v ∈ closure D := hD v
    rw [mem_closure_iff_seq_limit] at hv
    obtain ⟨x, hx, hlim⟩ := hv
    exact ⟨fun n => ⟨x n, hx n⟩, hlim⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro v w h
    have h1 := hf v
    rw [h] at h1
    exact tendsto_nhds_unique h1 (hf w)
  calc Cardinal.mk V ≤ Cardinal.mk (ℕ → D) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk D ^ Cardinal.aleph0 := by rw [Cardinal.mk_arrow]; simp
    _ ≤ κ ^ Cardinal.aleph0 := Cardinal.power_le_power_right hκ
