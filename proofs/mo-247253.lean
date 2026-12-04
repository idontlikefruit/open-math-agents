import OMAStatements.S_mo_247253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247253.main := by
  refine ⟨Complex.ofReal_injective, ⟨Complex.I, Complex.I_ne_zero, by norm_num⟩, ?_⟩
  rintro ⟨v, _, hv⟩
  nlinarith [sq_nonneg v]
