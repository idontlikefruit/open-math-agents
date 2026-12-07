import OMAStatements.S_arxiv_2004_12259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12259.main := by
  intro H a b c u v normA normTraceFreeA normalCurvature
  simp only [u, v, normA, normTraceFreeA, normalCurvature]
  ring
