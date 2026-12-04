import OMAStatements.S_mo_158496
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_158496.main := by
  intro X _ _ _ φ x y hxy hsurj hconv
  obtain ⟨T, hT⟩ := hconv (dist x y) (dist_pos.mpr hxy)
  obtain ⟨a, rfl⟩ := hsurj T x
  obtain ⟨b, rfl⟩ := hsurj T y
  exact (lt_irrefl _) (hT T le_rfl a b)
