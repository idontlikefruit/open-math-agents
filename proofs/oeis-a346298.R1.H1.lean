import OMAReductions.R_oeis_a346298_R1

namespace OMA.F1A346298
open OMA.S_oeis_a346298

theorem H1_holds : OMA.R_oeis_a346298_R1.H1 := by
  intro a ha m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (ha n).1.1 m h hmn
  · exact (ha m).1.1 n h hmn.symm

end OMA.F1A346298

theorem OMA.solution : OMA.R_oeis_a346298_R1.H1 := OMA.F1A346298.H1_holds
