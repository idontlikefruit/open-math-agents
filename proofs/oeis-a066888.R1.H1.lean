import OMAReductions.R_oeis_a066888_R1

private lemma pos_of_prime_in {n p : ℕ} (hp : p.Prime) (h1 : OMA.S_oeis_a066888.T n < p) (h2 : p ≤ OMA.S_oeis_a066888.T (n + 1)) :
    0 < OMA.S_oeis_a066888.a n := by
  unfold OMA.S_oeis_a066888.a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp⟩⟩

theorem OMA.solution : OMA.R_oeis_a066888_R1.H1 := by
  intro n h40 h0
  match n, h40, h0 with
  | 0, _, h => omega
  | 1, _, _ => exact pos_of_prime_in (p := 2) (by norm_num) (by decide) (by decide)
  | 2, _, _ => exact pos_of_prime_in (p := 5) (by norm_num) (by decide) (by decide)
  | 3, _, _ => exact pos_of_prime_in (p := 7) (by norm_num) (by decide) (by decide)
  | 4, _, _ => exact pos_of_prime_in (p := 11) (by norm_num) (by decide) (by decide)
  | 5, _, _ => exact pos_of_prime_in (p := 17) (by norm_num) (by decide) (by decide)
  | 6, _, _ => exact pos_of_prime_in (p := 23) (by norm_num) (by decide) (by decide)
  | 7, _, _ => exact pos_of_prime_in (p := 29) (by norm_num) (by decide) (by decide)
  | 8, _, _ => exact pos_of_prime_in (p := 37) (by norm_num) (by decide) (by decide)
  | 9, _, _ => exact pos_of_prime_in (p := 47) (by norm_num) (by decide) (by decide)
  | 10, _, _ => exact pos_of_prime_in (p := 59) (by norm_num) (by decide) (by decide)
  | 11, _, _ => exact pos_of_prime_in (p := 67) (by norm_num) (by decide) (by decide)
  | 12, _, _ => exact pos_of_prime_in (p := 79) (by norm_num) (by decide) (by decide)
  | 13, _, _ => exact pos_of_prime_in (p := 97) (by norm_num) (by decide) (by decide)
  | 14, _, _ => exact pos_of_prime_in (p := 107) (by norm_num) (by decide) (by decide)
  | 15, _, _ => exact pos_of_prime_in (p := 127) (by norm_num) (by decide) (by decide)
  | 16, _, _ => exact pos_of_prime_in (p := 137) (by norm_num) (by decide) (by decide)
  | 17, _, _ => exact pos_of_prime_in (p := 157) (by norm_num) (by decide) (by decide)
  | 18, _, _ => exact pos_of_prime_in (p := 173) (by norm_num) (by decide) (by decide)
  | 19, _, _ => exact pos_of_prime_in (p := 191) (by norm_num) (by decide) (by decide)
  | 20, _, _ => exact pos_of_prime_in (p := 211) (by norm_num) (by decide) (by decide)
  | 21, _, _ => exact pos_of_prime_in (p := 233) (by norm_num) (by decide) (by decide)
  | 22, _, _ => exact pos_of_prime_in (p := 257) (by norm_num) (by decide) (by decide)
  | 23, _, _ => exact pos_of_prime_in (p := 277) (by norm_num) (by decide) (by decide)
  | 24, _, _ => exact pos_of_prime_in (p := 307) (by norm_num) (by decide) (by decide)
  | 25, _, _ => exact pos_of_prime_in (p := 331) (by norm_num) (by decide) (by decide)
  | 26, _, _ => exact pos_of_prime_in (p := 353) (by norm_num) (by decide) (by decide)
  | 27, _, _ => exact pos_of_prime_in (p := 379) (by norm_num) (by decide) (by decide)
  | 28, _, _ => exact pos_of_prime_in (p := 409) (by norm_num) (by decide) (by decide)
  | 29, _, _ => exact pos_of_prime_in (p := 439) (by norm_num) (by decide) (by decide)
  | 30, _, _ => exact pos_of_prime_in (p := 467) (by norm_num) (by decide) (by decide)
  | 31, _, _ => exact pos_of_prime_in (p := 499) (by norm_num) (by decide) (by decide)
  | 32, _, _ => exact pos_of_prime_in (p := 541) (by norm_num) (by decide) (by decide)
  | 33, _, _ => exact pos_of_prime_in (p := 563) (by norm_num) (by decide) (by decide)
  | 34, _, _ => exact pos_of_prime_in (p := 599) (by norm_num) (by decide) (by decide)
  | 35, _, _ => exact pos_of_prime_in (p := 631) (by norm_num) (by decide) (by decide)
  | 36, _, _ => exact pos_of_prime_in (p := 673) (by norm_num) (by decide) (by decide)
  | 37, _, _ => exact pos_of_prime_in (p := 709) (by norm_num) (by decide) (by decide)
  | 38, _, _ => exact pos_of_prime_in (p := 743) (by norm_num) (by decide) (by decide)
  | 39, _, _ => exact pos_of_prime_in (p := 787) (by norm_num) (by decide) (by decide)
  | 40, _, _ => exact pos_of_prime_in (p := 821) (by norm_num) (by decide) (by decide)
  | _ + 41, h, _ => omega
