import OMAStatements.S_mo_293034
import Mathlib

namespace OMA.Aux293034
open Polynomial

lemma final (d e a : ℂ) (n : ℕ) (hd : d ≠ 0) :
    (-d) ^ n * ((-e / d) ^ n + a) = e ^ n + (-1) ^ n * a * d ^ n := by
  have h1 : (-d) * (-e / d) = e := by
    field_simp
  rw [mul_add, ← mul_pow, h1, neg_pow d]
  ring

lemma prod_lin (f : ℂ[X]) (hs : f.Splits) (hm : f.Monic) (d e : ℂ) (hd : d ≠ 0) :
    (f.roots.map (fun r => d * r + e)).prod = (-d) ^ f.natDegree * eval (-e / d) f := by
  have h4 : f.roots.map (fun r => d * r + e)
      = f.roots.map (fun r => (-d) * ((-e / d) - r)) := by
    apply Multiset.map_congr rfl
    intro r _
    field_simp
    ring
  rw [h4, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    ← hs.natDegree_eq_card_roots, ← hs.eval_eq_prod_roots_of_monic hm]

lemma key (a b c : ℂ) (n u v : ℕ) (hn : 0 < n) :
    (X ^ n + C a : ℂ[X]).resultant (X ^ (n * u + 1) + C b * X ^ (n * v) + C c) =
      (b * (-a) ^ v + c) ^ n + (-1) ^ n * a * ((-a) ^ u) ^ n := by
  have hsplit : (X ^ n + C a : ℂ[X]).Splits := IsAlgClosed.splits _
  have hmonic : (X ^ n + C a : ℂ[X]).Monic := monic_X_pow_add_C a hn.ne'
  have hdeg : (X ^ n + C a : ℂ[X]).natDegree = n := natDegree_X_pow_add_C
  have h1 := resultant_eq_prod_eval (X ^ n + C a : ℂ[X])
    (X ^ (n * u + 1) + C b * X ^ (n * v) + C c) _ le_rfl hsplit
  rw [hmonic.leadingCoeff, one_pow, one_mul] at h1
  rw [h1]
  have hroot : ∀ r ∈ (X ^ n + C a : ℂ[X]).roots, r ^ n = -a := by
    intro r hr
    have h := (mem_roots hmonic.ne_zero).mp hr
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at h
    linear_combination h
  have h3 : (X ^ n + C a : ℂ[X]).roots.map
        (X ^ (n * u + 1) + C b * X ^ (n * v) + C c : ℂ[X]).eval
      = (X ^ n + C a : ℂ[X]).roots.map (fun r => (-a) ^ u * r + (b * (-a) ^ v + c)) := by
    apply Multiset.map_congr rfl
    intro r hr
    have hr' := hroot r hr
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    rw [pow_succ, pow_mul, pow_mul, hr']
    ring
  rw [h3]
  by_cases hd : (-a) ^ u = 0
  · rw [hd]
    simp only [zero_mul, zero_add, zero_pow hn.ne', mul_zero, add_zero]
    rw [Multiset.map_const', Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots, hdeg]
  · rw [prod_lin _ hsplit hmonic _ _ hd, hdeg]
    simp only [eval_add, eval_pow, eval_X, eval_C]
    exact final _ _ _ _ hd

end OMA.Aux293034

theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn d e
  exact OMA.Aux293034.key a b c n u v hn
