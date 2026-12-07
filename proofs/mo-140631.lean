import OMAStatements.S_mo_140631
import Mathlib

namespace OMA.H140631
open OMA.S_mo_140631

lemma inj_of_units (L : Type) [CommRing L] [Nontrivial L] (hL : ∀ x : L, x ≠ 0 → IsUnit x)
    (M : Type) [AddCommGroup M] [Module L M] : Module.Injective L M := by
  have : IsSimpleModule L L := isSimpleModule_self_iff_isUnit.2 ⟨inferInstance, hL⟩
  have : IsSemisimpleRing L := (inferInstance : IsSemisimpleModule L L)
  exact Module.injective_of_isSemisimpleRing L M

lemma loc_vnr (R : Type) [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [p.IsPrime] (x : Localization.AtPrime p) :
    ∃ y : Localization.AtPrime p, x * x * y = x := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨b, hb⟩ := hR a
  refine ⟨algebraMap R _ b * algebraMap R _ (s : R), ?_⟩
  have hs := IsLocalization.mk'_spec (Localization.AtPrime p) a s
  simp only at hs ⊢
  calc IsLocalization.mk' (Localization.AtPrime p) a s * IsLocalization.mk' (Localization.AtPrime p) a s
        * (algebraMap R _ b * algebraMap R _ (s : R))
      = (IsLocalization.mk' (Localization.AtPrime p) a s * algebraMap R _ (s : R))
        * (algebraMap R _ b * IsLocalization.mk' (Localization.AtPrime p) a s) := by ring
    _ = algebraMap R _ (a * b) * IsLocalization.mk' (Localization.AtPrime p) a s := by
        rw [hs, map_mul]; ring
    _ = IsLocalization.mk' (Localization.AtPrime p) (a * b * a) s :=
        IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _
    _ = IsLocalization.mk' (Localization.AtPrime p) a s := by
        rw [show a * b * a = a * a * b by ring, hb]

lemma loc_units (R : Type) [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [p.IsPrime] (x : Localization.AtPrime p) (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := loc_vnr R hR p x
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x * y) with h | h
  · exact isUnit_of_mul_isUnit_left h
  · exfalso
    apply hx
    have e : x * (1 - x * y) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hy, sub_self]
    exact (h.mul_left_eq_zero).1 e

lemma all_inj (R : Type) [CommRing R] (hR : ∀ a : R, ∃ b : R, a * a * b = a)
    (p : Ideal R) [p.IsPrime] (M : Type) [AddCommGroup M] [Module R M] :
    Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
  inj_of_units _ (loc_units R hR p) _

def finSupp (K : Type) [Field K] : Submodule (ℕ → K) (ℕ → K) where
  carrier := {f | ∃ N : ℕ, ∀ n, N ≤ n → f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]
  smul_mem' := by
    rintro c f ⟨N, hN⟩
    exact ⟨N, fun n hn => by simp [hN n hn]⟩

lemma not_inj (K : Type) [Field K] : ¬ Module.Injective (ℕ → K) (finSupp K) := by
  intro hinj
  obtain ⟨h, hh⟩ := hinj.out (finSupp K).subtype Subtype.coe_injective LinearMap.id
  obtain ⟨N, hN⟩ := (h 1).2
  have hx : (Pi.single N (1 : K) : ℕ → K) ∈ finSupp K :=
    ⟨N + 1, fun n hn => Pi.single_eq_of_ne (by omega) _⟩
  have e1 := hh ⟨_, hx⟩
  simp only [Submodule.subtype_apply, LinearMap.id_apply] at e1
  have e2 : h (Pi.single N (1 : K)) = (Pi.single N (1 : K) : ℕ → K) • h 1 := by
    rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
  rw [e1] at e2
  have e3 := congrArg (fun z : finSupp K => (z : ℕ → K) N) e2
  simp only [Submodule.coe_smul, smul_eq_mul, Pi.mul_apply, Pi.single_eq_same, one_mul] at e3
  rw [hN N le_rfl] at e3
  exact one_ne_zero e3

end OMA.H140631

open OMA.H140631 OMA.S_mo_140631 in
theorem OMA.solution : type_of% @OMA.S_mo_140631.main := by
  refine ⟨fun R _ hR M _ _ _ p _ => all_inj R hR p M, fun K _ h => not_inj K ?_⟩
  refine h (finSupp K) (fun p _ => all_inj (ℕ → K) ?_ p _)
  intro a
  refine ⟨fun n => (a n)⁻¹, ?_⟩
  funext n
  simp only [Pi.mul_apply]
  rcases eq_or_ne (a n) 0 with h0 | h0
  · simp [h0]
  · field_simp
