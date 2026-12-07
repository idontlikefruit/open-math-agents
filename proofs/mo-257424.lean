import OMAStatements.S_mo_257424
import Mathlib

open Module

private lemma length_fin (R : Type*) [Ring R] (n : ℕ) :
    Module.length R (Fin n → R) = n * Module.length R R := by
  induction n with
  | zero =>
    have h0 : Module.length R (Fin 0 → R) = 0 := Module.length_eq_zero_iff.mpr inferInstance
    simp [h0]
  | succ n ih =>
    let e : (Fin (n + 1) → R) ≃ₗ[R] R × (Fin n → R) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          ext i
          exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl (funext fun _ => rfl)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : Module.length R (Fin (n + 1) → R) = Module.length R (R × (Fin n → R)) :=
      e.length_eq
    have hex : Module.length R (R × (Fin n → R)) =
        Module.length R R + Module.length R (Fin n → R) :=
      Module.length_eq_add_of_exact (LinearMap.inl R R (Fin n → R)) (LinearMap.snd R R (Fin n → R))
        LinearMap.inl_injective LinearMap.snd_surjective
        (fun ⟨x, y⟩ => by
          constructor
          · intro hy
            change y = 0 at hy
            subst hy
            exact ⟨x, rfl⟩
          · rintro ⟨a, ha⟩
            have h := congrArg Prod.snd ha
            simpa using h.symm)
    rw [he, hex, ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hex
  have hnoeth : IsNoetherianRing R := inferInstance
  have hfinR : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hposR : 0 < Module.length R R := Module.length_pos
  have hadd : Module.length R (Fin b → R) =
      Module.length R (LinearMap.ker g) + Module.length R (LinearMap.range g) :=
    Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
      (Submodule.subtype_injective _) g.surjective_rangeRestrict
      (fun x => by
        constructor
        · intro hx
          have hxg : g x = 0 := congrArg Subtype.val hx
          exact ⟨⟨x, hxg⟩, rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩
          exact Subtype.ext hy)
  have hker : Module.length R (LinearMap.ker g) = Module.length R (LinearMap.range f) :=
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hex)).length_eq
  have hrf : Module.length R (LinearMap.range f) ≤ Module.length R (Fin a → R) :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hrg : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hle : Module.length R (Fin b → R) ≤
      Module.length R (Fin a → R) + Module.length R (Fin c → R) := by
    rw [hadd, hker]
    exact add_le_add hrf hrg
  rw [length_fin, length_fin, length_fin, ← add_mul] at hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfinR
  rw [← hk] at hle hposR
  have hkpos : 0 < k := by
    exact_mod_cast hposR
  have hnat : b * k ≤ (a + c) * k := by
    exact_mod_cast hle
  exact Nat.le_of_mul_le_mul_right hnat hkpos
