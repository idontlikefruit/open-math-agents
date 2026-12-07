import OMAStatements.S_mo_223525
import Mathlib

namespace OMA.Mo223525

open OMA.S_mo_223525

private def v₀ : Formula → Prop
  | .box p => Derivable false p
  | _ => True

private lemma soundness_v₀ {p : Formula} (h : Derivable false p) :
    propositionalValue v₀ p := by
  induction h with
  | tautology p hp => exact hp v₀
  | distribution p q =>
    intro hpq hp
    exact Derivable.modusPonens hpq hp
  | loeb p =>
    intro h
    exact Derivable.modusPonens h (Derivable.modusPonens (Derivable.loeb p) (Derivable.necessitation h))
  | modusPonens _ _ ihpq ihp => exact ihpq ihp
  | @necessitation p hp _ => exact hp
  | coNecessitation hfalse => cases hfalse

private lemma derivable_false_of_true {p : Formula} (h : Derivable true p) :
    Derivable false p := by
  induction h with
  | tautology p hp => exact Derivable.tautology p hp
  | distribution p q => exact Derivable.distribution p q
  | loeb p => exact Derivable.loeb p
  | modusPonens _ _ ihpq ihp => exact Derivable.modusPonens ihpq ihp
  | necessitation _ ih => exact Derivable.necessitation ih
  | coNecessitation _ _ ih => exact soundness_v₀ ih

private lemma derivable_conj_left {b : Bool} {p q : Formula} (h : Derivable b (.conj p q)) :
    Derivable b p :=
  Derivable.modusPonens (Derivable.tautology (.imp (.conj p q) p) (fun _ hpq => hpq.1)) h

private lemma derivable_conj_right {b : Bool} {p q : Formula} (h : Derivable b (.conj p q)) :
    Derivable b q :=
  Derivable.modusPonens (Derivable.tautology (.imp (.conj p q) q) (fun _ hpq => hpq.2)) h

end OMA.Mo223525

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ hΓ
  have h1 : OMA.S_mo_223525.Derivable false (.imp Γ Γ.box.neg) :=
    OMA.Mo223525.derivable_conj_left hΓ
  have h2 : OMA.S_mo_223525.Derivable false (.imp Γ.box.neg Γ) :=
    OMA.Mo223525.derivable_conj_right hΓ
  constructor
  · intro hΓ_true
    have hΓ_false := OMA.Mo223525.derivable_false_of_true hΓ_true
    have h_box := OMA.S_mo_223525.Derivable.necessitation hΓ_false
    have h_negbox := OMA.S_mo_223525.Derivable.modusPonens h1 hΓ_false
    have h_bot := OMA.S_mo_223525.Derivable.modusPonens h_negbox h_box
    exact OMA.Mo223525.soundness_v₀ h_bot
  · intro hΓneg_true
    have hΓneg_false := OMA.Mo223525.derivable_false_of_true hΓneg_true
    have htaut : OMA.S_mo_223525.Derivable false
        (.imp (.imp Γ.box.neg Γ) (.imp Γ.neg Γ.box)) := by
      apply OMA.S_mo_223525.Derivable.tautology
      intro v hPQ hQF
      by_contra hP
      exact hQF (hPQ hP)
    have h_box : OMA.S_mo_223525.Derivable false Γ.box :=
      OMA.S_mo_223525.Derivable.modusPonens
        (OMA.S_mo_223525.Derivable.modusPonens htaut h2) hΓneg_false
    have hΓ_false : OMA.S_mo_223525.Derivable false Γ :=
      OMA.Mo223525.soundness_v₀ h_box
    have h_bot := OMA.S_mo_223525.Derivable.modusPonens hΓneg_false hΓ_false
    exact OMA.Mo223525.soundness_v₀ h_bot
