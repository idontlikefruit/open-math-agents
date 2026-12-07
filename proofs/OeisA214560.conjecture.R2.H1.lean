import OMAReductions.R_OeisA214560_conjecture_R2
import Mathlib

namespace A214560Proof
open QuadraticAlgebra
open scoped QuadraticAlgebra

private abbrev Q := QuadraticAlgebra ℤ (-2) 1
private abbrev Qm := QuadraticAlgebra (ZMod 841) (-2) 1
private def w : Q := ⟨0, 1⟩
private def wm : Qm := ⟨0, 1⟩
private def d : Q := ⟨9, 12⟩
private def red : Q →+* Qm where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private theorem norm_formula (z : Q) : 4 * z.norm = (2*z.re+z.im)^2 + 7*z.im^2 := by
  rw [norm_def]
  ring

private theorem factor (m : ℕ) (z : Q) (hn : z.norm = 2^m) (ho : (z.re+z.im) % 2 = 1) :
    z = w^m ∨ z = -(w^m) := by
  induction m generalizing z with
  | zero =>
    have hb := norm_formula z
    rw [hn, pow_zero] at hb
    have hb0 : z.im = 0 := by
      by_contra h
      have hs : 1 ≤ z.im^2 := by
        rcases lt_or_gt_of_ne h with h | h <;> nlinarith [sq_nonneg (z.im - 1), sq_nonneg (z.im + 1)]
      nlinarith [sq_nonneg (2*z.re+z.im)]
    rw [norm_def, hb0] at hn
    have ha : z.re = 1 ∨ z.re = -1 := by
      have h : (z.re-1)*(z.re+1)=0 := by push_cast at hn; nlinarith
      rcases mul_eq_zero.mp h with h | h <;> omega
    rcases ha with h | h
    · left; rw [pow_zero]; exact QuadraticAlgebra.ext h hb0
    · right; rw [pow_zero]; exact QuadraticAlgebra.ext h hb0
  | succ m ih =>
    have hmod : z.re % 2 = 0 := by
      by_contra h
      have ha : z.re % 2 = 1 := by omega
      have hb : z.im % 2 = 0 := by omega
      have hc : z.norm % 2 = 1 := by
        rw [norm_def]
        simp [Int.add_emod, Int.sub_emod, Int.mul_emod, ha, hb]
      rw [hn, pow_succ] at hc
      simp [Int.mul_emod] at hc
    let v : Q := ⟨z.im + z.re/2, -(z.re/2)⟩
    have hz : z = w * v := by
      ext <;> simp [w,v] <;> omega
    have hw : w.norm = 2 := by decide +kernel
    have hv : v.norm = 2^m := by
      rw [hz, map_mul, hw, pow_succ] at hn
      omega
    have hvo : (v.re+v.im) % 2 = 1 := by
      change (z.im + z.re/2 + -(z.re/2)) % 2 = 1
      omega
    rw [hz, pow_succ']
    rcases ih v hv hvo with h | h <;> simp [h]

private theorem first_order {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    ∃ b : R, (1+a)^n = 1+(n:R)*a+a^2*b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨(n:R)+(1+a)*b, ?_⟩
    rw [pow_succ, hb, Nat.cast_succ]
    ring

private theorem power_lift (s : ℕ) : ∃ v : Q,
    w^(812*29^s) = 1 + 29^(s+2)*(d + 29*v) := by
  induction s with
  | zero =>
    refine ⟨⟨-4499438022704159570037010440680533313165098695137555735975778563983651341011956238154932040148117768481805718451591104, 4879998997037821047772041193084490879342943300785115007261444602307648915223251128094130709915993073093339646148399309⟩, ?_⟩
    decide +kernel
  | succ s ih =>
    obtain ⟨v,hv⟩ := ih
    let a : Q := d + 29*v
    obtain ⟨b,hb⟩ := first_order (29^(s+2)*a) 29
    rw [pow_succ (29:ℕ), ← Nat.mul_assoc, pow_mul, hv]
    refine ⟨v+29^s*a^2*b, ?_⟩
    change (1+29^(s+2)*a)^29 = _
    rw [hb]
    push_cast
    rw [show s.succ+2 = (s+2)+1 by omega, pow_succ (29:Q) (s+2), pow_add (29:Q) s 2]
    dsimp [a]
    ring

private def scan (i : ℕ) : ℕ → Qm → Bool
  | 0, _ => true
  | n+1, z => (decide (z.im = 1 ∨ z.im = -1) == decide (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 13)) &&
      scan (i+1) n (z*wm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem scan_complete : scan 0 812 1 = true := by decide +kernel

private theorem scan_sound (n i j : ℕ) (hj : j < n) (h : scan i n (wm^i) = true)
    (hz : (wm^(i+j)).im = 1 ∨ (wm^(i+j)).im = -1) :
    i+j = 1 ∨ i+j = 2 ∨ i+j = 3 ∨ i+j = 5 ∨ i+j = 13 := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    by_cases hjz : j = 0
    · subst j
      simp only [Nat.add_zero] at hz ⊢
      have hz' := h.1
      rw [show decide ((wm^i).im = 1 ∨ (wm^i).im = -1) = true by simp [hz]] at hz'
      simpa using hz'
    · have hq : j-1 < n := by omega
      rw [← pow_succ] at h
      have hei : i+1+(j-1)=i+j := by omega
      simpa only [hei] using ih (i+1) (j-1) hq h.2 (by simpa only [hei] using hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem reducer (n : ℕ) : (red (w^n)).im = (wm^(n%812)).im := by
  have hw : red w = wm := by decide +kernel
  have hp : wm^812 = 1 := by decide +kernel
  have hdiv : wm^n = wm^(n%812)*(wm^812)^(n/812) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [map_pow, hw, hdiv, hp, one_pow, mul_one]

private theorem compare (r : ℕ)
    (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 13) :
    ((w^r).im = 1 ∨ (w^r).im = -1) ∧ ¬ (29 : ℤ) ∣ (w^r*d).im := by
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem im_cast_mul (c : ℤ) (z : Q) : ((c:Q)*z).im = c*z.im := by simp
private theorem im_nat_mul (c : ℕ) (z : Q) : ((c:Q)*z).im = c*z.im := by simp
private theorem im_29_mul (z : Q) : (29*z).im = 29*z.im := im_nat_mul 29 z

private theorem unique (r : ℕ) (hr : ¬ (29 : ℤ) ∣ (w^r*d).im) (q : ℕ) : ∀ s : ℕ,
    (w^(r+(812*29^s)*q)).im = (w^r).im → q = 0 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro s he
    by_contra hq
    obtain ⟨v,hv⟩ := power_lift s
    let a : Q := d + 29*v
    let c : ℤ := 29^(s+2)
    have hc : c = 29*29^(s+1) := by rw [show s+2 = (s+1)+1 by omega] at *; exact pow_succ' _ _
    have hc0 : c ≠ 0 := by simp [c]
    have hcast : 29^(s+2) = (c:Q) := by simp [c]
    obtain ⟨b,hb⟩ := first_order ((c:Q)*a) q
    have heq : w^(r+(812*29^s)*q) = w^r + (c:Q) *
        ((q:Q)*(w^r*d) + 29*((q:Q)*(w^r*v) + ((29^(s+1):ℤ):Q)*(w^r*a^2*b))) := by
      rw [pow_add, pow_mul, hv, hcast]
      change w^r * (1+(c:Q)*a)^q = _
      rw [hb]
      have hh : (c:Q) = 29*((29^(s+1):ℤ):Q) := by exact_mod_cast hc
      rw [hh]
      dsimp [a]
      ring
    have hproj := he
    rw [heq] at hproj
    simp only [im_add, im_cast_mul, im_nat_mul, im_29_mul] at hproj
    have hh : c*((q:ℤ)*(w^r*d).im + 29*((q:ℤ)*(w^r*v).im + (29^(s+1):ℤ)*(w^r*a^2*b).im)) = 0 := by
      omega
    have hb' : (q:ℤ)*(w^r*d).im + 29*((q:ℤ)*(w^r*v).im + (29^(s+1):ℤ)*(w^r*a^2*b).im) = 0 :=
      (mul_eq_zero.mp hh).resolve_left hc0
    have hdiv : (29 : ℤ) ∣ (q:ℤ)*(w^r*d).im := ⟨-((q:ℤ)*(w^r*v).im + (29^(s+1):ℤ)*(w^r*a^2*b).im), by omega⟩
    have hp : Prime (29 : ℤ) := by norm_num
    have hqdiv : (29:ℤ) ∣ (q:ℤ) := (hp.dvd_mul.mp hdiv).resolve_right hr
    have hqd : 29 ∣ q := by exact_mod_cast hqdiv
    obtain ⟨u,hu⟩ := hqd
    have hlu : u < q := by omega
    have hx : r+(812*29^s)*q = r+(812*29^(s+1))*u := by rw [hu, pow_succ]; ring
    have he' : (w^(r+(812*29^(s+1))*u)).im = (w^r).im := hx ▸ he
    have hzero := ih u hlu (s+1) he'
    omega

private theorem bounded (n : ℕ) (hn : (w^n).im = 1 ∨ (w^n).im = -1) : n ≤ 13 := by
  let r := n%812
  have hr0 : r < 812 := Nat.mod_lt _ (by decide)
  have he := reducer n
  have hz : (wm^r).im = 1 ∨ (wm^r).im = -1 := by
    rw [← he]
    rcases hn with h | h <;> simp [red,h]
  have hr := scan_sound 812 0 r hr0 (by simpa using scan_complete) (by simpa using hz)
  simp only [Nat.zero_add] at hr
  obtain ⟨hrim,hprime⟩ := compare r hr
  have he' : (w^n).im = (w^r).im := by
    have hw : red w = wm := by decide +kernel
    have hm : (red (w^r)).im = (wm^r).im := by rw [map_pow, hw]
    rw [← hm] at he
    change ((w^n).im : ZMod 841) = ((w^r).im : ZMod 841) at he
    have hne : (1:ZMod 841) ≠ -1 := by decide +kernel
    rcases hn with h | h <;> rcases hrim with g | g <;> rw [h,g] at he ⊢ <;>
      first | rfl | exact False.elim (hne he) | exact False.elim (hne he.symm)
  have hx : n = r+(812*29^0)*(n/812) := by simpa [r] using (Nat.mod_add_div n 812).symm
  have hq := unique r hprime (n/812) 0 (hx ▸ he')
  omega

private theorem solve (t k : ℕ) (h : t^2+7 = 2^(k+3)) : k ≤ 12 := by
  have hpow : 2^(k+3) = 8*2^k := by rw [pow_add]; ring
  have htodd : (t:ℤ) % 2 = 1 := by
    have he : (t:ℤ)^2+7 = 8*(2:ℤ)^k := by exact_mod_cast (h.trans hpow)
    by_contra hn
    have ht0 : (t:ℤ) % 2 = 0 := by omega
    have hh := congrArg (· % (2:ℤ)) he
    simp [Int.add_emod, Int.mul_emod, pow_two, ht0] at hh
  let x : ℤ := (t-1:ℤ)/2
  have ht : 2*x+1=(t:ℤ) := by omega
  have hT : (t:ℤ)^2+7 = 4*2^(k+1) := by
    have he : (t:ℤ)^2+7 = 8*(2:ℤ)^k := by exact_mod_cast (h.trans hpow)
    rw [he, pow_succ]
    ring
  let z : Q := if x % 2 = 0 then ⟨x,1⟩ else ⟨x+1,-1⟩
  have hn : z.norm = 2^(k+1) := by
    have ht' : (2*x+1)^2+7 = 4*2^(k+1) := by rw [ht]; exact hT
    dsimp [z]
    split <;> rw [norm_def] <;> dsimp <;> nlinarith
  have hz : (z.re+z.im) % 2 = 1 := by
    dsimp [z]
    split <;> dsimp <;> omega
  have hb : z.im = 1 ∨ z.im = -1 := by
    dsimp [z]
    split <;> simp
  have hf := factor (k+1) z hn hz
  have hw : (w^(k+1)).im = 1 ∨ (w^(k+1)).im = -1 := by
    rcases hf with he | he <;> rw [he] at hb
    · exact hb
    · simp only [im_neg] at hb
      rcases hb with hh | hh
      · right; omega
      · left; omega
  have := bounded (k+1) hw
  omega

end A214560Proof

open A214560Proof in
theorem OMA.solution : OMA.R_OeisA214560_conjecture_R2.H1 := by
  exact solve
