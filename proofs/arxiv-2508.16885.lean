import OMAStatements.S_arxiv_2508_16885
import Mathlib.Tactic

/-!
# Disproof for arXiv:2508.16885 (Table 1, Rule N.3.0.1)

We disprove the conjectured obstruction N.3.0.1 using the smooth genus-3 hyperelliptic curve
`y^2 = x^8 + 1` over `F = F_49` (`p = 7`, `r = 2`, `e = 1`), with `E_2 = F_{49^2}` and
`E_3 = F_{49^3}`.
Over `F`, `E_2`, and `E_3`, the point counts are `92`, `2108`, and `119708`, matching the
Weil roots `w = (-7, -7, -7)` (`normSq (-7) = 49`) and traces `a = (14, 14, 14)`.
Since `7 ∣ 14` and `extremal = 7 * 2 * 1 = 14`, we have `a 1 = extremal ∧ a 2 = extremal`,
contradicting the stated universal obstruction.
-/

namespace Disproof2508

open Polynomial

private instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Computable arithmetic models (`V2`, `V4`, `V6`) and orbit maps -/

structure V2 where
  a0 : ℕ
  a1 : ℕ
  deriving DecidableEq

def mul2 (x y : V2) : V2 :=
  { a0 := (x.a0 * y.a0 + 5 * (x.a1 * y.a1)) % 7
    a1 := (x.a0 * y.a1 + x.a1 * y.a0) % 7 }

def add2 (x y : V2) : V2 :=
  { a0 := (x.a0 + y.a0) % 7
    a1 := (x.a1 + y.a1) % 7 }

def frob2 (x : V2) : V2 :=
  { a0 := x.a0 % 7
    a1 := (6 * x.a1) % 7 }

def norm2 (x : V2) : ℕ :=
  (x.a0 * x.a0 + 2 * (x.a1 * x.a1)) % 7

def pow8_2 (x : V2) : V2 :=
  let x2 := mul2 x x
  let x4 := mul2 x2 x2
  mul2 x4 x4

structure V4 where
  a0 : ℕ
  a1 : ℕ
  b0 : ℕ
  b1 : ℕ
  deriving DecidableEq

def mul4 (x y : V4) : V4 :=
  { a0 := (x.a0 * y.a0 + 5 * (x.a1 * y.a1) +
      (x.b0 * y.b0 + 5 * (x.b1 * y.b1)) + 5 * (x.b0 * y.b1 + x.b1 * y.b0)) % 7
    a1 := (x.a0 * y.a1 + x.a1 * y.a0 +
      (x.b0 * y.b0 + 5 * (x.b1 * y.b1)) + (x.b0 * y.b1 + x.b1 * y.b0)) % 7
    b0 := (x.a0 * y.b0 + 5 * (x.a1 * y.b1) + x.b0 * y.a0 + 5 * (x.b1 * y.a1)) % 7
    b1 := (x.a0 * y.b1 + x.a1 * y.b0 + x.b0 * y.a1 + x.b1 * y.a0) % 7 }

def frob4 (x : V4) : V4 :=
  { a0 := x.a0 % 7
    a1 := (6 * x.a1) % 7
    b0 := (2 * x.b0 + 2 * x.b1) % 7
    b1 := (x.b0 + 5 * x.b1) % 7 }

def norm4 (x : V4) : ℕ :=
  let p := mul4 x (frob4 x)
  let f2 := frob4 (frob4 p)
  (mul4 p f2).a0

def pow8_4 (x : V4) : V4 :=
  let x2 := mul4 x x
  let x4 := mul4 x2 x2
  mul4 x4 x4

structure V6 where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  deriving DecidableEq

def mul6 (x y : V6) : V6 :=
  { a0 := (x.a0 * y.a0 + 5 * (x.a1 * y.a5 + x.a2 * y.a4 + x.a3 * y.a3 + x.a4 * y.a2 + x.a5 * y.a1)) % 7
    a1 := (x.a0 * y.a1 + x.a1 * y.a0 + 5 * (x.a2 * y.a5 + x.a3 * y.a4 + x.a4 * y.a3 + x.a5 * y.a2)) % 7
    a2 := (x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 + 5 * (x.a3 * y.a5 + x.a4 * y.a4 + x.a5 * y.a3)) % 7
    a3 := (x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 + 5 * (x.a4 * y.a5 + x.a5 * y.a4)) % 7
    a4 := (x.a0 * y.a4 + x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1 + x.a4 * y.a0 + 5 * (x.a5 * y.a5)) % 7
    a5 := (x.a0 * y.a5 + x.a1 * y.a4 + x.a2 * y.a3 + x.a3 * y.a2 + x.a4 * y.a1 + x.a5 * y.a0) % 7 }

def frob6 (x : V6) : V6 :=
  { a0 := x.a0 % 7
    a1 := (5 * x.a1) % 7
    a2 := (4 * x.a2) % 7
    a3 := (6 * x.a3) % 7
    a4 := (2 * x.a4) % 7
    a5 := (3 * x.a5) % 7 }

def norm6 (x : V6) : ℕ :=
  let f1 := frob6 x
  let f2 := frob6 f1
  let p2 := mul6 (mul6 x f1) f2
  (p2.a0 * p2.a0 + 5 * (p2.a1 * ((6 * p2.a5) % 7) + p2.a2 * p2.a4 +
    p2.a3 * ((6 * p2.a3) % 7) + p2.a4 * p2.a2 + p2.a5 * ((6 * p2.a1) % 7))) % 7

def pow8_6 (x : V6) : V6 :=
  let x2 := mul6 x x
  let x4 := mul6 x2 x2
  mul6 x4 x4

def sqCount7 (n : ℕ) : ℕ :=
  if n == 0 then 1 else if n == 1 || n == 2 || n == 4 then 2 else 0

def sum7 (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

def cosetContrib4 (z : V4) : ℕ :=
  let w := pow8_4 z
  let step (a : ℕ) : ℕ :=
    sqCount7 (norm4 ⟨(a * w.a0 + 1) % 7, (a * w.a1) % 7, (a * w.b0) % 7, (a * w.b1) % 7⟩)
  8 * (step 1 + step 2 + step 3 + step 4 + step 5 + step 6)

def cosetContrib6 (z : V6) : ℕ :=
  let w := pow8_6 z
  let step (a : ℕ) : ℕ :=
    sqCount7 (norm6 ⟨(a * w.a0 + 1) % 7, (a * w.a1) % 7, (a * w.a2) % 7,
      (a * w.a3) % 7, (a * w.a4) % 7, (a * w.a5) % 7⟩)
  8 * (step 1 + step 2 + step 3 + step 4 + step 5 + step 6)

def e3Slice (b1 : ℕ) : ℕ :=
  sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 1, c0, 0, b1, c1⟩

private lemma f49_point_sum_val :
    (sum7 fun a0 => sum7 fun a1 =>
      let t := add2 (pow8_2 ⟨a0, a1⟩) ⟨1, 0⟩
      sqCount7 (norm2 t)) = 90 := by rfl

private lemma e2_coset_sum_val :
    (sum7 fun b0 => sum7 fun b1 => cosetContrib4 ⟨1, 0, b0, b1⟩) +
      cosetContrib4 ⟨0, 0, 1, 0⟩ = 2104 := by rfl

private lemma e3_s0 : e3Slice 0 = 2384 := by rfl
private lemma e3_s1 : e3Slice 1 = 2176 := by rfl
private lemma e3_s2 : e3Slice 2 = 2096 := by rfl
private lemma e3_s3 : e3Slice 3 = 2544 := by rfl
private lemma e3_s4 : e3Slice 4 = 2288 := by rfl
private lemma e3_s5 : e3Slice 5 = 2272 := by rfl
private lemma e3_s6 : e3Slice 6 = 2352 := by rfl
private lemma e3_hb1 : (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 1, c1⟩) = 2912 := by rfl
private lemma e3_hb3 : (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 3, c1⟩) = 2912 := by rfl
private lemma e3_hbz : (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 0, c1⟩) = 2488 := by rfl
private lemma e3_h01 : (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨0, 1, c0, 0, 0, c1⟩) = 2976 := by rfl
private lemma e3_h001 : cosetContrib6 ⟨0, 0, 1, 0, 0, 0⟩ = 96 := by rfl

private lemma V2_no_sq_eq_one_add_U :
    ∀ a b : Fin 7, mul2 ⟨a.val, b.val⟩ ⟨a.val, b.val⟩ ≠ ⟨1, 1⟩ := by decide

private lemma V2_no_cube_eq_U :
    ∀ a b : Fin 7, mul2 (mul2 ⟨a.val, b.val⟩ ⟨a.val, b.val⟩) ⟨a.val, b.val⟩ ≠ ⟨0, 1⟩ := by decide

private lemma f49_unit_fib_card (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k < 7) :
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
      (p.1.val ≠ 0 ∨ p.2.val ≠ 0) ∧ norm2 ⟨p.1.val, p.2.val⟩ = k)).card = 8 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def mod7Fin (n : ℕ) : Fin 7 :=
  ⟨n % 7, Nat.mod_lt n (by decide : 0 < 7)⟩

private lemma frob6_iter_mod7 (m : ℕ) (x : V6) :
    (frob6^[m] x).a1 % 7 = (5 ^ m * x.a1) % 7 ∧
    (frob6^[m] x).a2 % 7 = (4 ^ m * x.a2) % 7 ∧
    (frob6^[m] x).a4 % 7 = (2 ^ m * x.a4) % 7 ∧
    (frob6^[m] x).a5 % 7 = (3 ^ m * x.a5) % 7 := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rcases ih (frob6 x) with ⟨h1, h2, h4, h5⟩
      rw [Function.iterate_succ_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1]; dsimp only [frob6]
        rw [Nat.mul_mod (5 ^ m), Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]
      · rw [h2]; dsimp only [frob6]
        rw [Nat.mul_mod (4 ^ m), Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]
      · rw [h4]; dsimp only [frob6]
        rw [Nat.mul_mod (2 ^ m), Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]
      · rw [h5]; dsimp only [frob6]
        rw [Nat.mul_mod (3 ^ m), Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, ← pow_succ]

private lemma mod7_mul_cancel_one (a b : ℕ) (x : Fin 7) (h : (a * b) % 7 = 1) :
    (a * ((b * x.val) % 7)) % 7 = x.val := by
  rw [Nat.mul_mod a, Nat.mod_mod, ← Nat.mul_mod, ← mul_assoc, Nat.mul_mod (a * b), h,
    one_mul, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]

private def fin7StepIdx (b0 : ℕ) : Fin 6 :=
  if b0 == 1 then 0
  else if b0 == 5 then 1
  else if b0 == 4 then 2
  else if b0 == 6 then 3
  else if b0 == 2 then 4
  else 5

private lemma frob6_a1_nz : ∀ k : Fin 6, (5 ^ k.val * 1) % 7 ≠ 0 := by decide

private lemma frob_step_idx_cancel : ∀ k : Fin 6, fin7StepIdx ((5 ^ k.val * 1) % 7) = k := by decide

private lemma frob_mod7_inv_b1 : ∀ k : Fin 6,
    (2 ^ ((6 - (fin7StepIdx ((5 ^ k.val * 1) % 7)).val) % 6) * 2 ^ k.val) % 7 = 1 := by decide

private lemma frob_mod7_inv_c0 : ∀ k : Fin 6,
    (4 ^ ((6 - (fin7StepIdx ((5 ^ k.val * 1) % 7)).val) % 6) * 4 ^ k.val) % 7 = 1 := by decide

private lemma frob_mod7_inv_c1 : ∀ k : Fin 6,
    (3 ^ ((6 - (fin7StepIdx ((5 ^ k.val * 1) % 7)).val) % 6) * 3 ^ k.val) % 7 = 1 := by decide

private lemma frob_r_a1 : ∀ b0 : Fin 7, b0 ≠ 0 →
    (5 ^ (fin7StepIdx b0.val).val * 1) % 7 = b0.val := by decide

private lemma frob_r_b1 : ∀ b0 : Fin 7, b0 ≠ 0 →
    (2 ^ (fin7StepIdx b0.val).val * 2 ^ ((6 - (fin7StepIdx b0.val).val) % 6)) % 7 = 1 := by decide

private lemma frob_r_c0 : ∀ b0 : Fin 7, b0 ≠ 0 →
    (4 ^ (fin7StepIdx b0.val).val * 4 ^ ((6 - (fin7StepIdx b0.val).val) % 6)) % 7 = 1 := by decide

private lemma frob_r_c1 : ∀ b0 : Fin 7, b0 ≠ 0 →
    (3 ^ (fin7StepIdx b0.val).val * 3 ^ ((6 - (fin7StepIdx b0.val).val) % 6)) % 7 = 1 := by decide

private lemma frob6_a4_nz : ∀ (k : Fin 3) (flag : Bool),
    (2 ^ (2 * k.val) * if flag then 1 else 3) % 7 ≠ 0 := by decide

private lemma frob2_k_cancel : ∀ (k : Fin 3) (flag : Bool),
    (let b := (2 ^ (2 * k.val) * if flag then 1 else 3) % 7
     if b == 1 || b == 3 then (0 : Fin 3) else if b == 4 || b == 5 then 1 else 2) = k := by decide

private lemma frob2_flag_cancel : ∀ (k : Fin 3) (flag : Bool),
    (let b := (2 ^ (2 * k.val) * if flag then 1 else 3) % 7
     (b == 1 || b == 4 || b == 2)) = flag := by decide

private lemma frob2_c0_cancel : ∀ (k : Fin 3) (flag : Bool),
    (let b := (2 ^ (2 * k.val) * if flag then 1 else 3) % 7
     let k' : Fin 3 := if b == 1 || b == 3 then 0 else if b == 4 || b == 5 then 1 else 2
     4 ^ (2 * ((3 - k'.val) % 3)) * 4 ^ (2 * k.val)) % 7 = 1 := by decide

private lemma frob2_c1_cancel : ∀ (k : Fin 3) (flag : Bool),
    (let b := (2 ^ (2 * k.val) * if flag then 1 else 3) % 7
     let k' : Fin 3 := if b == 1 || b == 3 then 0 else if b == 4 || b == 5 then 1 else 2
     3 ^ (2 * ((3 - k'.val) % 3)) * 3 ^ (2 * k.val)) % 7 = 1 := by decide

private lemma frob2_r_b1 : ∀ b1 : Fin 7, b1 ≠ 0 →
    (let k : Fin 3 := if b1.val == 1 || b1.val == 3 then 0 else if b1.val == 4 || b1.val == 5 then 1 else 2
     2 ^ (2 * k.val) * (if (b1.val == 1 || b1.val == 4 || b1.val == 2) = true then 1 else 3)) % 7 = b1.val := by decide

private lemma frob2_r_c0 : ∀ b1 : Fin 7, b1 ≠ 0 →
    (let k : Fin 3 := if b1.val == 1 || b1.val == 3 then 0 else if b1.val == 4 || b1.val == 5 then 1 else 2
     4 ^ (2 * k.val) * 4 ^ (2 * ((3 - k.val) % 3))) % 7 = 1 := by decide

private lemma frob2_r_c1 : ∀ b1 : Fin 7, b1 ≠ 0 →
    (let k : Fin 3 := if b1.val == 1 || b1.val == 3 then 0 else if b1.val == 4 || b1.val == 5 then 1 else 2
     3 ^ (2 * k.val) * 3 ^ (2 * ((3 - k.val) % 3))) % 7 = 1 := by decide

private lemma frob6_step_a1 (k : Fin 6) (c0 b1 c1 : ℕ) :
    mod7Fin (frob6^[k.val] ⟨1, 1, c0, 0, b1, c1⟩).a1 ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [mod7Fin, Fin.val_zero] at h1
  rw [(frob6_iter_mod7 k.val _).1] at h1
  dsimp only at h1
  exact frob6_a1_nz k h1

private def frobFwd (p : Fin 6 × Fin 7 × Fin 7 × Fin 7) :
    {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7 :=
  let v := frob6^[p.1.val] ⟨1, 1, p.2.2.1.val, 0, p.2.1.val, p.2.2.2.val⟩
  (⟨mod7Fin v.a1, frob6_step_a1 p.1 p.2.2.1.val p.2.1.val p.2.2.2.val⟩,
   mod7Fin v.a4, mod7Fin v.a2, mod7Fin v.a5)

private def frobInv (q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7) :
    Fin 6 × Fin 7 × Fin 7 × Fin 7 :=
  let k := fin7StepIdx q.1.1.val
  let kInv := (6 - k.val) % 6
  let v := frob6^[kInv] ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩
  (k, mod7Fin v.a4, mod7Fin v.a2, mod7Fin v.a5)

private lemma frob_left_inv : ∀ p : Fin 6 × Fin 7 × Fin 7 × Fin 7, frobInv (frobFwd p) = p := by
  rintro ⟨k, b1, c0, c1⟩
  dsimp only [frobInv, frobFwd]
  have ha1 : (frob6^[k.val] ⟨1, 1, c0.val, 0, b1.val, c1.val⟩).a1 % 7 =
      (5 ^ k.val * 1) % 7 := (frob6_iter_mod7 k.val _).1
  have h4 : (frob6^[k.val] ⟨1, 1, c0.val, 0, b1.val, c1.val⟩).a4 % 7 =
      (2 ^ k.val * b1.val) % 7 := (frob6_iter_mod7 k.val _).2.2.1
  have h2 : (frob6^[k.val] ⟨1, 1, c0.val, 0, b1.val, c1.val⟩).a2 % 7 =
      (4 ^ k.val * c0.val) % 7 := (frob6_iter_mod7 k.val _).2.1
  have h5 : (frob6^[k.val] ⟨1, 1, c0.val, 0, b1.val, c1.val⟩).a5 % 7 =
      (3 ^ k.val * c1.val) % 7 := (frob6_iter_mod7 k.val _).2.2.2
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · dsimp only [mod7Fin]
    rw [ha1]
    exact congrArg Fin.val (frob_step_idx_cancel k)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.1]; dsimp only
    rw [ha1, h4]
    exact mod7_mul_cancel_one _ _ b1 (frob_mod7_inv_b1 k)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    rw [ha1, h2]
    exact mod7_mul_cancel_one _ _ c0 (frob_mod7_inv_c0 k)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    rw [ha1, h5]
    exact mod7_mul_cancel_one _ _ c1 (frob_mod7_inv_c1 k)

private lemma frob_right_inv :
    ∀ q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7, frobFwd (frobInv q) = q := by
  rintro ⟨⟨b0, hb0⟩, b1, c0, c1⟩
  dsimp only [frobFwd, frobInv]
  refine Prod.ext (Subtype.ext (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).1]; dsimp only
    exact frob_r_a1 b0 hb0
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.1]; dsimp only
    rw [(frob6_iter_mod7 _ _).2.2.1]; dsimp only
    exact mod7_mul_cancel_one _ _ b1 (frob_r_b1 b0 hb0)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    exact mod7_mul_cancel_one _ _ c0 (frob_r_c0 b0 hb0)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    exact mod7_mul_cancel_one _ _ c1 (frob_r_c1 b0 hb0)

private lemma frob6_step_a4 (k : Fin 3) (flag : Bool) (c0 c1 : ℕ) :
    mod7Fin (frob6^[2 * k.val] ⟨1, 0, c0, 0, if flag then 1 else 3, c1⟩).a4 ≠ 0 := by
  intro h
  have h4 := congrArg Fin.val h
  simp only [mod7Fin, Fin.val_zero] at h4
  rw [(frob6_iter_mod7 (2 * k.val) _).2.2.1] at h4
  dsimp only at h4
  exact frob6_a4_nz k flag h4

private def frob2Fwd (p : Fin 3 × Bool × Fin 7 × Fin 7) :
    {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7 :=
  let b1Init : ℕ := if p.2.1 then 1 else 3
  let v := frob6^[2 * p.1.val] ⟨1, 0, p.2.2.1.val, 0, b1Init, p.2.2.2.val⟩
  (⟨mod7Fin v.a4, frob6_step_a4 p.1 p.2.1 p.2.2.1.val p.2.2.2.val⟩,
   mod7Fin v.a2, mod7Fin v.a5)

private def frob2Inv (q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7) :
    Fin 3 × Bool × Fin 7 × Fin 7 :=
  let b := q.1.1.val
  let k : Fin 3 := if b == 1 || b == 3 then 0 else if b == 4 || b == 5 then 1 else 2
  let flag : Bool := (b == 1 || b == 4 || b == 2)
  let kInv := (3 - k.val) % 3
  let v := frob6^[2 * kInv] ⟨1, 0, q.2.1.val, 0, b, q.2.2.val⟩
  (k, flag, mod7Fin v.a2, mod7Fin v.a5)

private lemma frob2_left_inv : ∀ p : Fin 3 × Bool × Fin 7 × Fin 7, frob2Inv (frob2Fwd p) = p := by
  rintro ⟨k, flag, c0, c1⟩
  dsimp only [frob2Inv, frob2Fwd]
  have ha4 : (frob6^[2 * k.val] ⟨1, 0, c0.val, 0, if flag then 1 else 3, c1.val⟩).a4 % 7 =
      (2 ^ (2 * k.val) * (if flag then 1 else 3)) % 7 := (frob6_iter_mod7 _ _).2.2.1
  have h2 : (frob6^[2 * k.val] ⟨1, 0, c0.val, 0, if flag then 1 else 3, c1.val⟩).a2 % 7 =
      (4 ^ (2 * k.val) * c0.val) % 7 := (frob6_iter_mod7 _ _).2.1
  have h5 : (frob6^[2 * k.val] ⟨1, 0, c0.val, 0, if flag then 1 else 3, c1.val⟩).a5 % 7 =
      (3 ^ (2 * k.val) * c1.val) % 7 := (frob6_iter_mod7 _ _).2.2.2
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · dsimp only [mod7Fin]
    simp only [ha4]
    exact congrArg Fin.val (frob2_k_cancel k flag)
  · dsimp only [mod7Fin]
    simp only [ha4]
    exact frob2_flag_cancel k flag
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    rw [h2]
    simp only [ha4]
    exact mod7_mul_cancel_one _ _ c0 (frob2_c0_cancel k flag)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    rw [h5]
    simp only [ha4]
    exact mod7_mul_cancel_one _ _ c1 (frob2_c1_cancel k flag)

private lemma frob2_right_inv : ∀ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7, frob2Fwd (frob2Inv q) = q := by
  rintro ⟨⟨b1, hb1⟩, c0, c1⟩
  dsimp only [frob2Fwd, frob2Inv]
  refine Prod.ext (Subtype.ext (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.1]; dsimp only
    exact frob2_r_b1 b1 hb1
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    rw [(frob6_iter_mod7 _ _).2.1]; dsimp only
    exact mod7_mul_cancel_one _ _ c0 (frob2_r_c0 b1 hb1)
  · dsimp only [mod7Fin]
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    rw [(frob6_iter_mod7 _ _).2.2.2]; dsimp only
    exact mod7_mul_cancel_one _ _ c1 (frob2_r_c1 b1 hb1)

/-! ### Shared Finite-Field, Irreducibility, and Square-Counting Helpers -/

noncomputable section

/-- A polynomial of degree 2 or 3 over a field with no roots in that field is irreducible. -/
private lemma irreducible_of_deg_two_or_three_no_root {K : Type*} [CommRing K] [IsDomain K]
    (hfield : IsField K) {P : K[X]}
    (hdeg : P.natDegree = 2 ∨ P.natDegree = 3) (hno : ∀ x : K, P.eval x ≠ 0) :
    Irreducible P := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hnotUnit : ¬ IsUnit P := by
    intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotUnit, fun {A B} hAB => ?_⟩
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hP0)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hP0)
  have hsum : A.natDegree + B.natDegree = P.natDegree := by
    rw [hAB, Polynomial.natDegree_mul hA0 hB0]
  have has_root_of_deg_one : ∀ Q : K[X], Q.natDegree = 1 → ∃ x : K, Q.eval x = 0 := by
    intro Q hQ1
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, natDegree_zero] at hQ1; omega)
    have hc1 : Q.coeff 1 ≠ 0 := by
      rwa [Polynomial.leadingCoeff, hQ1] at hlc
    let a := Q.coeff 1
    let b := Q.coeff 0
    obtain ⟨d, hd⟩ := hfield.mul_inv_cancel hc1
    refine ⟨-(b * d), ?_⟩
    have hQeq : Q = C a * X + C b := by
      ext n
      rcases n with _ | _ | n
      · simp [b]
      · simp [a]
      · simp only [coeff_add, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero, coeff_C]
        have hlt : Q.natDegree < n + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    rw [hQeq]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    change a * -(b * d) + b = 0
    linear_combination -b * hd
  by_contra hboth
  push Not at hboth
  have deg_pos : ∀ Q : K[X], Q ≠ 0 → ¬ IsUnit Q → 1 ≤ Q.natDegree := by
    intro Q hQ0 hQu
    by_contra h0
    have hQd : Q.natDegree = 0 := by omega
    apply hQu
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQd]
    have hc0 : Q.coeff 0 ≠ 0 := fun hc => hQ0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQd, hc, map_zero])
    obtain ⟨d, hd⟩ := hfield.mul_inv_cancel hc0
    exact isUnit_C.mpr ⟨⟨Q.coeff 0, d, hd, by rw [mul_comm, hd]⟩, rfl⟩
  have hA_pos := deg_pos A hA0 hboth.1
  have hB_pos := deg_pos B hB0 hboth.2
  have hdeg1 : A.natDegree = 1 ∨ B.natDegree = 1 := by omega
  rcases hdeg1 with h1 | h1
  · obtain ⟨x, hx⟩ := has_root_of_deg_one A h1
    exact hno x (by rw [hAB, eval_mul, hx, zero_mul])
  · obtain ⟨x, hx⟩ := has_root_of_deg_one B h1
    exact hno x (by rw [hAB, eval_mul, hx, mul_zero])

private lemma cast_mod_seven {K : Type*} [Ring K] [CharP K 7] (n : ℕ) :
    ((n % 7 : ℕ) : K) = (n : K) := by
  have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
  have hd : 7 * (n / 7) + n % 7 = n := Nat.div_add_mod n 7
  calc
    ((n % 7 : ℕ) : K) = ((7 * (n / 7) + n % 7 : ℕ) : K) := by
      push_cast; simp [h7]
    _ = (n : K) := by rw [hd]

private lemma natCast_pow_seven {K : Type*} [CommRing K] [CharP K 7] (n : ℕ) :
    (n : K) ^ 7 = (n : K) := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_pow_char (k : K) 1, one_pow, ih]

private lemma two_ne_zero_char7 {K : Type*} [Ring K] [CharP K 7] [Nontrivial K] :
    (2 : K) ≠ 0 := by
  intro h2
  have h1 : ((2 : ℕ) : K) = 0 := by exact_mod_cast h2
  rw [CharP.cast_eq_zero_iff K 7] at h1
  omega

private def fibCount {K : Type*} [Field K] (t : K) : ℕ := by
  classical exact if t = 0 then 1 else if IsSquare t then 2 else 0

private lemma fibCount_one {K : Type*} [Field K] : fibCount (1 : K) = 2 := by
  classical
  unfold fibCount
  simp [one_ne_zero, IsSquare.one]

private lemma fibCount_pow_seven {K : Type*} [Field K] [CharP K 7] (t : K) :
    fibCount (t ^ 7) = fibCount t := by
  classical
  unfold fibCount
  have hsq : IsSquare (t ^ 7) ↔ IsSquare t := by
    constructor
    · rintro ⟨r, hr⟩
      by_cases ht : t = 0
      · subst ht; exact ⟨0, by ring⟩
      · refine ⟨r / t ^ 3, ?_⟩
        symm
        calc
          r / t ^ 3 * (r / t ^ 3) = r * r / t ^ 6 := by ring
          _ = t ^ 7 / t ^ 6 := by rw [← hr]
          _ = t := by field_simp [ht]
    · rintro ⟨r, hr⟩
      refine ⟨r ^ 7, ?_⟩
      rw [hr, mul_pow]
  simp only [pow_eq_zero_iff (by decide : 7 ≠ 0), hsq]

private lemma card_sq_eq {K : Type*} [Field K] [CharP K 7] [Fintype K] (t : K) :
    Nat.card {y : K // y ^ 2 = t} = fibCount t := by
  classical
  unfold fibCount
  split_ifs with ht0 hsq
  · subst ht0
    have hsub : Subsingleton {y : K // y ^ 2 = 0} := ⟨fun a b => by
      ext
      have ha : a.1 = 0 := sq_eq_zero_iff.mp a.2
      have hb : b.1 = 0 := sq_eq_zero_iff.mp b.2
      rw [ha, hb]⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨⟨0, by ring⟩⟩⟩
  · obtain ⟨r, hr⟩ := hsq
    have hr0 : r ≠ 0 := by
      intro h0
      apply ht0
      rw [hr, h0, mul_zero]
    have hne : r ≠ -r := by
      intro heq
      have h2r : (2 : K) * r = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h2r with h2 | hr'
      · exact two_ne_zero_char7 h2
      · exact hr0 hr'
    have heqv : {y : K // y ^ 2 = t} ≃ Bool :=
      { toFun := fun y => decide (y.1 = r)
        invFun := fun b => if b then ⟨r, by rw [hr]; ring⟩ else ⟨-r, by rw [hr]; ring⟩
        left_inv := fun ⟨y, hy⟩ => by
          have hy' : (y - r) * (y + r) = 0 := by
            rw [show (y - r) * (y + r) = y ^ 2 - r * r by ring, hy, hr, sub_self]
          rcases mul_eq_zero.mp hy' with h1 | h2
          · have hyr : y = r := sub_eq_zero.mp h1
            subst hyr; simp
          · have hyr : y = -r := eq_neg_of_add_eq_zero_left h2
            subst hyr; simp [hne.symm]
        right_inv := fun b => by cases b <;> simp [hne.symm] }
    rw [Nat.card_congr heqv]
    simp
  · have : IsEmpty {y : K // y ^ 2 = t} := ⟨fun ⟨y, hy⟩ => hsq ⟨y, by rw [← hy]; ring⟩⟩
    exact Nat.card_of_isEmpty

private lemma isSquare_iff_pow_eq_one {K : Type*} [Field K] [CharP K 7] [Fintype K]
    (hodd : Fintype.card K % 2 = 1) (t : K) :
    IsSquare t ↔ t = 0 ∨ t ^ ((Fintype.card K - 1) / 2) = 1 := by
  classical
  let half : ℕ := (Fintype.card K - 1) / 2
  have heven : 2 * half = Fintype.card K - 1 := by dsimp [half]; omega
  change IsSquare t ↔ t = 0 ∨ t ^ half = 1
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r = 0
    · left; subst hr; ring
    · right
      rw [← sq, ← pow_mul, heven]
      exact FiniteField.pow_card_sub_one_eq_one r hr
  · rintro (rfl | hpow)
    · exact ⟨0, by ring⟩
    · have hlt : 1 < Fintype.card K := Fintype.one_lt_card
      have hhalf_pos : 0 < half := by dsimp [half]; omega
      have ht0 : t ≠ 0 := by
        intro ht
        rw [ht, zero_pow (Nat.ne_of_gt hhalf_pos)] at hpow
        exact zero_ne_one hpow
      let u : Kˣ := Units.mk0 t ht0
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      have hgord : orderOf g = Fintype.card K - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      have hgu : g ^ (k * (half : ℤ)) = 1 := by
        ext
        rw [Units.val_zpow_eq_zpow_val, zpow_mul, ← Units.val_zpow_eq_zpow_val, hk,
          zpow_natCast]
        exact hpow
      have hdvd : (orderOf g : ℤ) ∣ k * (half : ℤ) :=
        orderOf_dvd_iff_zpow_eq_one.mpr hgu
      rw [hgord, ← heven] at hdvd
      push_cast at hdvd
      have hk2 : (2 : ℤ) ∣ k := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hhalf_nz : (half : ℤ) ≠ 0 := by omega
        apply mul_right_cancel₀ hhalf_nz
        linarith
      obtain ⟨m, rfl⟩ := hk2
      refine ⟨(g ^ m : Kˣ), ?_⟩
      have htu : (u : K) = t := rfl
      rw [← htu, ← hk, mul_comm (2 : ℤ) m, zpow_mul, zpow_two, Units.val_mul]

private lemma sqCount7_spec {K : Type*} [Field K] [CharP K 7] [Fintype K]
    (hodd : Fintype.card K % 2 = 1) (h6 : 6 < Fintype.card K) (m : ℕ) (hm : m < 7)
    (t : K) (hnorm : (m : K) = t ^ ((Fintype.card K - 1) / 6))
    (hd6 : 3 * ((Fintype.card K - 1) / 6) = (Fintype.card K - 1) / 2) :
    fibCount t = sqCount7 m := by
  classical
  have hm0 : (m : K) = 0 ↔ m = 0 := by
    rw [CharP.cast_eq_zero_iff K 7]
    omega
  have hpos6 : 0 < (Fintype.card K - 1) / 6 := by omega
  have ht0_iff : t = 0 ↔ m = 0 := by
    rw [← hm0, hnorm, pow_eq_zero_iff (Nat.ne_of_gt hpos6)]
  have hpow3 : t ^ ((Fintype.card K - 1) / 2) = (m : K) ^ 3 := by
    rw [← hd6, mul_comm, pow_mul, ← hnorm]
  unfold fibCount
  by_cases hm0' : m = 0
  · have ht0 : t = 0 := ht0_iff.mpr hm0'
    subst hm0'; simp [ht0, sqCount7]
  · have ht0 : t ≠ 0 := fun h => hm0' (ht0_iff.mp h)
    rw [if_neg ht0, isSquare_iff_pow_eq_one hodd t, or_iff_right ht0, hpow3]
    have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
    have h5ne : (5 : K) ≠ 0 := by
      intro h5
      have h5' : ((5 : ℕ) : K) = 0 := by exact_mod_cast h5
      rw [CharP.cast_eq_zero_iff K 7] at h5'
      omega
    have h7m : ((m : K) ^ 3 = 1) ↔ (m == 1 || m == 2 || m == 4) = true := by
      rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simpa using show (2 : K) ^ 3 = 1 by linear_combination h7
      · simpa using show (3 : K) ^ 3 ≠ 1 by intro h3; apply h5ne; linear_combination h3 - 3 * h7
      · simpa using show (4 : K) ^ 3 = 1 by linear_combination 9 * h7
      · simpa using show (5 : K) ^ 3 ≠ 1 by intro h5'; apply h5ne; linear_combination h5' - 17 * h7
      · simpa using show (6 : K) ^ 3 ≠ 1 by intro h6'; apply h5ne; linear_combination h6' - 30 * h7
    unfold sqCount7
    have hb0 : (m == 0) = false := beq_false_of_ne hm0'
    rw [hb0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc : (m == 1 || m == 2 || m == 4) = true
    · simp [hc, h7m.mpr hc]
    · have hne : (m : K) ^ 3 ≠ 1 := fun h => hc (h7m.mp h)
      simp [hc, hne]

private lemma card_affine_curve_sum {K : Type*} [Field K] [CharP K 7] [Fintype K] (g : K → K) :
    Nat.card {pt : K × K // pt.2 ^ 2 = g pt.1} = ∑ x : K, fibCount (g x) := by
  classical
  let e : {pt : K × K // pt.2 ^ 2 = g pt.1} ≃ Σ x : K, {y : K // y ^ 2 = g x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ => ⟨x, ⟨y, h⟩⟩
      invFun := fun ⟨x, ⟨y, h⟩⟩ => ⟨⟨x, y⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => card_sq_eq (g x)

private lemma card_inf_pts_one {K : Type*} [Field K] [CharP K 7] [Fintype K] :
    Nat.card {y : K // y ^ 2 = 1} = 2 := by
  rw [card_sq_eq (1 : K), fibCount_one]

private lemma sum_fin7 (f : Fin 7 → ℕ) :
    ∑ i : Fin 7, f i = sum7 (fun n => if h : n < 7 then f ⟨n, h⟩ else 0) := by
  rw [Fin.sum_univ_seven, sum7]
  have h0 : (0 : Fin 7) = ⟨0, by decide⟩ := rfl
  have h1 : (1 : Fin 7) = ⟨1, by decide⟩ := rfl
  have h2 : (2 : Fin 7) = ⟨2, by decide⟩ := rfl
  have h3 : (3 : Fin 7) = ⟨3, by decide⟩ := rfl
  have h4 : (4 : Fin 7) = ⟨4, by decide⟩ := rfl
  have h5 : (5 : Fin 7) = ⟨5, by decide⟩ := rfl
  have h6 : (6 : Fin 7) = ⟨6, by decide⟩ := rfl
  simp only [Nat.reduceLT, ↓reduceDIte]
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]

private lemma sum_fin7_nat (f : ℕ → ℕ) :
    ∑ i : Fin 7, f i.val = sum7 f := by
  rw [Fin.sum_univ_seven]; rfl

private lemma sum_fin7_prod (f : ℕ → ℕ → ℕ) :
    (∑ p : Fin 7 × Fin 7, f p.1.val p.2.val) = sum7 (fun a => sum7 (fun b => f a b)) := by
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Fin.sum_univ_seven]
  simp only [Fin.sum_univ_seven]
  rfl

private lemma sum_fin7_curried (f : ℕ → ℕ → ℕ) :
    (∑ a : Fin 7, ∑ b : Fin 7, f a.val b.val) = sum7 (fun a => sum7 (fun b => f a b)) := by
  rw [Fin.sum_univ_seven]
  simp only [Fin.sum_univ_seven]
  rfl

/-! ### Explicit field `F49 = F_7[U] / (U^2 + 2)` -/

private def PF : (ZMod 7)[X] := X ^ 2 + C 2

private lemma PF_deg : PF.natDegree = 2 := by unfold PF; compute_degree!

private lemma PF_ne : PF ≠ 0 := by
  intro h; have := PF_deg; rw [h, natDegree_zero] at this; omega

private lemma PF_no_root : ∀ x : ZMod 7, PF.eval x ≠ 0 := by
  unfold PF; simp only [eval_add, eval_pow, eval_X, eval_C]; decide

private lemma PF_irr : Irreducible PF :=
  irreducible_of_deg_two_or_three_no_root (Field.toIsField (ZMod 7)) (Or.inl PF_deg) PF_no_root

private instance instFactPF : Fact (Irreducible PF) := ⟨PF_irr⟩

private abbrev F49 := AdjoinRoot PF

private instance instCharP_F49 : CharP F49 7 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod 7) F49)) 7

private def U : F49 := AdjoinRoot.root PF

private lemma U_sq : U ^ 2 = (5 : F49) := by
  have h : PF.eval₂ (algebraMap (ZMod 7) F49) U = 0 := AdjoinRoot.eval₂_root PF
  simp only [PF, eval₂_add, eval₂_X_pow, eval₂_C] at h
  change U ^ 2 + algebraMap (ZMod 7) F49 (2 : ℕ) = 0 at h
  rw [map_natCast] at h
  have h7 : (7 : F49) = 0 := CharP.cast_eq_zero F49 7
  linear_combination h - h7

private lemma U_pow_seven : U ^ 7 = 6 * U := by
  have h7 : (7 : F49) = 0 := CharP.cast_eq_zero F49 7
  calc
    U ^ 7 = (U ^ 2) ^ 3 * U := by ring
    _ = (5 : F49) ^ 3 * U := by rw [U_sq]
    _ = 6 * U := by linear_combination 17 * U * h7

private def ofV2 (x : V2) : F49 :=
  (x.a0 : F49) + (x.a1 : F49) * U

private lemma ofV2_mul (x y : V2) : ofV2 (mul2 x y) = ofV2 x * ofV2 y := by
  unfold ofV2 mul2
  dsimp only
  rw [cast_mod_seven, cast_mod_seven]
  push_cast
  linear_combination -(x.a1 : F49) * (y.a1 : F49) * U_sq

private lemma ofV2_add (x y : V2) : ofV2 (add2 x y) = ofV2 x + ofV2 y := by
  unfold ofV2 add2
  dsimp only
  rw [cast_mod_seven, cast_mod_seven]
  push_cast
  ring

private lemma ofV2_pow8 (x : V2) : ofV2 (pow8_2 x) = (ofV2 x) ^ 8 := by
  unfold pow8_2
  dsimp only
  rw [ofV2_mul, ofV2_mul, ofV2_mul]
  ring

private lemma ofV2_frob (x : V2) : ofV2 (frob2 x) = (ofV2 x) ^ 7 := by
  unfold ofV2 frob2
  dsimp only
  rw [cast_mod_seven, cast_mod_seven]
  push_cast
  rw [add_pow_char, mul_pow, natCast_pow_seven, natCast_pow_seven, U_pow_seven]
  ring

private lemma ofV2_norm (x : V2) : ((norm2 x : ℕ) : F49) = (ofV2 x) ^ 8 := by
  unfold norm2
  rw [cast_mod_seven]
  push_cast
  have hpow : (ofV2 x) ^ 8 = ofV2 x * (ofV2 x) ^ 7 := by ring
  rw [hpow, ← ofV2_frob]
  unfold ofV2 frob2
  dsimp only
  rw [cast_mod_seven, cast_mod_seven]
  push_cast
  have h7 : (7 : F49) = 0 := CharP.cast_eq_zero F49 7
  linear_combination -(x.a0 : F49) * (x.a1 : F49) * U * h7 -
    4 * (x.a1 : F49) ^ 2 * h7 - 6 * (x.a1 : F49) ^ 2 * U_sq

private def equivF49 : (Fin 7 × Fin 7) ≃ F49 := by
  let pb := AdjoinRoot.powerBasis PF_ne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, PF_deg]
  let e1 := pb.basis.equivFun.toEquiv.symm
  let e2 : (Fin 7 × Fin 7) ≃ (Fin pb.dim → ZMod 7) :=
    { toFun := fun p i => if (finCongr hdim i).val = 0 then (p.1.val : ZMod 7) else (p.2.val : ZMod 7)
      invFun := fun f =>
        (⟨(f ((finCongr hdim).symm 0)).val, ZMod.val_lt _⟩,
         ⟨(f ((finCongr hdim).symm 1)).val, ZMod.val_lt _⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun f => by
        funext i
        have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 := by omega
        rcases hi with h0 | h1
        · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
          subst hi0; simp
        · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
          subst hi1; simp }
  exact e2.trans e1

private lemma equivF49_apply (p : Fin 7 × Fin 7) :
    equivF49 p = ofV2 ⟨p.1.val, p.2.val⟩ := by
  unfold equivF49 ofV2
  dsimp only [Equiv.trans_apply]
  change (AdjoinRoot.powerBasis PF_ne).basis.equivFun.symm _ = _
  let pb := AdjoinRoot.powerBasis PF_ne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, PF_deg]
  have hb0 : pb.basis ((finCongr hdim).symm 0) = 1 := by rw [pb.basis_eq_pow]; simp
  have hb1 : pb.basis ((finCongr hdim).symm 1) = U := by
    rw [pb.basis_eq_pow]; simp [pb, AdjoinRoot.powerBasis_gen, U]
  apply pb.basis.equivFun.injective
  rw [pb.basis.equivFun.apply_symm_apply]
  have hcoe : ((p.1.val : F49) + (p.2.val : F49) * U) =
      (p.1.val : ZMod 7) • pb.basis ((finCongr hdim).symm 0) +
      (p.2.val : ZMod 7) • pb.basis ((finCongr hdim).symm 1) := by
    rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def]
    simp
  have hev : ∀ j : Fin pb.dim, pb.basis.equivFun (pb.basis j) = Pi.single j 1 := fun j => by
    ext k
    have h : ∀ v : F49, pb.basis.equivFun v k = pb.basis.repr v k := fun v => by simp
    rw [h, pb.basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hcoe, map_add, map_smul, map_smul, hev, hev]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 := by omega
  rcases hi with h0 | h1
  · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
    subst hi0
    simp
  · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
    subst hi1
    simp

private instance instFintype_F49 : Fintype F49 :=
  Fintype.ofEquiv (Fin 7 × Fin 7) equivF49

private lemma card_F49 : Fintype.card F49 = 49 := by
  rw [Fintype.card_congr equivF49.symm]
  simp

private lemma natCard_F49 : Nat.card F49 = 49 := by
  rw [Nat.card_eq_fintype_card, card_F49]

private lemma ofV2_inj {x y : V2} (hx0 : x.a0 < 7) (hx1 : x.a1 < 7)
    (hy0 : y.a0 < 7) (hy1 : y.a1 < 7) (heq : ofV2 x = ofV2 y) : x = y := by
  have hx : ofV2 x = equivF49 (⟨x.a0, hx0⟩, ⟨x.a1, hx1⟩) :=
    (equivF49_apply (⟨x.a0, hx0⟩, ⟨x.a1, hx1⟩)).symm
  have hy : ofV2 y = equivF49 (⟨y.a0, hy0⟩, ⟨y.a1, hy1⟩) :=
    (equivF49_apply (⟨y.a0, hy0⟩, ⟨y.a1, hy1⟩)).symm
  rw [hx, hy] at heq
  have hp := equivF49.injective heq
  cases x; cases y
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hp
  rw [hp.1, hp.2]

private lemma ofV2_eq_zero_iff (x : V2) (hx0 : x.a0 < 7) (hx1 : x.a1 < 7) :
    ofV2 x = 0 ↔ x.a0 = 0 ∧ x.a1 = 0 := by
  have h := ofV2_inj hx0 hx1 (by decide) (by decide) (y := ⟨0, 0⟩)
  have hz : ofV2 ⟨0, 0⟩ = 0 := by unfold ofV2; simp
  rw [hz] at h
  constructor
  · intro heq; have := h heq; cases x; simp_all
  · rintro ⟨h0, h1⟩; unfold ofV2; simp [h0, h1]

private lemma pointCount_F49_eq :
    OMA.S_arxiv_2508_16885.pointCount F49 F49 (X ^ 8 + 1) = 92 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  have hdeg : (X ^ 8 + 1 : F49[X]).natDegree = 8 := by compute_degree!
  have hlc : (X ^ 8 + 1 : F49[X]).leadingCoeff = 1 :=
    (monic_X_pow_add_C (1 : F49) (by decide : 8 ≠ 0)).leadingCoeff
  rw [hdeg, if_neg (by decide), hlc, map_one, card_inf_pts_one]
  have hmap : ((X ^ 8 + 1 : F49[X]).map (algebraMap F49 F49)) = X ^ 8 + 1 := by simp
  rw [hmap]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  rw [card_affine_curve_sum (fun x : F49 => x ^ 8 + 1)]
  rw [← Fintype.sum_equiv equivF49 (fun p : Fin 7 × Fin 7 =>
    fibCount ((equivF49 p) ^ 8 + 1)) (fun x : F49 => fibCount (x ^ 8 + 1)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a0 a1 : Fin 7,
      fibCount ((equivF49 (a0, a1)) ^ 8 + 1) =
        sqCount7 (norm2 (add2 (pow8_2 ⟨a0.val, a1.val⟩) ⟨1, 0⟩)) := by
    intro a0 a1
    let t := add2 (pow8_2 ⟨a0.val, a1.val⟩) ⟨1, 0⟩
    have ht : ofV2 t = (equivF49 (a0, a1)) ^ 8 + 1 := by
      dsimp only [t]
      rw [ofV2_add, ofV2_pow8, equivF49_apply]
      have h1 : ofV2 ⟨1, 0⟩ = 1 := by unfold ofV2; simp
      rw [h1]
    rw [← ht]
    refine sqCount7_spec (by rw [card_F49]) (by rw [card_F49]; decide) (norm2 t) (Nat.mod_lt _ (by decide)) (ofV2 t) ?_ ?_
    · rw [card_F49]; exact ofV2_norm t
    · rw [card_F49]
  rw [Finset.sum_congr rfl (fun a0 _ => Finset.sum_congr rfl (fun a1 _ => hterm a0 a1))]
  rw [Finset.sum_congr rfl (fun a0 _ => sum_fin7 _), sum_fin7 _]
  have h90 := f49_point_sum_val
  simp only [sum7, Nat.reduceLT, ↓reduceDIte] at h90 ⊢
  omega

private lemma f49_pow8_sum (f : F49 → ℕ) :
    ∑ u : F49ˣ, f ((u : F49) ^ 8) =
      8 * (f 1 + f 2 + f 3 + f 4 + f 5 + f 6) := by
  classical
  let g : F49ˣ → Fin 7 := fun u => ⟨norm2 ⟨(equivF49.symm (u : F49)).1.val, (equivF49.symm (u : F49)).2.val⟩,
    Nat.mod_lt _ (by decide)⟩
  have hg_pow : ∀ u : F49ˣ, ((g u).val : F49) = (u : F49) ^ 8 := by
    intro u
    let p := equivF49.symm (u : F49)
    have hu : (u : F49) = ofV2 ⟨p.1.val, p.2.val⟩ := by
      rw [← equivF49_apply p]; exact (equivF49.apply_symm_apply _).symm
    have h := ofV2_norm ⟨p.1.val, p.2.val⟩
    rw [← hu] at h
    exact h
  have hg_ne0 : ∀ u : F49ˣ, (g u).val ≠ 0 := by
    intro u h0
    have h := hg_pow u
    rw [h0, Nat.cast_zero] at h
    exact pow_ne_zero 8 u.ne_zero h.symm
  have hrew : ∑ u : F49ˣ, f ((u : F49) ^ 8) = ∑ u : F49ˣ, f ((g u).val : F49) :=
    Finset.sum_congr rfl fun u _ => by rw [← hg_pow u]
  rw [hrew, ← Finset.sum_fiberwise Finset.univ g (fun u => f ((g u).val : F49))]
  have hsplit : ∀ k ∈ (Finset.univ : Finset (Fin 7)),
      ∑ u ∈ Finset.univ.filter (fun u : F49ˣ => g u = k), f ((g u).val : F49) =
        if k.val = 0 then 0 else 8 * f (k.val : F49) := by
    intro k _
    by_cases hk0 : k.val = 0
    · have hemp : Finset.univ.filter (fun u : F49ˣ => g u = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ heq
        apply hg_ne0 u
        rw [heq, hk0]
      simp [hemp, hk0]
    · have hconst : ∑ u ∈ Finset.univ.filter (fun u : F49ˣ => g u = k), f ((g u).val : F49) =
          (Finset.univ.filter (fun u : F49ˣ => g u = k)).card * f (k.val : F49) := by
        have h1 : ∑ u ∈ Finset.univ.filter (fun u : F49ˣ => g u = k), f ((g u).val : F49) =
            ∑ _u ∈ Finset.univ.filter (fun u : F49ˣ => g u = k), f (k.val : F49) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [Finset.mem_filter] at hu
          rw [hu.2]
        rw [h1, Finset.sum_const, smul_eq_mul]
      rw [if_neg hk0, hconst]
      congr 1
      have hk1 : 1 ≤ k.val := by omega
      rw [← f49_unit_fib_card k.val hk1 k.isLt]
      refine Finset.card_bij (fun u _ => equivF49.symm (u : F49)) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        refine ⟨?_, ?_⟩
        · by_contra hboth
          push Not at hboth
          have h0 : equivF49.symm (u : F49) = (0, 0) := by ext <;> simp [hboth.1, hboth.2]
          have hu0 : (u : F49) = 0 := by
            rw [← equivF49.apply_symm_apply (u : F49), h0, equivF49_apply]
            unfold ofV2; simp
          exact u.ne_zero hu0
        · exact congrArg Fin.val hu
      · intro u1 _ u2 _ heq
        exact Units.ext (equivF49.symm.injective heq)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp0 : equivF49 p ≠ 0 := by
          rw [equivF49_apply]
          intro hz
          have hzz := (ofV2_eq_zero_iff ⟨p.1.val, p.2.val⟩ p.1.isLt p.2.isLt).mp hz
          rcases hp.1 with ha | hb
          · exact ha hzz.1
          · exact hb hzz.2
        refine ⟨Units.mk0 (equivF49 p) hp0, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext
        simp [g, hp.2]
  rw [Finset.sum_congr rfl hsplit, Fin.sum_univ_seven]
  simp
  ring

/-! ### Explicit field `E2 = F49[V] / (V^2 - (1 + U))` -/

private def PE2 : F49[X] := X ^ 2 - C (1 + U)

private lemma PE2_deg : PE2.natDegree = 2 := by unfold PE2; compute_degree!

private lemma PE2_ne : PE2 ≠ 0 := by
  intro h; have := PE2_deg; rw [h, natDegree_zero] at this; omega

private lemma PE2_no_root : ∀ x : F49, PE2.eval x ≠ 0 := by
  intro x h
  unfold PE2 at h
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  have hsq : x ^ 2 = 1 + U := sub_eq_zero.mp h
  let p := equivF49.symm x
  have hx : x = ofV2 ⟨p.1.val, p.2.val⟩ := by
    rw [← equivF49_apply p]; exact (equivF49.apply_symm_apply _).symm
  have hmul : ofV2 (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩) = ofV2 ⟨1, 1⟩ := by
    rw [ofV2_mul, ← hx, ← sq, hsq]
    unfold ofV2; simp
  have hlt0 : (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩).a0 < 7 := Nat.mod_lt _ (by decide)
  have hlt1 : (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩).a1 < 7 := Nat.mod_lt _ (by decide)
  exact V2_no_sq_eq_one_add_U p.1 p.2 (ofV2_inj hlt0 hlt1 (by decide) (by decide) hmul)

private lemma PE2_irr : Irreducible PE2 :=
  irreducible_of_deg_two_or_three_no_root (Field.toIsField F49) (Or.inl PE2_deg) PE2_no_root

private instance instFactPE2 : Fact (Irreducible PE2) := ⟨PE2_irr⟩

private abbrev E2 := AdjoinRoot PE2

private instance instCharP_E2 : CharP E2 7 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap F49 E2)) 7

private def V : E2 := AdjoinRoot.root PE2

private lemma V_sq : V ^ 2 = 1 + algebraMap F49 E2 U := by
  have h : PE2.eval₂ (algebraMap F49 E2) V = 0 := AdjoinRoot.eval₂_root PE2
  simp only [PE2, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [map_add, map_one] at h
  exact sub_eq_zero.mp h

private lemma U2_sq : (algebraMap F49 E2 U) ^ 2 = (5 : E2) := by
  rw [← map_pow, U_sq, map_ofNat]

private lemma U2_pow_seven : (algebraMap F49 E2 U) ^ 7 = 6 * algebraMap F49 E2 U := by
  rw [← map_pow, U_pow_seven, map_mul, map_ofNat]

private lemma V_pow_seven : V ^ 7 = (2 + algebraMap F49 E2 U) * V := by
  have h7 : (7 : E2) = 0 := CharP.cast_eq_zero E2 7
  calc
    V ^ 7 = (V ^ 2) ^ 3 * V := by ring
    _ = (1 + algebraMap F49 E2 U) ^ 3 * V := by rw [V_sq]
    _ = V + 3 * algebraMap F49 E2 U * V + 3 * (algebraMap F49 E2 U) ^ 2 * V +
        (algebraMap F49 E2 U) ^ 2 * algebraMap F49 E2 U * V := by ring
    _ = V + 3 * algebraMap F49 E2 U * V + 15 * V + 5 * algebraMap F49 E2 U * V := by rw [U2_sq]; ring
    _ = (2 + algebraMap F49 E2 U) * V := by
      linear_combination (2 * V + algebraMap F49 E2 U * V) * h7

private def equivE2 : (F49 × F49) ≃ E2 := by
  let pb := AdjoinRoot.powerBasis PE2_ne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, PE2_deg]
  let e1 := pb.basis.equivFun.toEquiv.symm
  let e2 : (F49 × F49) ≃ (Fin pb.dim → F49) :=
    { toFun := fun p i => if (finCongr hdim i).val = 0 then p.1 else p.2
      invFun := fun f => (f ((finCongr hdim).symm 0), f ((finCongr hdim).symm 1))
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun f => by
        funext i
        have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 := by omega
        rcases hi with h0 | h1
        · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
          subst hi0; simp
        · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
          subst hi1; simp }
  exact e2.trans e1

private lemma equivE2_apply (p : F49 × F49) :
    equivE2 p = algebraMap F49 E2 p.1 + algebraMap F49 E2 p.2 * V := by
  unfold equivE2
  dsimp only [Equiv.trans_apply]
  change (AdjoinRoot.powerBasis PE2_ne).basis.equivFun.symm _ = _
  let pb := AdjoinRoot.powerBasis PE2_ne
  have hdim : pb.dim = 2 := by rw [AdjoinRoot.powerBasis_dim, PE2_deg]
  have hb0 : pb.basis ((finCongr hdim).symm 0) = 1 := by rw [pb.basis_eq_pow]; simp
  have hb1 : pb.basis ((finCongr hdim).symm 1) = V := by
    rw [pb.basis_eq_pow]; simp [pb, AdjoinRoot.powerBasis_gen, V]
  apply pb.basis.equivFun.injective
  rw [pb.basis.equivFun.apply_symm_apply]
  have hcoe : algebraMap F49 E2 p.1 + algebraMap F49 E2 p.2 * V =
      p.1 • pb.basis ((finCongr hdim).symm 0) + p.2 • pb.basis ((finCongr hdim).symm 1) := by
    rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def]
    simp
  have hev : ∀ j : Fin pb.dim, pb.basis.equivFun (pb.basis j) = Pi.single j 1 := fun j => by
    ext k
    have h : ∀ v : E2, pb.basis.equivFun v k = pb.basis.repr v k := fun v => by simp
    rw [h, pb.basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hcoe, map_add, map_smul, map_smul, hev, hev]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 := by omega
  rcases hi with h0 | h1
  · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
    subst hi0
    simp
  · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
    subst hi1
    simp

private instance instFintype_E2 : Fintype E2 :=
  Fintype.ofEquiv (F49 × F49) equivE2

private lemma card_E2 : Fintype.card E2 = 2401 := by
  rw [Fintype.card_congr equivE2.symm, Fintype.card_prod, card_F49]

private lemma natCard_E2 : Nat.card E2 = 49 ^ 2 := by
  rw [Nat.card_eq_fintype_card, card_E2]
  norm_num

private def ofV4 (x : V4) : E2 :=
  (x.a0 : E2) + (x.a1 : E2) * algebraMap F49 E2 U +
    ((x.b0 : E2) + (x.b1 : E2) * algebraMap F49 E2 U) * V

private lemma ofV4_eq_equivE2 (x : V4) :
    ofV4 x = equivE2 (ofV2 ⟨x.a0, x.a1⟩, ofV2 ⟨x.b0, x.b1⟩) := by
  rw [equivE2_apply]
  unfold ofV4 ofV2
  simp [map_add, map_mul, map_natCast]

private lemma ofV4_inj {x y : V4} (hx0 : x.a0 < 7) (hx1 : x.a1 < 7) (hx2 : x.b0 < 7) (hx3 : x.b1 < 7)
    (hy0 : y.a0 < 7) (hy1 : y.a1 < 7) (hy2 : y.b0 < 7) (hy3 : y.b1 < 7)
    (heq : ofV4 x = ofV4 y) : x = y := by
  rw [ofV4_eq_equivE2, ofV4_eq_equivE2] at heq
  have hp := equivE2.injective heq
  have ha := ofV2_inj hx0 hx1 hy0 hy1 (Prod.mk.inj hp).1
  have hb := ofV2_inj hx2 hx3 hy2 hy3 (Prod.mk.inj hp).2
  cases x; cases y
  simp_all

private lemma ofV4_mul (x y : V4) : ofV4 (mul4 x y) = ofV4 x * ofV4 y := by
  unfold ofV4 mul4
  dsimp only
  rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
  push_cast
  let U2 := algebraMap F49 E2 U
  have hU2 : U2 ^ 2 = 5 := U2_sq
  have hV2 : V ^ 2 = 1 + U2 := V_sq
  change _ = _
  calc
    (x.a0 : E2) * y.a0 + 5 * (x.a1 * y.a1) + (x.b0 * y.b0 + 5 * (x.b1 * y.b1)) +
        5 * (x.b0 * y.b1 + x.b1 * y.b0) +
        (x.a0 * y.a1 + x.a1 * y.a0 + (x.b0 * y.b0 + 5 * (x.b1 * y.b1)) +
          (x.b0 * y.b1 + x.b1 * y.b0)) * U2 +
        (x.a0 * y.b0 + 5 * (x.a1 * y.b1) + x.b0 * y.a0 + 5 * (x.b1 * y.a1) +
          (x.a0 * y.b1 + x.a1 * y.b0 + x.b0 * y.a1 + x.b1 * y.a0) * U2) * V
      = (x.a0 * y.a0 + (x.a1 * y.a1) * 5 + (x.b0 * y.b0 + (x.b1 * y.b1) * 5) +
          (x.b0 * y.b1 + x.b1 * y.b0) * 5 +
          (x.a0 * y.a1 + x.a1 * y.a0 + x.b0 * y.b0 + (x.b1 * y.b1) * 5 +
            x.b0 * y.b1 + x.b1 * y.b0) * U2 +
          (x.a0 * y.b0 + (x.a1 * y.b1) * 5 + x.b0 * y.a0 + (x.b1 * y.a1) * 5 +
            (x.a0 * y.b1 + x.a1 * y.b0 + x.b0 * y.a1 + x.b1 * y.a0) * U2) * V) := by ring
    _ = ((x.a0 : E2) + x.a1 * U2 + (x.b0 + x.b1 * U2) * V) *
          ((y.a0 : E2) + y.a1 * U2 + (y.b0 + y.b1 * U2) * V) := by
        rw [← hU2]
        have hstep : ((x.a0 : E2) + x.a1 * U2 + (x.b0 + x.b1 * U2) * V) *
            ((y.a0 : E2) + y.a1 * U2 + (y.b0 + y.b1 * U2) * V) =
            (x.a0 * y.a0 + x.a1 * y.a1 * U2 ^ 2 +
              (x.b0 * y.b0 + (x.b0 * y.b1 + x.b1 * y.b0) * U2 + x.b1 * y.b1 * U2 ^ 2) * V ^ 2 +
              (x.a0 * y.a1 + x.a1 * y.a0) * U2 +
              (x.a0 * y.b0 + x.b0 * y.a0 + (x.a1 * y.b1 + x.b1 * y.a1) * U2 ^ 2 +
                (x.a0 * y.b1 + x.a1 * y.b0 + x.b0 * y.a1 + x.b1 * y.a0) * U2) * V) := by ring
        rw [hstep, hV2]
        ring

private lemma ofV4_pow8 (x : V4) : ofV4 (pow8_4 x) = (ofV4 x) ^ 8 := by
  unfold pow8_4
  dsimp only
  rw [ofV4_mul, ofV4_mul, ofV4_mul]
  ring

private lemma ofV4_frob (x : V4) : ofV4 (frob4 x) = (ofV4 x) ^ 7 := by
  unfold ofV4 frob4
  dsimp only
  rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
  push_cast
  rw [add_pow_char, add_pow_char, mul_pow, mul_pow, add_pow_char, mul_pow,
    natCast_pow_seven, natCast_pow_seven, natCast_pow_seven, natCast_pow_seven,
    U2_pow_seven, V_pow_seven]
  have h7 : (7 : E2) = 0 := CharP.cast_eq_zero E2 7
  have h1 : (algebraMap F49 E2 U * (2 + algebraMap F49 E2 U)) * 6 =
      2 + 5 * algebraMap F49 E2 U := by
    calc
      (algebraMap F49 E2 U * (2 + algebraMap F49 E2 U)) * 6
        = 12 * algebraMap F49 E2 U + 6 * (algebraMap F49 E2 U) ^ 2 := by ring
      _ = 12 * algebraMap F49 E2 U + 30 := by rw [U2_sq]; ring
      _ = 2 + 5 * algebraMap F49 E2 U := by
        linear_combination (4 + algebraMap F49 E2 U) * h7
  calc
    (x.a0 : E2) + 6 * x.a1 * algebraMap F49 E2 U +
        (2 * x.b0 + 2 * x.b1 + (x.b0 + 5 * x.b1) * algebraMap F49 E2 U) * V
      = x.a0 + 6 * x.a1 * algebraMap F49 E2 U +
        (x.b0 * (2 + algebraMap F49 E2 U) + x.b1 * (2 + 5 * algebraMap F49 E2 U)) * V := by ring
    _ = x.a0 + x.a1 * (6 * algebraMap F49 E2 U) +
        (x.b0 + x.b1 * (6 * algebraMap F49 E2 U)) * ((2 + algebraMap F49 E2 U) * V) := by
        rw [← h1]; ring

private lemma frob4_fixed_eq {y : V4} (_hy0 : y.a0 < 7) (hy1 : y.a1 < 7)
    (hy2 : y.b0 < 7) (hy3 : y.b1 < 7) (hfix : frob4 y = y) :
    y.a1 = 0 ∧ y.b0 = 0 ∧ y.b1 = 0 := by
  have h0 : (6 * y.a1) % 7 = y.a1 := congrArg V4.a1 hfix
  have h1 : (2 * y.b0 + 2 * y.b1) % 7 = y.b0 := congrArg V4.b0 hfix
  have h2 : (y.b0 + 5 * y.b1) % 7 = y.b1 := congrArg V4.b1 hfix
  omega

private lemma ofV4_norm (x : V4) : ((norm4 x : ℕ) : E2) = (ofV4 x) ^ 400 := by
  let p := mul4 x (frob4 x)
  let r := mul4 p (frob4 (frob4 p))
  have hr : ofV4 r = (ofV4 x) ^ 400 := by
    simp only [r, p, ofV4_mul, ofV4_frob]
    ring
  have hfix_E2 : (ofV4 r) ^ 7 = ofV4 r := by
    rw [hr, ← pow_mul]
    have hexp : 400 * 7 = 400 + 2400 := by norm_num
    rw [hexp, pow_add]
    by_cases hx0 : ofV4 x = 0
    · rw [hx0, zero_pow (by decide), zero_mul]
    · have h2400 : (ofV4 x) ^ (2401 - 1) = 1 := by
        rw [← card_E2]
        exact FiniteField.pow_card_sub_one_eq_one (ofV4 x) hx0
      rw [show (2400 : ℕ) = 2401 - 1 by norm_num, h2400, mul_one]
  have hr0 : r.a0 < 7 := Nat.mod_lt _ (by decide)
  have hr1 : r.a1 < 7 := Nat.mod_lt _ (by decide)
  have hr2 : r.b0 < 7 := Nat.mod_lt _ (by decide)
  have hr3 : r.b1 < 7 := Nat.mod_lt _ (by decide)
  have hfr0 : (frob4 r).a0 < 7 := Nat.mod_lt _ (by decide)
  have hfr1 : (frob4 r).a1 < 7 := Nat.mod_lt _ (by decide)
  have hfr2 : (frob4 r).b0 < 7 := Nat.mod_lt _ (by decide)
  have hfr3 : (frob4 r).b1 < 7 := Nat.mod_lt _ (by decide)
  have hfix : frob4 r = r := ofV4_inj hfr0 hfr1 hfr2 hfr3 hr0 hr1 hr2 hr3 (by rw [ofV4_frob, hfix_E2])
  obtain ⟨ha1, hb0, hb1⟩ := frob4_fixed_eq hr0 hr1 hr2 hr3 hfix
  have hrval : ofV4 r = (r.a0 : E2) := by
    unfold ofV4
    rw [ha1, hb0, hb1]
    simp
  have hnorm_eq : norm4 x = r.a0 := rfl
  rw [hnorm_eq, ← hrval, hr]

private lemma cosetContrib4_spec (z : V4) :
    ∑ u : F49ˣ, fibCount ((algebraMap F49 E2 (u : F49) * ofV4 z) ^ 8 + 1) =
      cosetContrib4 z := by
  have hrew : ∀ u : F49ˣ, (algebraMap F49 E2 (u : F49) * ofV4 z) ^ 8 + 1 =
      algebraMap F49 E2 ((u : F49) ^ 8) * (ofV4 z) ^ 8 + 1 := fun u => by rw [mul_pow, map_pow]
  simp only [hrew]
  rw [f49_pow8_sum (fun r => fibCount (algebraMap F49 E2 r * (ofV4 z) ^ 8 + 1))]
  have hstep : ∀ a : ℕ,
      fibCount (algebraMap F49 E2 (a : F49) * (ofV4 z) ^ 8 + 1) =
      sqCount7 (norm4 ⟨(a * (pow8_4 z).a0 + 1) % 7, (a * (pow8_4 z).a1) % 7,
        (a * (pow8_4 z).b0) % 7, (a * (pow8_4 z).b1) % 7⟩) := by
    intro a
    let w := pow8_4 z
    let t : V4 := ⟨(a * w.a0 + 1) % 7, (a * w.a1) % 7, (a * w.b0) % 7, (a * w.b1) % 7⟩
    have ht : ofV4 t = algebraMap F49 E2 (a : F49) * ofV4 (pow8_4 z) + 1 := by
      unfold ofV4 t
      dsimp only
      rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
      push_cast
      ring
    rw [ofV4_pow8 z] at ht
    rw [← ht]
    refine sqCount7_spec (by rw [card_E2]) (by rw [card_E2]; decide) (norm4 t) (Nat.mod_lt _ (by decide)) (ofV4 t) ?_ ?_
    · rw [card_E2]; exact ofV4_norm t
    · rw [card_E2]
  have h1 := hstep 1
  have h2 := hstep 2
  have h3 := hstep 3
  have h4 := hstep 4
  have h5 := hstep 5
  have h6 := hstep 6
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  rfl

private def eNz2 : (F49ˣ × (F49 ⊕ Unit)) ≃ {x : E2 // x ≠ 0} :=
  { toFun := fun
      | (u, Sum.inl b) => ⟨algebraMap F49 E2 (u : F49) * (1 + algebraMap F49 E2 b * V), by
          intro h0
          have hz : equivE2 (u, u * b) = 0 := by
            rw [equivE2_apply]
            linear_combination h0 - (by rw [map_mul]; ring :
              algebraMap F49 E2 (u : F49) * (1 + algebraMap F49 E2 b * V) =
              algebraMap F49 E2 (u : F49) + algebraMap F49 E2 ((u : F49) * b) * V)
          have hp : ((u : F49), (u : F49) * b) = (0, 0) :=
            equivE2.injective (hz.trans (by rw [equivE2_apply]; simp))
          exact u.ne_zero (Prod.mk.inj hp).1⟩
      | (u, Sum.inr ()) => ⟨algebraMap F49 E2 (u : F49) * V, by
          intro h0
          have hz : equivE2 (0, u) = 0 := by
            rw [equivE2_apply]; simpa using h0
          have hp : ((0 : F49), (u : F49)) = (0, 0) :=
            equivE2.injective (hz.trans (by rw [equivE2_apply]; simp))
          exact u.ne_zero (Prod.mk.inj hp).2⟩
    invFun := fun ⟨x, hx⟩ =>
      let p := equivE2.symm x
      if hp1 : p.1 = 0 then
        have hp2 : p.2 ≠ 0 := by
          intro h2
          apply hx
          rw [← equivE2.apply_symm_apply x]
          change equivE2 p = 0
          have : p = (0, 0) := Prod.ext hp1 h2
          rw [this, equivE2_apply]; simp
        (Units.mk0 p.2 hp2, Sum.inr ())
      else
        (Units.mk0 p.1 hp1, Sum.inl (p.2 / p.1))
    left_inv := fun
      | (u, Sum.inl b) => by
          dsimp only
          have heq : equivE2.symm (algebraMap F49 E2 (u : F49) * (1 + algebraMap F49 E2 b * V)) =
              ((u : F49), (u : F49) * b) := by
            apply equivE2.injective
            rw [equivE2.apply_symm_apply, equivE2_apply, map_mul]
            ring
          simp only [heq, Units.ne_zero, ↓reduceDIte, mul_div_cancel_left₀ _ u.ne_zero, Units.mk0_val]
      | (u, Sum.inr ()) => by
          dsimp only
          have heq : equivE2.symm (algebraMap F49 E2 (u : F49) * V) = (0, (u : F49)) := by
            apply equivE2.injective
            rw [equivE2.apply_symm_apply, equivE2_apply]
            simp
          simp only [heq, ↓reduceDIte, Units.mk0_val]
    right_inv := fun s => by
      dsimp only
      have hs : algebraMap F49 E2 (equivE2.symm s.1).1 + algebraMap F49 E2 (equivE2.symm s.1).2 * V = s.1 := by
        rw [← equivE2_apply]; exact equivE2.apply_symm_apply s.1
      split_ifs with hp1
      · refine Subtype.ext ?_
        dsimp only
        simp only [Units.val_mk0]
        calc
          algebraMap F49 E2 (equivE2.symm s.1).2 * V
            = algebraMap F49 E2 (equivE2.symm s.1).1 + algebraMap F49 E2 (equivE2.symm s.1).2 * V := by
                rw [hp1, map_zero, zero_add]
          _ = s.1 := hs
      · refine Subtype.ext ?_
        dsimp only
        simp only [Units.val_mk0]
        calc
          algebraMap F49 E2 (equivE2.symm s.1).1 * (1 + algebraMap F49 E2 ((equivE2.symm s.1).2 / (equivE2.symm s.1).1) * V)
            = algebraMap F49 E2 (equivE2.symm s.1).1 + algebraMap F49 E2 (equivE2.symm s.1).2 * V := by
                rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hp1]
          _ = s.1 := hs }

private lemma pointCount_E2_eq :
    OMA.S_arxiv_2508_16885.pointCount F49 E2 (X ^ 8 + 1) = 2108 := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  have hdeg : (X ^ 8 + 1 : F49[X]).natDegree = 8 := by compute_degree!
  have hlc : (X ^ 8 + 1 : F49[X]).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp
  rw [hdeg, if_neg (by decide), hlc, map_one, card_inf_pts_one]
  have hmap : ((X ^ 8 + 1 : F49[X]).map (algebraMap F49 E2)) = X ^ 8 + 1 := by simp
  rw [hmap]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  rw [card_affine_curve_sum (fun x : E2 => x ^ 8 + 1)]
  have hsplit0 : ∑ x : E2, fibCount (x ^ 8 + 1) =
      2 + ∑ x : {x : E2 // x ≠ 0}, fibCount (x.1 ^ 8 + 1) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : E2 => fibCount (x ^ 8 + 1)) 0]
    simp [fibCount_one]
  rw [hsplit0]
  rw [← Fintype.sum_equiv eNz2
    (fun s => fibCount ((algebraMap F49 E2 (s.1 : F49) * match s.2 with
      | Sum.inl b => 1 + algebraMap F49 E2 b * V | Sum.inr () => V) ^ 8 + 1))
    (fun x : {x : E2 // x ≠ 0} => fibCount (x.1 ^ 8 + 1))
    (fun ⟨u, t⟩ => by cases t <;> rfl)]
  rw [Fintype.sum_prod_type_right, Fintype.sum_sum_type,
    show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton]
  dsimp only
  have hinl : ∑ b : F49, ∑ u : F49ˣ,
      fibCount ((algebraMap F49 E2 (u : F49) * (1 + algebraMap F49 E2 b * V)) ^ 8 + 1) =
      sum7 fun b0 => sum7 fun b1 => cosetContrib4 ⟨1, 0, b0, b1⟩ := by
    rw [Fintype.sum_equiv equivF49.symm
      (fun b : F49 => ∑ u : F49ˣ,
        fibCount ((algebraMap F49 E2 (u : F49) * (1 + algebraMap F49 E2 b * V)) ^ 8 + 1))
      (fun p : Fin 7 × Fin 7 => cosetContrib4 ⟨1, 0, p.1.val, p.2.val⟩)
      (fun b => ?_)]
    · exact sum_fin7_prod (fun b0 b1 => cosetContrib4 ⟨1, 0, b0, b1⟩)
    · have hb : ofV4 ⟨1, 0, (equivF49.symm b).1.val, (equivF49.symm b).2.val⟩ =
          1 + algebraMap F49 E2 b * V := by
        have hbn : ofV2 ⟨(equivF49.symm b).1.val, (equivF49.symm b).2.val⟩ = b := by
          rw [← equivF49_apply]; exact equivF49.apply_symm_apply b
        conv_rhs => rw [← hbn]
        unfold ofV4 ofV2
        simp only [Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, map_add, map_mul, map_natCast]
      rw [← hb]
      exact cosetContrib4_spec _
  have hinr : ∑ u : F49ˣ,
      fibCount ((algebraMap F49 E2 (u : F49) * V) ^ 8 + 1) =
      cosetContrib4 ⟨0, 0, 1, 0⟩ := by
    have hV : ofV4 ⟨0, 0, 1, 0⟩ = V := by unfold ofV4; simp
    rw [← hV]
    exact cosetContrib4_spec _
  rw [hinl, hinr]
  have hsum := e2_coset_sum_val
  omega

/-! ### Explicit field `E3 = F49[T] / (T^3 - U)` -/

private def PE3 : F49[X] := X ^ 3 - C U

private lemma PE3_deg : PE3.natDegree = 3 := by unfold PE3; compute_degree!

private lemma PE3_ne : PE3 ≠ 0 := by
  intro h; have := PE3_deg; rw [h, natDegree_zero] at this; omega

private lemma PE3_no_root : ∀ x : F49, PE3.eval x ≠ 0 := by
  intro x h
  unfold PE3 at h
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  have hcube : x ^ 3 = U := sub_eq_zero.mp h
  let p := equivF49.symm x
  have hx : x = ofV2 ⟨p.1.val, p.2.val⟩ := by
    rw [← equivF49_apply p]; exact (equivF49.apply_symm_apply _).symm
  have hx3 : ofV2 ⟨p.1.val, p.2.val⟩ * ofV2 ⟨p.1.val, p.2.val⟩ * ofV2 ⟨p.1.val, p.2.val⟩ = x ^ 3 := by
    rw [← hx]; ring
  have hmul : ofV2 (mul2 (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩) ⟨p.1.val, p.2.val⟩) = ofV2 ⟨0, 1⟩ := by
    rw [ofV2_mul, ofV2_mul, hx3, hcube]
    unfold ofV2; simp
  have hlt0 : (mul2 (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩) ⟨p.1.val, p.2.val⟩).a0 < 7 := Nat.mod_lt _ (by decide)
  have hlt1 : (mul2 (mul2 ⟨p.1.val, p.2.val⟩ ⟨p.1.val, p.2.val⟩) ⟨p.1.val, p.2.val⟩).a1 < 7 := Nat.mod_lt _ (by decide)
  exact V2_no_cube_eq_U p.1 p.2 (ofV2_inj hlt0 hlt1 (by decide) (by decide) hmul)

private lemma PE3_irr : Irreducible PE3 :=
  irreducible_of_deg_two_or_three_no_root (Field.toIsField F49) (Or.inr PE3_deg) PE3_no_root

private instance instFactPE3 : Fact (Irreducible PE3) := ⟨PE3_irr⟩

private abbrev E3 := AdjoinRoot PE3

private instance instCharP_E3 : CharP E3 7 :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap F49 E3)) 7

private def T : E3 := AdjoinRoot.root PE3

private lemma T_cube : T ^ 3 = algebraMap F49 E3 U := by
  have h : PE3.eval₂ (algebraMap F49 E3) T = 0 := AdjoinRoot.eval₂_root PE3
  simp only [PE3, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

private lemma U3_sq : (algebraMap F49 E3 U) ^ 2 = (5 : E3) := by
  rw [← map_pow, U_sq, map_ofNat]

private lemma T_six : T ^ 6 = (5 : E3) := by
  calc
    T ^ 6 = (T ^ 3) ^ 2 := by ring
    _ = (algebraMap F49 E3 U) ^ 2 := by rw [T_cube]
    _ = 5 := U3_sq

private lemma T_pow_seven : T ^ 7 = 5 * T := by
  calc
    T ^ 7 = T ^ 6 * T := by ring
    _ = 5 * T := by rw [T_six]

private def equivE3 : (F49 × F49 × F49) ≃ E3 := by
  let pb := AdjoinRoot.powerBasis PE3_ne
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, PE3_deg]
  let e1 := pb.basis.equivFun.toEquiv.symm
  let e2 : (F49 × F49 × F49) ≃ (Fin pb.dim → F49) :=
    { toFun := fun p i =>
        let k := (finCongr hdim i).val
        if k = 0 then p.1 else if k = 1 then p.2.1 else p.2.2
      invFun := fun f =>
        (f ((finCongr hdim).symm 0), f ((finCongr hdim).symm 1), f ((finCongr hdim).symm 2))
      left_inv := fun ⟨_, _, _⟩ => by ext <;> simp
      right_inv := fun f => by
        funext i
        have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 ∨ (finCongr hdim i).val = 2 := by omega
        rcases hi with h0 | h1 | h2
        · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
          subst hi0; simp
        · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
          subst hi1; simp
        · have hi2 : i = (finCongr hdim).symm 2 := (finCongr hdim).injective (Fin.ext h2)
          subst hi2; simp }
  exact e2.trans e1

private lemma equivE3_apply (p : F49 × F49 × F49) :
    equivE3 p = algebraMap F49 E3 p.1 + algebraMap F49 E3 p.2.1 * T + algebraMap F49 E3 p.2.2 * T ^ 2 := by
  unfold equivE3
  dsimp only [Equiv.trans_apply]
  change (AdjoinRoot.powerBasis PE3_ne).basis.equivFun.symm _ = _
  let pb := AdjoinRoot.powerBasis PE3_ne
  have hdim : pb.dim = 3 := by rw [AdjoinRoot.powerBasis_dim, PE3_deg]
  have hb0 : pb.basis ((finCongr hdim).symm 0) = 1 := by rw [pb.basis_eq_pow]; simp
  have hb1 : pb.basis ((finCongr hdim).symm 1) = T := by
    rw [pb.basis_eq_pow]; simp [pb, AdjoinRoot.powerBasis_gen, T]
  have hb2 : pb.basis ((finCongr hdim).symm 2) = T ^ 2 := by
    rw [pb.basis_eq_pow]; simp [pb, AdjoinRoot.powerBasis_gen, T]
  apply pb.basis.equivFun.injective
  rw [pb.basis.equivFun.apply_symm_apply]
  have hcoe : algebraMap F49 E3 p.1 + algebraMap F49 E3 p.2.1 * T + algebraMap F49 E3 p.2.2 * T ^ 2 =
      p.1 • pb.basis ((finCongr hdim).symm 0) + p.2.1 • pb.basis ((finCongr hdim).symm 1) +
        p.2.2 • pb.basis ((finCongr hdim).symm 2) := by
    rw [hb0, hb1, hb2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp
  have hev : ∀ j : Fin pb.dim, pb.basis.equivFun (pb.basis j) = Pi.single j 1 := fun j => by
    ext k
    have h : ∀ v : E3, pb.basis.equivFun v k = pb.basis.repr v k := fun v => by simp
    rw [h, pb.basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hcoe, map_add, map_add, map_smul, map_smul, map_smul, hev, hev, hev]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hi : (finCongr hdim i).val = 0 ∨ (finCongr hdim i).val = 1 ∨ (finCongr hdim i).val = 2 := by omega
  rcases hi with h0 | h1 | h2
  · have hi0 : i = (finCongr hdim).symm 0 := (finCongr hdim).injective (Fin.ext h0)
    subst hi0
    simp
  · have hi1 : i = (finCongr hdim).symm 1 := (finCongr hdim).injective (Fin.ext h1)
    subst hi1
    simp
  · have hi2 : i = (finCongr hdim).symm 2 := (finCongr hdim).injective (Fin.ext h2)
    subst hi2
    simp

private instance instFintype_E3 : Fintype E3 :=
  Fintype.ofEquiv (F49 × F49 × F49) equivE3

private lemma card_E3 : Fintype.card E3 = 117649 := by
  rw [Fintype.card_congr equivE3.symm, Fintype.card_prod, Fintype.card_prod, card_F49]

private lemma natCard_E3 : Nat.card E3 = 49 ^ 3 := by
  rw [Nat.card_eq_fintype_card, card_E3]
  norm_num

private def ofV6 (x : V6) : E3 :=
  (x.a0 : E3) + (x.a1 : E3) * T + (x.a2 : E3) * T ^ 2 +
    (x.a3 : E3) * T ^ 3 + (x.a4 : E3) * T ^ 4 + (x.a5 : E3) * T ^ 5

private lemma ofV6_eq_equivE3 (x : V6) :
    ofV6 x = equivE3 (ofV2 ⟨x.a0, x.a3⟩, ofV2 ⟨x.a1, x.a4⟩, ofV2 ⟨x.a2, x.a5⟩) := by
  rw [equivE3_apply]
  unfold ofV6 ofV2
  simp only [map_add, map_mul, map_natCast, ← T_cube]
  ring

private lemma ofV6_inj {x y : V6}
    (hx0 : x.a0 < 7) (hx1 : x.a1 < 7) (hx2 : x.a2 < 7)
    (hx3 : x.a3 < 7) (hx4 : x.a4 < 7) (hx5 : x.a5 < 7)
    (hy0 : y.a0 < 7) (hy1 : y.a1 < 7) (hy2 : y.a2 < 7)
    (hy3 : y.a3 < 7) (hy4 : y.a4 < 7) (hy5 : y.a5 < 7)
    (heq : ofV6 x = ofV6 y) : x = y := by
  rw [ofV6_eq_equivE3, ofV6_eq_equivE3] at heq
  have hp := equivE3.injective heq
  have h03 := ofV2_inj hx0 hx3 hy0 hy3 (Prod.mk.inj hp).1
  have h14 := ofV2_inj hx1 hx4 hy1 hy4 (Prod.mk.inj (Prod.mk.inj hp).2).1
  have h25 := ofV2_inj hx2 hx5 hy2 hy5 (Prod.mk.inj (Prod.mk.inj hp).2).2
  cases x; cases y
  simp only [V2.mk.injEq] at h03 h14 h25
  rw [h03.1, h14.1, h25.1, h03.2, h14.2, h25.2]

private lemma ofV6_mul (x y : V6) : ofV6 (mul6 x y) = ofV6 x * ofV6 y := by
  unfold ofV6 mul6
  dsimp only
  rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
  push_cast
  have hT6 : T ^ 6 = 5 := T_six
  have hT7 : T ^ 7 = 5 * T := by rw [show T ^ 7 = T ^ 6 * T by ring, hT6]
  have hT8 : T ^ 8 = 5 * T ^ 2 := by rw [show T ^ 8 = T ^ 6 * T ^ 2 by ring, hT6]
  have hT9 : T ^ 9 = 5 * T ^ 3 := by rw [show T ^ 9 = T ^ 6 * T ^ 3 by ring, hT6]
  have hT10 : T ^ 10 = 5 * T ^ 4 := by rw [show T ^ 10 = T ^ 6 * T ^ 4 by ring, hT6]
  symm
  calc
    ((x.a0 : E3) + x.a1 * T + x.a2 * T ^ 2 + x.a3 * T ^ 3 + x.a4 * T ^ 4 + x.a5 * T ^ 5) *
        ((y.a0 : E3) + y.a1 * T + y.a2 * T ^ 2 + y.a3 * T ^ 3 + y.a4 * T ^ 4 + y.a5 * T ^ 5)
      = x.a0 * y.a0 + (x.a0 * y.a1 + x.a1 * y.a0) * T +
        (x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0) * T ^ 2 +
        (x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0) * T ^ 3 +
        (x.a0 * y.a4 + x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1 + x.a4 * y.a0) * T ^ 4 +
        (x.a0 * y.a5 + x.a1 * y.a4 + x.a2 * y.a3 + x.a3 * y.a2 + x.a4 * y.a1 + x.a5 * y.a0) * T ^ 5 +
        (x.a1 * y.a5 + x.a2 * y.a4 + x.a3 * y.a3 + x.a4 * y.a2 + x.a5 * y.a1) * T ^ 6 +
        (x.a2 * y.a5 + x.a3 * y.a4 + x.a4 * y.a3 + x.a5 * y.a2) * T ^ 7 +
        (x.a3 * y.a5 + x.a4 * y.a4 + x.a5 * y.a3) * T ^ 8 +
        (x.a4 * y.a5 + x.a5 * y.a4) * T ^ 9 +
        (x.a5 * y.a5) * T ^ 10 := by ring
    _ = _ := by rw [hT6, hT7, hT8, hT9, hT10]; ring

private lemma ofV6_pow8 (x : V6) : ofV6 (pow8_6 x) = (ofV6 x) ^ 8 := by
  unfold pow8_6
  dsimp only
  rw [ofV6_mul, ofV6_mul, ofV6_mul]
  ring

private lemma ofV6_frob (x : V6) : ofV6 (frob6 x) = (ofV6 x) ^ 7 := by
  unfold ofV6 frob6
  dsimp only
  rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
  push_cast
  simp only [add_pow_char, mul_pow, natCast_pow_seven, ← pow_mul]
  have h7 : (7 : E3) = 0 := CharP.cast_eq_zero E3 7
  have hT7 : T ^ 7 = 5 * T := T_pow_seven
  have hT14 : T ^ 14 = 4 * T ^ 2 := by
    calc T ^ 14 = (T ^ 7) ^ 2 := by ring
      _ = (5 * T) ^ 2 := by rw [hT7]
      _ = 4 * T ^ 2 := by linear_combination 3 * T ^ 2 * h7
  have hT21 : T ^ 21 = 6 * T ^ 3 := by
    calc T ^ 21 = (T ^ 7) ^ 3 := by ring
      _ = (5 * T) ^ 3 := by rw [hT7]
      _ = 6 * T ^ 3 := by linear_combination 17 * T ^ 3 * h7
  have hT28 : T ^ 28 = 2 * T ^ 4 := by
    calc T ^ 28 = (T ^ 14) ^ 2 := by ring
      _ = (4 * T ^ 2) ^ 2 := by rw [hT14]
      _ = 2 * T ^ 4 := by linear_combination 2 * T ^ 4 * h7
  have hT35 : T ^ 35 = 3 * T ^ 5 := by
    calc T ^ 35 = T ^ 14 * T ^ 21 := by ring
      _ = (4 * T ^ 2) * (6 * T ^ 3) := by rw [hT14, hT21]
      _ = 3 * T ^ 5 := by linear_combination 3 * T ^ 5 * h7
  rw [hT7, hT14, hT21, hT28, hT35]
  ring

private lemma frob6_fixed_eq {y : V6}
    (hy1 : y.a1 < 7) (hy2 : y.a2 < 7)
    (hy3 : y.a3 < 7) (hy4 : y.a4 < 7) (hy5 : y.a5 < 7)
    (hfix : frob6 y = y) :
    y.a1 = 0 ∧ y.a2 = 0 ∧ y.a3 = 0 ∧ y.a4 = 0 ∧ y.a5 = 0 := by
  have h1 : (5 * y.a1) % 7 = y.a1 := congrArg V6.a1 hfix
  have h2 : (4 * y.a2) % 7 = y.a2 := congrArg V6.a2 hfix
  have h3 : (6 * y.a3) % 7 = y.a3 := congrArg V6.a3 hfix
  have h4 : (2 * y.a4) % 7 = y.a4 := congrArg V6.a4 hfix
  have h5 : (3 * y.a5) % 7 = y.a5 := congrArg V6.a5 hfix
  omega

private lemma frob6_three_mod7 : ∀ n : Fin 7,
    ((6 * ((6 * ((6 * n.val) % 7)) % 7)) % 7 = (6 * n.val) % 7) ∧
    ((4 * ((4 * ((4 * n.val) % 7)) % 7)) % 7 = n.val) ∧
    ((2 * ((2 * ((2 * n.val) % 7)) % 7)) % 7 = n.val) ∧
    ((3 * ((3 * ((3 * n.val) % 7)) % 7)) % 7 = (6 * n.val) % 7) ∧
    ((5 * ((5 * ((5 * n.val) % 7)) % 7)) % 7 = (6 * n.val) % 7) := by decide

private lemma mul6_frob6_three_a0 (g : V6)
    (hg0 : g.a0 < 7) (hg1 : g.a1 < 7) (hg2 : g.a2 < 7)
    (hg3 : g.a3 < 7) (hg4 : g.a4 < 7) (hg5 : g.a5 < 7) :
    (g.a0 * g.a0 + 5 * (g.a1 * ((6 * g.a5) % 7) + g.a2 * g.a4 +
      g.a3 * ((6 * g.a3) % 7) + g.a4 * g.a2 + g.a5 * ((6 * g.a1) % 7))) % 7 =
    (mul6 g (frob6 (frob6 (frob6 g)))).a0 := by
  unfold mul6 frob6
  dsimp only
  rw [(frob6_three_mod7 ⟨g.a3, hg3⟩).1, (frob6_three_mod7 ⟨g.a2, hg2⟩).2.1,
    (frob6_three_mod7 ⟨g.a4, hg4⟩).2.2.1, (frob6_three_mod7 ⟨g.a5, hg5⟩).2.2.2.1,
    (frob6_three_mod7 ⟨g.a1, hg1⟩).2.2.2.2, show ((g.a0 % 7) % 7) % 7 = g.a0 by omega]

private lemma ofV6_norm (x : V6) : ((norm6 x : ℕ) : E3) = (ofV6 x) ^ 19608 := by
  let f1 := frob6 x
  let f2 := frob6 f1
  let p2 := mul6 (mul6 x f1) f2
  let r := mul6 p2 (frob6 (frob6 (frob6 p2)))
  have hr : ofV6 r = (ofV6 x) ^ 19608 := by
    simp only [r, p2, f2, f1, ofV6_mul, ofV6_frob]
    ring
  have hfix_E3 : (ofV6 r) ^ 7 = ofV6 r := by
    rw [hr, ← pow_mul]
    have hexp : 19608 * 7 = 19608 + 117648 := by norm_num
    rw [hexp, pow_add]
    by_cases hx0 : ofV6 x = 0
    · rw [hx0, zero_pow (by decide), zero_mul]
    · have hcard : (ofV6 x) ^ (117649 - 1) = 1 := by
        rw [← card_E3]
        exact FiniteField.pow_card_sub_one_eq_one (ofV6 x) hx0
      rw [show (117648 : ℕ) = 117649 - 1 by norm_num, hcard, mul_one]
  have hr0 : r.a0 < 7 := Nat.mod_lt _ (by decide)
  have hr1 : r.a1 < 7 := Nat.mod_lt _ (by decide)
  have hr2 : r.a2 < 7 := Nat.mod_lt _ (by decide)
  have hr3 : r.a3 < 7 := Nat.mod_lt _ (by decide)
  have hr4 : r.a4 < 7 := Nat.mod_lt _ (by decide)
  have hr5 : r.a5 < 7 := Nat.mod_lt _ (by decide)
  have hfr0 : (frob6 r).a0 < 7 := Nat.mod_lt _ (by decide)
  have hfr1 : (frob6 r).a1 < 7 := Nat.mod_lt _ (by decide)
  have hfr2 : (frob6 r).a2 < 7 := Nat.mod_lt _ (by decide)
  have hfr3 : (frob6 r).a3 < 7 := Nat.mod_lt _ (by decide)
  have hfr4 : (frob6 r).a4 < 7 := Nat.mod_lt _ (by decide)
  have hfr5 : (frob6 r).a5 < 7 := Nat.mod_lt _ (by decide)
  have hfix : frob6 r = r :=
    ofV6_inj hfr0 hfr1 hfr2 hfr3 hfr4 hfr5 hr0 hr1 hr2 hr3 hr4 hr5 (by rw [ofV6_frob, hfix_E3])
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := frob6_fixed_eq hr1 hr2 hr3 hr4 hr5 hfix
  have hr_eq : ofV6 r = (r.a0 : E3) := by
    unfold ofV6
    rw [ha1, ha2, ha3, ha4, ha5]
    simp
  have hnorm_eq : norm6 x = r.a0 :=
    mul6_frob6_three_a0 p2 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [hnorm_eq, ← hr_eq, hr]

private lemma cosetContrib6_spec (z : V6) :
    ∑ u : F49ˣ, fibCount ((algebraMap F49 E3 (u : F49) * ofV6 z) ^ 8 + 1) =
      cosetContrib6 z := by
  have hrew : ∀ u : F49ˣ, (algebraMap F49 E3 (u : F49) * ofV6 z) ^ 8 + 1 =
      algebraMap F49 E3 ((u : F49) ^ 8) * (ofV6 z) ^ 8 + 1 := fun u => by rw [mul_pow, map_pow]
  simp only [hrew]
  rw [f49_pow8_sum (fun r => fibCount (algebraMap F49 E3 r * (ofV6 z) ^ 8 + 1))]
  have hstep : ∀ a : ℕ,
      fibCount (algebraMap F49 E3 (a : F49) * (ofV6 z) ^ 8 + 1) =
      sqCount7 (norm6 ⟨(a * (pow8_6 z).a0 + 1) % 7, (a * (pow8_6 z).a1) % 7,
        (a * (pow8_6 z).a2) % 7, (a * (pow8_6 z).a3) % 7,
        (a * (pow8_6 z).a4) % 7, (a * (pow8_6 z).a5) % 7⟩) := by
    intro a
    let w := pow8_6 z
    let t : V6 := ⟨(a * w.a0 + 1) % 7, (a * w.a1) % 7, (a * w.a2) % 7,
      (a * w.a3) % 7, (a * w.a4) % 7, (a * w.a5) % 7⟩
    have ht : ofV6 t = algebraMap F49 E3 (a : F49) * ofV6 (pow8_6 z) + 1 := by
      unfold ofV6 t
      dsimp only
      rw [cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven, cast_mod_seven]
      push_cast
      ring
    rw [ofV6_pow8 z] at ht
    rw [← ht]
    refine sqCount7_spec (by rw [card_E3]) (by rw [card_E3]; decide) (norm6 t) (Nat.mod_lt _ (by decide)) (ofV6 t) ?_ ?_
    · rw [card_E3]; exact ofV6_norm t
    · rw [card_E3]
  have h1 := hstep 1
  have h2 := hstep 2
  have h3 := hstep 3
  have h4 := hstep 4
  have h5 := hstep 5
  have h6 := hstep 6
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  rfl

private lemma coset_sum_frob_invariance (z : E3) :
    (∑ u : F49ˣ, fibCount ((algebraMap F49 E3 (u : F49) * z ^ 7) ^ 8 + 1)) =
    (∑ u : F49ˣ, fibCount ((algebraMap F49 E3 (u : F49) * z) ^ 8 + 1)) := by
  let σ : F49ˣ ≃ F49ˣ :=
    { toFun := fun u => ⟨(u : F49) ^ 7, ((u⁻¹ : F49ˣ) : F49) ^ 7,
        by rw [← mul_pow, u.mul_inv, one_pow], by rw [← mul_pow, u.inv_mul, one_pow]⟩
      invFun := fun v => ⟨(v : F49) ^ 7, ((v⁻¹ : F49ˣ) : F49) ^ 7,
        by rw [← mul_pow, v.mul_inv, one_pow], by rw [← mul_pow, v.inv_mul, one_pow]⟩
      left_inv := fun u => by
        ext
        change ((u : F49) ^ 7) ^ 7 = u
        rw [← pow_mul]
        have h48 : (u : F49) ^ (49 - 1) = 1 := by
          rw [← card_F49]; exact FiniteField.pow_card_sub_one_eq_one (u : F49) u.ne_zero
        calc (u : F49) ^ 49 = (u : F49) ^ 48 * (u : F49) := by ring
          _ = 1 * (u : F49) := by rw [show (48 : ℕ) = 49 - 1 by norm_num, h48]
          _ = u := one_mul _
      right_inv := fun v => by
        ext
        change ((v : F49) ^ 7) ^ 7 = v
        rw [← pow_mul]
        have h48 : (v : F49) ^ (49 - 1) = 1 := by
          rw [← card_F49]; exact FiniteField.pow_card_sub_one_eq_one (v : F49) v.ne_zero
        calc (v : F49) ^ 49 = (v : F49) ^ 48 * (v : F49) := by ring
          _ = 1 * (v : F49) := by rw [show (48 : ℕ) = 49 - 1 by norm_num, h48]
          _ = v := one_mul _ }
  rw [← Fintype.sum_equiv σ _ (fun u =>
    fibCount ((algebraMap F49 E3 (u : F49) * z ^ 7) ^ 8 + 1)) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hpow7 : (algebraMap F49 E3 ((σ u : F49ˣ) : F49) * z ^ 7) ^ 8 + 1 =
      ((algebraMap F49 E3 (u : F49) * z) ^ 8 + 1) ^ 7 := by
    have hsu : ((σ u : F49ˣ) : F49) = (u : F49) ^ 7 := rfl
    rw [hsu, map_pow, ← mul_pow, ← pow_mul, mul_comm 7 8, pow_mul, add_pow_char, one_pow]
  rw [hpow7, fibCount_pow_seven]

private lemma cosetContrib6_frob (v : V6) :
    cosetContrib6 (frob6 v) = cosetContrib6 v := by
  rw [← cosetContrib6_spec, ← cosetContrib6_spec, ofV6_frob]
  exact coset_sum_frob_invariance (ofV6 v)

private lemma cosetContrib6_frob_iter (k : ℕ) (v : V6) :
    cosetContrib6 (frob6^[k] v) = cosetContrib6 v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', cosetContrib6_frob, ih]

private def eNz3 : (F49ˣ × ((F49 × F49) ⊕ (F49 ⊕ Unit))) ≃ {x : E3 // x ≠ 0} :=
  { toFun := fun
      | (u, Sum.inl (b, c)) => ⟨algebraMap F49 E3 (u : F49) * (1 + algebraMap F49 E3 b * T + algebraMap F49 E3 c * T ^ 2), by
          intro h0
          have hz : equivE3 (u, u * b, u * c) = 0 := by
            rw [equivE3_apply]
            linear_combination h0 - (by rw [map_mul, map_mul]; ring :
              algebraMap F49 E3 (u : F49) * (1 + algebraMap F49 E3 b * T + algebraMap F49 E3 c * T ^ 2) =
              algebraMap F49 E3 (u : F49) + algebraMap F49 E3 ((u : F49) * b) * T + algebraMap F49 E3 ((u : F49) * c) * T ^ 2)
          have hp : ((u : F49), (u : F49) * b, (u : F49) * c) = (0, 0, 0) :=
            equivE3.injective (hz.trans (by rw [equivE3_apply]; simp))
          exact u.ne_zero (Prod.mk.inj hp).1⟩
      | (u, Sum.inr (Sum.inl c)) => ⟨algebraMap F49 E3 (u : F49) * (T + algebraMap F49 E3 c * T ^ 2), by
          intro h0
          have hz : equivE3 (0, u, u * c) = 0 := by
            rw [equivE3_apply, map_zero, zero_add]
            have heq : algebraMap F49 E3 (u : F49) * (T + algebraMap F49 E3 c * T ^ 2) =
                algebraMap F49 E3 (u : F49) * T + algebraMap F49 E3 ((u : F49) * c) * T ^ 2 := by
              rw [map_mul]; ring
            linear_combination h0 - heq
          have hp : ((0 : F49), (u : F49), (u : F49) * c) = (0, 0, 0) :=
            equivE3.injective (hz.trans (by rw [equivE3_apply]; simp))
          exact u.ne_zero (Prod.mk.inj (Prod.mk.inj hp).2).1⟩
      | (u, Sum.inr (Sum.inr ())) => ⟨algebraMap F49 E3 (u : F49) * T ^ 2, by
          intro h0
          have hz : equivE3 (0, 0, u) = 0 := by
            rw [equivE3_apply]; simpa using h0
          have hp : ((0 : F49), (0 : F49), (u : F49)) = (0, 0, 0) :=
            equivE3.injective (hz.trans (by rw [equivE3_apply]; simp))
          exact u.ne_zero (Prod.mk.inj (Prod.mk.inj hp).2).2⟩
    invFun := fun ⟨x, hx⟩ =>
      let p := equivE3.symm x
      if hp1 : p.1 ≠ 0 then
        (Units.mk0 p.1 hp1, Sum.inl (p.2.1 / p.1, p.2.2 / p.1))
      else if hp2 : p.2.1 ≠ 0 then
        (Units.mk0 p.2.1 hp2, Sum.inr (Sum.inl (p.2.2 / p.2.1)))
      else
        have hp3 : p.2.2 ≠ 0 := by
          intro h3
          apply hx
          rw [← equivE3.apply_symm_apply x]
          change equivE3 p = 0
          have h1 : p.1 = 0 := not_not.mp hp1
          have h2 : p.2.1 = 0 := not_not.mp hp2
          have : p = (0, 0, 0) := Prod.ext h1 (Prod.ext h2 h3)
          rw [this, equivE3_apply]; simp
        (Units.mk0 p.2.2 hp3, Sum.inr (Sum.inr ()))
    left_inv := fun
      | (u, Sum.inl (b, c)) => by
          dsimp only
          have heq : equivE3.symm (algebraMap F49 E3 (u : F49) * (1 + algebraMap F49 E3 b * T + algebraMap F49 E3 c * T ^ 2)) =
              ((u : F49), (u : F49) * b, (u : F49) * c) := by
            apply equivE3.injective
            rw [equivE3.apply_symm_apply, equivE3_apply, map_mul, map_mul]
            ring
          simp only [heq]
          simp [u.ne_zero]
      | (u, Sum.inr (Sum.inl c)) => by
          dsimp only
          have heq : equivE3.symm (algebraMap F49 E3 (u : F49) * (T + algebraMap F49 E3 c * T ^ 2)) =
              (0, (u : F49), (u : F49) * c) := by
            apply equivE3.injective
            rw [equivE3.apply_symm_apply, equivE3_apply, map_mul]
            simp only [map_zero, zero_add]
            ring
          simp only [heq]
          simp [u.ne_zero]
      | (u, Sum.inr (Sum.inr ())) => by
          dsimp only
          have heq : equivE3.symm (algebraMap F49 E3 (u : F49) * T ^ 2) = (0, 0, (u : F49)) := by
            apply equivE3.injective
            rw [equivE3.apply_symm_apply, equivE3_apply]
            simp
          simp only [heq]
          simp
    right_inv := fun s => by
      dsimp only
      have hs : algebraMap F49 E3 (equivE3.symm s.1).1 +
          algebraMap F49 E3 (equivE3.symm s.1).2.1 * T +
          algebraMap F49 E3 (equivE3.symm s.1).2.2 * T ^ 2 = s.1 := by
        rw [← equivE3_apply]; exact equivE3.apply_symm_apply s.1
      split_ifs with hp1 hp2
      · refine Subtype.ext ?_
        dsimp only
        simp only [Units.val_mk0]
        calc
          algebraMap F49 E3 (equivE3.symm s.1).1 *
              (1 + algebraMap F49 E3 ((equivE3.symm s.1).2.1 / (equivE3.symm s.1).1) * T +
                algebraMap F49 E3 ((equivE3.symm s.1).2.2 / (equivE3.symm s.1).1) * T ^ 2)
            = algebraMap F49 E3 (equivE3.symm s.1).1 +
                algebraMap F49 E3 (equivE3.symm s.1).2.1 * T +
                algebraMap F49 E3 (equivE3.symm s.1).2.2 * T ^ 2 := by
                rw [mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
                  mul_div_cancel₀ _ hp1, mul_div_cancel₀ _ hp1]
          _ = s.1 := hs
      · refine Subtype.ext ?_
        dsimp only
        have hp1z : (equivE3.symm s.1).1 = 0 := not_not.mp hp1
        simp only [Units.val_mk0]
        calc
          algebraMap F49 E3 (equivE3.symm s.1).2.1 *
              (T + algebraMap F49 E3 ((equivE3.symm s.1).2.2 / (equivE3.symm s.1).2.1) * T ^ 2)
            = algebraMap F49 E3 (equivE3.symm s.1).1 +
                algebraMap F49 E3 (equivE3.symm s.1).2.1 * T +
                algebraMap F49 E3 (equivE3.symm s.1).2.2 * T ^ 2 := by
                rw [hp1z, map_zero, zero_add, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hp2]
          _ = s.1 := hs
      · refine Subtype.ext ?_
        dsimp only
        have hp1z : (equivE3.symm s.1).1 = 0 := not_not.mp hp1
        have hp2z : (equivE3.symm s.1).2.1 = 0 := not_not.mp hp2
        simp only [Units.val_mk0]
        calc
          algebraMap F49 E3 (equivE3.symm s.1).2.2 * T ^ 2
            = algebraMap F49 E3 (equivE3.symm s.1).1 +
                algebraMap F49 E3 (equivE3.symm s.1).2.1 * T +
                algebraMap F49 E3 (equivE3.symm s.1).2.2 * T ^ 2 := by
                rw [hp1z, hp2z, map_zero, zero_add, zero_mul, zero_add]
          _ = s.1 := hs }

private lemma e3_hsplit_b0 :
    (∑ p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7),
      cosetContrib6 ⟨1, p.1.1.val, p.2.1.val, 0, p.1.2.val, p.2.2.val⟩) =
    (∑ q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩) +
    (∑ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, 0, q.2.1.val, 0, q.1.1.val, q.2.2.val⟩) +
    (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 0, c1⟩) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun b0 : Fin 7 => ∑ b1 : Fin 7, ∑ c : Fin 7 × Fin 7,
    cosetContrib6 ⟨1, b0.val, c.1.val, 0, b1.val, c.2.val⟩) (0 : Fin 7)]
  have hb0z : (∑ b1 : Fin 7, ∑ c : Fin 7 × Fin 7,
      cosetContrib6 ⟨1, (0 : Fin 7).val, c.1.val, 0, b1.val, c.2.val⟩) =
      (∑ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7,
        cosetContrib6 ⟨1, 0, q.2.1.val, 0, q.1.1.val, q.2.2.val⟩) +
      (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 0, c1⟩) := by
    simp only [Fin.val_zero]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun b1 : Fin 7 => ∑ c : Fin 7 × Fin 7,
      cosetContrib6 ⟨1, 0, c.1.val, 0, b1.val, c.2.val⟩) (0 : Fin 7)]
    rw [add_comm]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · simp_rw [Fintype.sum_prod_type]
    · exact sum_fin7_prod (fun c0 c1 => cosetContrib6 ⟨1, 0, c0, 0, 0, c1⟩)
  have hb0nz : (∑ b0 : {b0 : Fin 7 // b0 ≠ 0}, ∑ b1 : Fin 7, ∑ c : Fin 7 × Fin 7,
      cosetContrib6 ⟨1, b0.1.val, c.1.val, 0, b1.val, c.2.val⟩) =
      (∑ q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7,
        cosetContrib6 ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩) := by
    rw [Fintype.sum_prod_type]; dsimp only
    refine Finset.sum_congr rfl fun b0 _ => ?_
    simp_rw [Fintype.sum_prod_type]
  rw [hb0nz, hb0z, add_comm (∑ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7, _), add_assoc]
  ring

private lemma e3_hf1 :
    (∑ q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩) =
    6 * (e3Slice 0 + e3Slice 1 + e3Slice 2 + e3Slice 3 + e3Slice 4 + e3Slice 5 + e3Slice 6) := by
  let efrob : (Fin 6 × Fin 7 × Fin 7 × Fin 7) ≃ ({b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7) :=
    ⟨frobFwd, frobInv, frob_left_inv, frob_right_inv⟩
  rw [← Fintype.sum_equiv efrob
    (fun p : Fin 6 × Fin 7 × Fin 7 × Fin 7 =>
      cosetContrib6 (frob6^[p.1.val] ⟨1, 1, p.2.2.1.val, 0, p.2.1.val, p.2.2.2.val⟩))
    (fun q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7 =>
      cosetContrib6 ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩)
    (fun ⟨k, b1, c0, c1⟩ => by
      refine congrArg cosetContrib6 ?_
      fin_cases k <;>
        simp [efrob, frobFwd, mod7Fin, frob6, Nat.mod_eq_of_lt b1.isLt,
          Nat.mod_eq_of_lt c0.isLt, Nat.mod_eq_of_lt c1.isLt])]
  have hcongr : (∑ p : Fin 6 × Fin 7 × Fin 7 × Fin 7,
      cosetContrib6 (frob6^[p.1.val] ⟨1, 1, p.2.2.1.val, 0, p.2.1.val, p.2.2.2.val⟩)) =
      ∑ k : Fin 6, ∑ b1 : Fin 7, ∑ c0 : Fin 7, ∑ c1 : Fin 7,
        cosetContrib6 ⟨1, 1, c0.val, 0, b1.val, c1.val⟩ := by
    rw [Fintype.sum_prod_type]; dsimp only
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun c0 _ =>
      Finset.sum_congr rfl fun c1 _ => cosetContrib6_frob_iter k.val _
  rw [hcongr, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  refine congrArg (6 * ·) ?_
  have hinner : ∀ b1 : Fin 7, (∑ c0 : Fin 7, ∑ c1 : Fin 7,
      cosetContrib6 ⟨1, 1, c0.val, 0, b1.val, c1.val⟩) = e3Slice b1.val := fun b1 => by
    exact sum_fin7_curried (fun c0 c1 => cosetContrib6 ⟨1, 1, c0, 0, b1.val, c1⟩)
  simp_rw [hinner]
  rw [Fin.sum_univ_seven]
  rfl

private lemma e3_hf2 :
    (∑ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, 0, q.2.1.val, 0, q.1.1.val, q.2.2.val⟩) =
    3 * ((sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 1, c1⟩) +
      (sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨1, 0, c0, 0, 3, c1⟩)) := by
  let efrob2 : (Fin 3 × Bool × Fin 7 × Fin 7) ≃ ({b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7) :=
    ⟨frob2Fwd, frob2Inv, frob2_left_inv, frob2_right_inv⟩
  rw [← Fintype.sum_equiv efrob2
    (fun p : Fin 3 × Bool × Fin 7 × Fin 7 =>
      cosetContrib6 (frob6^[2 * p.1.val] ⟨1, 0, p.2.2.1.val, 0, if p.2.1 then 1 else 3, p.2.2.2.val⟩))
    (fun q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7 =>
      cosetContrib6 ⟨1, 0, q.2.1.val, 0, q.1.1.val, q.2.2.val⟩)
    (fun ⟨k, flag, c0, c1⟩ => by
      refine congrArg cosetContrib6 ?_
      fin_cases k <;> cases flag <;>
        simp [efrob2, frob2Fwd, mod7Fin, frob6, Nat.mod_eq_of_lt c0.isLt, Nat.mod_eq_of_lt c1.isLt])]
  have hcongr : (∑ p : Fin 3 × Bool × Fin 7 × Fin 7,
      cosetContrib6 (frob6^[2 * p.1.val] ⟨1, 0, p.2.2.1.val, 0, if p.2.1 then 1 else 3, p.2.2.2.val⟩)) =
      ∑ k : Fin 3, ∑ flag : Bool, ∑ c0 : Fin 7, ∑ c1 : Fin 7,
        cosetContrib6 ⟨1, 0, c0.val, 0, if flag then 1 else 3, c1.val⟩ := by
    rw [Fintype.sum_prod_type]; dsimp only
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun flag _ => Finset.sum_congr rfl fun c0 _ =>
      Finset.sum_congr rfl fun c1 _ => cosetContrib6_frob_iter (2 * k.val) _
  rw [hcongr, Finset.sum_const, Finset.card_fin, smul_eq_mul, Fintype.sum_bool]
  refine congrArg (3 * ·) ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact sum_fin7_curried (fun c0 c1 => cosetContrib6 ⟨1, 0, c0, 0, 1, c1⟩)
  · exact sum_fin7_curried (fun c0 c1 => cosetContrib6 ⟨1, 0, c0, 0, 3, c1⟩)

private lemma e3_hf1_val :
    (∑ q : {b0 : Fin 7 // b0 ≠ 0} × Fin 7 × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, q.1.1.val, q.2.2.1.val, 0, q.2.1.val, q.2.2.2.val⟩) = 96672 := by
  rw [e3_hf1, e3_s0, e3_s1, e3_s2, e3_s3, e3_s4, e3_s5, e3_s6]

private lemma e3_hf2_val :
    (∑ q : {b1 : Fin 7 // b1 ≠ 0} × Fin 7 × Fin 7,
      cosetContrib6 ⟨1, 0, q.2.1.val, 0, q.1.1.val, q.2.2.val⟩) = 17472 := by
  rw [e3_hf2, e3_hb1, e3_hb3]

private lemma e3_sum_arith :
    2 + (2 + ((∑ p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7),
        cosetContrib6 ⟨1, p.1.1.val, p.2.1.val, 0, p.1.2.val, p.2.2.val⟩) +
      ((sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨0, 1, c0, 0, 0, c1⟩) +
        cosetContrib6 ⟨0, 0, 1, 0, 0, 0⟩))) = 119708 := by
  rw [e3_hsplit_b0, e3_hf1_val, e3_hf2_val, e3_hbz, e3_h01, e3_h001]

private noncomputable def e3f1 (u : F49ˣ) (bc : F49 × F49) : ℕ :=
  fibCount ((algebraMap F49 E3 (u : F49) * (1 + algebraMap F49 E3 bc.1 * T + algebraMap F49 E3 bc.2 * T ^ 2)) ^ 8 + 1)

private noncomputable def e3f2 (u : F49ˣ) (c : F49) : ℕ :=
  fibCount ((algebraMap F49 E3 (u : F49) * (T + algebraMap F49 E3 c * T ^ 2)) ^ 8 + 1)

private noncomputable def e3f3 (u : F49ˣ) : ℕ :=
  fibCount ((algebraMap F49 E3 (u : F49) * T ^ 2) ^ 8 + 1)

private lemma e3_h001_sum :
    (∑ u : F49ˣ, e3f3 u) =
    cosetContrib6 ⟨0, 0, 1, 0, 0, 0⟩ := by
  unfold e3f3
  have hv : ofV6 ⟨0, 0, 1, 0, 0, 0⟩ = T ^ 2 := by unfold ofV6; simp
  rw [← hv]; exact cosetContrib6_spec _

private lemma e3_h01_sum :
    (∑ c : F49, ∑ u : F49ˣ, e3f2 u c) =
    sum7 fun c0 => sum7 fun c1 => cosetContrib6 ⟨0, 1, c0, 0, 0, c1⟩ := by
  unfold e3f2
  rw [Fintype.sum_equiv equivF49.symm
    (fun c : F49 => ∑ u : F49ˣ,
      fibCount ((algebraMap F49 E3 (u : F49) * (T + algebraMap F49 E3 c * T ^ 2)) ^ 8 + 1))
    (fun p : Fin 7 × Fin 7 => cosetContrib6 ⟨0, 1, p.1.val, 0, 0, p.2.val⟩)
    (fun c => ?_)]
  · exact sum_fin7_prod (fun c0 c1 => cosetContrib6 ⟨0, 1, c0, 0, 0, c1⟩)
  · have hv : ofV6 ⟨0, 1, (equivF49.symm c).1.val, 0, 0, (equivF49.symm c).2.val⟩ =
        T + algebraMap F49 E3 c * T ^ 2 := by
      rw [ofV6_eq_equivE3, equivE3_apply]
      have hc : ofV2 ⟨(equivF49.symm c).1.val, (equivF49.symm c).2.val⟩ = c := by
        rw [← equivF49_apply]; exact equivF49.apply_symm_apply c
      have h00 : ofV2 ⟨0, 0⟩ = 0 := by unfold ofV2; simp
      have h10 : ofV2 ⟨1, 0⟩ = 1 := by unfold ofV2; simp
      rw [h00, h10, hc]; simp
    rw [← hv]; exact cosetContrib6_spec _

private lemma e3_h1bc_sum :
    (∑ bc : F49 × F49, ∑ u : F49ˣ, e3f1 u bc) =
    ∑ p : (Fin 7 × Fin 7) × (Fin 7 × Fin 7),
      cosetContrib6 ⟨1, p.1.1.val, p.2.1.val, 0, p.1.2.val, p.2.2.val⟩ := by
  unfold e3f1
  let eBC : (F49 × F49) ≃ (Fin 7 × Fin 7) × (Fin 7 × Fin 7) :=
    Equiv.prodCongr equivF49.symm equivF49.symm
  refine Fintype.sum_equiv eBC _ _ (fun ⟨b, c⟩ => ?_)
  have hv : ofV6 ⟨1, (equivF49.symm b).1.val, (equivF49.symm c).1.val, 0,
      (equivF49.symm b).2.val, (equivF49.symm c).2.val⟩ =
      1 + algebraMap F49 E3 b * T + algebraMap F49 E3 c * T ^ 2 := by
    rw [ofV6_eq_equivE3, equivE3_apply]
    have hb : ofV2 ⟨(equivF49.symm b).1.val, (equivF49.symm b).2.val⟩ = b := by
      rw [← equivF49_apply]; exact equivF49.apply_symm_apply b
    have hc : ofV2 ⟨(equivF49.symm c).1.val, (equivF49.symm c).2.val⟩ = c := by
      rw [← equivF49_apply]; exact equivF49.apply_symm_apply c
    have h10 : ofV2 ⟨1, 0⟩ = 1 := by unfold ofV2; simp
    rw [h10, hb, hc]; simp
  rw [← hv]
  exact cosetContrib6_spec _

private lemma pointCount_E3_step1 :
    OMA.S_arxiv_2508_16885.pointCount F49 E3 (X ^ 8 + 1) =
    2 + (2 + ∑ x : {x : E3 // x ≠ 0}, fibCount (x.1 ^ 8 + 1)) := by
  unfold OMA.S_arxiv_2508_16885.pointCount
  have hdeg : (X ^ 8 + 1 : F49[X]).natDegree = 8 := by compute_degree!
  have hlc : (X ^ 8 + 1 : F49[X]).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp
  rw [hdeg, if_neg (by decide), hlc, map_one, card_inf_pts_one]
  have hmap : ((X ^ 8 + 1 : F49[X]).map (algebraMap F49 E3)) = X ^ 8 + 1 := by simp
  rw [hmap]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  rw [card_affine_curve_sum (fun x : E3 => x ^ 8 + 1)]
  have hsplit0 : ∑ x : E3, fibCount (x ^ 8 + 1) =
      2 + ∑ x : {x : E3 // x ≠ 0}, fibCount (x.1 ^ 8 + 1) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun x : E3 => fibCount (x ^ 8 + 1)) 0]
    simp [fibCount_one]
  rw [hsplit0, add_comm _ 2]

private lemma sum_prod_triple {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
    (f₁ : α → β₁ → ℕ) (f₂ : α → β₂ → ℕ) (f₃ : α → ℕ) :
    (∑ s : α × (β₁ ⊕ (β₂ ⊕ Unit)),
      Sum.elim (f₁ s.1) (Sum.elim (f₂ s.1) (fun _ => f₃ s.1)) s.2) =
    (∑ b₁ : β₁, ∑ a : α, f₁ a b₁) +
      ((∑ b₂ : β₂, ∑ a : α, f₂ a b₂) + (∑ a : α, f₃ a)) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_sum_type, Fintype.sum_sum_type,
    show (Finset.univ : Finset Unit) = {()} from rfl, Finset.sum_singleton]
  refine congrArg₂ HAdd.hAdd ?_ (congrArg₂ HAdd.hAdd ?_ ?_)
  · exact Fintype.sum_congr _ _ fun b₁ => Fintype.sum_congr _ _ fun a => rfl
  · exact Fintype.sum_congr _ _ fun b₂ => Fintype.sum_congr _ _ fun a => rfl
  · exact Fintype.sum_congr _ _ fun a => rfl

private lemma pointCount_E3_step2a :
    (∑ x : {x : E3 // x ≠ 0}, fibCount (x.1 ^ 8 + 1)) =
    ∑ s : F49ˣ × ((F49 × F49) ⊕ (F49 ⊕ Unit)),
      Sum.elim (e3f1 s.1) (Sum.elim (e3f2 s.1) (fun _ => e3f3 s.1)) s.2 := by
  exact (Fintype.sum_equiv eNz3 _ _ (fun ⟨u, t⟩ => by rcases t with ⟨b, c⟩ | c | ⟨⟩ <;> rfl)).symm

private lemma pointCount_E3_step2b :
    (∑ s : F49ˣ × ((F49 × F49) ⊕ (F49 ⊕ Unit)),
      Sum.elim (e3f1 s.1) (Sum.elim (e3f2 s.1) (fun _ => e3f3 s.1)) s.2) =
    (∑ bc : F49 × F49, ∑ u : F49ˣ, e3f1 u bc) +
    ((∑ c : F49, ∑ u : F49ˣ, e3f2 u c) +
    (∑ u : F49ˣ, e3f3 u)) := by
  exact sum_prod_triple e3f1 e3f2 e3f3

private lemma pointCount_E3_eq :
    OMA.S_arxiv_2508_16885.pointCount F49 E3 (X ^ 8 + 1) = 119708 := by
  rw [pointCount_E3_step1, pointCount_E3_step2a, pointCount_E3_step2b,
    e3_h1bc_sum, e3_h01_sum, e3_h001_sum]
  exact e3_sum_arith

end

end Disproof2508

open Disproof2508 Polynomial Complex
open scoped ComplexConjugate

/-- Refutes the conjectured obstruction N.3.0.1 using the smooth genus-3 curve `y^2 = x^8 + 1`
over `F_49` (`p = 7, r = 2, e = 1`), where `w = (-7, -7, -7)` and `a = (14, 14, 14)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2508_16885.main) := by
  intro hmain
  have hspec := hmain F49 E2 E3 7 2 1 (by decide) (by decide) (by decide) (by decide)
    natCard_F49 (by rw [natCard_E2, natCard_F49]) (by rw [natCard_E3, natCard_F49])
    (X ^ 8 + 1 : F49[X])
    (by
      rw [Polynomial.Separable]
      refine ⟨1, -X, ?_⟩
      have hderiv : Polynomial.derivative (X ^ 8 + 1 : F49[X]) = 8 * X ^ 7 := by
        simp
        rw [map_ofNat C 7]
        norm_num
      have h8 : (8 : F49[X]) = 1 := by
        have h7 : (7 : F49) = 0 := CharP.cast_eq_zero F49 7
        have h8f : (8 : F49) = 1 := by linear_combination h7
        rw [← map_ofNat C 8, h8f, map_one]
      rw [hderiv, h8]
      ring)
    (Or.inr (by compute_degree!))
    (fun _ => (-7 : ℂ))
    (fun _ => by rw [natCard_F49, Complex.normSq_apply]; norm_num)
    (by
      rw [natCard_F49, pointCount_F49_eq]
      simp only [OMA.S_arxiv_2508_16885.powerSum, map_neg, map_ofNat]
      norm_num)
    (by
      rw [natCard_F49, pointCount_E2_eq]
      simp only [OMA.S_arxiv_2508_16885.powerSum, map_neg, map_ofNat]
      norm_num)
    (by
      rw [natCard_F49, pointCount_E3_eq]
      simp only [OMA.S_arxiv_2508_16885.powerSum, map_neg, map_ofNat]
      norm_num)
    (fun _ => (14 : ℤ))
    (fun _ _ _ => le_rfl)
    (fun _ => by simp only [pow_one, map_neg, map_ofNat]; norm_num)
    (fun _ => ⟨2, by norm_num⟩)
  exact hspec (Or.inr ⟨rfl, rfl⟩)
