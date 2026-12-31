import Projective157_Base
import SkewMagma_Algebra

/-
  SkewMagma_F157.lean
  Мост между косой магмой `⋆_ε` и полем проективного порядка `N(12) = 157`.
  Pure Lean 4 (Init only, zero Mathlib, complete proofs).
-/

set_option maxRecDepth 200000

namespace MagmaProjective.F157

open Projective157

def projShell (q : Nat) : Nat :=
  q * q + q + 1

theorem shell12_and_cyclotomic :
    projShell 12 = P ∧
    1 + omega + powMod omega 2 = P ∧
    (1 + omega + powMod omega 2) % P = 0 := by
  decide

def modP (x : Int) : Nat :=
  (x % (P : Int)).toNat

def skewOpF157 (ε : Int) (a b : Nat) : Nat :=
  modP (MagmaProjective.skewOp ε (a : Int) (b : Int))

theorem skewOpF157_split (ε : Int) (a b : Nat) :
    skewOpF157 ε a b =
      modP (MagmaProjective.symPart (a : Int) (b : Int) +
            MagmaProjective.skewPart ε (a : Int) (b : Int)) := by
  unfold skewOpF157
  have h := (MagmaProjective.skewOp_canonical_split ε (a : Int) (b : Int)).1
  rw [h]

def poleL : Nat := 12
def poleR : Nat := 145

theorem skewF157_poles_all_check :
    (List.range P).all (fun b => skewOpF157 12 poleL b == 144) = true ∧
    (List.range P).all (fun a => skewOpF157 12 a poleR == 144) = true := by
  decide

theorem skewF157_poles_close_in_H3 :
    (∀ b : Nat, b 
      !(List.range P).all (fun x =>
        (skewOpF157 12 e x == x) && (skewOpF157 12 x e == x))) = true := by
  decide

theorem skewF157_singer_obstruction :
    P - 1 = 12 * 13 ∧
    12 % 3 = 0 ∧
    13 % 3 = 1 ∧
    h12.elem 144 = true ∧
    h13.elem 144 = false := by
  decide

end MagmaProjective.F157
