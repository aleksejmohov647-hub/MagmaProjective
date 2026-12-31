import Projective157_Base
import SkewMagma_Algebra

/-
  SkewMagma_F157_Part1.lean
  Мост между косой магмой `⋆_ε` и полем проективного порядка `N(12) = 157` (Часть 1 из 2).
  Pure Lean 4 (Init only, zero Mathlib, complete formal proofs).

  Основные результаты:
  1. Проективная оболочка `N(12) = 12² + 12 + 1 = 157` и круговое замыкание
     `1 + ω + ω² = 157 ≡ 0 (mod 157)` при `ω = 12`.
  2. Точная согласованность операции `skewOpF157` с каноническим расщеплением `S + A_ε`.
  3. Алгебраическое доказательство замыкания константных полюсов `p_L = 12` и `p_R = 145`
     в `H₃ = {1, 12, 144}` для всех `a, b : Nat` (без перебора списков).
-/

namespace MagmaProjective

open Projective157

/-! ==========================================================================
    I. ПРОЕКТИВНАЯ ОБОЛОЧКА `N(12) = 157` И КРУГОВОЕ УРАВНЕНИЕ `1 + ω + ω² = 157`
    ========================================================================== -/

/-- Размер проективной оболочки порядка `q` в натуральных числах: `N(q) = q² + q + 1`. -/
def projShell (q : Nat) : Nat :=
  q * q + q + 1

/-- Согласованность `projShell : Nat → Nat` с полиномом `projPoints : Int → Int` из ядра. -/
theorem projShell_eq_projPoints (q : Nat) :
    (projShell q : Int) = projPoints (q : Int) := by
  unfold projShell projPoints
  rw [Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul]
  rfl

/-- Теорема 1.1 (Проективный порядок `q = 12` и круговое тождество в `𝔽₁₅₇`):
    1) `N(12) = 157 = P`.
    2) `1 + ω + ω² = 157`, т.е. `ω² + ω + 1 ≡ 0 (mod 157)`. -/
theorem shell12_and_cyclotomic :
    projShell 12 = P ∧
    1 + omega + powMod omega 2 = P ∧
    (1 + omega + powMod omega 2) % P = 0 := by
  decide

/-! ==========================================================================
    II. ОПЕРАЦИЯ КОСОЙ МАГМЫ В `𝔽₁₅₇` И ЗАМЫКАНИЕ ПОЛЮСОВ В `H₃ = {1, 12, 144}`
    ========================================================================== -/

/-- Приведение целого числа по модулю `P = 157` в канонический представитель `{0, ..., 156}`. -/
def modP (x : Int) : Nat :=
  (x % (P : Int)).toNat

/-- Операция косой магмы в `𝔽₁₅₇` с параметром кручения `ε : Int`:
    `a ⋆_ε b = (a * b + ε * (a - b)) mod 157`. -/
def skewOpF157 (ε : Int) (a b : Nat) : Nat :=
  modP (skewOp ε (a : Int) (b : Int))

/-- Теорема 2.1 (Точная согласованность редукции `mod 157` с алгебраическим ядром):
    Вычисление в `𝔽₁₅₇` совпадает с каноническим расщеплением
    `S(a, b) + A_ε(a, b) (mod 157)`. -/
theorem skewOpF157_split (ε : Int) (a b : Nat) :
    skewOpF157 ε a b =
      modP (symPart (a : Int) (b : Int) + skewPart ε (a : Int) (b : Int)) := by
  unfold skewOpF157
  have h := (skewOp_canonical_split ε (a : Int) (b : Int)).1
  rw [h]

/-- Левый полюс кручения `ω = 12`: `p_L = 12`. -/
def poleL : Nat := 12

/-- Правый полюс кручения `ω = 12`: `p_R = -12 ≡ 145 (mod 157)`. -/
def poleR : Nat := 145

/-- Свойство `modP` на каноническом интервале `0 ≤ k < 157`. -/
theorem modP_of_lt (k : Nat) (hk : k < P) : modP (k : Int) = k := by
  unfold modP P at hk ⊢
  have hmod : ((k : Int) % (157 : Int)) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  rfl

/-- Инвариантность `modP` при сдвиге на кратное `P = 157`. -/
theorem modP_add_mul_P (x k : Int) : modP (x + (P : Int) * k) = modP x := by
  unfold modP
  rw [Int.add_mul_emod_self_left]

/-- Теорема 2.2 (Замыкание константных полюсов в `H₃ = {1, 12, 144}`):
    При кручении `ε = 12`:
    1) Левый полюс `12` переводит любой элемент `b : Nat` в `144 = ω² ∈ H₃`.
    2) Правый полюс `145` переводит любой элемент `a : Nat` в `144 = ω² ∈ H₃`.
    3) Оба полюса имеют квадрат `144 ∈ H₃`, замыкающий мультипликативный 3-цикл `1 → 12 → 144 → 1`. -/
theorem skewF157_poles_close_in_H3 :
    (∀ b : Nat, skewOpF157 12 poleL b = 144) ∧
    (∀ a : Nat, skewOpF157 12 a poleR = 144) ∧
    Projective157.mul poleL poleL = 144 ∧
    Projective157.mul poleR poleR = 144 ∧
    h3.elem 144 = true ∧
    Projective157.mul 144 12 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold skewOpF157 poleL
    have hcast : ((12 : Nat) : Int) = (12 : Int) := rfl
    have h144 : (12 : Int) * 12 = ((144 : Nat) : Int) := rfl
    rw [hcast]
    have hpole := (skew_constant_poles_bifurcation 12 (12 : Int) (b : Int)).1
    rw [hpole, h144]
    exact modP_of_lt 144 (by decide)
  · intro a
    unfold skewOpF157 poleR
    have hcast : ((145 : Nat) : Int) = (-12 : Int) + (P : Int) * 1 := by decide
    have h144 : (12 : Int) * 12 = ((144 : Nat) : Int) := rfl
    have hshift : skewOp 12 (a : Int) ((-12 : Int) + (P : Int) * 1) =
        skewOp 12 (a : Int) (-12 : Int) + (P : Int) * ((a : Int) - 12) := by
      unfold skewOp P
      have hm1 : (a : Int) * (-12 + (157 : Int) * 1) = (a : Int) * (-12) + (157 : Int) * (a : Int) := by
        rw [Int.mul_add, Int.mul_one, Int.mul_comm (a : Int) 157]
      have hm2 : (12 : Int) * ((a : Int) - (-12 + (157 : Int) * 1)) =
          (12 : Int) * ((a : Int) - (-12)) + (157 : Int) * (-12) := by
        have hs : (a : Int) - (-12 + (157 : Int) * 1) = ((a : Int) - (-12)) - (157 : Int) := by omega
        rw [hs, Int.mul_sub, Int.mul_comm 12 157]
        omega
      have hm3 : (157 : Int) * ((a : Int) - 12) = (157 : Int) * (a : Int) + (157 : Int) * (-12) := by
        rw [Int.mul_sub]
        omega
      rw [hm1, hm2, hm3]
      omega
    rw [hcast, hshift, modP_add_mul_P]
    have hpole := (skew_constant_poles_bifurcation 12 (a : Int) (-12 : Int)).2.1
    rw [hpole, h144]
    exact modP_of_lt 144 (by decide)
  · decide

end MagmaProjective
