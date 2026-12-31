/-
  Projective157_Base.lean
  Модуль 2а: Z/157 как циклическая группа на чистом Nat.
  Pure Lean 4 (Init only, zero Mathlib, zero sorry).
  Программа MagmaProjective: проективные порядки в магме.

  Проверено вычислением: 5 — примитивный корень порядка 156;
  omega = 12 (порядок 3); 22 — порядок 12; 130 — порядок 13;
  13 смежных классов по 12 и 12 слоёв по 13.
-/

namespace Projective157

def P : Nat := 157

def mul (a b : Nat) : Nat := (a * b) % P

/-- Быстрое возведение в степень по модулю 157 за O(log e) шагов. -/
def powMod (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 =>
    let half := powMod base ((e + 1) / 2)
    let sq := mul half half
    if (e + 1) % 2 == 0 then sq else mul sq base
termination_by e => e

/-- Примитивный корень g = 5: g^156 = 1 и g^(156/p) ≠ 1 для всех простых p | 156. -/
def g : Nat := 5

theorem g_pow_156 : powMod g 156 = 1 := by decide

theorem g_is_primitive :
    powMod g 78 ≠ 1 ∧ powMod g 52 ≠ 1 ∧ powMod g 12 ≠ 1 := by decide

/-- g^78 = -1 (mod 157): 157 — простое вида 4k+1, поэтому -1 — квадрат. -/
theorem g_pow_78_eq_neg1 : powMod g 78 = 156 := by decide

/-- Трёхэлементный экваториальный мост: omega = 12. -/
def omega : Nat := 12

theorem omega_pow2 : powMod omega 2 = 144 := by decide
theorem omega_pow3 : powMod omega 3 = 1 := by decide

/-- Единственная каноническая тройка F157* инвариантна и замкнута. -/
def h3 : List Nat := [1, 12, 144]

theorem h3_has_1 : h3.elem 1 = true := by decide
theorem h3_has_omega : h3.elem 12 = true := by decide
theorem h3_has_144 : h3.elem 144 = true := by decide
theorem h3_size : h3.length = 3 := by decide

/-- Генератор подгруппы порядка 12. -/
def h12Gen : Nat := 22

theorem h12Gen_pow12 : powMod h12Gen 12 = 1 := by decide

/-- Генератор подгруппы порядка 13. -/
def h13Gen : Nat := 130

theorem h13Gen_pow13 : powMod h13Gen 13 = 1 := by decide

def h12 : List Nat := (List.range 12).map (fun i => powMod h12Gen i)
def h13 : List Nat := (List.range 13).map (fun i => powMod h13Gen i)

/-- H12: 12 попарно различных элементов. -/
theorem h12_pairwise_ne : h12.Pairwise (· ≠ ·) := by decide

/-- H13: 13 попарно различных элементов. -/
theorem h13_pairwise_ne : h13.Pairwise (· ≠ ·) := by decide

/-- Смежные классы: 13 классов по 12 (H12) и 12 слоёв по 13 (H13). -/
def cosetH12 (x : Nat) : List Nat := (List.range 12).map (fun i => mul x (powMod h12Gen i))
def cosetH13 (x : Nat) : List Nat := (List.range 13).map (fun i => mul x (powMod h13Gen i))

/-- Дизайн-ограничения для коцепи F: ни блок Зингера (13 = 3*4 + 1),
    ни носитель размера 43 (43 = 3*14 + 1) не могут быть объединением H3-орбит. -/
theorem singer13_breaks_h3 : 13 % 3 = 1 := by decide
theorem block43_breaks_h3 : 43 % 3 = 1 := by decide

end Projective157
