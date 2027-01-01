------------------------------------------------------------------------------
-- === [MAGMA-CLIFFORD UNIFIED BRIDGE: ЧАСТЬ 1/2 НАЧАЛО] ===
/-
  Magma_Clifford_Bridge.lean
  Финальный мостовой модуль программы `MagmaProjective`:
  связывает скалярно-проективную суперпозицию магм `S + A_ε`
  (для произвольного проективного порядка `q` и поля `𝔽_157`)
  с операторным расщеплением `elemSym ⊕ elemSkew` и базисом Шевалле `E_{u,v}`
  в алгебрах Клиффорда–Ли (`CliffordOdd.TheoremMaximum`).
  Pure Lean 4 (`Init` only, zero `Mathlib`, complete proofs).
-/

import SkewMagma_Algebra
import SkewMagma_F157_Part1
import SkewMagma_F157_Part2
import SkewMagma_ProjectiveOrder

namespace MagmaProjective

/-! ==========================================================================
    I. ОПЕРАТОРНАЯ СУПЕРПОЗИЦИЯ МАГМ НА БАЗИСЕ РАЗМЕРНОСТИ `m`
    ========================================================================== -/

/-- Целочисленная матрица размерности `m × m`. -/
abbrev OpMat (m : Nat) := Fin m → Fin m → Int

/-- Матричная единица `E_{u, v}`. -/
def opE {m : Nat} (u v : Fin m) : OpMat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

/-- Симметрическая операторная магма: `𝒮(u, v) = E_{u, v} + E_{v, u}` (`elemSym`). -/
def opSym {m : Nat} (u v : Fin m) : OpMat m :=
  fun i j => opE u v i j + opE v u i j

/-- Антикоммутативная разностная операторная магма: `𝒜(u, v) = E_{u, v} - E_{v, u}` (`elemSkew`). -/
def opSkew {m : Nat} (u v : Fin m) : OpMat m :=
  fun i j => opE u v i j - opE v u i j

/-- Картановский диагональный элемент: `ℋ(u, v) = E_{u, u} - E_{v, v}` (`elemDiag`). -/
def opDiag {m : Nat} (u v : Fin m) : OpMat m :=
  fun i j => opE u u i j - opE v v i j

/-- Операторная суперпозиция магм с параметром кручения `ε : Int`:
    `ℳ_ε(u, v) = 𝒮(u, v) + ε * 𝒜(u, v)`. -/
def opSuperposition {m : Nat} (ε : Int) (u v : Fin m) : OpMat m :=
  fun i j => opSym u v i j + ε * opSkew u v i j

/-- Матричное умножение и коммутатор Ли `[A, B] = A * B - B * A`. -/
def opMul {m : Nat} (A B : OpMat m) : OpMat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def opComm {m : Nat} (A B : OpMat m) : OpMat m :=
  fun i j => opMul A B i j - opMul B A i j

/-! ==========================================================================
    II. ТЕОРЕМА ОБ ОПЕРАТОРНОЙ ИНТЕРФЕРЕНЦИИ И ПОЛЯРИЗАЦИИ ШЕВАЛЛЕ
    ========================================================================== -/

/-- Теорема 1.1 (Операторное расщепление и антисимметрическая интерференция):
    Для любых `ε : Int` и `u, v : Fin m`:
    1) `ℳ_ε(u, v) - 𝒮(u, v) = ε * 𝒜(u, v)` (выделение разностного канала).
    2) `ℳ_ε(u, v) - ℳ_ε(v, u) = 2 * ε * 𝒜(u, v)` (удвоение разностного генератора `so(m)`). -/
theorem opSuperposition_interference {m : Nat} (ε : Int) (u v : Fin m) (i j : Fin m) :
    (opSuperposition ε u v i j - opSym u v i j = ε * opSkew u v i j) ∧
    (opSuperposition ε u v i j - opSuperposition ε v u i j = 2 * (ε * opSkew u v i j)) := by
  unfold opSuperposition opSym opSkew opE
  refine ⟨by omega, ?_⟩
  by_cases hiu : i = u <;> by_cases hjv : j = v <;>
  by_cases hiv : i = v <;> by_cases hju : j = u <;> by_cases huv : u = v <;>
  simp only [hiu, hjv, hiv, hju, huv, and_self, and_true, and_false, true_and, false_and, ↓reduceIte] <;>
  omega

/-- Теорема 1.2 (Поляризация суперпозиции при `ε = ±1` в базис Шевалле `E_{u,v}`):
    При единичном кручении `ε = 1` и зеркальном кручении `ε = -1`
    операторная суперпозиция выделяет чистые корневые векторы Шевалле:
    1) `ℳ_1(u, v) = 2 * E_{u, v}` и `ℳ_{-1}(u, v) = 2 * E_{v, u}`.
    2) Сумма `ℳ_1(u, v) + ℳ_{-1}(u, v) = 2 * 𝒮(u, v)` (симметрический скачок ранга).
    3) Разность `ℳ_1(u, v) - ℳ_{-1}(u, v) = 2 * 𝒜(u, v)` (вращение Ли `so(m)`). -/
theorem opSuperposition_chevalley_polarization {m : Nat} (u v : Fin m) (i j : Fin m) :
    opSuperposition 1 u v i j = 2 * opE u v i j ∧
    opSuperposition (-1) u v i j = 2 * opE v u i j ∧
    opSuperposition 1 u v i j + opSuperposition (-1) u v i j = 2 * opSym u v i j ∧
    opSuperposition 1 u v i j - opSuperposition (-1) u v i j = 2 * opSkew u v i j := by
  unfold opSuperposition opSym opSkew opE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem foldl_nat_zero (n : Nat) (g : Nat → Int) (hg : ∀ k < n, g k = 0) :
    Fin.foldl n (fun acc (k : Fin n) => acc + g k.val) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hlast := hg m (Nat.lt_succ_self m)
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [hprev, hlast]
    omega

private theorem foldl_nat_indicator (n idx : Nat) :
    Fin.foldl n (fun acc (k : Fin n) => acc + if k.val = idx then (1 : Int) else 0) 0 =
      if idx < n then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hmi : m = idx
    · subst hmi
      have h1 : ¬(m < m) := Nat.lt_irrefl m
      have h2 : m < m + 1 := Nat.lt_succ_self m
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl]
      omega
    · have hiff : idx < m + 1 ↔ idx < m := by omega
      rw [ite_eq_right hmi]
      by_cases hlt : idx < m
      · rw [ite_eq_left hlt, ite_eq_left (hiff.mpr hlt)]; omega
      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hiff.mp h))]; omega

private theorem opMul_opE_eq {m : Nat} (u v w : Fin m) :
    opMul (opE u v) (opE v w) = opE u w := by
  funext i j
  unfold opMul opE
  by_cases hiu : i = u
  · by_cases hjw : j = w
    · subst hiu; subst hjw
      have hterm : ∀ (k : Fin m),
          (if i = i ∧ k = v then (1 : Int) else 0) * (if k = v ∧ j = j then 1 else 0) =
            if k.val = v.val then 1 else 0 := by
        intro k
        by_cases hkv : k.val = v.val
        · have hkeq : k = v := Fin.ext hkv
          rw [ite_eq_left hkv, ite_eq_left ⟨rfl, hkeq⟩, ite_eq_left ⟨hkeq, rfl⟩]
          omega
        · have hkne : k ≠ v := fun h => hkv (congrArg Fin.val h)
          rw [ite_eq_right hkv, ite_eq_right (fun h : i = i ∧ k = v => hkne h.2),
              ite_eq_right (fun h : k = v ∧ j = j => hkne h.1)]
          omega
      simp only [hterm]
      rw [foldl_nat_indicator m v.val, ite_eq_left v.isLt, ite_eq_left (⟨rfl, rfl⟩ : i = i ∧ j = j)]
    · simp only [hiu, hjw, and_false, ↓reduceIte]
      have hterm : ∀ (k : Fin m),
          (if u = u ∧ k = v then (1 : Int) else 0) * (if k = v ∧ j = w then 1 else 0) =
            (fun _ => (0 : Int)) k.val := by
        intro k; simp [hjw]
      simp only [hterm]
      exact foldl_nat_zero m (fun _ => 0) (fun _ _ => rfl)
  · simp only [hiu, false_and, ↓reduceIte]
    have hterm : ∀ (k : Fin m),
        (if i = u ∧ k = v then (1 : Int) else 0) * (if k = v ∧ j = w then 1 else 0) =
          (fun _ => (0 : Int)) k.val := by
      intro k; simp [hiu]
    simp only [hterm]
    exact foldl_nat_zero m (fun _ => 0) (fun _ _ => rfl)

private theorem opMul_scale_left_right {m : Nat} (A B : OpMat m) (i j : Fin m) :
    opMul (fun p q => 2 * A p q) (fun p q => 2 * B p q) i j = 4 * opMul A B i j := by
  unfold opMul
  suffices hs : ∀ (n : Nat) (hn : n ≤ m),
      Fin.foldl n (fun acc (k : Fin n) =>
        acc + (2 * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) *
              (2 * B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ j)) 0 =
      4 * Fin.foldl n (fun acc (k : Fin n) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ *
              B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ j) 0 from hs m (Nat.le_refl m)
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hn)]
    omega

-- === [MAGMA-CLIFFORD UNIFIED BRIDGE: ЧАСТЬ 1/2 КОНЕЦ] ===
------------------------------------------------------------------------------
