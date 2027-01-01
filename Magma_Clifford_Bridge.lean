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
  by_cases hiv : i = v <;> by_cases hju : j = u <;> simp [hiu, hjv, hiv, hju] <;> omega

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

private theorem foldl_zero_op {m : Nat} (f : Fin m → Int) (hf : ∀ k, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  suffices h : ∀ (n : Nat) (hn : n ≤ m),
      Fin.foldl n (fun acc k => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩) 0 = 0 from
    h m (Nat.le_refl m)
  intro n hn
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hprev := ih (Nat.le_of_succ_le hn)
    dsimp only at hprev ⊢
    rw [hprev, hf ⟨k, hn⟩]
    omega

private theorem opMul_opE_eq {m : Nat} (u v w : Fin m) :
    opMul (opE u v) (opE v w) = opE u w := by
  funext i j
  unfold opMul opE
  by_cases hiu : i = u
  · by_cases hjw : j = w
    · subst hiu; subst hjw
      suffices h : ∀ (n : Nat) (hn : n ≤ m),
          Fin.foldl n (fun acc (k : Fin n) =>
            acc + (if i = i ∧ (⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ : Fin m) = v then (1 : Int) else 0) *
                  (if (⟨k.val, Nat.lt_of_lt_of_le k.isLt hn⟩ : Fin m) = v ∧ j = j then 1 else 0)) 0 =
          if v.val < n then 1 else 0 by
        have hres := h m (Nat.le_refl m)
        rw [if_pos v.isLt, if_pos ⟨rfl, rfl⟩] at hres
        exact hres
      intro n hn
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Fin.foldl_succ_last]
        have hprev := ih (Nat.le_of_succ_le hn)
        dsimp only at hprev ⊢
        rw [hprev]
        by_cases hvk : v.val = k
        · have hv_eq : (⟨k, hn⟩ : Fin m) = v := Fin.ext hvk.symm
          have hlt1 : ¬(v.val < k) := by omega
          have hlt2 : v.val < k + 1 := by omega
          rw [if_neg hlt1, if_pos hlt2, if_pos ⟨rfl, hv_eq⟩, if_pos ⟨hv_eq, rfl⟩]
          omega
        · have hv_ne : (⟨k, hn⟩ : Fin m) ≠ v := fun h => hvk (congrArg Fin.val h).symm
          have hiff : v.val < k + 1 ↔ v.val < k := by omega
          rw [if_neg (fun h : i = i ∧ (⟨k, hn⟩ : Fin m) = v => hv_ne h.2),
              if_neg (fun h : (⟨k, hn⟩ : Fin m) = v ∧ j = j => hv_ne h.1)]
          by_cases hlt : v.val < k
          · rw [if_pos hlt, if_pos (hiff.mpr hlt)]; omega
          · rw [if_neg hlt, if_neg (fun h => hlt (hiff.mp h))]; omega
    · simp only [hiu, hjw, and_false, ↓reduceIte]
      apply foldl_zero_op; intro k
      by_cases hkv : k = v <;> simp [hkv, hjw]
  · simp only [hiu, false_and, ↓reduceIte]
    apply foldl_zero_op; intro k
    simp [hiu]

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
    have hprev := ih (Nat.le_of_succ_le hn)
    dsimp only at hprev ⊢
    rw [hprev]; omega

/-- Теорема 1.3 (Картановское замыкание и транзитивность поляризованной суперпозиции):
    1) Коммутатор зеркальных суперпозиций `[ℳ_1(u, v), ℳ_{-1}(u, v)]` порождает
       диагональный элемент Картана `4 * ℋ(u, v)`.
    2) Произведение `ℳ_1(u, v) * ℳ_1(v, w) = 2 * ℳ_1(u, w)` (транзитивность базиса Шевалле). -/
theorem opSuperposition_cartan_and_trans {m : Nat} (u v w : Fin m) :
    opComm (opSuperposition 1 u v) (opSuperposition (-1) u v) =
      (fun i j => 4 * opDiag u v i j) ∧
    opMul (opSuperposition 1 u v) (opSuperposition 1 v w) =
      (fun i j => 2 * opSuperposition 1 u w i j) := by
  have hm1 : opSuperposition 1 u v = fun i j => 2 * opE u v i j := by
    funext i j; exact (opSuperposition_chevalley_polarization u v i j).1
  have hm2 : opSuperposition (-1) u v = fun i j => 2 * opE v u i j := by
    funext i j; exact (opSuperposition_chevalley_polarization u v i j).2.1
  have hm_vw : opSuperposition 1 v w = fun i j => 2 * opE v w i j := by
    funext i j; exact (opSuperposition_chevalley_polarization v w i j).1
  have hm_uw : opSuperposition 1 u w = fun i j => 2 * opE u w i j := by
    funext i j; exact (opSuperposition_chevalley_polarization u w i j).1
  refine ⟨?_, ?_⟩
  · rw [hm1, hm2]
    funext i j
    unfold opComm opDiag
    rw [opMul_scale_left_right, opMul_scale_left_right, opMul_opE_eq u v u, opMul_opE_eq v u v]
    omega
  · rw [hm1, hm_vw, hm_uw]
    funext i j
    rw [opMul_scale_left_right, opMul_opE_eq u v w]
    omega

-- === [MAGMA-CLIFFORD UNIFIED BRIDGE: ЧАСТЬ 1/2 КОНЕЦ] ===
------------------------------------------------------------------------------
