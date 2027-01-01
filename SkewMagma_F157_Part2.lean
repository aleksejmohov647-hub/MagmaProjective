------------------------------------------------------------------------------
-- === [SKEW-MAGMA F157 PART 2: ЧАСТЬ 1/2 НАЧАЛО] ===
/-
  SkewMagma_F157_Part2.lean
  Завершение моста суперпозиции магм в проективной оболочке `N(12) = 157`:
  1) Проекция суперпозиции `S + A_12` и изотопии Алберта в `𝔽_157`.
  2) Сократимость (закон латинского квадрата) чистой разностной магмы `A_12 (mod 157)`.
  3) Безусловное отсутствие двусторонней единицы при `ε = 12` в `𝔽_157`.
  4) Обструкция подгруппы Зингера (`157 - 1 = 12 * 13`: `144 ∈ H_12`, но `144 ∉ H_13`).
-/

import SkewMagma_F157_Part1

namespace MagmaProjective

/-! ==========================================================================
    ВСПОМОГАТЕЛЬНЫЕ МОДУЛЬНЫЕ ЛЕММЫ (ТОЧНОЕ РАСКРЫТИЕ `modP` И `Projective157.P`)
    ========================================================================== -/

private theorem p2_modP_def (x : Int) :
    modP x = (x % 157).toNat := rfl

private theorem p2_modP_eq_iff (x y : Int) :
    modP x = modP y ↔ x % 157 = y % 157 := by
  rw [p2_modP_def, p2_modP_def]
  have hx0 : 0 ≤ x % 157 := Int.emod_nonneg x (by decide : (157 : Int) ≠ 0)
  have hy0 : 0 ≤ y % 157 := Int.emod_nonneg y (by decide : (157 : Int) ≠ 0)
  constructor
  · intro h
    have h1 : ((x % 157).toNat : Int) = ((y % 157).toNat : Int) := congrArg Int.ofNat h
    rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at h1
    exact h1
  · intro h
    rw [h]

private theorem p2_modP_zero_iff (x : Int) :
    modP x = 0 ↔ x % 157 = 0 := by
  have h0 : modP 0 = 0 := rfl
  rw [← h0, p2_modP_eq_iff]
  simp

private theorem p2_modP_mul_left (c x : Int) :
    modP (c * (modP x : Int)) = modP (c * x) := by
  rw [p2_modP_eq_iff, p2_modP_def]
  have hx0 : 0 ≤ x % 157 := Int.emod_nonneg x (by decide : (157 : Int) ≠ 0)
  rw [Int.toNat_of_nonneg hx0, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem p2_inv12_mod157 (x : Int) :
    modP (144 * (12 * x)) = modP x := by
  rw [p2_modP_eq_iff]
  have h1 : 144 * (12 * x) = x + (11 * x) * 157 := by omega
  rw [h1, Int.add_mul_emod_self_right]

private theorem p2_eq_of_sub_emod_zero (x y : Nat) (hx : x < 157) (hy : y < 157)
    (hdiff : ((x : Int) - (y : Int)) % 157 = 0) : x = y := by
  have hlt : -157 < (x : Int) - (y : Int) ∧ (x : Int) - (y : Int) < 157 := by omega
  have hmod_small : ((x : Int) - (y : Int)) % 157 = (x : Int) - (y : Int) ∨
                    ((x : Int) - (y : Int)) % 157 = (x : Int) - (y : Int) + 157 := by
    by_cases hnonneg : 0 ≤ (x : Int) - (y : Int)
    · left; exact Int.emod_eq_of_lt hnonneg hlt.2
    · right
      have hpos : 0 ≤ (x : Int) - (y : Int) + 157 := by omega
      have hlt2 : (x : Int) - (y : Int) + 157 < 157 := by omega
      have hshift : ((x : Int) - (y : Int) + 157) % 157 = ((x : Int) - (y : Int)) % 157 := by
        have h1 : (x : Int) - (y : Int) + 157 = ((x : Int) - (y : Int)) + 1 * 157 := by omega
        rw [h1, Int.add_mul_emod_self_right]
      rw [← hshift, Int.emod_eq_of_lt hpos hlt2]
  omega

private theorem p2_skewOpF157_eq_modP (ε : Int) (a b : Nat) :
    skewOpF157 ε a b = modP (skewOp ε (a : Int) (b : Int)) := by
  unfold skewOpF157
  rw [p2_modP_eq_iff]
  have ha : (modP (a : Int) : Int) = (a : Int) % 157 := by
    rw [p2_modP_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (157 : Int) ≠ 0))
  have hb : (modP (b : Int) : Int) = (b : Int) % 157 := by
    rw [p2_modP_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (157 : Int) ≠ 0))
  unfold skewOp
  rw [ha, hb, Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod ε, Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod,
      ← Int.mul_emod, ← Int.add_emod]

/-! ==========================================================================
    I. СУПЕРПОЗИЦИЯ И СОКРАТИМОСТЬ РАЗНОСТНОЙ МАГМЫ В `𝔽_157`
    ========================================================================== -/

/-- Разностная магма `A_ε(a, b) = ε * (a - b) (mod 157)`. -/
def diffOpF157 (ε : Int) (a b : Nat) : Nat :=
  modP (skewPart ε (a : Int) (b : Int))

/-- Теорема 2.1 (Разложение суперпозиции и изотопия Алберта в `𝔽_157`):
    Для любых `a, b : Nat`:
    1) `a ⋆_12 b ≡ a * b + 12 * (a - b) (mod 157)` (суперпозиция классической и разностной магм).
    2) `a ⋆_12 b ≡ (a - 12) * (b + 12) + 144 (mod 157)` (главная изотопия в поле `𝔽_157`). -/
theorem skewF157_superposition_and_isotopy (a b : Nat) :
    skewOpF157 12 a b = modP ((a : Int) * (b : Int) + skewPart 12 (a : Int) (b : Int)) ∧
    skewOpF157 12 a b = modP (((a : Int) - 12) * ((b : Int) + 12) + 144) := by
  rw [p2_skewOpF157_eq_modP]
  refine ⟨?_, ?_⟩
  · rw [(skewOp_canonical_split 12 (a : Int) (b : Int)).1]
    rfl
  · rw [skewOp_isotopy_form 12 (a : Int) (b : Int)]
    rfl

/-- Теорема 2.2 (Закон квазигруппы / сократимость разностной магмы `A_12` в `𝔽_157`):
    В отличие от полной суперпозиции `skewOpF157` (вырождающейся на полюсах `12` и `145`),
    чистая разностная магма `diffOpF157 12` строго сократима слева и справа по модулю `157`
    (формирует идеальный латинский квадрат на `{0, ..., 156}`). -/
theorem diffF157_latin_square_cancellation :
    (∀ a b₁ b₂ : Nat, b₁ < 157 → b₂ < 157 →
      diffOpF157 12 a b₁ = diffOpF157 12 a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Nat, a₁ < 157 → a₂ < 157 →
      diffOpF157 12 a₁ b = diffOpF157 12 a₂ b → a₁ = a₂) := by
  dsimp only [diffOpF157, skewPart]
  refine ⟨?_, ?_⟩
  · intro a b₁ b₂ hb₁ hb₂ h
    have hmul : modP (144 * (12 * ((a : Int) - (b₁ : Int)))) =
                modP (144 * (12 * ((a : Int) - (b₂ : Int)))) := by
      rw [← p2_modP_mul_left 144, h, p2_modP_mul_left 144]
    rw [p2_inv12_mod157, p2_inv12_mod157, p2_modP_eq_iff] at hmul
    have hdiff : ((b₂ : Int) - (b₁ : Int)) % 157 = 0 := by
      have hsub : (b₂ : Int) - (b₁ : Int) = ((a : Int) - (b₁ : Int)) - ((a : Int) - (b₂ : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact (p2_eq_of_sub_emod_zero b₂ b₁ hb₂ hb₁ hdiff).symm
  · intro a₁ a₂ b ha₁ ha₂ h
    have hmul : modP (144 * (12 * ((a₁ : Int) - (b : Int)))) =
                modP (144 * (12 * ((a₂ : Int) - (b : Int)))) := by
      rw [← p2_modP_mul_left 144, h, p2_modP_mul_left 144]
    rw [p2_inv12_mod157, p2_inv12_mod157, p2_modP_eq_iff] at hmul
    have hdiff : ((a₁ : Int) - (a₂ : Int)) % 157 = 0 := by
      have hsub : (a₁ : Int) - (a₂ : Int) = ((a₁ : Int) - (b : Int)) - ((a₂ : Int) - (b : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact p2_eq_of_sub_emod_zero a₁ a₂ ha₁ ha₂ hdiff

-- === [SKEW-MAGMA F157 PART 2: ЧАСТЬ 1/2 КОНЕЦ] ===
------------------------------------------------------------------------------
