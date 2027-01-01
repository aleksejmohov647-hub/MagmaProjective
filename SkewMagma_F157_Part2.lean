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
      ← Int.mul_emod]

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
------------------------------------------------------------------------------
-- === [SKEW-MAGMA F157 PART 2: ЧАСТЬ 2/2 НАЧАЛО] ===

/-! ==========================================================================
    II. РАЗРУШЕНИЕ ДВУСТОРОННЕЙ ЕДИНИЦЫ И ОБСТРУКЦИЯ ПОДГРУППЫ ЗИНГЕРА В `𝔽_157`
    ========================================================================== -/

/-- Теорема 2.3 (Отсутствие двусторонней единицы в `𝔽_157` при кручении `ω = 12`):
    Ни один элемент `e < 157` не может быть двусторонней единицей операции `⋆_12`
    даже на паре `{0, 1}`. Доказано конструктивно для всех `e < 157`. -/
theorem skewF157_no_two_sided_identity (e : Nat) (he : e < 157) :
    ¬ (skewOpF157 12 e 0 = 0 ∧
       skewOpF157 12 0 e = 0 ∧
       skewOpF157 12 e 1 = 1 ∧
       skewOpF157 12 1 e = 1) := by
  intro ⟨he0, _, he1, h1e⟩
  rw [p2_skewOpF157_eq_modP] at he0 he1 h1e
  unfold skewOp at he0 he1 h1e
  have h1 : modP 1 = 1 := rfl
  rw [p2_modP_zero_iff] at he0
  rw [← h1, p2_modP_eq_iff] at he1 h1e
  rw [h1] at he1 h1e
  have h2 : (2 : Int) % 157 = 2 := rfl
  have hsum : (2 * (e : Int)) % 157 = 2 := by
    have hadd : 2 * (e : Int) = ((e : Int) * 1 + 12 * ((e : Int) - 1)) +
                                ((1 : Int) * (e : Int) + 12 * (1 - (e : Int))) := by omega
    rw [hadd, Int.add_emod, he1, h1e, ← Int.add_emod, h2]
  have h2lt : 0 ≤ 2 * (e : Int) ∧ 2 * (e : Int) < 314 := by omega
  have hmod2 : (2 * (e : Int)) % 157 = 2 * (e : Int) ∨
               (2 * (e : Int)) % 157 = 2 * (e : Int) - 157 := by
    by_cases hlt157 : 2 * (e : Int) < 157
    · left; exact Int.emod_eq_of_lt h2lt.1 hlt157
    · right
      have hnonneg : 0 ≤ 2 * (e : Int) - 157 := by omega
      have hlt' : 2 * (e : Int) - 157 < 157 := by omega
      have hshift : (2 * (e : Int) - 157 + 157) % 157 = (2 * (e : Int) - 157) % 157 := by
        have h1' : 2 * (e : Int) - 157 + 157 = (2 * (e : Int) - 157) + 1 * 157 := by omega
        rw [h1', Int.add_mul_emod_self_right]
      have hcancel : 2 * (e : Int) - 157 + 157 = 2 * (e : Int) := by omega
      rw [hcancel] at hshift
      rw [hshift, Int.emod_eq_of_lt hnonneg hlt']
  have he_eq1 : e = 1 := by omega
  subst he_eq1
  simp at he0

/-- Предикат принадлежности подгруппе `H_12 = {x ∈ 𝔽_157^\times | x^12 ≡ 1 (mod 157)}`. -/
def inSubgroupH12 (x : Nat) : Prop :=
  0 < x ∧ x < 157 ∧ (x ^ 12) % 157 = 1

/-- Предикат принадлежности подгруппе Зингера `H_13 = {x ∈ 𝔽_157^\times | x^13 ≡ 1 (mod 157)}`. -/
def inSingerSubgroupH13 (x : Nat) : Prop :=
  0 < x ∧ x < 157 ∧ (x ^ 13) % 157 = 1

/-- Теорема 2.4 (Обструкция подгруппы Зингера `H_13` для полюсного квадрата `144`):
    1) Мультипликативная группа поля `𝔽_157^\times` расщепляется как `157 - 1 = 12 * 13`.
    2) Квадрат полюсов `144 = 12^2 (mod 157)` лежит в подгруппе `H_12` (`144^12 ≡ 1`),
       но строго не попадает в подгруппу Зингера `H_13` (`144^13 ≡ 144 ≠ 1`). -/
theorem skewF157_singer_obstruction :
    157 - 1 = 12 * 13 ∧
    inSubgroupH12 144 ∧
    ¬ inSingerSubgroupH13 144 ∧
    (144 ^ 13) % 157 = 144 := by
  unfold inSubgroupH12 inSingerSubgroupH13
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, ?_, by decide⟩
  intro ⟨_, _, h13⟩
  have hval : (144 ^ 13) % 157 = 144 := by decide
  rw [hval] at h13
  omega

/-- Теорема 2.5 (Сводная теорема фазового моста `N(12) = 157`):
    Объединяет суперпозицию, закон квазигруппы для разностной части,
    разрушение двусторонней единицы и обструкцию Зингера в единый пакет. -/
theorem skewF157_phase_bridge_complete :
    (∀ a b : Nat,
      skewOpF157 12 a b = modP ((a : Int) * (b : Int) + skewPart 12 (a : Int) (b : Int)) ∧
      skewOpF157 12 a b = modP (((a : Int) - 12) * ((b : Int) + 12) + 144)) ∧
    ((∀ a b₁ b₂ : Nat, b₁ < 157 → b₂ < 157 →
        diffOpF157 12 a b₁ = diffOpF157 12 a b₂ → b₁ = b₂) ∧
      (∀ a₁ a₂ b : Nat, a₁ < 157 → a₂ < 157 →
        diffOpF157 12 a₁ b = diffOpF157 12 a₂ b → a₁ = a₂)) ∧
    (∀ e : Nat, e < 157 →
      ¬ (skewOpF157 12 e 0 = 0 ∧ skewOpF157 12 0 e = 0 ∧
         skewOpF157 12 e 1 = 1 ∧ skewOpF157 12 1 e = 1)) ∧
    (157 - 1 = 12 * 13 ∧ inSubgroupH12 144 ∧ ¬ inSingerSubgroupH13 144 ∧ (144 ^ 13) % 157 = 144) :=
  ⟨skewF157_superposition_and_isotopy,
   diffF157_latin_square_cancellation,
   skewF157_no_two_sided_identity,
   skewF157_singer_obstruction⟩

end MagmaProjective
-- === [SKEW-MAGMA F157 PART 2: ЧАСТЬ 2/2 КОНЕЦ] ===
------------------------------------------------------------------------------
