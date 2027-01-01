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
      rw [← hshift, Int.emod_eq_of_lt hnonneg hlt']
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
