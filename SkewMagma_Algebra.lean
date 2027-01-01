/-
  SkewMagma_Algebra.lean
  Арифметико-алгебраическое ядро программы `MagmaProjective`.
  Полная конструктивная верификация на чистом ядре Lean 4 (`Init`).
-/

namespace MagmaProjective

/-! ==========================================================================
    I. КОСАЯ МАГМА, РАСЩЕПЛЕНИЕ, РАЗРУШЕНИЕ ЕДИНИЦЫ И КОНСТАНТНЫЕ ПОЛЮСА
    ========================================================================== -/

/-- Косая (знаковая зеркальная) магма с параметром кручения `ε`:
    `a ⋆_ε b = a * b + ε * (a - b)`. -/
def skewOp (ε a b : Int) : Int :=
  a * b + ε * (a - b)

/-- Симметрическая (коммутативная) часть операции: `S(a, b) = a * b`. -/
def symPart (a b : Int) : Int :=
  a * b

/-- Кососимметрическая (антикоммутативная) часть операции: `A_ε(a, b) = ε * (a - b)`. -/
def skewPart (ε a b : Int) : Int :=
  ε * (a - b)

/-- Теорема 1.1 (Каноническое расщепление косой магмы):
    Операция `⋆_ε` однозначно раскладывается в сумму коммутативной части `S(a,b)`
    и антисимметричной части `A_ε(a,b) = -A_ε(b,a)`. -/
theorem skewOp_canonical_split (ε a b : Int) :
    skewOp ε a b = symPart a b + skewPart ε a b ∧
    symPart a b = symPart b a ∧
    skewPart ε a b = - skewPart ε b a := by
  unfold skewOp symPart skewPart
  refine ⟨rfl, Int.mul_comm a b, ?_⟩
  rw [Int.mul_sub, Int.mul_sub]
  omega

/-- Теорема 1.2 (Классический предел `ε = 0` и разрушение двусторонней единицы при `ε ≠ 0`):
    1) При `ε = 0` операция вырождается в обычное умножение с двусторонней единицей `1`.
    2) При `ε ≠ 0` ни один элемент `e : Int` не может быть двусторонней единицей
       даже на паре тестовых элементов `{0, 1}`. -/
theorem skew_identity_destruction (ε : Int) :
    (ε = 0 → ∀ a : Int, skewOp 0 1 a = a ∧ skewOp 0 a 1 = a) ∧
    (ε ≠ 0 → ∀ e : Int,
      ¬ (skewOp ε e 0 = 0 ∧ skewOp ε 0 e = 0 ∧
         skewOp ε e 1 = 1 ∧ skewOp ε 1 e = 1)) := by
  unfold skewOp
  refine ⟨fun _ a => by simp, fun hε e ⟨he0, _, he1, h1e⟩ => ?_⟩
  simp only [Int.mul_zero, Int.sub_zero, Int.zero_add,
             Int.mul_one, Int.one_mul] at he0 he1 h1e
  have hs1 : ε * (e - 1) = ε * e - ε := by
    rw [Int.mul_sub, Int.mul_one]
  have hs2 : ε * (1 - e) = ε - ε * e := by
    rw [Int.mul_sub, Int.mul_one]
  rw [hs1] at he1
  rw [hs2] at h1e
  have he_eq_one : e = 1 := by omega
  subst he_eq_one
  rw [Int.mul_one] at he0
  exact hε he0

/-- Теорема 1.3 (Бифуркация константных полюсов):
    При `ε ≠ 0` элементы `p_L = ε` и `p_R = -ε` являются различными
    односторонними константными полюсами со значением `ε²`:
    `ε ⋆_ε b = ε²` для любого `b` и `a ⋆_ε (-ε) = ε²` для любого `a`. -/
theorem skew_constant_poles_bifurcation (ε a b : Int) :
    skewOp ε ε b = ε * ε ∧
    skewOp ε a (-ε) = ε * ε ∧
    (ε ≠ 0 → ε ≠ -ε) := by
  unfold skewOp
  refine ⟨?_, ?_, fun hε h => by omega⟩
  · rw [Int.mul_sub]; omega
  · have h1 : a - -ε = a + ε := by omega
    rw [h1, Int.mul_neg, Int.mul_add, Int.mul_comm a ε]
    omega

/-! ==========================================================================
    II. АССОЦИАТОР КАК ИНВАРИАНТ НЕАССОЦИАТИВНОСТИ (СЛЕПОТА ПО СРЕДНЕМУ ЭЛЕМЕНТУ)
    ========================================================================== -/

/-- Ассоциатор косой магмы `Assoc_ε(a, b, c) = ((a ⋆_ε b) ⋆_ε c) - (a ⋆_ε (b ⋆_ε c))`. -/
def skewAssoc (ε a b c : Int) : Int :=
  skewOp ε (skewOp ε a b) c - skewOp ε a (skewOp ε b c)

/-- Теорема 2.1 (Точная явная формула ассоциатора косой магмы):
    `Assoc_ε(a, b, c) = ε * (ε * (a - c) + 2 * a * c - a - c)`.
    Ассоциатор строго не зависит от среднего аргумента `b`. -/
theorem skewAssoc_closed_form (ε a b c : Int) :
    skewAssoc ε a b c =
      ε * (ε * (a - c) + (2 * (a * c) - a - c)) := by
  unfold skewAssoc skewOp
  have t : a - (b * c + ε * (b - c)) = a - b * c - ε * (b - c) := by omega
  rw [t]
  simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
  have h1 : (a * b) * c = a * (b * c) := Int.mul_assoc a b c
  have h2 : (ε * a) * c = ε * (a * c) := Int.mul_assoc ε a c
  have h3 : (ε * b) * c = ε * (b * c) := Int.mul_assoc ε b c
  have h4 : a * (ε * b) = ε * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a ε, Int.mul_assoc]
  have h5 : a * (ε * c) = ε * (a * c) := by
    rw [← Int.mul_assoc, Int.mul_comm a ε, Int.mul_assoc]
  have h6 : ε * (2 * (a * c)) = 2 * (ε * (a * c)) := by
    rw [← Int.mul_assoc, Int.mul_comm ε 2, Int.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  omega

/-- Следствие 2.2 (Закон булевых идемпотентных краёв `{0, 1}`):
    При `a = c ∈ {0, 1}` ассоциатор `Assoc_ε(a, b, a)` строго равен нулю
    для любого кручения `ε` и любого среднего элемента `b`
    (ключевое свойство бинарного гиперкуба `𝔽₂ⁿ`). -/
theorem skewAssoc_zero_on_boolean_ends (ε a b : Int) (ha : a = 0 ∨ a = 1) :
    skewAssoc ε a b a = 0 := by
  rw [skewAssoc_closed_form]
  rcases ha with rfl | rfl <;> simp

------------------------------------------------------------------------------
/-! ==========================================================================
    III. СУПЕРПОЗИЦИЯ МАГМ, АФФИННАЯ ИЗОТОПИЯ И ЗАКОН КВАЗИГРУППЫ РАЗНОСТНОЙ МАГМЫ
    ========================================================================== -/

/-- Теорема 3.1 (Интерференция суперпозиции и диагональное вырождение):
    1) Разность суперпозиции `⋆_ε` и классической магмы `S` выделяет разностную магму `A_ε`.
    2) Коммутатор косой магмы равен удвоенной разностной магме `2 * A_ε(a, b)`.
    3) При `ε ≠ 0` суперпозиция совпадает с классической магмой тогда и только тогда,
       когда аргументы равны (`a = b`, диагональ). -/
theorem skew_superposition_interference (ε a b : Int) :
    (skewOp ε a b - symPart a b = skewPart ε a b) ∧
    (skewOp ε a b - skewOp ε b a = 2 * skewPart ε a b) ∧
    (ε ≠ 0 → (skewOp ε a b = symPart a b ↔ a = b)) := by
  unfold skewOp symPart skewPart
  refine ⟨by omega, ?_, ?_⟩
  · have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm, Int.mul_sub, Int.mul_sub]
    omega
  · intro hε
    constructor
    · intro heq
      have hmul : ε * (a - b) = 0 := by omega
      rcases Int.mul_eq_zero.mp hmul with h1 | h2
      · exact False.elim (hε h1)
      · omega
    · intro hab
      subst hab
      simp

/-- Теорема 3.2 (Главная аффинная изотопия Алберта):
    Суперпозиция `a ⋆_ε b = a * b + ε * (a - b)` тождественно разлагается в
    сдвинутое произведение `(a - ε) * (b + ε) + ε²`.
    Это строго объясняет бифуркацию полюсов `a = ε` и `b = -ε` занулением сомножителей. -/
theorem skewOp_isotopy_form (ε a b : Int) :
    skewOp ε a b = (a - ε) * (b + ε) + ε * ε := by
  unfold skewOp
  have h1 : (a - ε) * (b + ε) = a * (b + ε) - ε * (b + ε) := Int.sub_mul a ε (b + ε)
  have h2 : a * (b + ε) = a * b + ε * a := by
    rw [Int.mul_add, Int.mul_comm a ε]
  have h3 : ε * (b + ε) = ε * b + ε * ε := Int.mul_add ε b ε
  have h4 : ε * (a - b) = ε * a - ε * b := Int.mul_sub ε a b
  rw [h1, h2, h3, h4]
  omega

/-- Теорема 3.3 (Медиальность / энтропийность разностной магмы):
    Чистая разностная магма `A_ε(x, y) = ε * (x - y)` является медиальной
    (энтропийной) операцией: `(a ⊖ b) ⊖ (c ⊖ d) = (a ⊖ c) ⊖ (b ⊖ d)`. -/
theorem skewPart_medial (ε a b c d : Int) :
    skewPart ε (skewPart ε a b) (skewPart ε c d) =
      skewPart ε (skewPart ε a c) (skewPart ε b d) := by
  unfold skewPart
  simp only [Int.mul_sub]
  omega

/-- Теорема 3.4 (Закон сократимости / свойство квазигруппы для разностной магмы):
    В отличие от косой магмы (имеющей поглощающие полюса `±ε`), чистая разностная
    магма `A_ε` при `ε ≠ 0` является строго сократимой слева и справа
    (не имеет полюсов и формирует латинский квадрат в конечных полях). -/
theorem skewPart_cancellation (ε : Int) (hε : ε ≠ 0) :
    (∀ a b₁ b₂ : Int, skewPart ε a b₁ = skewPart ε a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Int, skewPart ε a₁ b = skewPart ε a₂ b → a₁ = a₂) := by
  unfold skewPart
  refine ⟨?_, ?_⟩
  · intro a b₁ b₂ h
    have hdiff : ε * (b₂ - b₁) = 0 := by
      have hs : ε * (b₂ - b₁) = ε * (a - b₁) - ε * (a - b₂) := by
        simp only [Int.mul_sub]
        omega
      omega
    rcases Int.mul_eq_zero.mp hdiff with hz | hb
    · exact False.elim (hε hz)
    · omega
  · intro a₁ a₂ b h
    have hdiff : ε * (a₁ - a₂) = 0 := by
      have hs : ε * (a₁ - a₂) = ε * (a₁ - b) - ε * (a₂ - b) := by
        simp only [Int.mul_sub]
        omega
      omega
    rcases Int.mul_eq_zero.mp hdiff with hz | ha
    · exact False.elim (hε hz)
    · omega

/-- Теорема 3.5 (Универсальная лемма модульного сдвига аргументов):
    Сдвиг левого или правого аргумента на величину вида `m * k` выносит
    слагаемое, строго кратное `m` (мгновенная редукция `mod P` без ручной алгебры). -/
theorem skewOp_shift_mul (ε a b m k : Int) :
    skewOp ε (a + m * k) b = skewOp ε a b + m * (k * (b + ε)) ∧
    skewOp ε a (b + m * k) = skewOp ε a b + m * (k * (a - ε)) := by
  unfold skewOp
  refine ⟨?_, ?_⟩
  · have h1 : (a + m * k) * b = a * b + m * (k * b) := by
      rw [Int.add_mul, Int.mul_assoc m k b]
    have h2 : ε * ((a + m * k) - b) = ε * (a - b) + m * (k * ε) := by
      have hs : (a + m * k) - b = (a - b) + m * k := by omega
      rw [hs, Int.mul_add, ← Int.mul_assoc ε m k, Int.mul_comm ε m, Int.mul_assoc m ε k, Int.mul_comm ε k]
    have h3 : m * (k * (b + ε)) = m * (k * b) + m * (k * ε) := by
      simp only [Int.mul_add]
    rw [h1, h2, h3]
    omega
  · have h1 : a * (b + m * k) = a * b + m * (k * a) := by
      rw [Int.mul_add, ← Int.mul_assoc a m k, Int.mul_comm a m, Int.mul_assoc m a k, Int.mul_comm a k]
    have h2 : ε * (a - (b + m * k)) = ε * (a - b) - m * (k * ε) := by
      have hs : a - (b + m * k) = (a - b) - m * k := by omega
      rw [hs, Int.mul_sub, ← Int.mul_assoc ε m k, Int.mul_comm ε m, Int.mul_assoc m ε k, Int.mul_comm ε k]
    have h3 : m * (k * (a - ε)) = m * (k * a) - m * (k * ε) := by
      simp only [Int.mul_sub]
    rw [h1, h2, h3]
    omega

end MagmaProjective
-- === [SKEW-MAGMA ALGEBRA SECTION III END] ===
------------------------------------------------------------------------------
------------------------------------------------------------------------------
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
    ВСПОМОГАТЕЛЬНЫЕ МОДУЛЬНЫЕ ЛЕММЫ (АВТОНОМНЫЕ ДЛЯ `Part2`)
    ========================================================================== -/

private theorem p2_modP_eq_iff (x y : Int) :
    modP x = modP y ↔ x % 157 = y % 157 := by
  unfold modP P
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
  rw [p2_modP_eq_iff]
  unfold modP P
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
        simpa using Int.add_emod_self ((x : Int) - (y : Int)) 157
      rw [← hshift, Int.emod_eq_of_lt hpos hlt2]
  omega

/-! ==========================================================================
    I. СУПЕРПОЗИЦИЯ И СОКРАТИМОСТЬ РАЗНОСТНОЙ МАГМЫ В `𝔽_157`
    ========================================================================== -/

/-- Разностная магма `A_ε(a, b) = ε * (a - b) (mod 157)`. -/
def diffOpF157 (ε a b : Nat) : Nat :=
  modP (skewPart (ε : Int) (a : Int) (b : Int))

/-- Теорема 2.1 (Разложение суперпозиции и изотопия Алберта в `𝔽_157`):
    Для любых `a, b : Nat`:
    1) `a ⋆_12 b ≡ a * b + 12 * (a - b) (mod 157)` (суперпозиция классической и разностной магм).
    2) `a ⋆_12 b ≡ (a - 12) * (b + 12) + 144 (mod 157)` (главная изотопия в поле `𝔽_157`). -/
theorem skewF157_superposition_and_isotopy (a b : Nat) :
    skewOpF157 omega12 a b = modP ((a : Int) * (b : Int) + skewPart 12 (a : Int) (b : Int)) ∧
    skewOpF157 omega12 a b = modP (((a : Int) - 12) * ((b : Int) + 12) + 144) := by
  refine ⟨rfl, ?_⟩
  unfold skewOpF157 omega12
  rw [skewOp_isotopy_form 12 (a : Int) (b : Int)]
  rfl

/-- Теорема 2.2 (Закон квазигруппы / сократимость разностной магмы `A_12` в `𝔽_157`):
    В отличие от полной суперпозиции `skewOpF157` (вырождающейся на полюсах `12` и `145`),
    чистая разностная магма `diffOpF157 12` строго сократима слева и справа по модулю `157`
    (формирует идеальный латинский квадрат на `{0, ..., 156}`). -/
theorem diffF157_latin_square_cancellation :
    (∀ a b₁ b₂ : Nat, b₁ < P → b₂ < P →
      diffOpF157 omega12 a b₁ = diffOpF157 omega12 a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Nat, a₁ < P → a₂ < P →
      diffOpF157 omega12 a₁ b = diffOpF157 omega12 a₂ b → a₁ = a₂) := by
  unfold diffOpF157 omega12 skewPart P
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

/-! ==========================================================================
    II. РАЗРУШЕНИЕ ДВУСТОРОННЕЙ ЕДИНИЦЫ И ОБСТРУКЦИЯ ПОДГРУППЫ ЗИНГЕРА В `𝔽_157`
    ========================================================================== -/

/-- Теорема 2.3 (Отсутствие двусторонней единицы в `𝔽_157` при кручении `ω = 12`):
    Ни один элемент `e < 157` не может быть двусторонней единицей операции `⋆_12`
    даже на паре `{0, 1}`. Доказано конструктивно для всех `e < P`. -/
theorem skewF157_no_two_sided_identity (e : Nat) (he : e < P) :
    ¬ (skewOpF157 omega12 e 0 = 0 ∧
       skewOpF157 omega12 0 e = 0 ∧
       skewOpF157 omega12 e 1 = 1 ∧
       skewOpF157 omega12 1 e = 1) := by
  intro ⟨he0, _, he1, h1e⟩
  unfold skewOpF157 omega12 skewOp at he0 he1 h1e
  have h1 : modP 1 = 1 := rfl
  rw [p2_modP_zero_iff] at he0
  rw [← h1, p2_modP_eq_iff] at he1 h1e
  have h2 : (2 : Int) % 157 = 2 := rfl
  have hsum : (2 * (e : Int)) % 157 = 2 := by
    have hadd : 2 * (e : Int) = ((e : Int) * 1 + 12 * ((e : Int) - 1)) +
                                ((1 : Int) * (e : Int) + 12 * (1 - (e : Int))) := by omega
    rw [hadd, Int.add_emod, he1, h1e, ← Int.add_emod, h2]
  unfold P at he
  have h2lt : 0 ≤ 2 * (e : Int) ∧ 2 * (e : Int) < 314 := by omega
  have hmod2 : (2 * (e : Int)) % 157 = 2 * (e : Int) ∨
               (2 * (e : Int)) % 157 = 2 * (e : Int) - 157 := by
    by_cases hlt157 : 2 * (e : Int) < 157
    · left; exact Int.emod_eq_of_lt h2lt.1 hlt157
    · right
      have hnonneg : 0 ≤ 2 * (e : Int) - 157 := by omega
      have hlt' : 2 * (e : Int) - 157 < 157 := by omega
      have hshift : (2 * (e : Int) - 157 + 157) % 157 = (2 * (e : Int) - 157) % 157 := by
        simpa using Int.add_emod_self (2 * (e : Int) - 157) 157
      have hcancel : 2 * (e : Int) - 157 + 157 = 2 * (e : Int) := by omega
      rw [hcancel] at hshift
      rw [← hshift, Int.emod_eq_of_lt hnonneg hlt']
  have he_eq1 : e = 1 := by omega
  subst he_eq1
  simp at he0

/-- Предикат принадлежности подгруппе `H_12 = {x ∈ 𝔽_157^\times | x^12 ≡ 1 (mod 157)}`. -/
def inSubgroupH12 (x : Nat) : Prop :=
  0 < x ∧ x < P ∧ (x ^ 12) % P = 1

/-- Предикат принадлежности подгруппе Зингера `H_13 = {x ∈ 𝔽_157^\times | x^13 ≡ 1 (mod 157)}`. -/
def inSingerSubgroupH13 (x : Nat) : Prop :=
  0 < x ∧ x < P ∧ (x ^ 13) % P = 1

/-- Теорема 2.4 (Обструкция подгруппы Зингера `H_13` для полюсного квадрата `144`):
    1) Мультипликативная группа поля `𝔽_157^\times` расщепляется как `157 - 1 = 12 * 13`.
    2) Квадрат полюсов `144 = 12^2 (mod 157)` лежит в подгруппе `H_12` (`144^12 ≡ 1`),
       но строго не попадает в подгруппу Зингера `H_13` (`144^13 ≡ 144 ≠ 1`). -/
theorem skewF157_singer_obstruction :
    P - 1 = 12 * 13 ∧
    inSubgroupH12 144 ∧
    ¬ inSingerSubgroupH13 144 ∧
    (144 ^ 13) % P = 144 := by
  unfold inSubgroupH12 inSingerSubgroupH13 P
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
      skewOpF157 omega12 a b = modP ((a : Int) * (b : Int) + skewPart 12 (a : Int) (b : Int)) ∧
      skewOpF157 omega12 a b = modP (((a : Int) - 12) * ((b : Int) + 12) + 144)) ∧
    ((∀ a b₁ b₂ : Nat, b₁ < P → b₂ < P →
        diffOpF157 omega12 a b₁ = diffOpF157 omega12 a b₂ → b₁ = b₂) ∧
      (∀ a₁ a₂ b : Nat, a₁ < P → a₂ < P →
        diffOpF157 omega12 a₁ b = diffOpF157 omega12 a₂ b → a₁ = a₂)) ∧
    (∀ e : Nat, e < P →
      ¬ (skewOpF157 omega12 e 0 = 0 ∧ skewOpF157 omega12 0 e = 0 ∧
         skewOpF157 omega12 e 1 = 1 ∧ skewOpF157 omega12 1 e = 1)) ∧
    (P - 1 = 12 * 13 ∧ inSubgroupH12 144 ∧ ¬ inSingerSubgroupH13 144 ∧ (144 ^ 13) % P = 144) :=
  ⟨skewF157_superposition_and_isotopy,
   diffF157_latin_square_cancellation,
   skewF157_no_two_sided_identity,
   skewF157_singer_obstruction⟩

end MagmaProjective
-- === [SKEW-MAGMA F157 PART 2 END] ===
------------------------------------------------------------------------------
