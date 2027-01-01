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

skewPart_cancellation (ε : Int) (hε : ε ≠ 0) :
    (∀ a b₁ b₂ : Int, skewPart ε a b₁ = skewPart ε a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Int, skewPart ε a₁ b = skewPart ε a₂ b → a₁ = a₂) := by
  unfold skewPart
  refine ⟨?_, ?_⟩
  · intro a b₁ b₂ h
    have hdiff : ε * (b₂ - b₁) = 0 := by
      have hs : ε * (b₂ - b₁) = ε * (a - b₁) - ε * (a - b₂) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        omega
      omega
    rcases Int.mul_eq_zero.mp hdiff with hz | hb
    · exact False.elim (hε hz)
    · omega
  · intro a₁ a₂ b h
    have hdiff : ε * (a₁ - a₂) = 0 := by
      have hs : ε * (a₁ - a₂) = ε * (a₁ - b) - ε * (a₂ - b) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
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
      rw [Int.mul_add, Int.mul_add]
    rw [h1, h2, h3]
    omega
  · have h1 : a * (b + m * k) = a * b + m * (k * a) := by
      rw [Int.mul_add, ← Int.mul_assoc a m k, Int.mul_comm a m, Int.mul_assoc m a k, Int.mul_comm a k]
    have h2 : ε * (a - (b + m * k)) = ε * (a - b) - m * (k * ε) := by
      have hs : a - (b + m * k) = (a - b) - m * k := by omega
      rw [hs, Int.mul_sub, ← Int.mul_assoc ε m k, Int.mul_comm ε m, Int.mul_assoc m ε k, Int.mul_comm ε k]
    have h3 : m * (k * (a - ε)) = m * (k * a) - m * (k * ε) := by
      rw [Int.mul_sub, Int.mul_sub]
    rw [h1, h2, h3]
    omega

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
