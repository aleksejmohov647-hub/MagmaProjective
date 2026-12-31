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

end MagmaProjective
