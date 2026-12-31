/-
  SkewMagma_Algebra.lean (Часть 1 из 2: Операция, константные полюса и ассоциатор)
  Арифметико-алгебраическое ядро программы `MagmaProjective`.
  Pure Lean 4 (Init only, zero Mathlib, zero sorry, zero custom axioms).
-/

namespace MagmaProjective

/-! ==========================================================================
    I. КОСАЯ МАГМА, КОНСТАНТНЫЕ ПОЛЮСА И СИММЕТРИЧЕСКОЕ/КОСОСИММЕТРИЧЕСКОЕ РАСЩЕПЛЕНИЕ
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
  have h1 : ε * (a - b) = ε * a - ε * b := Int.mul_sub ε a b
  have h2 : ε * (b - a) = ε * b - ε * a := Int.mul_sub ε b a
  rw [h1, h2]
  omega

/-- Теорема 1.2 (Бифуркация константных полюсов):
    При `ε ≠ 0` элементы `p_L = ε` и `p_R = -ε` являются различными
    односторонними константными полюсами со значением `ε²`:
    `ε ⋆_ε b = ε²` для любого `b` и `a ⋆_ε (-ε) = ε²` для любого `a`. -/
theorem skew_constant_poles_bifurcation (ε a b : Int) :
    skewOp ε ε b = ε * ε ∧
    skewOp ε a (-ε) = ε * ε ∧
    (ε ≠ 0 → ε ≠ -ε) := by
  unfold skewOp
  refine ⟨?_, ?_, fun hε h => by omega⟩
  · have h1 : ε * (ε - b) = ε * ε - ε * b := Int.mul_sub ε ε b
    rw [h1]; omega
  · have h1 : a - -ε = a + ε := by omega
    have h2 : a * -ε = -(a * ε) := Int.mul_neg a ε
    have h3 : ε * (a + ε) = ε * a + ε * ε := Int.mul_add ε a ε
    have h4 : a * ε = ε * a := Int.mul_comm a ε
    rw [h1, h2, h3, h4]; omega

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
  have L1 : (a * b + ε * (a - b)) * c = (a * b) * c + (ε * (a - b)) * c :=
    Int.add_mul _ _ c
  have L2 : ε * (a * b + ε * (a - b) - c) =
      ε * (a * b) + ε * (ε * (a - b)) - ε * c := by
    rw [Int.mul_sub, Int.mul_add]
  have R1 : a * (b * c + ε * (b - c)) = a * (b * c) + a * (ε * (b - c)) :=
    Int.mul_add a _ _
  have R2 : ε * (a - (b * c + ε * (b - c))) =
      ε * a - ε * (b * c) - ε * (ε * (b - c)) := by
    have t : a - (b * c + ε * (b - c)) = a - b * c - ε * (b - c) := by omega
    rw [t, Int.mul_sub, Int.mul_sub]
  have h_assoc_mul : (a * b) * c = a * (b * c) := Int.mul_assoc a b c
  have e1 : ε * (a - b) = ε * a - ε * b := Int.mul_sub ε a b
  have e2 : ε * (b - c) = ε * b - ε * c := Int.mul_sub ε b c
  have e3 : (ε * a - ε * b) * c = ε * (a * c) - ε * (b * c) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  have e4 : a * (ε * b - ε * c) = ε * (a * b) - ε * (a * c) := by
    rw [Int.mul_sub]
    have c1 : a * (ε * b) = ε * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a ε, Int.mul_assoc]
    have c2 : a * (ε * c) = ε * (a * c) := by
      rw [← Int.mul_assoc, Int.mul_comm a ε, Int.mul_assoc]
    rw [c1, c2]
  have e5 : ε * (ε * a - ε * b) = ε * (ε * a) - ε * (ε * b) := Int.mul_sub ε _ _
  have e6 : ε * (ε * b - ε * c) = ε * (ε * b) - ε * (ε * c) := Int.mul_sub ε _ _
  have rhs1 : ε * (ε * (a - c) + (2 * (a * c) - a - c)) =
      ε * (ε * (a - c)) + ε * (2 * (a * c) - a - c) := Int.mul_add ε _ _
  have rhs2 : ε * (a - c) = ε * a - ε * c := Int.mul_sub ε a c
  have rhs3 : ε * (ε * a - ε * c) = ε * (ε * a) - ε * (ε * c) := Int.mul_sub ε _ _
  have rhs4 : ε * (2 * (a * c) - a - c) =
      2 * (ε * (a * c)) - ε * a - ε * c := by
    rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm ε 2, Int.mul_assoc]
  have ec : (ε * (a - b)) * c = ε * (a * c) - ε * (b * c) := by rw [e1, e3]
  have ae : a * (ε * (b - c)) = ε * (a * b) - ε * (a * c) := by rw [e2, e4]
  have ee1 : ε * (ε * (a - b)) = ε * (ε * a) - ε * (ε * b) := by rw [e1, e5]
  have ee2 : ε * (ε * (b - c)) = ε * (ε * b) - ε * (ε * c) := by rw [e2, e6]
  rw [L1, L2, R1, R2, h_assoc_mul, ec, ae, ee1, ee2, rhs1, rhs2, rhs3, rhs4]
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
