------------------------------------------------------------------------------
-- === [SKEW-MAGMA PROJECTIVE ORDER: ЧАСТЬ 1/2 НАЧАЛО] ===
/-
  SkewMagma_ProjectiveOrder.lean
  Универсальный механизм погружения ПРОИЗВОЛЬНОГО проективного порядка `q`
  в суперпозицию классической и разностной магм в кольце Зингера `ℤ / N(q)ℤ`,
  где `N(q) = q² + q + 1`.
  Pure Lean 4 (`Init` only, zero `Mathlib`, конструктивные доказательства для всех `q`).
-/

import SkewMagma_Algebra

namespace MagmaProjective

/-! ==========================================================================
    I. УНИВЕРСАЛЬНАЯ ПРОЕКТИВНАЯ ОБОЛОЧКА `N(q) = q² + q + 1` И КРУГОВОЕ ТОЖДЕСТВО
    ========================================================================== -/

/-- Размер проективной плоскости `PG(2, q)` (порядок группы Зингера): `N(q) = q² + q + 1`. -/
def shellSize (q : Nat) : Nat :=
  q * q + q + 1

/-- `shellSize q` строго положителен для любого `q : Nat`. -/
theorem shellSize_pos (q : Nat) : 0 < shellSize q := by
  unfold shellSize
  omega

/-- При `q ≥ 2` оболочка `N(q) ≥ 7`, и все базовые элементы `{0, 1, 2, q, q², q² + 1}`
    строго меньше `N(q)`. -/
theorem shellSize_bounds {q : Nat} (hq : 2 ≤ q) :
    7 ≤ shellSize q ∧
    q < shellSize q ∧
    q * q < shellSize q ∧
    q * q + 1 < shellSize q := by
  unfold shellSize
  have hq2 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Теорема 1.1 (Универсальное круговое тождество Фробениуса–Зингера):
    Для любого `q ≥ 1` выполняется `q³ = (q - 1) * N(q) + 1` в `ℕ`,
    и в целых числах `q * (q * q) = 1 + ((q : Int) - 1) * (shellSize q : Int)`. -/
theorem universal_cyclotomic_identity (q : Nat) :
    (q : Int) * ((q : Int) * (q : Int)) =
      1 + ((q : Int) - 1) * (shellSize q : Int) := by
  unfold shellSize
  have h1 : ((q * q + q + 1 : Nat) : Int) = (q : Int) * (q : Int) + (q : Int) + 1 := by
    push_cast
    omega
  rw [h1]
  have h2 : ((q : Int) - 1) * ((q : Int) * (q : Int) + (q : Int) + 1) =
      (q : Int) * ((q : Int) * (q : Int)) + (q : Int) * (q : Int) + (q : Int) -
      ((q : Int) * (q : Int) + (q : Int) + 1) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
  rw [h2]
  omega

/-! ==========================================================================
    II. СУПЕРПОЗИЦИЯ МАГМ И РАЗНОСТНАЯ КВАЗИГРУППА В КОЛЬЦЕ ЗИНГЕРА `ℤ / N(q)ℤ`
    ========================================================================== -/

/-- Канонический представитель в кольце Зингера `{0, ..., N(q) - 1}`. -/
def modN (q : Nat) (x : Int) : Nat :=
  (x % (shellSize q : Int)).toNat

/-- Косая магма (суперпозиция `S + A_q`) в кольце проективного порядка `q`:
    `a ⋆_q b = (a * b + q * (a - b)) mod (q² + q + 1)`. -/
def skewOpShell (q a b : Nat) : Nat :=
  modN q (skewOp (q : Int) (a : Int) (b : Int))

/-- Чистая разностная магма (оператор разности Зингера, скрученный автоморфизмом Фробениуса `q`):
    `a ⊖_q b = q * (a - b) mod (q² + q + 1)`. -/
def diffOpShell (q a b : Nat) : Nat :=
  modN q (skewPart (q : Int) (a : Int) (b : Int))

private theorem modN_def (q : Nat) (x : Int) :
    modN q x = (x % (shellSize q : Int)).toNat := rfl

private theorem shellSize_int_ne_zero (q : Nat) : (shellSize q : Int) ≠ 0 := by
  have h := shellSize_pos q
  omega

private theorem modN_eq_iff (q : Nat) (x y : Int) :
    modN q x = modN q y ↔ x % (shellSize q : Int) = y % (shellSize q : Int) := by
  rw [modN_def, modN_def]
  have hne := shellSize_int_ne_zero q
  have hx0 : 0 ≤ x % (shellSize q : Int) := Int.emod_nonneg x hne
  have hy0 : 0 ≤ y % (shellSize q : Int) := Int.emod_nonneg y hne
  constructor
  · intro h
    have h1 : ((x % (shellSize q : Int)).toNat : Int) = ((y % (shellSize q : Int)).toNat : Int) :=
      congrArg Int.ofNat h
    rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at h1
    exact h1
  · intro h
    rw [h]

private theorem modN_of_lt (q k : Nat) (hk : k < shellSize q) :
    modN q (k : Int) = k := by
  rw [modN_def]
  have hmod : (k : Int) % (shellSize q : Int) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hk)
  rw [hmod]
  rfl

private theorem modN_add_mul_N (q : Nat) (x k : Int) :
    modN q (x + (shellSize q : Int) * k) = modN q x := by
  rw [modN_eq_iff, Int.mul_comm (shellSize q : Int) k, Int.add_mul_emod_self_right]

private theorem modN_mul_left (q : Nat) (c x : Int) :
    modN q (c * (modN q x : Int)) = modN q (c * x) := by
  rw [modN_eq_iff, modN_def]
  have hx0 : 0 ≤ x % (shellSize q : Int) := Int.emod_nonneg x (shellSize_int_ne_zero q)
  rw [Int.toNat_of_nonneg hx0, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Теорема 2.1 (Универсальная обратимость элемента `q` в кольце `ℤ / N(q)ℤ`):
    Для любого `q : Nat` квадрат `q²` является двусторонним мультипликативным обратным к `q`:
    `q² * (q * x) ≡ x (mod N(q))`. -/
theorem universal_inv_q_modN (q : Nat) (x : Int) :
    modN q (((q : Int) * (q : Int)) * ((q : Int) * x)) = modN q x := by
  rw [modN_eq_iff]
  have hcyc := universal_cyclotomic_identity q
  have hprod : ((q : Int) * (q : Int)) * ((q : Int) * x) =
      x + (((q : Int) - 1) * x) * (shellSize q : Int) := by
    have hassoc : ((q : Int) * (q : Int)) * ((q : Int) * x) =
        ((q : Int) * ((q : Int) * (q : Int))) * x := by
      rw [← Int.mul_assoc, Int.mul_comm ((q : Int) * (q : Int)) (q : Int)]
    rw [hassoc, hcyc, Int.add_mul, Int.one_mul, Int.mul_assoc ((q : Int) - 1) (shellSize q : Int) x,
        Int.mul_comm (shellSize q : Int) x, ← Int.mul_assoc ((q : Int) - 1) x (shellSize q : Int)]
  rw [hprod, Int.add_mul_emod_self_right]

private theorem eq_of_sub_emodN_zero (q x y : Nat) (hx : x < shellSize q) (hy : y < shellSize q)
    (hdiff : ((x : Int) - (y : Int)) % (shellSize q : Int) = 0) : x = y := by
  let N : Int := (shellSize q : Int)
  have hN : 0 < N := Int.ofNat_lt.mpr (shellSize_pos q)
  have hlt : -N < (x : Int) - (y : Int) ∧ (x : Int) - (y : Int) < N := by
    dsimp only [N]; omega
  have hmod_small : ((x : Int) - (y : Int)) % N = (x : Int) - (y : Int) ∨
                    ((x : Int) - (y : Int)) % N = (x : Int) - (y : Int) + N := by
    by_cases hnonneg : 0 ≤ (x : Int) - (y : Int)
    · left; exact Int.emod_eq_of_lt hnonneg hlt.2
    · right
      have hpos : 0 ≤ (x : Int) - (y : Int) + N := by omega
      have hlt2 : (x : Int) - (y : Int) + N < N := by omega
      have hshift : ((x : Int) - (y : Int) + N) % N = ((x : Int) - (y : Int)) % N := by
        have h1 : (x : Int) - (y : Int) + N = ((x : Int) - (y : Int)) + 1 * N := by omega
        rw [h1, Int.add_mul_emod_self_right]
      rw [← hshift, Int.emod_eq_of_lt hpos hlt2]
  dsimp only [N] at hmod_small hlt
  omega

/-- Теорема 2.2 (Универсальный закон квазигруппы Зингера для любого проективного порядка `q`):
    Для ЛЮБОГО `q : Nat` (включая случаи составного `N(q)`) чистая разностная магма
    `diffOpShell q a b = q * (a - b) mod N(q)` является строгой двусторонне сократимой
    квазигруппой (формирует латинский квадрат на `{0, ..., q² + q}`). -/
theorem universal_diffShell_latin_square (q : Nat) :
    (∀ a b₁ b₂ : Nat, b₁ < shellSize q → b₂ < shellSize q →
      diffOpShell q a b₁ = diffOpShell q a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Nat, a₁ < shellSize q → a₂ < shellSize q →
      diffOpShell q a₁ b = diffOpShell q a₂ b → a₁ = a₂) := by
  dsimp only [diffOpShell, skewPart]
  let q2 : Int := (q : Int) * (q : Int)
  refine ⟨?_, ?_⟩
  · intro a b₁ b₂ hb₁ hb₂ h
    have hmul : modN q (q2 * ((q : Int) * ((a : Int) - (b₁ : Int)))) =
                modN q (q2 * ((q : Int) * ((a : Int) - (b₂ : Int)))) := by
      rw [← modN_mul_left q q2, h, modN_mul_left q q2]
    dsimp only [q2] at hmul
    rw [universal_inv_q_modN, universal_inv_q_modN, modN_eq_iff] at hmul
    have hdiff : ((b₂ : Int) - (b₁ : Int)) % (shellSize q : Int) = 0 := by
      have hsub : (b₂ : Int) - (b₁ : Int) = ((a : Int) - (b₁ : Int)) - ((a : Int) - (b₂ : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact (eq_of_sub_emodN_zero q b₂ b₁ hb₂ hb₁ hdiff).symm
  · intro a₁ a₂ b ha₁ ha₂ h
    have hmul : modN q (q2 * ((q : Int) * ((a₁ : Int) - (b : Int)))) =
                modN q (q2 * ((q : Int) * ((a₂ : Int) - (b : Int)))) := by
      rw [← modN_mul_left q q2, h, modN_mul_left q q2]
    dsimp only [q2] at hmul
    rw [universal_inv_q_modN, universal_inv_q_modN, modN_eq_iff] at hmul
    have hdiff : ((a₁ : Int) - (a₂ : Int)) % (shellSize q : Int) = 0 := by
      have hsub : (a₁ : Int) - (a₂ : Int) = ((a₁ : Int) - (b : Int)) - ((a₂ : Int) - (b : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact eq_of_sub_emodN_zero q a₁ a₂ ha₁ ha₂ hdiff

-- === [SKEW-MAGMA PROJECTIVE ORDER: ЧАСТЬ 1/2 КОНЕЦ] ===
------------------------------------------------------------------------------
-- === [SKEW-MAGMA PROJECTIVE ORDER: ЧАСТЬ 1/2 НАЧАЛО] ===
/-
  SkewMagma_ProjectiveOrder.lean
  Универсальный механизм погружения ПРОИЗВОЛЬНОГО проективного порядка `q`
  в суперпозицию классической и разностной магм в кольце Зингера `ℤ / N(q)ℤ`,
  где `N(q) = q² + q + 1`, с конструктивной 3-циклической обструкцией
  и регулярным перестановочным представлением пары Фробениуса–Зингера `(T_q, F_q)`.
  Pure Lean 4 (`Init` only, zero `Mathlib`, конструктивные доказательства для всех `q`).
-/

import SkewMagma_Algebra

namespace MagmaProjective

/-! ==========================================================================
    I. УНИВЕРСАЛЬНАЯ ПРОЕКТИВНАЯ ОБОЛОЧКА `N(q) = q² + q + 1` И КРУГОВОЕ ТОЖДЕСТВО
    ========================================================================== -/

/-- Размер проективной плоскости `PG(2, q)` (порядок группы Зингера): `N(q) = q² + q + 1`. -/
def shellSize (q : Nat) : Nat :=
  q * q + q + 1

/-- `shellSize q` строго положителен для любого `q : Nat`. -/
theorem shellSize_pos (q : Nat) : 0 < shellSize q := by
  unfold shellSize
  omega

/-- При `q ≥ 2` оболочка `N(q) ≥ 7`, и все базовые элементы `{0, 1, 2, q, q², q² + 1}`
    строго меньше `N(q)`. -/
theorem shellSize_bounds {q : Nat} (hq : 2 ≤ q) :
    7 ≤ shellSize q ∧
    q < shellSize q ∧
    q * q < shellSize q ∧
    q * q + 1 < shellSize q := by
  unfold shellSize
  have hq2 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- Теорема 1.1 (Универсальное круговое тождество Фробениуса–Зингера):
    Для любого `q : Nat` в целых числах выполняется
    `q * (q * q) = 1 + ((q : Int) - 1) * (shellSize q : Int)`. -/
theorem universal_cyclotomic_identity (q : Nat) :
    (q : Int) * ((q : Int) * (q : Int)) =
      1 + ((q : Int) - 1) * (shellSize q : Int) := by
  unfold shellSize
  have h1 : ((q * q + q + 1 : Nat) : Int) = (q : Int) * (q : Int) + (q : Int) + 1 := by
    push_cast
    omega
  rw [h1]
  have h2 : ((q : Int) - 1) * ((q : Int) * (q : Int) + (q : Int) + 1) =
      (q : Int) * ((q : Int) * (q : Int)) + (q : Int) * (q : Int) + (q : Int) -
      ((q : Int) * (q : Int) + (q : Int) + 1) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
  rw [h2]
  omega

/-! ==========================================================================
    II. СУПЕРПОЗИЦИЯ МАГМ И РАЗНОСТНАЯ КВАЗИГРУППА В КОЛЬЦЕ ЗИНГЕРА `ℤ / N(q)ℤ`
    ========================================================================== -/

/-- Канонический представитель в кольце Зингера `{0, ..., N(q) - 1}`. -/
def modN (q : Nat) (x : Int) : Nat :=
  (x % (shellSize q : Int)).toNat

/-- Косая магма (суперпозиция `S + A_q`) в кольце проективного порядка `q`:
    `a ⋆_q b = (a * b + q * (a - b)) mod (q² + q + 1)`. -/
def skewOpShell (q a b : Nat) : Nat :=
  modN q (skewOp (q : Int) (a : Int) (b : Int))

/-- Чистая разностная магма (оператор разности Зингера, скрученный автоморфизмом Фробениуса `q`):
    `a ⊖_q b = q * (a - b) mod (q² + q + 1)`. -/
def diffOpShell (q a b : Nat) : Nat :=
  modN q (skewPart (q : Int) (a : Int) (b : Int))

private theorem modN_def (q : Nat) (x : Int) :
    modN q x = (x % (shellSize q : Int)).toNat := rfl

private theorem shellSize_int_ne_zero (q : Nat) : (shellSize q : Int) ≠ 0 := by
  have h := shellSize_pos q
  omega

theorem modN_eq_iff (q : Nat) (x y : Int) :
    modN q x = modN q y ↔ x % (shellSize q : Int) = y % (shellSize q : Int) := by
  rw [modN_def, modN_def]
  have hne := shellSize_int_ne_zero q
  have hx0 : 0 ≤ x % (shellSize q : Int) := Int.emod_nonneg x hne
  have hy0 : 0 ≤ y % (shellSize q : Int) := Int.emod_nonneg y hne
  constructor
  · intro h
    have h1 : ((x % (shellSize q : Int)).toNat : Int) = ((y % (shellSize q : Int)).toNat : Int) :=
      congrArg Int.ofNat h
    rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hy0] at h1
    exact h1
  · intro h
    rw [h]

theorem modN_of_lt (q k : Nat) (hk : k < shellSize q) :
    modN q (k : Int) = k := by
  rw [modN_def]
  have hmod : (k : Int) % (shellSize q : Int) = (k : Int) :=
    Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hk)
  rw [hmod]
  rfl

theorem modN_of_nat (q k : Nat) :
    modN q (k : Int) = k % shellSize q := by
  have hdiv : k = shellSize q * (k / shellSize q) + k % shellSize q :=
    (Nat.div_add_mod k (shellSize q)).symm
  have hlt : k % shellSize q < shellSize q :=
    Nat.mod_lt k (shellSize_pos q)
  have hcast : (k : Int) = (shellSize q : Int) * ((k / shellSize q : Nat) : Int) +
      ((k % shellSize q : Nat) : Int) := by
    calc (k : Int)
        = ((shellSize q * (k / shellSize q) + k % shellSize q : Nat) : Int) := congrArg Nat.cast hdiv
      _ = (shellSize q : Int) * ((k / shellSize q : Nat) : Int) +
            ((k % shellSize q : Nat) : Int) := by push_cast; rfl
  have hmod_eq : modN q (k : Int) = modN q ((k % shellSize q : Nat) : Int) := by
    rw [modN_eq_iff, hcast, Int.add_comm, Int.add_mul_emod_self_left]
  rw [hmod_eq, modN_of_lt q (k % shellSize q) hlt]

theorem modN_mul_left (q : Nat) (c x : Int) :
    modN q (c * (modN q x : Int)) = modN q (c * x) := by
  rw [modN_eq_iff, modN_def]
  have hx0 : 0 ≤ x % (shellSize q : Int) := Int.emod_nonneg x (shellSize_int_ne_zero q)
  rw [Int.toNat_of_nonneg hx0, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Теорема 2.1 (Универсальная обратимость элемента `q` в кольце `ℤ / N(q)ℤ`):
    Для любого `q : Nat` квадрат `q²` является двусторонним мультипликативным обратным к `q`:
    `q² * (q * x) ≡ x (mod N(q))`. -/
theorem universal_inv_q_modN (q : Nat) (x : Int) :
    modN q (((q : Int) * (q : Int)) * ((q : Int) * x)) = modN q x := by
  rw [modN_eq_iff]
  have hcyc := universal_cyclotomic_identity q
  have hprod : ((q : Int) * (q : Int)) * ((q : Int) * x) =
      x + (((q : Int) - 1) * x) * (shellSize q : Int) := by
    have hassoc : ((q : Int) * (q : Int)) * ((q : Int) * x) =
        ((q : Int) * ((q : Int) * (q : Int))) * x := by
      rw [← Int.mul_assoc, Int.mul_comm ((q : Int) * (q : Int)) (q : Int)]
    rw [hassoc, hcyc, Int.add_mul, Int.one_mul, Int.mul_assoc ((q : Int) - 1) (shellSize q : Int) x,
        Int.mul_comm (shellSize q : Int) x, ← Int.mul_assoc ((q : Int) - 1) x (shellSize q : Int)]
  rw [hprod, Int.add_mul_emod_self_right]

private theorem eq_of_sub_emodN_zero (q x y : Nat) (hx : x < shellSize q) (hy : y < shellSize q)
    (hdiff : ((x : Int) - (y : Int)) % (shellSize q : Int) = 0) : x = y := by
  let N : Int := (shellSize q : Int)
  have hN : 0 < N := Int.ofNat_lt.mpr (shellSize_pos q)
  have hlt : -N < (x : Int) - (y : Int) ∧ (x : Int) - (y : Int) < N := by
    dsimp only [N]; omega
  have hmod_small : ((x : Int) - (y : Int)) % N = (x : Int) - (y : Int) ∨
                    ((x : Int) - (y : Int)) % N = (x : Int) - (y : Int) + N := by
    by_cases hnonneg : 0 ≤ (x : Int) - (y : Int)
    · left; exact Int.emod_eq_of_lt hnonneg hlt.2
    · right
      have hpos : 0 ≤ (x : Int) - (y : Int) + N := by omega
      have hlt2 : (x : Int) - (y : Int) + N < N := by omega
      have hshift : ((x : Int) - (y : Int) + N) % N = ((x : Int) - (y : Int)) % N := by
        have h1 : (x : Int) - (y : Int) + N = ((x : Int) - (y : Int)) + 1 * N := by omega
        rw [h1, Int.add_mul_emod_self_right]
      rw [← hshift, Int.emod_eq_of_lt hpos hlt2]
  dsimp only [N] at hmod_small hlt
  omega

/-- Теорема 2.2 (Универсальный закон квазигруппы Зингера для любого проективного порядка `q`):
    Для ЛЮБОГО `q : Nat` чистая разностная магма `diffOpShell q a b = q * (a - b) mod N(q)`
    является строгой двусторонне сократимой квазигруппой (формирует латинский квадрат на `{0, ..., q² + q}`). -/
theorem universal_diffShell_latin_square (q : Nat) :
    (∀ a b₁ b₂ : Nat, b₁ < shellSize q → b₂ < shellSize q →
      diffOpShell q a b₁ = diffOpShell q a b₂ → b₁ = b₂) ∧
    (∀ a₁ a₂ b : Nat, a₁ < shellSize q → a₂ < shellSize q →
      diffOpShell q a₁ b = diffOpShell q a₂ b → a₁ = a₂) := by
  dsimp only [diffOpShell, skewPart]
  let q2 : Int := (q : Int) * (q : Int)
  refine ⟨?_, ?_⟩
  · intro a b₁ b₂ hb₁ hb₂ h
    have hmul : modN q (q2 * ((q : Int) * ((a : Int) - (b₁ : Int)))) =
                modN q (q2 * ((q : Int) * ((a : Int) - (b₂ : Int)))) := by
      rw [← modN_mul_left q q2, h, modN_mul_left q q2]
    dsimp only [q2] at hmul
    rw [universal_inv_q_modN, universal_inv_q_modN, modN_eq_iff] at hmul
    have hdiff : ((b₂ : Int) - (b₁ : Int)) % (shellSize q : Int) = 0 := by
      have hsub : (b₂ : Int) - (b₁ : Int) = ((a : Int) - (b₁ : Int)) - ((a : Int) - (b₂ : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact (eq_of_sub_emodN_zero q b₂ b₁ hb₂ hb₁ hdiff).symm
  · intro a₁ a₂ b ha₁ ha₂ h
    have hmul : modN q (q2 * ((q : Int) * ((a₁ : Int) - (b : Int)))) =
                modN q (q2 * ((q : Int) * ((a₂ : Int) - (b : Int)))) := by
      rw [← modN_mul_left q q2, h, modN_mul_left q q2]
    dsimp only [q2] at hmul
    rw [universal_inv_q_modN, universal_inv_q_modN, modN_eq_iff] at hmul
    have hdiff : ((a₁ : Int) - (a₂ : Int)) % (shellSize q : Int) = 0 := by
      have hsub : (a₁ : Int) - (a₂ : Int) = ((a₁ : Int) - (b : Int)) - ((a₂ : Int) - (b : Int)) := by omega
      rw [hsub, Int.sub_emod, hmul, ← Int.sub_emod]
      simp
    exact eq_of_sub_emodN_zero q a₁ a₂ ha₁ ha₂ hdiff

-- === [SKEW-MAGMA PROJECTIVE ORDER: ЧАСТЬ 1/2 КОНЕЦ] ===
