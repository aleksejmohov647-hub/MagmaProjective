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

 /-! ==========================================================================
    III. КОНСТРУКТИВНАЯ ТЕОРЕМА О 3-ОРБИТЕ ФРОБЕНИУСА И ОБСТРУКЦИИ ЗИНГЕРА
    ========================================================================== -/

/-- Возведение в степень в кольце Зингера `ℤ / N(q)ℤ` (на чистом `Nat`). -/
def powModN (q base : Nat) : Nat → Nat
  | 0 => 1 % shellSize q
  | k + 1 => (powModN q base k * base) % shellSize q

private theorem powModN_mod_self (q base k : Nat) :
    powModN q base k % shellSize q = powModN q base k := by
  cases k <;> exact Nat.mod_mod _ _

private theorem powModN_add (q base a b : Nat) :
private theorem powModN_add (q base a b : Nat) :
    powModN q base (a + b) = (powModN q base a * powModN q base b) % shellSize q := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    dsimp only [powModN]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_one, powModN_mod_self]
  | succ m ih =>
    rw [Nat.add_succ]
    dsimp only [powModN]
    rw [ih, Nat.mul_mod ((powModN q base a * powModN q base m) % shellSize q) base,
        Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod (powModN q base a) (powModN q base m * base),
        powModN_mod_self]

private theorem powModN_mul (q base a b : Nat) :
    powModN q base (a * b) = powModN q (powModN q base a) b := by
  induction b with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, powModN_add]
    dsimp only [powModN]
    rw [ih]

/-- Вспомогательное тождество в `ℕ`: для любого `q ≥ 1` выполнено `q³ = 1 + (q - 1) * N(q)`. -/
private theorem q_cube_nat_id {q : Nat} (hq1 : 1 ≤ q) :
    q * q * q = 1 + (q - 1) * shellSize q := by
  unfold shellSize
  have h1 : (q - 1) * (q * q + q + 1) + 1 =
      (q - 1) * (q * q) + ((q - 1) * q + (q - 1) + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have h2 : (q - 1) * q + (q - 1) + 1 = q * q := by
    calc (q - 1) * q + (q - 1) + 1
        = (q - 1) * q + ((q - 1) + 1) := by omega
      _ = (q - 1) * q + q := by rw [Nat.sub_add_cancel hq1]
      _ = ((q - 1) + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * q := by rw [Nat.sub_add_cancel hq1]
  have h3 : (q - 1) * (q * q) + q * q = q * q * q := by
    calc (q - 1) * (q * q) + q * q
        = ((q - 1) + 1) * (q * q) := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * (q * q) := by rw [Nat.sub_add_cancel hq1]
      _ = q * q * q := Nat.mul_comm q (q * q)
  omega

/-- При `q ≥ 2` выполняются точные редукции `q² ≡ q² (mod N(q))` и `q³ ≡ 1 (mod N(q))`. -/
theorem q_sq_and_cube_modN {q : Nat} (hq : 2 ≤ q) :
    powModN q q 2 = q * q ∧
    powModN q q 3 = 1 := by
  obtain ⟨h7, hq_lt, hq2_lt, _⟩ := shellSize_bounds hq
  have h1_lt : 1 < shellSize q := by omega
  have hp1 : powModN q q 1 = q := by
    dsimp only [powModN]
    rw [Nat.mod_eq_of_lt h1_lt, Nat.one_mul, Nat.mod_eq_of_lt hq_lt]
  have hp2 : powModN q q 2 = q * q := by
    have h11 : 2 = 1 + 1 := rfl
    rw [h11, powModN_add, hp1, Nat.mod_eq_of_lt hq2_lt]
  have hp3 : powModN q q 3 = 1 := by
    have h21 : 3 = 2 + 1 := rfl
    rw [h21, powModN_add, hp2, hp1, q_cube_nat_id (by omega : 1 ≤ q),
        Nat.mul_comm (q - 1) (shellSize q), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h1_lt]
  exact ⟨hp2, hp3⟩

/-- Значения степеней квадрата полюсов `q²` на остатках `{0, 1, 2, 3}` по модулю `N(q)` при `q ≥ 2`. -/
theorem q_sq_powModN_small {q : Nat} (hq : 2 ≤ q) :
    powModN q (q * q) 0 = 1 ∧
    powModN q (q * q) 1 = q * q ∧
    powModN q (q * q) 2 = q ∧
    powModN q (q * q) 3 = 1 := by
  obtain ⟨h7, hq_lt, hq2_lt, _⟩ := shellSize_bounds hq
  obtain ⟨hp2, hp3⟩ := q_sq_and_cube_modN hq
  have h1_lt : 1 < shellSize q := by omega
  have h0 : powModN q (q * q) 0 = 1 := Nat.mod_eq_of_lt h1_lt
  have h1 : powModN q (q * q) 1 = q * q := by
    dsimp only [powModN]
    rw [Nat.mod_eq_of_lt h1_lt, Nat.one_mul, Nat.mod_eq_of_lt hq2_lt]
  have h2 : powModN q (q * q) 2 = q := by
    have hp1 : powModN q q 1 = q := by
      dsimp only [powModN]
      rw [Nat.mod_eq_of_lt h1_lt, Nat.one_mul, Nat.mod_eq_of_lt hq_lt]
    rw [← hp2, ← powModN_mul]
    have h4 : 2 * 2 = 3 + 1 := rfl
    rw [h4, powModN_add, hp3, hp1, Nat.one_mul, Nat.mod_eq_of_lt hq_lt]
  have h3 : powModN q (q * q) 3 = 1 := by
    rw [← hp2, ← powModN_mul]
    have h6 : 2 * 3 = 3 + 3 := rfl
    rw [h6, powModN_add, hp3, Nat.one_mul, Nat.mod_eq_of_lt h1_lt]
  exact ⟨h0, h1, h2, h3⟩

/-- Теорема 3.1 (Универсальный критерий 3-циклической обструкции Зингера для всех `q ≥ 2`):
    В кольце проективного порядка `N(q) = q² + q + 1` для любого `q ≥ 2` и любого показателя `k : Nat`:
    1) `(q²)^k ≡ 1 (mod N(q)) ↔ k % 3 = 0` (строгий 3-цикл `H₃ = {1, q, q²}`).
    2) Элемент `q²` не может одновременно лежать в мультипликативных подгруппах
       показателя `q` и показателя `q + 1`: `¬ ((q²)^q ≡ 1 ∧ (q²)^(q+1) ≡ 1 (mod N(q)))`. -/
theorem universal_singer_three_cycle_criterion {q : Nat} (hq : 2 ≤ q) (k : Nat) :
    (powModN q (q * q) k = 1 ↔ k % 3 = 0) ∧
    ¬ (powModN q (q * q) q = 1 ∧ powModN q (q * q) (q + 1) = 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := q_sq_powModN_small hq
  have h1_lt : 1 < shellSize q := by
    have := (shellSize_bounds hq).1; omega
  have hq2_ne1 : q * q ≠ 1 := by
    have : 4 ≤ q * q := Nat.mul_le_mul hq hq; omega
  have hq_ne1 : q ≠ 1 := by omega
  have h_iff : ∀ m : Nat, powModN q (q * q) m = 1 ↔ m % 3 = 0 := by
    intro m
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have h3m : powModN q (q * q) (3 * (m / 3)) = 1 := by
      rw [powModN_mul, h3]
      induction (m / 3) with
      | zero => exact h0
      | succ d ih =>
        dsimp only [powModN]
        rw [ih, Nat.one_mul, Nat.mod_eq_of_lt h1_lt]
    have hred : powModN q (q * q) m = powModN q (q * q) (m % 3) := by
      calc powModN q (q * q) m
          = powModN q (q * q) (3 * (m / 3) + m % 3) := congrArg (powModN q (q * q)) hdiv
        _ = (powModN q (q * q) (3 * (m / 3)) * powModN q (q * q) (m % 3)) % shellSize q := powModN_add _ _ _ _
        _ = powModN q (q * q) (m % 3) := by rw [h3m, Nat.one_mul, powModN_mod_self]
    rw [hred]
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with hr0 | hr1 | hr2
    · rw [hr0, h0]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [hr1, h1]; exact ⟨fun h => False.elim (hq2_ne1 h), fun h => by omega⟩
    · rw [hr2, h2]; exact ⟨fun h => False.elim (hq_ne1 h), fun h => by omega⟩
  refine ⟨h_iff k, fun ⟨hq_eq, hq1_eq⟩ => ?_⟩
  have hm1 : q % 3 = 0 := (h_iff q).mp hq_eq
  have hm2 : (q + 1) % 3 = 0 := (h_iff (q + 1)).mp hq1_eq
  omega

/-! ==========================================================================
    IV. РЕГУЛЯРНОЕ ПЕРЕСТАНОВОЧНОЕ ПРЕДСТАВЛЕНИЕ ПАРЫ ЗИНГЕРА–ФРОБЕНИУСА
    ========================================================================== -/

/-- Матрица циклического сдвига Зингера `T_q` в пространстве размерности `N(q)`:
    `(T_q)_{i, j} = 1 ↔ i ≡ j + 1 (mod N(q))`. -/
def singerShiftMat (q : Nat) (i j : Fin (shellSize q)) : Int :=
  if i.val = (j.val + 1) % shellSize q then 1 else 0

/-- Матрица автоморфизма Фробениуса `F_q` в пространстве размерности `N(q)`:
    `(F_q)_{i, j} = 1 ↔ i ≡ q * j (mod N(q))`. -/
def frobeniusPermMat (q : Nat) (i j : Fin (shellSize q)) : Int :=
  if i.val = (q * j.val) % shellSize q then 1 else 0

/-- Теорема 4.1 (Свойства неподвижной точки `0`, выколотой оболочки `q(q+1)`
    и скрученной коммутации Фробениуса–Зингера):
    1) Начало координат `0` является неподвижной точкой `F_q` (`(F_q)_{0,0} = 1`),
       выделяющей выколотую оболочку чётной размерности `N(q) - 1 = q * (q + 1)`.
    2) При `1 ≤ q` сдвиг Зингера `T_q` не имеет неподвижных точек (`(T_q)_{i,i} = 0`).
    3) Отображение Фробениуса `j ↦ (q * j) % N(q)` является строгой биекцией на `{0, ..., N(q) - 1}`
       для любого `q : Nat` (с явным обратным `i ↦ (q² * i) % N(q)`).
    4) Выполняется аффинное скручивание сдвига автоморфизмом Фробениуса:
       `q * (j + 1) ≡ (q * j + q) (mod N(q))`. -/
theorem singer_frobenius_structure (q : Nat) :
    frobeniusPermMat q ⟨0, shellSize_pos q⟩ ⟨0, shellSize_pos q⟩ = 1 ∧
    shellSize q - 1 = q * (q + 1) ∧
    (1 ≤ q → ∀ i : Fin (shellSize q), singerShiftMat q i i = 0) ∧
    (∀ j : Fin (shellSize q), (q * q * ((q * j.val) % shellSize q)) % shellSize q = j.val) ∧
    (∀ j : Nat, (q * (j + 1)) % shellSize q = ((q * j) % shellSize q + q) % shellSize q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [frobeniusPermMat]
    rw [Nat.mul_zero, Nat.zero_mod]
    rfl
  · unfold shellSize
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro hq1 i
    dsimp only [singerShiftMat]
    apply ite_eq_right
    intro heq
    have hlt := i.isLt
    by_cases hlast : i.val + 1 = shellSize q
    · rw [hlast, Nat.mod_self] at heq
      have h0 : i.val = 0 := heq
      rw [h0] at hlast
      have hq2 : 1 ≤ q * q := Nat.mul_le_mul hq1 hq1
      unfold shellSize at hlast
      omega
    · have hmod : (i.val + 1) % shellSize q = i.val + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod] at heq
      omega
  · intro j
    have hinv := universal_inv_q_modN q (j.val : Int)
    rw [modN_of_lt q j.val j.isLt] at hinv
    have hmul_left : modN q (((q : Int) * (q : Int)) * (modN q ((q : Int) * (j.val : Int)) : Int)) = j.val := by
      rw [modN_mul_left, hinv]
    have hcast_qj : ((q : Int) * (j.val : Int)) = ((q * j.val : Nat) : Int) := by
      push_cast; rfl
    rw [hcast_qj, modN_of_nat q (q * j.val)] at hmul_left
    have hcast : (((q : Int) * (q : Int)) * (((q * j.val) % shellSize q : Nat) : Int)) =
        ((q * q * ((q * j.val) % shellSize q) : Nat) : Int) := by
      push_cast; rfl
    rw [hcast, modN_of_nat] at hmul_left
    exact hmul_left
  · intro j
    rw [Nat.mul_add, Nat.mul_one,
        Nat.add_mod (q * j) q (shellSize q),
        Nat.add_mod (q * j % shellSize q) q (shellSize q),
        Nat.mod_mod (q * j) (shellSize q)]

end MagmaProjective
