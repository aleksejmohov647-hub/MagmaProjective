/-
  Projective12_F157_Bridge.lean
  Этапы I, II, III, IV:
  1) Конструктивная биекция `Fin 52 × Fin 3 ↔ 𝔽_157^×` на чистом `Init`.
  2) Масштабируемость разностной магмы `diffOpF157 12` на `Fin 157`
     и инвариантность относительно группы `H₃ = {1, 12, 144}`.
  3) Геометрически замкнутый интерфейс `H3OrbitCarrier12` на `Fin 157`.
  4) Двойственность для 4 столбцов оси `L_∞` (`axis_cols_forced_of_equations`).
  5) Верификация SAT-кандидата `satCandidateList` и его спектра разностей.
  Pure Lean 4 (`Init` only, zero `Mathlib`, complete proofs).
-/

import Projective12_Orbit3_Base
import SkewMagma_F157_Part2

set_option maxRecDepth 200000

namespace MagmaProjective.Order12

open Projective157

/-- Канонический минимальный представитель `H₃`-орбиты для `x : Nat`. -/
def repH3 (x : Nat) : Nat :=
  let x1 := mul 12 x
  let x2 := mul 144 x
  Nat.min x (Nat.min x1 x2)

/-- Список из 52 минимальных представителей классов `𝔽_157^× / H₃`. -/
def cosetRepsList : List Nat :=
  (List.range 156).filterMap fun i =>
    let x := i + 1
    if repH3 x = x then some x else none

/-- Прямое отображение индекса орбиты `j : Fin 52` в представителя класса `H₃`. -/
def orbitToRep (j : Fin 52) : Nat :=
  cosetRepsList.getD j.val 0

/-- Типизированный элемент `s : Fin 3` внутри `j`-й орбиты подгруппы `H₃ = {1, 12, 144}`. -/
def orbitElem (j : Fin 52) (s : Fin 3) : Fin 157 :=
  let r := orbitToRep j
  let g := match s.val with | 0 => 1 | 1 => 12 | _ => 144
  ⟨mul g r, Nat.mod_lt _ (by decide)⟩

/-- Быстрый поиск индекса орбиты в `0..51` на чистом `Init`. -/
def findOrbitAux (r : Nat) : Nat → Option (Fin 52)
  | 0 => none
  | k + 1 =>
    if hk : k < 52 then
      if orbitToRep ⟨k, hk⟩ = r then some ⟨k, hk⟩ else findOrbitAux r k
    else findOrbitAux r k

def findOrbitIdx (r : Nat) : Option (Fin 52) :=
  findOrbitAux r 52

/-- Таблица обратного отображения `x ∈ {0..156} ↦ Option (Fin 52)`. -/
def unitToOrbitList : List (Option (Fin 52)) :=
  (List.range 157).map fun x =>
    if x = 0 then none else findOrbitIdx (repH3 x)

/-- Обратное отображение элемента `x : Fin 157` в индекс орбиты `Option (Fin 52)`. -/
def elemToOrbit (x : Fin 157) : Option (Fin 52) :=
  unitToOrbitList.getD x.val none

/-- Теорема II.1 (Полная двусторонняя биекция `Fin 52 × Fin 3 ↔ 𝔽_157^×`). -/
theorem orbit_encoding_roundtrip :
    cosetRepsList.length = 52 ∧
    unitToOrbitList.length = 157 ∧
    elemToOrbit ⟨0, by decide⟩ = none ∧
    (∀ (j : Fin 52) (s : Fin 3),
      (orbitElem j s).val ≠ 0 ∧
      elemToOrbit (orbitElem j s) = some j) ∧
    (∀ (x : Fin 157), x.val ≠ 0 → (elemToOrbit x).isSome = true) := by
  decide

/-- Теорема II.2а (Универсальная масштабируемость разностной магмы `diffOpF157 12`). -/
theorem diffOpF157_scale_equivariant (g a b : Nat) :
    diffOpF157 12 (g * a) (g * b) =
      modP ((g : Int) * (diffOpF157 12 a b : Int)) := by
  unfold diffOpF157 skewPart modP
  have hP : (P : Int) = 157 := rfl
  rw [hP]
  have hx0 : 0 ≤ (12 * ((a : Int) - (b : Int))) % 157 :=
    Int.emod_nonneg _ (by decide : (157 : Int) ≠ 0)
  have hmul_mod :
      ((g : Int) * ((12 * ((a : Int) - (b : Int))) % 157).toNat) % 157 =
      ((g : Int) * (12 * ((a : Int) - (b : Int)))) % 157 := by
    rw [Int.toNat_of_nonneg hx0, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hcast :
      (12 : Int) * (((g * a : Nat) : Int) - ((g * b : Nat) : Int)) =
      (g : Int) * (12 * ((a : Int) - (b : Int))) := by
    push_cast
    rw [Int.mul_sub, Int.mul_sub,
        ← Int.mul_assoc 12 (g : Int) (a : Int),
        ← Int.mul_assoc 12 (g : Int) (b : Int),
        Int.mul_comm 12 (g : Int),
        Int.mul_assoc (g : Int) 12 (a : Int),
        Int.mul_assoc (g : Int) 12 (b : Int)]
    exact (Int.mul_sub (g : Int) (12 * (a : Int)) (12 * (b : Int))).symm
  rw [hmul_mod, hcast]

/-- Следствие II.2б (Инвариантность разностной магмы под действием группы `H₃`). -/
theorem diffOpF157_H3_equivariant (a b : Nat) :
    diffOpF157 12 (12 * a) (12 * b) = modP (12 * (diffOpF157 12 a b : Int)) ∧
    diffOpF157 12 (144 * a) (144 * b) = modP (144 * (diffOpF157 12 a b : Int)) :=
  ⟨diffOpF157_scale_equivariant 12 a b, diffOpF157_scale_equivariant 144 a b⟩

/-- Действие элемента `s : Fin 3` группы `H₃ = {1, 12, 144}` на точку `x : Fin 157`. -/
def actH3 (s : Fin 3) (x : Fin 157) : Fin 157 :=
  let g := match s.val with | 0 => 1 | 1 => 12 | _ => 144
  ⟨mul g x.val, Nat.mod_lt _ (by decide)⟩

/-- Индикатор принадлежности точки базовой прямой (чистый `Init`). -/
def bitOf (b : Bool) : Nat := if b then 1 else 0

/-- Число общих точек двух прямых `L₁, L₂ : Fin 157 → Bool` на `Fin 157`. -/
def lineInter157 (L₁ L₂ : Fin 157 → Bool) : Nat :=
  Fin.foldl 157 (fun acc x => acc + bitOf (L₁ x && L₂ x)) 0

/-- Задача II.3 (Полный геометрически замкнутый интерфейс `H3OrbitCarrier12`). -/
structure H3OrbitCarrier12 where
  mat : Orbit3Matrix12
  valid : IsValidOrbit3Params mat
  axisLine : Fin 157 → Bool
  pencilBase : Fin 4 → Fin 157 → Bool
  baseLine : Fin 52 → Fin 157 → Bool
  h_axis_def : ∀ x : Fin 157,
    axisLine x = match elemToOrbit x with
      | none => mat.fixFix == 1
      | some j => mat.fixRow j == 3
  h_pencil_inf : ∀ p : Fin 4, pencilBase p ⟨0, by decide⟩ = true
  h_pencil_orbit_inv : ∀ (p : Fin 4) (j : Fin 52) (s : Fin 3),
    pencilBase p (orbitElem j s) = pencilBase p (orbitElem j ⟨0, by decide⟩)
  h_base_inf : ∀ i : Fin 52,
    bitOf (baseLine i ⟨0, by decide⟩) = mat.fixCol i
  h_base_orbit : ∀ (i j : Fin 52),
    bitOf (baseLine i (orbitElem j ⟨0, by decide⟩)) +
    bitOf (baseLine i (orbitElem j ⟨1, by decide⟩)) +
    bitOf (baseLine i (orbitElem j ⟨2, by decide⟩)) = mat.orbMat i j
  h_axis_base_inter : ∀ i : Fin 52,
    lineInter157 axisLine (baseLine i) = 1
  h_pencil_base_inter : ∀ (p : Fin 4) (i : Fin 52),
    lineInter157 (pencilBase p) (baseLine i) = 1
  h_base_inter : ∀ (i i' : Fin 52) (s : Fin 3),
    (i ≠ i' ∨ s.val ≠ 0) →
    lineInter157 (baseLine i) (fun x => baseLine i' (actH3 s x)) = 1

/-! ==========================================================================
    ЭТАП I (Задача I.1): Алгебраическая двойственность столбцов оси L_∞
    ========================================================================== -/

/-- Если 4 числа ≤ 3 дают в сумме 12, то каждое из них равно 3. -/
theorem four_le_three_sum_twelve (a b c d : Nat)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3)
    (hsum : a + b + c + d = 12) :
    a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by
  omega

/-- Сумма элементов в первых 4 столбцах (ось `L_∞`) для строки `i`. -/
def axisColsSum (M : Orbit3Matrix12) (i : Fin 52) : Nat :=
  M.orbMat i ⟨0, by decide⟩ + M.orbMat i ⟨1, by decide⟩ +
  M.orbMat i ⟨2, by decide⟩ + M.orbMat i ⟨3, by decide⟩

/-- Теорема I.1 (Ядро двойственности для 4 столбцов оси `L_∞`). -/
theorem axis_cols_forced_of_equations (M : Orbit3Matrix12)
    (hff : M.fixFix = 1)
    (hfr_bound : ∀ j : Fin 52, M.fixRow j ≤ 3)
    (hfr_sum :
      M.fixRow ⟨0, by decide⟩ + M.fixRow ⟨1, by decide⟩ +
      M.fixRow ⟨2, by decide⟩ + M.fixRow ⟨3, by decide⟩ = 12)
    (hfc_bound : ∀ i : Fin 52, M.fixCol i ≤ 1)
    (hdot_axis : ∀ i : Fin 52,
      M.fixFix * M.fixCol i +
      (M.fixRow ⟨0, by decide⟩ * M.orbMat i ⟨0, by decide⟩ +
       M.fixRow ⟨1, by decide⟩ * M.orbMat i ⟨1, by decide⟩ +
       M.fixRow ⟨2, by decide⟩ * M.orbMat i ⟨2, by decide⟩ +
       M.fixRow ⟨3, by decide⟩ * M.orbMat i ⟨3, by decide⟩) = 3) :
    (M.fixRow ⟨0, by decide⟩ = 3 ∧ M.fixRow ⟨1, by decide⟩ = 3 ∧
     M.fixRow ⟨2, by decide⟩ = 3 ∧ M.fixRow ⟨3, by decide⟩ = 3) ∧
    (∀ i : Fin 52,
      (M.fixCol i = 0 ∧ axisColsSum M i = 1) ∨
      (M.fixCol i = 1 ∧ axisColsSum M i = 0)) ∧
    (∀ (i : Fin 52) (j : Fin 4),
      M.orbMat i ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ ≤ 1) := by
  have h4 := four_le_three_sum_twelve
    (M.fixRow ⟨0, by decide⟩) (M.fixRow ⟨1, by decide⟩)
    (M.fixRow ⟨2, by decide⟩) (M.fixRow ⟨3, by decide⟩)
    (hfr_bound ⟨0, by decide⟩) (hfr_bound ⟨1, by decide⟩)
    (hfr_bound ⟨2, by decide⟩) (hfr_bound ⟨3, by decide⟩)
    hfr_sum
  have hrows : ∀ i : Fin 52,
      (M.fixCol i = 0 ∧ axisColsSum M i = 1) ∨
      (M.fixCol i = 1 ∧ axisColsSum M i = 0) := by
    intro i
    have hd := hdot_axis i
    rw [hff, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2] at hd
    have hfc := hfc_bound i
    unfold axisColsSum
    omega
  refine ⟨h4, hrows, ?_⟩
  intro i j
  have hi := hrows i
  unfold axisColsSum at hi
  rcases j with ⟨val, isLt⟩
  match val with
  | 0 => change M.orbMat i ⟨0, by decide⟩ ≤ 1; omega
  | 1 => change M.orbMat i ⟨1, by decide⟩ ≤ 1; omega
  | 2 => change M.orbMat i ⟨2, by decide⟩ ≤ 1; omega
  | 3 => change M.orbMat i ⟨3, by decide⟩ ≤ 1; omega

/-! ==========================================================================
    ЭТАП III–IV: Спецификация узкой SAT-модели и спектр кандидата L
    ========================================================================== -/

/-- Вес строки `L : Fin 157 → Bool` на выколотой оболочке `{1..156}`. -/
def puncturedWeight157 (L : Fin 157 → Bool) : Nat :=
  Fin.foldl 156 (fun acc i =>
    acc + bitOf (L ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) 0

/-- Число точек прямой `L` внутри `j`-й орбиты подгруппы `H₃`. -/
def orbitHitCount (L : Fin 157 → Bool) (j : Fin 52) : Nat :=
  bitOf (L (orbitElem j ⟨0, by decide⟩)) +
  bitOf (L (orbitElem j ⟨1, by decide⟩)) +
  bitOf (L (orbitElem j ⟨2, by decide⟩))

/-- Индекс орбиты в `b`-й группе пучка `∞`. -/
def pencilOrbitIdx (b : Fin 4) (k : Fin 12) : Fin 52 :=
  ⟨4 + 12 * b.val + k.val, by
    have hb := b.isLt
    have hk := k.isLt
    omega⟩

/-- Число точек прямой `L` в `b`-й группе пучка `∞` (12 орбит). -/
def pencilBlockHitCount (L : Fin 157 → Bool) (b : Fin 4) : Nat :=
  Fin.foldl 12 (fun acc k => acc + orbitHitCount L (pencilOrbitIdx b k)) 0

/-- Булева проверка допустимой нетривиальной базовой прямой `L` (Этап III.1). -/
def checkValidNontrivialBaseLine (L : Fin 157 → Bool) : Bool :=
  (L ⟨0, by decide⟩ == false) &&
  (puncturedWeight157 L == 13) &&
  (Fin.foldl 4 (fun acc k =>
    acc + orbitHitCount L ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) 0 == 1) &&
  ((List.range 4).all fun b =>
    if hb : b < 4 then pencilBlockHitCount L ⟨b, hb⟩ == 3 else false) &&
  (lineInter157 L (fun x => L (actH3 ⟨1, by decide⟩ x)) == 1) &&
  ((List.range 52).all fun j =>
    if hj : j < 52 then orbitHitCount L ⟨j, hj⟩ ≤ 2 else false)

/-- Первый 13-элементный блок-кандидат из SAT-солвера CaDiCaL. -/
def satCandidateList : List Nat :=
  [4, 132, 145, 146, 147, 149, 150, 151, 152, 153, 154, 155, 156]

/-- Предвычисленная булева таблица длины 157 для O(1)-редукции в `decide`. -/
def satCandidateTable : List Bool :=
  (List.range 157).map fun x => satCandidateList.contains x

def satCandidateLine (x : Fin 157) : Bool :=
  satCandidateTable.getD x.val false

/-- Верификация: `satCandidateLine` удовлетворяет аксиомам узкой модели. -/
theorem satCandidateLine_is_valid :
    checkValidNontrivialBaseLine satCandidateLine = true := by
  decide

/-- Однократно вычисленный список всех 169 разностей `diffOpF157 12 a b`. -/
def allDiffs12 (L : List Nat) : List Nat :=
  L.flatMap fun a => L.map fun b => diffOpF157 12 a b

/-- Кратность попадания разности `diffOpF157 12 a b` в вычет `target`. -/
def diffMultiplicity (L : List Nat) (target : Nat) : Nat :=
  (allDiffs12 L).countP (fun d => d == target)

/-- Число различных ненулевых вычетов, покрываемых разностями `a ⊖₁₂ b`. -/
def diffNonzeroCoverage (L : List Nat) : Nat :=
  let ds := allDiffs12 L
  (List.range 156).countP fun i => ds.contains (i + 1)

/-- Вырожденность интервала `149..156` в разностной магме `diffOpF157 12`:
    полюс `145` встречается 9 раз, покрывается только 50 из 156 вычетов. -/
theorem satCandidate_diff_spectrum :
    diffMultiplicity satCandidateList 145 = 9 ∧
    diffNonzeroCoverage satCandidateList = 50 := by
  decide

/-! ==========================================================================
    ЭТАП I (Задача I.1): Алгебраическая двойственность столбцов оси L_∞
    ========================================================================== -/

/-- Если 4 числа ≤ 3 дают в сумме 12, то каждое из них равно 3. -/
theorem four_le_three_sum_twelve (a b c d : Nat)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3)
    (hsum : a + b + c + d = 12) :
    a = 3 ∧ b = 3 ∧ c = 3 ∧ d = 3 := by
  omega

/-- Сумма элементов в первых 4 столбцах (ось `L_∞`) для строки `i`. -/
def axisColsSum (M : Orbit3Matrix12) (i : Fin 52) : Nat :=
  M.orbMat i ⟨0, by decide⟩ + M.orbMat i ⟨1, by decide⟩ +
  M.orbMat i ⟨2, by decide⟩ + M.orbMat i ⟨3, by decide⟩

/-- Теорема I.1 (Ядро двойственности для 4 столбцов оси `L_∞`). -/
theorem axis_cols_forced_of_equations (M : Orbit3Matrix12)
    (hff : M.fixFix = 1)
    (hfr_bound : ∀ j : Fin 52, M.fixRow j ≤ 3)
    (hfr_sum :
      M.fixRow ⟨0, by decide⟩ + M.fixRow ⟨1, by decide⟩ +
      M.fixRow ⟨2, by decide⟩ + M.fixRow ⟨3, by decide⟩ = 12)
    (hfc_bound : ∀ i : Fin 52, M.fixCol i ≤ 1)
    (hdot_axis : ∀ i : Fin 52,
      M.fixFix * M.fixCol i +
      (M.fixRow ⟨0, by decide⟩ * M.orbMat i ⟨0, by decide⟩ +
       M.fixRow ⟨1, by decide⟩ * M.orbMat i ⟨1, by decide⟩ +
       M.fixRow ⟨2, by decide⟩ * M.orbMat i ⟨2, by decide⟩ +
       M.fixRow ⟨3, by decide⟩ * M.orbMat i ⟨3, by decide⟩) = 3) :
    (M.fixRow ⟨0, by decide⟩ = 3 ∧ M.fixRow ⟨1, by decide⟩ = 3 ∧
     M.fixRow ⟨2, by decide⟩ = 3 ∧ M.fixRow ⟨3, by decide⟩ = 3) ∧
    (∀ i : Fin 52,
      (M.fixCol i = 0 ∧ axisColsSum M i = 1) ∨
      (M.fixCol i = 1 ∧ axisColsSum M i = 0)) ∧
    (∀ (i : Fin 52) (j : Fin 4),
      M.orbMat i ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ ≤ 1) := by
  have h4 := four_le_three_sum_twelve
    (M.fixRow ⟨0, by decide⟩) (M.fixRow ⟨1, by decide⟩)
    (M.fixRow ⟨2, by decide⟩) (M.fixRow ⟨3, by decide⟩)
    (hfr_bound ⟨0, by decide⟩) (hfr_bound ⟨1, by decide⟩)
    (hfr_bound ⟨2, by decide⟩) (hfr_bound ⟨3, by decide⟩)
    hfr_sum
  have hrows : ∀ i : Fin 52,
      (M.fixCol i = 0 ∧ axisColsSum M i = 1) ∨
      (M.fixCol i = 1 ∧ axisColsSum M i = 0) := by
    intro i
    have hd := hdot_axis i
    rw [hff, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2] at hd
    have hfc := hfc_bound i
    unfold axisColsSum
    omega
  refine ⟨h4, hrows, ?_⟩
  intro i j
  have hi := hrows i
  unfold axisColsSum at hi
  rcases j with ⟨val, isLt⟩
  match val with
  | 0 => change M.orbMat i ⟨0, by decide⟩ ≤ 1; omega
  | 1 => change M.orbMat i ⟨1, by decide⟩ ≤ 1; omega
  | 2 => change M.orbMat i ⟨2, by decide⟩ ≤ 1; omega
  | 3 => change M.orbMat i ⟨3, by decide⟩ ≤ 1; omega

/-! ==========================================================================
    ЭТАП III–IV: Спецификация узкой SAT-модели и спектр кандидата L
    ========================================================================== -/

/-- Вес строки `L : Fin 157 → Bool` на выколотой оболочке `{1..156}`. -/
def puncturedWeight157 (L : Fin 157 → Bool) : Nat :=
  Fin.foldl 156 (fun acc i =>
    acc + bitOf (L ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) 0

/-- Число точек прямой `L` внутри `j`-й орбиты подгруппы `H₃`. -/
def orbitHitCount (L : Fin 157 → Bool) (j : Fin 52) : Nat :=
  bitOf (L (orbitElem j ⟨0, by decide⟩)) +
  bitOf (L (orbitElem j ⟨1, by decide⟩)) +
  bitOf (L (orbitElem j ⟨2, by decide⟩))

/-- Индекс орбиты в `b`-й группе пучка `∞`. -/
def pencilOrbitIdx (b : Fin 4) (k : Fin 12) : Fin 52 :=
  ⟨4 + 12 * b.val + k.val, by
    have hb := b.isLt
    have hk := k.isLt
    omega⟩

/-- Число точек прямой `L` в `b`-й группе пучка `∞` (12 орбит). -/
def pencilBlockHitCount (L : Fin 157 → Bool) (b : Fin 4) : Nat :=
  Fin.foldl 12 (fun acc k => acc + orbitHitCount L (pencilOrbitIdx b k)) 0

/-- Булева проверка допустимой нетривиальной базовой прямой `L` (Этап III.1). -/
def checkValidNontrivialBaseLine (L : Fin 157 → Bool) : Bool :=
  (L ⟨0, by decide⟩ == false) &&
  (puncturedWeight157 L == 13) &&
  (Fin.foldl 4 (fun acc k =>
    acc + orbitHitCount L ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩) 0 == 1) &&
  ((List.range 4).all fun b =>
    if hb : b < 4 then pencilBlockHitCount L ⟨b, hb⟩ == 3 else false) &&
  (lineInter157 L (fun x => L (actH3 ⟨1, by decide⟩ x)) == 1) &&
  ((List.range 52).all fun j =>
    if hj : j < 52 then orbitHitCount L ⟨j, hj⟩ ≤ 2 else false)

/-- Первый 13-элементный блок-кандидат из SAT-солвера CaDiCaL. -/
def satCandidateList : List Nat :=
  [4, 132, 145, 146, 147, 149, 150, 151, 152, 153, 154, 155, 156]

/-- Предвычисленная булева таблица длины 157 для O(1)-редукции в `decide`. -/
def satCandidateTable : List Bool :=
  (List.range 157).map fun x => satCandidateList.contains x

def satCandidateLine (x : Fin 157) : Bool :=
  satCandidateTable.getD x.val false

/-- Верификация: `satCandidateLine` удовлетворяет аксиомам узкой модели. -/
theorem satCandidateLine_is_valid :
    checkValidNontrivialBaseLine satCandidateLine = true := by
  decide

/-- Однократно вычисленный список всех 169 разностей `diffOpF157 12 a b`. -/
def allDiffs12 (L : List Nat) : List Nat :=
  L.flatMap fun a => L.map fun b => diffOpF157 12 a b

/-- Кратность попадания разности `diffOpF157 12 a b` в вычет `target`. -/
def diffMultiplicity (L : List Nat) (target : Nat) : Nat :=
  (allDiffs12 L).countP (fun d => d == target)

/-- Число различных ненулевых вычетов, покрываемых разностями `a ⊖₁₂ b`. -/
def diffNonzeroCoverage (L : List Nat) : Nat :=
  let ds := allDiffs12 L
  (List.range 156).countP fun i => ds.contains (i + 1)

/-- Вырожденность интервала `149..156` в разностной магме `diffOpF157 12`:
    полюс `145` встречается 9 раз, покрывается только 50 из 156 вычетов. -/
theorem satCandidate_diff_spectrum :
    diffMultiplicity satCandidateList 145 = 9 ∧
    diffNonzeroCoverage satCandidateList = 50 := by
  decide

end MagmaProjective.Order12

