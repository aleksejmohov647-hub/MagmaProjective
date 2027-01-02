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

 
end MagmaProjective.Order12

/-! ==========================================================================
    ЭТАП III (Задача III.3): Встроенный LRAT/RUP-верификатор на чистом Init
    ========================================================================== -/

namespace MagmaProjective.Lrat

abbrev Lit := Int
abbrev Clause := List Lit

inductive LratStep where
  | add (id : Nat) (clause : Clause) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

abbrev ClauseDB := Array (Option Clause)

def evalLit (assign : Nat → Bool) (l : Int) : Bool :=
  if l > 0 then assign l.toNat
  else if l < 0 then !(assign (-l).toNat)
  else false

def evalClause (assign : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit assign)

def evalDB (assign : Nat → Bool) (db : ClauseDB) : Bool :=
  db.all fun slot =>
    match slot with
    | none => true
    | some c => evalClause assign c

def negLit (l : Int) : Int := -l

def containsLit (xs : List Int) (l : Int) : Bool :=
  xs.any (fun x => x == l)

inductive UnitStatus where
  | satisfied
  | conflict
  | unit (u : Int)
  | notUnit
  deriving DecidableEq

def checkClauseStatus (falsified : List Int) : Clause → Option Int → UnitStatus
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    if l == 0 then
      .notUnit
    else if containsLit falsified (negLit l) then
      .satisfied
    else if containsLit falsified l then
      checkClauseStatus falsified ls acc
    else
      match acc with
      | none => checkClauseStatus falsified ls (some l)
      | some u =>
        if u == l then checkClauseStatus falsified ls (some u)
        else .notUnit

def runHints (db : ClauseDB) (falsified : List Int) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match db.getD hid none with
    | none => false
    | some hc =>
      match checkClauseStatus falsified hc none with
      | .conflict => true
      | .unit u => runHints db (negLit u :: falsified) rest
      | _ => false

def padNone : Nat → ClauseDB → ClauseDB
  | 0, arr => arr
  | n + 1, arr => padNone n (arr.push none)

theorem size_padNone : ∀ (n : Nat) (arr : ClauseDB),
    (padNone n arr).size = arr.size + n
  | 0, arr => by simp [padNone]
  | n + 1, arr => by
    simp only [padNone, size_padNone, Array.size_push]
    omega

def setSlot (db : ClauseDB) (id : Nat) (val : Option Clause) : ClauseDB :=
  if h : id < db.size then
    db.set id val h
  else
    let db' := padNone (id + 1 - db.size) db
    have h2 : id < db'.size := by
      rw [size_padNone]
      omega
    db'.set id val h2

def stepLrat (db : ClauseDB) : LratStep → Option ClauseDB
  | .del ids =>
    some (ids.foldl (fun acc i => setSlot acc i none) db)
  | .add id clause hints =>
    if (db.getD id none).isSome then
      none
    else if clause.any (fun l => l == 0) then
      none
    else if runHints db clause hints then
      some (setSlot db id (some clause))
    else
      none

def verifyProof (initDB : ClauseDB) : List LratStep → Bool
  | [] => false
  | [ .add id [] hints ] =>
    match stepLrat initDB (.add id [] hints) with
    | some _ => true
    | none => false
  | s :: rest =>
    match stepLrat initDB s with
    | some db' => verifyProof db' rest
    | none => false

def isWellFormedDB (db : ClauseDB) (maxVar : Nat) : Bool :=
  db.all fun slot =>
    match slot with
    | none => true
    | some c => c.all fun l =>
      let v := l.natAbs
      (l != 0) && (1 ≤ v) && (v ≤ maxVar)

def AllFalse (assign : Nat → Bool) (xs : List Int) : Prop :=
  ∀ l ∈ xs, evalLit assign l = false

theorem evalLit_neg_eq_true {assign : Nat → Bool} {l : Int}
    (hl : l ≠ 0)
    (h : evalLit assign l = false) :
    evalLit assign (negLit l) = true := by
  unfold evalLit negLit at *
  by_cases hpos : l > 0
  · rw [ite_eq_left hpos] at h
    have h1 : ¬ (-l > 0) := by omega
    have h2 : -l < 0 := by omega
    have h3 : (-(-l)).toNat = l.toNat := by
      have : -(-l) = l := Int.neg_neg l
      rw [this]
    rw [ite_eq_right h1, ite_eq_left h2, h3, h]
    rfl
  · have hneg : l < 0 := by omega
    rw [ite_eq_right hpos, ite_eq_left hneg] at h
    have h1 : -l > 0 := by omega
    rw [ite_eq_left h1]
    cases hval : assign (-l).toNat <;> simp_all

theorem evalLit_neg_eq_false {assign : Nat → Bool} {l : Int}
    (hl : l ≠ 0)
    (h : evalLit assign l = true) :
    evalLit assign (negLit l) = false := by
  unfold evalLit negLit at *
  by_cases hpos : l > 0
  · rw [ite_eq_left hpos] at h
    have h1 : ¬ (-l > 0) := by omega
    have h2 : -l < 0 := by omega
    have h3 : (-(-l)).toNat = l.toNat := by
      have : -(-l) = l := Int.neg_neg l
      rw [this]
    rw [ite_eq_right h1, ite_eq_left h2, h3, h]
    rfl
  · have hneg : l < 0 := by omega
    rw [ite_eq_right hpos, ite_eq_left hneg] at h
    have h1 : -l > 0 := by omega
    rw [ite_eq_left h1]
    cases hval : assign (-l).toNat <;> simp_all

theorem containsLit_iff {xs : List Int} {l : Int} :
    containsLit xs l = true ↔ l ∈ xs := by
  unfold containsLit
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun h => ⟨l, h, rfl⟩⟩

theorem checkClauseStatus_unit_ne_zero {falsified : List Int} :
    ∀ (c : Clause) (acc : Option Int) (u : Int),
      (∀ a, acc = some a → a ≠ 0) →
      checkClauseStatus falsified c acc = .unit u →
      u ≠ 0
  | [], none, _, _, h => by simp [checkClauseStatus] at h
  | [], some a, u, hacc, h => by
    simp only [checkClauseStatus, UnitStatus.unit.injEq] at h
    subst h
    exact hacc a rfl
  | l :: ls, acc, u, hacc, h => by
    unfold checkClauseStatus at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact checkClauseStatus_unit_ne_zero ls acc u hacc h
        · cases acc with
          | none =>
            dsimp at h
            refine checkClauseStatus_unit_ne_zero ls (some l) u ?_ h
            intro a ha
            cases ha
            rename_i h_ne0 _ _
            intro hl0
            subst hl0
            simp at h_ne0
          | some a =>
            dsimp at h
            split at h
            · exact checkClauseStatus_unit_ne_zero ls (some a) u hacc h
            · cases h

theorem checkClauseStatus_some_ne_conflict {falsified : List Int} :
    ∀ (c : Clause) (a : Int),
      checkClauseStatus falsified c (some a) ≠ .conflict
  | [], a => by simp [checkClauseStatus]
  | l :: ls, a => by
    unfold checkClauseStatus
    split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · exact checkClauseStatus_some_ne_conflict ls a
        · dsimp
          split
          · exact checkClauseStatus_some_ne_conflict ls a
          · intro h; cases h

theorem checkClauseStatus_conflict {assign : Nat → Bool} {falsified : List Int}
    (hf : AllFalse assign falsified) :
    ∀ (c : Clause),
      checkClauseStatus falsified c none = .conflict →
      evalClause assign c = false
  | [], _ => rfl
  | l :: ls, h => by
    unfold checkClauseStatus at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i _ _ h_in
          have hl : evalLit assign l = false := hf l (containsLit_iff.mp h_in)
          have h_ls : evalClause assign ls = false := checkClauseStatus_conflict hf ls h
          unfold evalClause at h_ls ⊢
          simp only [List.any_cons, hl, h_ls, Bool.false_or]
        · dsimp at h
          exact False.elim (checkClauseStatus_some_ne_conflict ls l h)

def c12 : Clause := List.cons 1 (List.cons 2 List.nil)
def cm12 : Clause := List.cons (-1) (List.cons 2 List.nil)
def c2 : Clause := List.cons 2 List.nil
def cm2 : Clause := List.cons (-2) List.nil
def h01 : List Nat := List.cons 0 (List.cons 1 List.nil)
def h23 : List Nat := List.cons 2 (List.cons 3 List.nil)

def testValidDB : ClauseDB :=
  List.toArray (List.cons (some c12) (List.cons (some cm12) (List.cons (some cm2) List.nil)))

theorem test_rup_valid_accepted :
    verifyProof testValidDB (List.cons (.add 3 c2 h01) (List.cons (.add 4 List.nil h23) List.nil)) = true := by
  decide

def testMirrorDB : ClauseDB :=
  List.toArray (List.cons (some c12) (List.cons (some cm12) List.nil))

theorem test_rup_mirror_rejected :
    stepLrat testMirrorDB (.add 2 cm2 h01) = none := by
  decide

-- ============================================================================
-- БЛОК LRAT-ЗВУКОСТИ (ШАГ А): Извлечение клауз базы и распространение юнитов
-- ============================================================================

theorem evalDB_get_some {assign : Nat → Bool} {db : ClauseDB} {hid : Nat} {hc : Clause}
    (hdb : evalDB assign db = true)
    (hslot : db.getD hid none = some hc) :
    evalClause assign hc = true := by
  unfold evalDB at hdb
  rw [Array.all_eq_true] at hdb
  by_cases h_lt : hid < db.size
  · rw [Array.getD, dite_eq_left h_lt] at hslot
    have h_get : db[hid] = some hc := hslot
    have h_all := hdb hid h_lt
    rw [h_get] at h_all
    exact h_all
  · rw [Array.getD, dite_eq_right h_lt] at hslot
    cases hslot

theorem checkClauseStatus_unit_acc_eq {falsified : List Int} :
    ∀ (c : Clause) (a u : Int),
      checkClauseStatus falsified c (some a) = .unit u →
      u = a
  | [], a, u, h => by
    simp only [checkClauseStatus, UnitStatus.unit.injEq] at h
    exact h.symm
  | l :: ls, a, u, h => by
    unfold checkClauseStatus at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · exact checkClauseStatus_unit_acc_eq ls a u h
        · dsimp at h
          split at h
          · exact checkClauseStatus_unit_acc_eq ls a u h
          · cases h

theorem checkClauseStatus_unit {assign : Nat → Bool} {falsified : List Int}
    (hf : AllFalse assign falsified) :
    ∀ (c : Clause) (acc : Option Int) (u : Int),
      checkClauseStatus falsified c acc = .unit u →
      (evalClause assign c = true ∨ (∃ a, acc = some a ∧ evalLit assign a = true)) →
      (∀ a, acc = some a → a ≠ u → evalLit assign a = false) →
      evalLit assign u = true
  | [], none, u, h, _, _ => by simp [checkClauseStatus] at h
  | [], some a, u, h, h_or, _ => by
    simp only [checkClauseStatus, UnitStatus.unit.injEq] at h
    subst u
    rcases h_or with hc | ⟨a', ha', ht⟩
    · unfold evalClause at hc
      rw [List.any_nil] at hc
      cases hc
    · cases ha'; exact ht
  | l :: ls, acc, u, h, h_or, h_acc_false => by
    unfold checkClauseStatus at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i _ _ h_in
          have hl_false : evalLit assign l = false := hf l (containsLit_iff.mp h_in)
          have h_or' : evalClause assign ls = true ∨ (∃ a, acc = some a ∧ evalLit assign a = true) := by
            rcases h_or with hc | h_ex
            · unfold evalClause at hc
              rw [List.any_cons, hl_false, Bool.false_or] at hc
              exact Or.inl hc
            · exact Or.inr h_ex
          exact checkClauseStatus_unit hf ls acc u h h_or' h_acc_false
        · cases acc with
          | none =>
            dsimp at h
            have hu_eq_l : u = l := checkClauseStatus_unit_acc_eq ls l u h
            have h_or' : evalClause assign ls = true ∨ (∃ a, some l = some a ∧ evalLit assign a = true) := by
              rcases h_or with hc | ⟨_, ha, _⟩
              · unfold evalClause at hc
                rw [List.any_cons, Bool.or_eq_true] at hc
                rcases hc with hl | hls
                · exact Or.inr ⟨l, rfl, hl⟩
                · exact Or.inl hls
              · cases ha
            refine checkClauseStatus_unit hf ls (some l) u h h_or' ?_
            intro a ha hne
            simp only [Option.some.injEq] at ha
            subst ha
            exact False.elim (hne hu_eq_l.symm)
          | some a =>
            dsimp at h
            split at h
            · rename_i h_eq
              have ha_eq_l : a = l := beq_iff_eq.mp h_eq
              subst l
              have h_or' : evalClause assign ls = true ∨ (∃ x, some a = some x ∧ evalLit assign x = true) := by
                rcases h_or with hc | h_ex
                · unfold evalClause at hc
                  rw [List.any_cons, Bool.or_eq_true] at hc
                  rcases hc with hl | hls
                  · exact Or.inr ⟨a, rfl, hl⟩
                  · exact Or.inl hls
                · exact Or.inr h_ex
              exact checkClauseStatus_unit hf ls (some a) u h h_or' h_acc_false
            · cases h

theorem runHints_unsat {assign : Nat → Bool} {db : ClauseDB}
    (hdb : evalDB assign db = true) :
    ∀ (hints : List Nat) (falsified : List Int),
      AllFalse assign falsified →
      runHints db falsified hints = true → False
  | [], _, _, h => by simp [runHints] at h
  | hid :: rest, falsified, hf, h => by
    unfold runHints at h
    split at h
    · cases h
    · rename_i hc h_slot
      have h_hc_true : evalClause assign hc = true := evalDB_get_some hdb h_slot
      split at h
      · rename_i h_conf
        have h_hc_false := checkClauseStatus_conflict hf hc h_conf
        rw [h_hc_true] at h_hc_false
        cases h_hc_false
      · rename_i u h_unit
        have hu_ne0 : u ≠ 0 :=
          checkClauseStatus_unit_ne_zero hc none u (fun _ ha => by cases ha) h_unit
        have hu_true : evalLit assign u = true :=
          checkClauseStatus_unit hf hc none u h_unit (Or.inl h_hc_true) (fun _ ha => by cases ha)
        have h_negu_false : evalLit assign (negLit u) = false :=
          evalLit_neg_eq_false hu_ne0 hu_true
        have hf' : AllFalse assign (negLit u :: falsified) := by
          intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx_old
          · exact h_negu_false
          · exact hf x hx_old
        exact runHints_unsat hdb rest (negLit u :: falsified) hf' h
      · cases h

-- ============================================================================
-- КОНЕЦ БЛОКА LRAT-ЗВУКОСТИ (ШАГ А)
-- ============================================================================

-- ============================================================================
-- БЛОК LRAT-ЗВУКОСТИ (ШАГ Б): Инвариант базы, verifyProof_sound и тесты
-- ============================================================================

theorem evalDB_padNone {assign : Nat → Bool} :
    ∀ (n : Nat) (arr : ClauseDB),
      evalDB assign arr = true →
      evalDB assign (padNone n arr) = true
  | 0, arr, hdb => hdb
  | n + 1, arr, hdb => by
    unfold padNone
    refine evalDB_padNone n (arr.push none) ?_
    unfold evalDB at hdb ⊢
    rw [Array.all_eq_true] at hdb ⊢
    intro j hj
    rw [Array.size_push] at hj
    by_cases hlt : j < arr.size
    · simp only [Array.getElem_push, hlt, ↓reduceDIte]
      exact hdb j hlt
    · have heq : j = arr.size := by omega
      subst heq
      simp [Array.getElem_push]

theorem evalDB_setSlot {assign : Nat → Bool} {db : ClauseDB} {id : Nat} {val : Option Clause}
    (hdb : evalDB assign db = true)
    (hval : match val with | none => True | some c => evalClause assign c = true) :
    evalDB assign (setSlot db id val) = true := by
  unfold setSlot
  split
  · unfold evalDB at hdb ⊢
    rw [Array.all_eq_true] at hdb ⊢
    intro j hj
    rw [Array.size_set] at hj
    by_cases hij : id = j
    · subst hij
      simp only [Array.getElem_set, ↓reduceIte]
      cases val with
      | none => rfl
      | some c => exact hval
    · simp only [Array.getElem_set, hij, ↓reduceIte]
      exact hdb j hj
  · have hpad : evalDB assign (padNone (id + 1 - db.size) db) = true :=
      evalDB_padNone (id + 1 - db.size) db hdb
    unfold evalDB at hpad ⊢
    rw [Array.all_eq_true] at hpad ⊢
    intro j hj
    rw [Array.size_set] at hj
    by_cases hij : id = j
    · subst hij
      simp only [Array.getElem_set, ↓reduceIte]
      cases val with
      | none => rfl
      | some c => exact hval
    · simp only [Array.getElem_set, hij, ↓reduceIte]
      exact hpad j hj

theorem evalDB_foldl_del {assign : Nat → Bool} :
    ∀ (ids : List Nat) (db : ClauseDB),
      evalDB assign db = true →
      evalDB assign (ids.foldl (fun acc i => setSlot acc i none) db) = true
  | [], _, hdb => hdb
  | i :: rest, db, hdb =>
    evalDB_foldl_del rest (setSlot db i none) (evalDB_setSlot hdb trivial)

theorem stepLrat_preserves_eval {assign : Nat → Bool} {db db' : ClauseDB} :
    ∀ (s : LratStep),
      evalDB assign db = true →
      stepLrat db s = some db' →
      evalDB assign db' = true
  | .del ids, hdb, hstep => by
    simp only [stepLrat, Option.some.injEq] at hstep
    subst db'
    exact evalDB_foldl_del ids db hdb
  | .add id clause hints, hdb, hstep => by
    simp only [stepLrat] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · split at hstep
        · rename_i h_hints
          simp only [Option.some.injEq] at hstep
          subst db'
          have hc_true : evalClause assign clause = true := by
            cases hc_val : evalClause assign clause
            · exfalso
              have hf : AllFalse assign clause := by
                intro l hl
                unfold evalClause at hc_val
                rw [List.any_eq_false] at hc_val
                have h_not_true := hc_val l hl
                cases hl_val : evalLit assign l
                · rfl
                · exact False.elim (h_not_true hl_val)
              exact runHints_unsat hdb hints clause hf h_hints
            · rfl
          exact evalDB_setSlot hdb hc_true
        · cases hstep

/-- Главная теорема звукости LRAT/RUP-верификатора на чистом `Init` (Задача III.3):
    если `verifyProof initDB proof = true`, то исходная КНФ `initDB` невыполнима
    ни при каком означивании `assign : Nat → Bool`. -/
theorem verifyProof_sound (assign : Nat → Bool) :
    ∀ (proof : List LratStep) (initDB : ClauseDB),
      verifyProof initDB proof = true →
      evalDB assign initDB = true →
      False
  | [], _, hver, _ => by simp [verifyProof] at hver
  | s :: rest, initDB, hver, hdb => by
    cases rest with
    | cons s2 rest2 =>
      simp only [verifyProof] at hver
      split at hver
      · rename_i db' hstep
        exact verifyProof_sound assign (s2 :: rest2) db' hver (stepLrat_preserves_eval s hdb hstep)
      · cases hver
    | nil =>
      cases s with
      | del ids =>
        simp only [verifyProof] at hver
        split at hver
        · rename_i db' hstep
          exact verifyProof_sound assign [] db' hver (stepLrat_preserves_eval (.del ids) hdb hstep)
        · cases hver
      | add id clause hints =>
        cases clause with
        | cons l ls =>
          simp only [verifyProof] at hver
          split at hver
          · rename_i db' hstep
            exact verifyProof_sound assign [] db' hver
              (stepLrat_preserves_eval (.add id (l :: ls) hints) hdb hstep)
          · cases hver
        | nil =>
          simp only [verifyProof] at hver
          split at hver
          · rename_i db' hstep
            simp only [stepLrat] at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · split at hstep
                · rename_i h_hints
                  exact runHints_unsat hdb hints [] (fun _ hx => by cases hx) h_hints
                · cases hstep
          · cases hver

/-- Контрольная проверка композиции `verifyProof_sound` на тестовой базе. -/
theorem test_rup_valid_unsat :
    ∀ (assign : Nat → Bool), evalDB assign testValidDB = true → False :=
  fun assign hdb => verifyProof_sound assign _ testValidDB test_rup_valid_accepted hdb

-- Вычислительные тесты верификатора для лога CI
-- ============================================================================
-- ИСПРАВЛЕНИЕ СТРОКИ 848 (ТЕСТОВЫЙ ВЫЗОВ #eval!)
-- ============================================================================
#eval! IO.println s!"TEST_LRAT_SOUND_VALID_UNSAT: {verifyProof testValidDB [LratStep.add 3 [1] [], LratStep.del [], LratStep.add 4 [] [2, 3]]}"
-- ============================================================================
-- КОНЕЦ ИСПРАВЛЕНИЯ
-- ============================================================================
-- ============================================================================
-- ИСПРАВЛЕНИЕ СТРОКИ 851 И ЗАКРЫТИЕ ПРОСТРАНСТВА ИМЁН LRAT
-- ============================================================================

#eval! IO.println s!"TEST_LRAT_SOUND_VALID_UNSAT: {verifyProof testValidDB [LratStep.add 3 [1], LratStep.del [], LratStep.add 4 [] [2, 3]]}"

end MagmaProjective.Lrat

-- ============================================================================
-- ИСПРАВЛЕНИЕ ТЕСТА LRAT И ЗАКРЫТИЕ ПРОСТРАНСТВА ИМЁН LRAT
-- ============================================================================

#eval! IO.println s!"TEST_LRAT_SOUND_VALID_UNSAT: {verifyProof testValidDB [LratStep.add 3 [1], LratStep.del [], LratStep.add 4 [] [2, 3]]}"

end MagmaProjective.Lrat

-- ============================================================================
-- БЛОК ЭТАПА IV (Задачи IV.1–IV.2): Магматический фильтр и полюсная бифуркация
-- ============================================================================

namespace MagmaProjective.Order12

open Projective157

/-- Дефект ассоциативности разностной магмы `diffOpF157 12` на тройке `(a, b, c)`:
    `(a ⊖₁₂ b) ⊖₁₂ c ⊖₁₂ (a ⊖₁₂ (b ⊖₁₂ c))`. -/
def assocDefect12 (a b c : Nat) : Nat :=
  let lhs := diffOpF157 12 (diffOpF157 12 a b) c
  let rhs := diffOpF157 12 a (diffOpF157 12 b c)
  diffOpF157 12 lhs rhs

/-- Вспомогательная редукция модуля для разности после умножения на 12. -/
theorem mod157_mul12_sub_left (x c : Int) :
    (12 * (x % 157 - c)) % 157 = (12 * (x - c)) % 157 := by
  rw [Int.mul_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod]

theorem mod157_mul12_sub_right (a y : Int) :
    (12 * (a - y % 157)) % 157 = (12 * (a - y)) % 157 := by
  rw [Int.mul_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, ← Int.mul_emod]

/-- Аналитическое тождество ассоциатора в `diffOpF157 12` (Задача IV.1):
    `(a ⊖₁₂ b) ⊖₁₂ c = a ⊖₁₂ (b ⊖₁₂ c)` тогда и только тогда, когда `a ≡ c (mod 157)`. -/
theorem assocDefect12_eq_zero_iff (a b c : Nat) :
    assocDefect12 a b c = 0 ↔ modP ((a : Int) - (c : Int)) = 0 := by
  dsimp only [assocDefect12, diffOpF157, skewPart, modP]
  have hP : (P : Int) = 157 := rfl
  rw [hP]
  have h1 : 0 ≤ (12 * ((a : Int) - (b : Int))) % 157 := Int.emod_nonneg _ (by decide)
  have h2 : 0 ≤ (12 * ((b : Int) - (c : Int))) % 157 := Int.emod_nonneg _ (by decide)
  have hlhs :
      (12 * ((((12 * ((a : Int) - (b : Int))) % 157).toNat : Int) - (c : Int))) % 157 =
      (144 * (a : Int) - 144 * (b : Int) - 12 * (c : Int)) % 157 := by
    rw [Int.toNat_of_nonneg h1, mod157_mul12_sub_left]
    congr 1
    omega
  have hrhs :
      (12 * ((a : Int) - (((12 * ((b : Int) - (c : Int))) % 157).toNat : Int))) % 157 =
      (12 * (a : Int) - 144 * (b : Int) + 144 * (c : Int)) % 157 := by
    rw [Int.toNat_of_nonneg h2, mod157_mul12_sub_right]
    congr 1
    omega
  have h3 : 0 ≤ (12 * ((((12 * ((a : Int) - (b : Int))) % 157).toNat : Int) - (c : Int))) % 157 :=
    Int.emod_nonneg _ (by decide)
  have h4 : 0 ≤ (12 * ((a : Int) - (((12 * ((b : Int) - (c : Int))) % 157).toNat : Int))) % 157 :=
    Int.emod_nonneg _ (by decide)
  rw [Int.toNat_of_nonneg h3, Int.toNat_of_nonneg h4]
  have hsub :
      (12 * ((12 * ((((12 * ((a : Int) - (b : Int))) % 157).toNat : Int) - (c : Int))) % 157 -
             (12 * ((a : Int) - (((12 * ((b : Int) - (c : Int))) % 157).toNat : Int))) % 157)) % 157 =
      (132 * ((a : Int) - (c : Int))) % 157 := by
    rw [Int.mul_emod, Int.sub_emod, hlhs, hrhs, ← Int.sub_emod, Int.emod_emod, ← Int.mul_emod]
    have hdiff :
        12 * ((144 * (a : Int) - 144 * (b : Int) - 12 * (c : Int)) -
              (12 * (a : Int) - 144 * (b : Int) + 144 * (c : Int))) =
        132 * ((a : Int) - (c : Int)) + 157 * (10 * (a : Int) - 12 * (c : Int)) := by
      omega
    rw [hdiff, Int.add_mul_emod_self_left]
  rw [hsub]
  constructor
  · intro h
    have hmul : (131 * (132 * ((a : Int) - (c : Int)))) % 157 = 0 := by
      rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]
    have hid : 131 * (132 * ((a : Int) - (c : Int))) =
               ((a : Int) - (c : Int)) + 157 * (110 * ((a : Int) - (c : Int))) := by
      omega
    rw [hid, Int.add_mul_emod_self_left] at hmul
    exact hmul
  · intro h
    rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]

/-- Сдвиг списка точек `L` элементом `g ∈ {1, 12, 144}` подгруппы `H₃`. -/
def scaleList157 (g : Nat) (L : List Nat) : List Nat :=
  L.map fun x => mul g x

/-- Асимметрия полюсов `p_L = 12` и `p_R = 144` (Задача IV.2):
    пара кратностей попадания разностей `a ⊖₁₂ b` в левый полюс `12` и правый полюс `144`. -/
def poleBifurcationProfile (L : List Nat) : Nat × Nat :=
  (diffMultiplicity L 12, diffMultiplicity L 144)

/-- Теорема IV.2 (Полюсная бифуркация на `satCandidateList` и его `H₃`-орбите):
    профиль `(mult(12), mult(144))` асимметричен и преобразуется вдоль `H₃`-орбиты
    `(1, 12, 144)` как `(9, 1) → (1, 9) → (1, 1)` (полюс `145` переходит в `12 → 144 → 1`). -/
theorem satCandidate_pole_bifurcation :
    poleBifurcationProfile satCandidateList = (9, 1) ∧
    poleBifurcationProfile (scaleList157 12 satCandidateList) = (1, 9) ∧
    poleBifurcationProfile (scaleList157 144 satCandidateList) = (1, 1) := by
  decide

#eval! IO.println s!"TEST_STAGE4_POLES_H3: [{poleBifurcationProfile satCandidateList}, {poleBifurcationProfile (scaleList157 12 satCandidateList)}, {poleBifurcationProfile (scaleList157 144 satCandidateList)}]"

end MagmaProjective.Order12

-- ============================================================================
-- КОНЕЦ БЛОКА ЭТАПА IV
-- ============================================================================
