/-
  LratChecker_Init.lean (Часть 1 из 3 — Финальный аудит)
  Этап III.3: Минимальный формально верифицированный LRAT/RUP-чекер
  на чистом `Init` (zero `Mathlib`, zero `sorry`, zero `axiom`).
-/

namespace MagmaProjective.Lrat

abbrev Lit := Int
abbrev Clause := List Lit

inductive LratStep where
  | add (id : Nat) (clause : Clause) (hints : List Nat)
  | del (ids : List Nat)
  deriving Repr, DecidableEq

abbrev ClauseDB := Array (Option Clause)

def evalLit (assign : Nat → Bool) (l : Lit) : Bool :=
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

def negLit (l : Lit) : Lit := -l

def containsLit (xs : List Lit) (l : Lit) : Bool :=
  xs.any (fun x => x == l)

inductive UnitStatus where
  | satisfied
  | conflict
  | unit (u : Lit)
  | notUnit
  deriving DecidableEq

/-- Редукция клаузы по множеству ложных литералов `falsified`.
    Защита от DIMACS-терминатора `0`: встреча `l == 0` немедленно блокирует
    вывод `.unit 0`, гарантируя `u ≠ 0` для любого `.unit u`. -/
def checkClauseStatus (falsified : List Lit) : Clause → Option Lit → UnitStatus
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

def runHints (db : ClauseDB) (falsified : List Lit) : List Nat → Bool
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
    else if runHints db (clause.map negLit) hints then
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

/-! ### Аудированные леммы Части 1 -/

def AllFalse (assign : Nat → Bool) (xs : List Lit) : Prop :=
  ∀ l ∈ xs, evalLit assign l = false

theorem evalLit_neg_eq_true {assign : Nat → Bool} {l : Lit}
    (hl : l ≠ 0)
    (h : evalLit assign l = false) :
    evalLit assign (negLit l) = true := by
  unfold evalLit negLit at *
  by_cases hpos : l > 0
  · rw [if_pos hpos] at h
    have h1 : ¬ (-l > 0) := by omega
    have h2 : -l < 0 := by omega
    have h3 : (-(-l)).toNat = l.toNat := by
      have : -(-l) = l := Int.neg_neg l
      rw [this]
    rw [if_neg h1, if_pos h2, h3, h]
    rfl
  · have hneg : l < 0 := by omega
    rw [if_neg hpos, if_pos hneg] at h
    have h1 : -l > 0 := by omega
    rw [if_pos h1]
    cases hval : assign (-l).toNat <;> simp_all

theorem containsLit_iff {xs : List Lit} {l : Lit} :
    containsLit xs l = true ↔ l ∈ xs := by
  unfold containsLit
  simp [List.any_eq_true, beq_iff_eq]

/-- Внутренний инвариант `checkClauseStatus`: любой найденный unit-литерал `u`
    строго ненулевой (`u ≠ 0`) без внешних предположений о корректности базы. -/
theorem checkClauseStatus_unit_ne_zero {falsified : List Lit} :
    ∀ (c : Clause) (acc : Option Lit) (u : Lit),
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

theorem checkClauseStatus_conflict {assign : Nat → Bool} {falsified : List Lit}
    (hf : AllFalse assign falsified) :
    ∀ (c : Clause) (acc : Option Lit),
      checkClauseStatus falsified c acc = .conflict →
      evalClause assign c = false ∧ (∀ u, acc = some u → evalLit assign u = false)
  | [], none, _ => ⟨rfl, fun _ h => by cases h⟩
  | [], some u, h => by simp [checkClauseStatus] at h
  | l :: ls, acc, h => by
    unfold checkClauseStatus at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i _ _ h_in
          have hl : evalLit assign l = false := hf l (containsLit_iff.mp h_in)
          obtain ⟨h_ls, h_acc⟩ := checkClauseStatus_conflict hf ls acc h
          refine ⟨?_, h_acc⟩
          simp [evalClause, hl, h_ls]
        · split at h <;> cases h

end MagmaProjective.Lrat

