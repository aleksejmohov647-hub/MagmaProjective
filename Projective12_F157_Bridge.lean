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

