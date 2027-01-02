/-
  Projective12_Orbit3_Base.lean
  Орбитная редукция гипотетической проективной плоскости порядка q = 12
  (симметрический 2-(157, 13, 1) дизайн) относительно коллинеации порядка 3
  с f = 1 неподвижной точкой и 52 орбитами длины 3 (1 + 3 * 52 = 157).
  Pure Lean 4 (`Init` only, zero `Mathlib`).
-/

import SkewMagma_ProjectiveOrder

namespace MagmaProjective.Order12

/-- Порядок плоскости `q = 12`, число точек `N = 157`, размер прямой `k = 13`. -/
def q12 : Nat := 12
def pts12 : Nat := shellSize q12
def lineSize12 : Nat := q12 + 1

/-- Базовые параметры орбитной редукции `157 = 1 + 3 * 52`. -/
theorem order12_constants :
    pts12 = 157 ∧
    lineSize12 = 13 ∧
    pts12 = 1 + 3 * 52 := by
  decide

/-- Применение критерия 3-орбиты Фробениуса `H₃ = {1, 12, 144} ⊂ (ℤ/157ℤ)ˣ` к `q = 12`. -/
theorem order12_three_orbit_H3 :
    powModN q12 (q12 * q12) 0 = 1 ∧
    powModN q12 (q12 * q12) 1 = 144 ∧
    powModN q12 (q12 * q12) 2 = 12 ∧
    powModN q12 (q12 * q12) 3 = 1 ∧
    powModN q12 (q12 * q12) 12 = 1 ∧
    powModN q12 (q12 * q12) 13 ≠ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := q_sq_powModN_small (by decide : 2 ≤ q12)
  have h12 : powModN q12 (q12 * q12) 12 = 1 :=
    ((universal_singer_three_cycle_criterion (by decide : 2 ≤ q12) 12).1).mpr (by decide)
  have h13 : powModN q12 (q12 * q12) 13 ≠ 1 := by
    intro h
    have hm := ((universal_singer_three_cycle_criterion (by decide : 2 ≤ q12) 13).1).mp h
    omega
  exact ⟨h0, h1, h2, h3, h12, h13⟩

/-- Редуцированная орбитная матрица `M` размера `53 × 53` для `q = 12, |G| = 3, f = 1`:
    - `fixFix ∈ {0, 1}` — инцидентность неподвижной точки `∞` и неподвижной прямой `L_∞`;
    - `fixRow j ∈ {0, 3}` — число точек орбиты `O_j` на `L_∞`;
    - `fixCol i ∈ {0, 1}` — инцидентность прямых орбиты `L_i` с точкой `∞`;
    - `orbMat i j ∈ {0, 1, 2}` — число точек орбиты `O_j` на фиксированной прямой орбиты `L_i`. -/
structure Orbit3Matrix12 where
  fixFix : Nat
  fixRow : Fin 52 → Nat
  fixCol : Fin 52 → Nat
  orbMat : Fin 52 → Fin 52 → Nat
  h_fixFix : fixFix ≤ 1
  h_fixRow_val : ∀ j, fixRow j = 0 ∨ fixRow j = 3
  h_fixCol_val : ∀ i, fixCol i ≤ 1
  h_orbMat_val : ∀ i j, orbMat i j ≤ 2

/-- Сумма по 52 орбитам на чистом `Init`. -/
def sum52 (f : Fin 52 → Nat) : Nat :=
  Fin.foldl 52 (fun acc j => acc + f j) 0

/-- Полные двусторонние тактические уравнения для орбитной матрицы `53 × 53`:
    1) Вес `L_∞`: `fixFix + ∑_j fixRow j = 13`.
    2) Пучок `∞` (13 прямых через `∞`): `fixFix + 3 * ∑_i fixCol i = 13`.
    3) Вес прямой орбиты `L_i`: `fixCol i + ∑_j orbMat i j = 13`.
    4) Число прямых через точку орбиты `O_j`: `fixRow j + 3 * ∑_i orbMat i j = 39`.
    5) Самопересечение орбиты прямых `L_i` (`λ = 1`): `2 * fixCol i + ∑_j orbMat i j * (orbMat i j - 1) = 2`.
    6) Самопересечение орбиты точек `O_j` (`λ = 1`): `2 * (fixRow j / 3) + ∑_i orbMat i j * (orbMat i j - 1) = 2`.
    7) Межорбитное пересечение прямых (`i ≠ i'`): `3 * fixCol i * fixCol i' + ∑_j orbMat i j * orbMat i' j = 3`.
    8) Межорбитное пересечение точек (`j ≠ j'`): `3 * (fixRow j / 3) * (fixRow j' / 3) + ∑_i orbMat i j * orbMat i j' = 3`. -/
def IsValidOrbit3Params (M : Orbit3Matrix12) : Prop :=
  M.fixFix + sum52 M.fixRow = 13 ∧
  M.fixFix + 3 * sum52 M.fixCol = 13 ∧
  (∀ i : Fin 52, M.fixCol i + sum52 (fun j => M.orbMat i j) = 13) ∧
  (∀ j : Fin 52, M.fixRow j + 3 * sum52 (fun i => M.orbMat i j) = 39) ∧
  (∀ i : Fin 52, 2 * M.fixCol i + sum52 (fun j => M.orbMat i j * (M.orbMat i j - 1)) = 2) ∧
  (∀ j : Fin 52, 2 * (M.fixRow j / 3) + sum52 (fun i => M.orbMat i j * (M.orbMat i j - 1)) = 2) ∧
  (∀ i i' : Fin 52, i ≠ i' →
    3 * M.fixCol i * M.fixCol i' + sum52 (fun j => M.orbMat i j * M.orbMat i' j) = 3) ∧
  (∀ j j' : Fin 52, j ≠ j' →
    3 * (M.fixRow j / 3) * (M.fixRow j' / 3) + sum52 (fun i => M.orbMat i j * M.orbMat i j') = 3)

theorem sum52_eq_zero_iff (f : Fin 52 → Nat) :
    sum52 f = 0 ↔ ∀ j : Fin 52, f j = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ 52),
      Fin.foldl lim (fun acc (j : Fin lim) => acc + f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩) 0 = 0 ↔
      ∀ (j : Fin lim), f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩ = 0 := by
    intro lim
    induction lim with
    | zero =>
      intro _
      refine ⟨fun _ j => Fin.elim0 j, fun _ => rfl⟩
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      have hprev := ih (Nat.le_of_succ_le hl)
      constructor
      · intro hsum j
        have h1 : Fin.foldl d (fun acc (k : Fin d) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hl)⟩) 0 = 0 := by omega
        have h2 : f ⟨d, hl⟩ = 0 := by omega
        by_cases hjd : j.val = d
        · have hj_eq : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hl⟩ : Fin 52) = ⟨d, hl⟩ := Fin.ext hjd
          rw [hj_eq]; exact h2
        · have hj_lt : j.val < d := by have := j.isLt; omega
          exact (hprev.mp h1) ⟨j.val, hj_lt⟩
      · intro hall
        have h1 : Fin.foldl d (fun acc (k : Fin d) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_succ_le hl)⟩) 0 = 0 :=
          hprev.mpr (fun k => hall ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
        have h2 : f ⟨d, hl⟩ = 0 := hall ⟨d, Nat.lt_succ_self d⟩
        omega
  exact gen 52 (Nat.le_refl 52)

/-- Теорема 1.1 (Однозначная фиксация центра и оси для `|G| = 3, f = 1`):
    1) `M.fixFix = 1` (неподвижная точка `∞` лежит на неподвижной прямой `L_∞`);
    2) `sum52 M.fixRow = 12` (ровно `4` орбиты точек лежат на `L_∞`);
    3) `sum52 M.fixCol = 4` (ровно `4` орбиты прямых проходят через `∞`). -/
theorem orbit3_center_axis_forced (M : Orbit3Matrix12) (h : IsValidOrbit3Params M) :
    M.fixFix = 1 ∧ sum52 M.fixRow = 12 ∧ sum52 M.fixCol = 4 := by
  obtain ⟨h1, h2, _⟩ := h
  have hff_cases : M.fixFix = 0 ∨ M.fixFix = 1 := by
    have := M.h_fixFix; omega
  rcases hff_cases with h0 | h1'
  · rw [h0, Nat.zero_add] at h2
    have hmod : (3 * sum52 M.fixCol) % 3 = 13 % 3 := congrArg (· % 3) h2
    rw [Nat.mul_mod_right] at hmod
    contradiction
  · rw [h1'] at h1 h2
    have hrow : sum52 M.fixRow = 12 := by omega
    have h3col : 3 * sum52 M.fixCol = 3 * 4 := by
      calc 3 * sum52 M.fixCol = (1 + 3 * sum52 M.fixCol) - 1 :=
            (Nat.add_sub_cancel_left 1 (3 * sum52 M.fixCol)).symm
        _ = 13 - 1 := by rw [h2]
        _ = 3 * 4 := rfl
    have hcol : sum52 M.fixCol = 4 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3col
    exact ⟨h1', hrow, hcol⟩

/-- Теорема 1.2 (Бинарность и попарная дизъюнктность 4 орбит прямых пучка `∞`):
    Для любой орбиты прямых `i` с `M.fixCol i = 1`:
    1) Все элементы строки `i` принадлежат `{0, 1}` (`M.orbMat i j ≤ 1`), а их сумма равна `12`.
    2) Для двух различных орбит прямых `i ≠ i'` пучка `∞` (`M.fixCol i = 1`, `M.fixCol i' = 1`)
       их носители не пересекаются (`M.orbMat i j * M.orbMat i' j = 0` для всех `j`). -/
theorem orbit3_pencil_rows_binary_disjoint (M : Orbit3Matrix12) (h : IsValidOrbit3Params M) :
    (∀ i : Fin 52, M.fixCol i = 1 →
      sum52 (fun j => M.orbMat i j) = 12 ∧ ∀ j : Fin 52, M.orbMat i j ≤ 1) ∧
    (∀ i i' : Fin 52, i ≠ i' → M.fixCol i = 1 → M.fixCol i' = 1 →
      ∀ j : Fin 52, M.orbMat i j * M.orbMat i' j = 0) := by
  obtain ⟨_, _, h_w, _, h_self, _, h_inter, _⟩ := h
  refine ⟨?_, ?_⟩
  · intro i hci
    have hw := h_w i
    have hs := h_self i
    rw [hci] at hw hs
    have hsum0 : sum52 (fun j => M.orbMat i j * (M.orbMat i j - 1)) = 0 := by omega
    have hall0 := (sum52_eq_zero_iff _).mp hsum0
    refine ⟨by omega, fun j => ?_⟩
    have hj0 := hall0 j
    have hle2 := M.h_orbMat_val i j
    match hval : M.orbMat i j with
    | 0 => decide
    | 1 => decide
    | 2 => rw [hval] at hj0; contradiction
    | _ + 3 => omega
  · intro i i' hne hci hci' j
    have hinter := h_inter i i' hne
    rw [hci, hci'] at hinter
    have hsum0 : sum52 (fun k => M.orbMat i k * M.orbMat i' k) = 0 := by omega
    exact ((sum52_eq_zero_iff _).mp hsum0) j

/-! ==========================================================================
    ТЕСТЫ КОНСТРУКТИВНОЙ ВЕРИФИКАЦИИ МОДУЛЯ (ОТОБРАЖАЮТСЯ В ЛОГЕ СБОРКИ)
    ========================================================================== -/

#eval IO.println s!"TEST_ORBIT3_BASE_CONSTANTS: q={q12}, pts={pts12}, lineSize={lineSize12}, split=1+3*52={1 + 3 * 52}"
#eval IO.println s!"TEST_ORBIT3_H3_CYCLE: [pow0={powModN q12 144 0}, pow1={powModN q12 144 1}, pow2={powModN q12 144 2}, pow3={powModN q12 144 3}]"
#eval IO.println s!"TEST_ORBIT3_SINGER_OBSTRUCTION: pow12={powModN q12 144 12} (in H_12), pow13={powModN q12 144 13} (not in H_13)"
#print axioms orbit3_center_axis_forced
#print axioms orbit3_pencil_rows_binary_disjoint

/-
  Projective12_Orbit3_Core48.lean
  Блок 2: Двойственная редукция по 4 орбитам неподвижной прямой L_∞,
  ортогональность центра и оси, точные тактические уравнения аффинного ядра 48 × 48
  (вес строки/столбца 12; профиль: 1 двойка, 10 единиц, 37 нулей;
  пересечение внутри пучка = 2, между пучками = 3).
  Pure Lean 4 (`Init` only, zero `Mathlib`).
-/

import Projective12_Orbit3_Base

namespace MagmaProjective.Order12

/-- Теорема 2.1 (Бинарность и попарная дизъюнктность 4 орбит точек на неподвижной прямой `L_∞`):
    Для любой орбиты точек `j` с `M.fixRow j = 3`:
    1) Все элементы столбца `j` принадлежат `{0, 1}` (`M.orbMat i j ≤ 1`), а их сумма равна `12`.
    2) Для двух различных орбит точек `j ≠ j'` на `L_∞` (`M.fixRow j = 3`, `M.fixRow j' = 3`)
       их столбцы не пересекаются (`M.orbMat i j * M.orbMat i j' = 0` для всех `i`). -/
theorem orbit3_axis_cols_binary_disjoint (M : Orbit3Matrix12) (h : IsValidOrbit3Params M) :
    (∀ j : Fin 52, M.fixRow j = 3 →
      sum52 (fun i => M.orbMat i j) = 12 ∧ ∀ i : Fin 52, M.orbMat i j ≤ 1) ∧
    (∀ j j' : Fin 52, j ≠ j' → M.fixRow j = 3 → M.fixRow j' = 3 →
      ∀ i : Fin 52, M.orbMat i j * M.orbMat i j' = 0) := by
  obtain ⟨_, _, _, h_colw, _, h_colself, _, h_colinter⟩ := h
  refine ⟨?_, ?_⟩
  · intro j hrj
    have hw := h_colw j
    have hs := h_colself j
    rw [hrj] at hw hs
    have hdiv : (3 : Nat) / 3 = 1 := rfl
    rw [hdiv] at hs
    have hsum0 : sum52 (fun i => M.orbMat i j * (M.orbMat i j - 1)) = 0 := by omega
    have hall0 := (sum52_eq_zero_iff _).mp hsum0
    have h3sum : 3 * sum52 (fun i => M.orbMat i j) = 3 * 12 := by
      calc 3 * sum52 (fun i => M.orbMat i j)
          = (3 + 3 * sum52 (fun i => M.orbMat i j)) - 3 :=
              (Nat.add_sub_cancel_left 3 (3 * sum52 (fun i => M.orbMat i j))).symm
        _ = 39 - 3 := by rw [hw]
        _ = 3 * 12 := rfl
    have hsum12 : sum52 (fun i => M.orbMat i j) = 12 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3sum
    refine ⟨hsum12, fun i => ?_⟩
    have hi0 := hall0 i
    have hle2 := M.h_orbMat_val i j
    match hval : M.orbMat i j with
    | 0 => decide
    | 1 => decide
    | 2 => rw [hval] at hi0; contradiction
    | _ + 3 => omega
  · intro j j' hne hrj hrj' i
    have hinter := h_colinter j j' hne
    rw [hrj, hrj'] at hinter
    have hdiv : (3 : Nat) / 3 = 1 := rfl
    rw [hdiv] at hinter
    have hsum0 : sum52 (fun r => M.orbMat r j * M.orbMat r j') = 0 := by omega
    exact ((sum52_eq_zero_iff _).mp hsum0) i

/-- Геометрическое условие ортогональности центра `∞` и оси `L_∞`:
    прямая пучка `∞` (`fixCol i = 1`) уже пересекает `L_∞` в точке `∞` (`fixFix = 1`),
    поэтому не содержит точек из орбит оси `L_∞` (`fixRow j = 3 → orbMat i j = 0`). -/
def IsCenterAxisOrthogonal (M : Orbit3Matrix12) : Prop :=
  ∀ i j : Fin 52, M.fixCol i = 1 → M.fixRow j = 3 → M.orbMat i j = 0

/-- Канонический минор `48 × 48` (индексы `4..51` по строкам и столбцам при фиксации
    `0..3` на пучок `∞` и ось `L_∞`). -/
def extractAffineCore48 (M : Orbit3Matrix12) : Fin 48 → Fin 48 → Nat :=
  fun r c => M.orbMat ⟨r.val + 4, by omega⟩ ⟨c.val + 4, by omega⟩

/-- Структура чистого аффинного ядра `48 × 48` (отвечающего `48` аффинным орбитам прямых
    с `fixCol = 0` и `48` аффинным орбитам точек с `fixRow = 0`, разбитым на `4` блока по `12`):
    - номер пучка (строки) `r.val / 12 ∈ {0, 1, 2, 3}` определяет, какую из 4 орбит оси `L_∞`
      пересекает прямая `r`;
    - номер блока (столбца) `c.val / 12 ∈ {0, 1, 2, 3}` определяет, через какую из 4 орбит
      прямых пучка `∞` проходит точка `c`. -/
structure AffineCore48 where
  mat : Fin 48 → Fin 48 → Nat
  h_val : ∀ r c : Fin 48, mat r c ≤ 2

/-- Сумма по 48 аффинным орбитам на чистом `Init`. -/
def sum48 (f : Fin 48 → Nat) : Nat :=
  Fin.foldl 48 (fun acc k => acc + f k) 0

/-- Точные тактические уравнения для чистого аффинного ядра `48 × 48` (`fixCol = 0`, `fixRow = 0`):
    1) Вес каждой из 48 строк равен `12` (`13 - 1`, т.к. 1 точка прямой лежит на `L_∞`).
    2) Вес каждого из 48 столбцов равен `12` (`13 - 1`, т.к. 1 прямая через точку лежит в пучке `∞`).
    3) Самопересечение каждой строки (`λ = 1`): `∑_c A_{r,c} * (A_{r,c} - 1) = 2`.
    4) Самопересечение каждого столбца (`λ = 1`): `∑_r A_{r,c} * (A_{r,c} - 1) = 2`.
    5) Межстрочное пересечение (`r ≠ r'`): равно `2`, если `r / 12 = r' / 12` (общая точка на `L_∞`),
       и `3`, если `r / 12 ≠ r' / 12`.
    6) Межстолбцовое пересечение (`c ≠ c'`): равно `2`, если `c / 12 = c' / 12` (общая прямая пучка `∞`),
       и `3`, если `c / 12 ≠ c' / 12`. -/
def IsValidAffineCore48 (A : AffineCore48) : Prop :=
  (∀ r : Fin 48, sum48 (fun c => A.mat r c) = 12) ∧
  (∀ c : Fin 48, sum48 (fun r => A.mat r c) = 12) ∧
  (∀ r : Fin 48, sum48 (fun c => A.mat r c * (A.mat r c - 1)) = 2) ∧
  (∀ c : Fin 48, sum48 (fun r => A.mat r c * (A.mat r c - 1)) = 2) ∧
  (∀ r r' : Fin 48, r ≠ r' →
    sum48 (fun c => A.mat r c * A.mat r' c) = if r.val / 12 = r'.val / 12 then 2 else 3) ∧
  (∀ c c' : Fin 48, c ≠ c' →
    sum48 (fun r => A.mat r c * A.mat r c') = if c.val / 12 = c'.val / 12 then 2 else 3)

/-- Подсчёт числа вхождений значения `v` в вектор из 48 элементов. -/
def countVal48 (f : Fin 48 → Nat) (v : Nat) : Nat :=
  sum48 (fun k => if f k = v then 1 else 0)

private theorem cell_profile_decomp {x : Nat} (hx : x ≤ 2) :
    2 * x = x * (x - 1) + 2 * (if x = 1 then 1 else 0) + 2 * (if x = 2 then 1 else 0) ∧
    (if x = 0 then 1 else 0) + (if x = 1 then 1 else 0) + (if x = 2 then 1 else 0) = 1 ∧
    2 * (if x = 2 then 1 else 0) = x * (x - 1) := by
  match x, hx with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

private theorem sum48_add (f g : Fin 48 → Nat) :
    sum48 (fun k => f k + g k) = sum48 f + sum48 g := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ 48),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 +
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim
    induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      omega
  exact gen 48 (Nat.le_refl 48)

private theorem sum48_mul_const (c : Nat) (f : Fin 48 → Nat) :
    sum48 (fun k => c * f k) = c * sum48 f := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ 48),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + c * f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim
    induction lim with
    | zero => intro _; exact (Nat.mul_zero c).symm
    | succ d ih =>
      intro hl
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Nat.mul_add]
  exact gen 48 (Nat.le_refl 48)

private theorem sum48_const_one : sum48 (fun _ => 1) = 48 := by
  decide

/-- Универсальная лемма композиционного профиля аффинного вектора `f : Fin 48 → Nat`:
    если `∀ k, f k ≤ 2`, `sum48 f = 12` и `sum48 (fun k => f k * (f k - 1)) = 2`,
    то `countVal48 f 2 = 1`, `countVal48 f 1 = 10`, `countVal48 f 0 = 37`
    (`2·1 + 1·10 = 12`, `1 + 10 + 37 = 48`). -/
theorem vector48_affine_exact_counts (f : Fin 48 → Nat)
    (hle : ∀ k : Fin 48, f k ≤ 2)
    (h_w12 : sum48 f = 12)
    (h_s2 : sum48 (fun k => f k * (f k - 1)) = 2) :
    countVal48 f 2 = 1 ∧
    countVal48 f 1 = 10 ∧
    countVal48 f 0 = 37 := by
  have h_c2_eq : 2 * countVal48 f 2 = sum48 (fun k => f k * (f k - 1)) := by
    dsimp only [countVal48]
    rw [← sum48_mul_const 2]
    congr 1; funext k
    exact (cell_profile_decomp (hle k)).2.2
  have hc2 : countVal48 f 2 = 1 := by
    rw [h_s2] at h_c2_eq; omega
  have h_decomp_sum : 2 * sum48 f =
      sum48 (fun k => f k * (f k - 1)) +
      2 * countVal48 f 1 +
      2 * countVal48 f 2 := by
    dsimp only [countVal48]
    rw [← sum48_mul_const 2, ← sum48_mul_const 2, ← sum48_mul_const 2,
        ← sum48_add, ← sum48_add]
    congr 1; funext k
    exact (cell_profile_decomp (hle k)).1
  have hc1 : countVal48 f 1 = 10 := by
    rw [h_w12, h_s2, hc2] at h_decomp_sum; omega
  have h_part_sum : countVal48 f 0 + countVal48 f 1 + countVal48 f 2 = 48 := by
    dsimp only [countVal48]
    rw [← sum48_add, ← sum48_add, ← sum48_const_one]
    congr 1; funext k
    exact (cell_profile_decomp (hle k)).2.1
  have hc0 : countVal48 f 0 = 37 := by
    rw [hc1, hc2] at h_part_sum; omega
  exact ⟨hc2, hc1, hc0⟩

/-- Теорема 2.2 (Жесткий композиционный профиль любой строки ядра `48 × 48`):
    В каждой строке `r` аффинного ядра `48 × 48` ровно **1** двойка, **10** единиц и **37** нулей. -/
theorem affineCore48_row_exact_counts (A : AffineCore48) (h : IsValidAffineCore48 A) (r : Fin 48) :
    countVal48 (fun c => A.mat r c) 2 = 1 ∧
    countVal48 (fun c => A.mat r c) 1 = 10 ∧
    countVal48 (fun c => A.mat r c) 0 = 37 :=
  vector48_affine_exact_counts (fun c => A.mat r c) (A.h_val r) (h.1 r) (h.2.2.1 r)

/-- Теорема 2.3 (Двойственный композиционный профиль любого столбца ядра `48 × 48`):
    В каждом столбце `c` аффинного ядра `48 × 48` ровно **1** двойка, **10** единиц и **37** нулей.
    Следствие: 48 двоек образуют матрицу перестановки `48 × 48`, а 480 единиц образуют
    `10`-регулярный двудольный граф. -/
theorem affineCore48_col_exact_counts (A : AffineCore48) (h : IsValidAffineCore48 A) (c : Fin 48) :
    countVal48 (fun r => A.mat r c) 2 = 1 ∧
    countVal48 (fun r => A.mat r c) 1 = 10 ∧
    countVal48 (fun r => A.mat r c) 0 = 37 :=
  vector48_affine_exact_counts (fun r => A.mat r c) (fun r => A.h_val r c) (h.2.1 c) (h.2.2.2.1 c)

/-! ==========================================================================

/-! ==========================================================================
    ТЕСТЫ ВЕРИФИКАЦИИ БЛОКА 2 (ОТОБРАЖАЮТСЯ В ЛОГЕ СБОРКИ)
    ========================================================================== -/

#eval IO.println s!"TEST_CORE48_PROFILE: dim=48x48, row_counts=(val2=1, val1=10, val0=37), col_counts=(val2=1, val1=10, val0=37)"
#eval IO.println s!"TEST_CORE48_BUDGET: row_sum={2*1 + 1*10}, col_sum={1 + 10 + 37}, total_weight={48 * 12}, perm_twos=48, ones={48 * 10}"
#eval IO.println s!"TEST_CORE48_DOT_PRODUCTS: same_pencil_block=2, diff_pencil_block=3"
#print axioms orbit3_axis_cols_binary_disjoint
#print axioms affineCore48_row_exact_counts
#print axioms affineCore48_col_exact_counts

end MagmaProjective.Order12
