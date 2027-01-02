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

end MagmaProjective.Order12
