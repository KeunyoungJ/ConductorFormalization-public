module

public import Conductor.Primitive
public import Conductor.Ratio
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor.ShortModel

open WeierstrassCurve

/-- The rational Weierstrass curve of the integer short equation. -/
def toCurve (E : ShortModel) : WeierstrassCurve ℚ := ⟨0, 0, 0, E.A, E.B⟩

instance (E : ShortModel) : E.toCurve.IsShortNF := ⟨rfl, rfl, rfl⟩

/-- The discriminant of the displayed equation agrees with Mathlib's normalization. -/
theorem toCurve_Δ (E : ShortModel) : E.toCurve.Δ = (E.equationDiscriminant : ℚ) := by
  rw [Δ_of_isShortNF]
  simp [toCurve, equationDiscriminant, F]

theorem toCurve_isElliptic_iff (E : ShortModel) : E.toCurve.IsElliptic ↔ E.IsNonsingular := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, toCurve_Δ]
  simp [equationDiscriminant, IsNonsingular]

private theorem rat_F_ne_zero (E : ShortModel) [E.toCurve.IsElliptic] :
    4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 ≠ 0 := by
  have hΔ := E.toCurve.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  exact right_ne_zero_of_mul hΔ

/-- The manuscript's ratio gives the j-invariant when the sixth coefficient is nonzero. -/
theorem toCurve_j_div_1728 (E : ShortModel) [E.toCurve.IsElliptic] (hB : E.B ≠ 0) :
    E.toCurve.j / 1728 = E.ratio / (E.ratio - 1) := by
  let f : ℚ := 4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2
  have hden : 27 * (E.B : ℚ) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.cast_ne_zero.mpr hB))
  have hsub : -4 * (E.A : ℚ) ^ 3 - 27 * (E.B : ℚ) ^ 2 = -f := by
    dsimp [f]
    ring
  calc
    E.toCurve.j / 1728 = 4 * (E.A : ℚ) ^ 3 / f := by
      rw [j_of_isShortNF]
      change 6912 * (E.A : ℚ) ^ 3 / f / 1728 = _
      have hcoef : (6912 : ℚ) = 1728 * 4 := by norm_num
      rw [div_div, mul_comm f, hcoef, mul_assoc, mul_div_mul_left _ _ (by norm_num : (1728 : ℚ) ≠ 0)]
    _ = E.ratio / (E.ratio - 1) := by
      rw [ratio, div_sub_one hden, div_div_div_cancel_right₀ hden, hsub, neg_mul, neg_div_neg_eq]

theorem toCurve_j_eq_zero_iff (E : ShortModel) [E.toCurve.IsElliptic] :
    E.toCurve.j = 0 ↔ E.A = 0 := by
  rw [j_eq_zero_iff, c₄_of_isShortNF]
  norm_num [toCurve]

theorem toCurve_j_eq_1728_iff (E : ShortModel) [E.toCurve.IsElliptic] :
    E.toCurve.j = 1728 ↔ E.B = 0 := by
  rw [j_of_isShortNF]
  simp only [toCurve]
  rw [div_eq_iff (E.rat_F_ne_zero)]
  constructor
  · intro h
    have hzero : (1728 : ℚ) * (27 * (E.B : ℚ) ^ 2) = 0 := by linear_combination -h
    simpa using hzero
  · intro hB
    simp [hB]
    ring

/-- An admissible rational change between integer short equations scales their coefficients
by the fourth and sixth powers of its inverse unit. -/
theorem rat_scale_of_variableChange {E E' : ShortModel} {C : VariableChange ℚ}
    (h : C • E.toCurve = E'.toCurve) :
    (E'.A : ℚ) = (↑C.u⁻¹ : ℚ) ^ 4 * (E.A : ℚ) ∧
      (E'.B : ℚ) = (↑C.u⁻¹ : ℚ) ^ 6 * (E.B : ℚ) := by
  have h₄ := variableChange_c₄ E.toCurve C
  rw [h, c₄_of_isShortNF, c₄_of_isShortNF, mul_left_comm _ (-48 : ℚ)] at h₄
  have h₆ := variableChange_c₆ E.toCurve C
  rw [h, c₆_of_isShortNF, c₆_of_isShortNF, mul_left_comm _ (-864 : ℚ)] at h₆
  exact ⟨mul_left_cancel₀ (by norm_num) h₄, mul_left_cancel₀ (by norm_num) h₆⟩

/-- A rational change between two primitive integer short equations identifies their
coefficient pairs. -/
theorem eq_of_isPrimitive_of_variableChange {E E' : ShortModel}
    (hE : E.IsPrimitive) (hE' : E'.IsPrimitive) {C : VariableChange ℚ}
    (h : C • E.toCurve = E'.toCurve) : E = E' := by
  obtain ⟨hA, hB⟩ := rat_scale_of_variableChange h
  exact eq_of_isPrimitive_of_rat_scale hE hE' C.u⁻¹.ne_zero hA hB

/-- Every elliptic Weierstrass equation over ℚ has a unique primitive integer short
representative under admissible rational changes of variables. -/
theorem existsUnique_primitive_variableChange (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃! P : ShortModel, P.IsPrimitive ∧ P.IsNonsingular ∧
      ∃ C : VariableChange ℚ, C • W = P.toCurve := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨C, hshort⟩ := W.exists_variableChange_isShortNF
  let _ : (C • W).IsShortNF := hshort
  have hΔ := (C • W).isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF] at hΔ
  obtain ⟨P, ⟨hP, hPn, r, hr, hA, hB⟩, _⟩ :=
    existsUnique_primitive_rat_scale (C • W).a₄ (C • W).a₆ (right_ne_zero_of_mul hΔ)
  let D : VariableChange ℚ := ⟨(Units.mk0 r hr)⁻¹, 0, 0, 0⟩
  have hD : D • (C • W) = P.toCurve := by
    ext
    all_goals
      simp [D, toCurve, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, hA, hB]
  refine ⟨P, ⟨hP, hPn, D * C, (mul_smul D C W).trans hD⟩, ?_⟩
  rintro Q ⟨hQ, _, K, hK⟩
  apply eq_of_isPrimitive_of_variableChange hQ hP (C := (D * C) * K⁻¹)
  rw [mul_smul, ← hK, inv_smul_smul, mul_smul, hD]

end Conductor.ShortModel
