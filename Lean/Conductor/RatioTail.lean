module

public import Conductor.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Conductor.PrimitiveModel

variable (N : PrimitiveModel → ℕ)

/-- Models with conductor below `X`, both coefficients nonzero, and height
strictly greater than `Y` times the conductor. -/
def regularRatioTail (X Y : ℝ) : Set PrimitiveModel :=
  {E ∈ below N X | E.val.A ≠ 0 ∧ E.val.B ≠ 0 ∧ Y * (N E : ℝ) < (E.val.height : ℝ)}

/-- A summable height moment bounds the ratio tail uniformly in both cutoffs. -/
theorem regularRatioTail_finite_and_ncard_le {s X Y : ℝ}
    (hN : ∀ E, 0 < N E) (hs : 1 < s) (hMoment : Summable (regularWeight N s))
    (hX : 0 < X) (hY : 0 < Y) :
    (regularRatioTail N X Y).Finite ∧
      ((regularRatioTail N X Y).ncard : ℝ) ≤
        (∑' E, regularWeight N s E) * X ^ (s - 1 / 6) / Y ^ (1 / 6 : ℝ) := by
  let threshold : ℝ := Y ^ (1 / 6 : ℝ) / X ^ (s - 1 / 6)
  have hThreshold : 0 < threshold :=
    div_pos (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hX _)
  have hExponent : 0 ≤ s - 1 / 6 := by linarith
  have hTerm (E : PrimitiveModel) (hE : E ∈ regularRatioTail N X Y) :
      threshold ≤ regularWeight N s E := by
    obtain ⟨hBelow, hA, hB, hHeight⟩ := hE
    have hConductor : (N E : ℝ) < X := hBelow
    have hPos : 0 < (N E : ℝ) := by exact_mod_cast hN E
    have hHeightPower :
        (Y * (N E : ℝ)) ^ (1 / 6 : ℝ) ≤ (E.val.height : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg hY.le hPos.le) hHeight.le (by norm_num)
    have hConductorPower : (N E : ℝ) ^ (s - 1 / 6) ≤ X ^ (s - 1 / 6) :=
      Real.rpow_le_rpow hPos.le hConductor.le hExponent
    calc
      threshold ≤ Y ^ (1 / 6 : ℝ) / (N E : ℝ) ^ (s - 1 / 6) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hY.le _)
          (Real.rpow_pos_of_pos hPos _) hConductorPower
      _ = (Y * (N E : ℝ)) ^ (1 / 6 : ℝ) / (N E : ℝ) ^ s := by
        rw [Real.rpow_sub hPos, div_div_eq_mul_div, Real.mul_rpow hY.le hPos.le]
      _ ≤ regularWeight N s E := by
        rw [regularWeight, ite_eq_left ⟨hA, hB⟩]
        exact div_le_div_of_nonneg_right hHeightPower (Real.rpow_nonneg hPos.le _)
  obtain ⟨hFinite, hCard⟩ := regularWeight_finite_and_ncard_mul_le N hMoment hThreshold hTerm
  refine ⟨hFinite, ?_⟩
  rw [← div_div_eq_mul_div]
  exact (le_div_iff₀ hThreshold).mpr hCard

end Conductor.PrimitiveModel
