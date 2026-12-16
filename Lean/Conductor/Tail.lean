module

public import Conductor.Moment
public import Conductor.Summation
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

@[expose] public section

open Asymptotics Filter
open scoped Topology

namespace Conductor

/-- An error with power-law growth strictly below the main scale vanishes
after normalization. -/
theorem tendsto_div_mainScale_of_isBigO {f : ℝ → ℝ} {a : ℝ} (ha : a < 5 / 6)
    (hf : f =O[atTop] fun X : ℝ => X ^ a) :
    Tendsto (fun X => f X / mainScale X) atTop (𝓝 0) := by
  have hPower : (fun X : ℝ => X ^ a) =o[atTop] mainScale := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX hzero
      exact ((Real.rpow_pos_of_pos hX (5 / 6)).ne' hzero).elim
    · have hDecay := tendsto_rpow_neg_atTop (sub_pos.mpr ha)
      refine hDecay.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      rw [neg_sub, Real.rpow_sub hX, mainScale]
  exact (hf.trans_isLittleO hPower).tendsto_div_nhds_zero

/-- The spacing and series inequalities at `n = 100`, `s = 99 / 97`,
and `τ = 10⁻⁴` in the English v2 manuscript. -/
theorem moment_parameters :
    (100 : ℝ) / (100 - 2) < 99 / 97 ∧
      2 * (99 / 97 : ℝ) * (1 / 10 ^ 4) < (99 / 97 - 1) / 12 := by
  norm_num

/-- The power saving in the nonexceptional high-height term from v2 (9)
at the height cutoff `X ^ (9 / 8 : ℝ)`. -/
theorem high_tail_exponent_gap : (5 / 6 : ℝ) - (99 / 97 - 3 / 16) = 1 / 4656 := by
  norm_num

namespace PrimitiveModel

/-- Only the moment at 99/97 and the exceptional families are needed above the box. -/
theorem high_estimates_of_moment (N : PrimitiveModel → ℕ)
    (hN : ∀ E, 0 < N E) (hMoment : Summable (regularWeight N (99 / 97)))
    (hFinite : ∀ᶠ X in atTop, (exceptional N X).Finite)
    (hAxes : (fun X => ((exceptional N X).ncard : ℝ)) =O[atTop]
      fun X : ℝ => X ^ (1 / 2 + 2 / 97 : ℝ)) :
    (∀ᶠ X in atTop, (high N X).Finite) ∧
    ((fun X => ((high N X).ncard : ℝ)) =O[atTop] fun X : ℝ =>
      X ^ (99 / 97 - 3 / 16 : ℝ) + X ^ (1 / 2 + 2 / 97 : ℝ)) := by
  obtain ⟨c, hc⟩ := hAxes.bound
  let M := ∑' E, regularWeight N (99 / 97) E
  have hPos := eventually_gt_atTop (0 : ℝ)
  constructor
  · filter_upwards [hPos, hFinite] with X hX hf
    exact (high_finite_and_ncard_le N hN (by norm_num : (0 : ℝ) < 99 / 97) hMoment hX hf).1
  · refine isBigO_iff.mpr ⟨max M c, ?_⟩
    filter_upwards [hPos, hFinite, hc] with X hX hf hC
    have h₁ := Real.rpow_nonneg hX.le (99 / 97 - 3 / 16 : ℝ)
    have h₂ := Real.rpow_nonneg hX.le (1 / 2 + 2 / 97 : ℝ)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h₂] at hC
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (add_nonneg h₁ h₂), mul_add]
    have h := (high_finite_and_ncard_le N hN (by norm_num : (0 : ℝ) < 99 / 97) hMoment hX hf).2
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left M c) h₁)
      (hC.trans (mul_le_mul_of_nonneg_right (le_max_right M c) h₂)))

end PrimitiveModel

/-- The bound from v2 (9) at the height cutoff `X ^ (9 / 8 : ℝ)` makes
the normalized high-height contribution tend to zero. -/
theorem tendsto_high_div_mainScale {high : ℝ → ℝ}
    (hHigh : high =O[atTop] fun X : ℝ =>
      X ^ (99 / 97 - 3 / 16 : ℝ) + X ^ (1 / 2 + 2 / 97 : ℝ)) :
    Tendsto (fun X => high X / mainScale X) atTop (𝓝 0) := by
  have hPowers : (fun X : ℝ => X ^ (99 / 97 - 3 / 16 : ℝ) + X ^ (1 / 2 + 2 / 97 : ℝ))
      =O[atTop] fun X : ℝ => X ^ (99 / 97 - 3 / 16 : ℝ) := by
    refine isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hNonneg : 0 ≤ X := zero_le_one.trans hX
    rw [Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg hNonneg _) (Real.rpow_nonneg hNonneg _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hNonneg _), two_mul]
    have hExponentOrder : (1 / 2 + 2 / 97 : ℝ) ≤ 99 / 97 - 3 / 16 := by norm_num
    exact add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hX hExponentOrder)
  have hExponent : (99 / 97 - 3 / 16 : ℝ) < 5 / 6 := by
    apply sub_pos.mp
    rw [high_tail_exponent_gap]
    norm_num
  exact tendsto_div_mainScale_of_isBigO hExponent (hHigh.trans hPowers)

end Conductor
