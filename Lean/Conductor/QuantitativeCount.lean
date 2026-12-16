module

public import Conductor.GlobalReduction
public import Conductor.RowArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Conductor

open Filter Asymptotics Diagonal
open scoped Topology

private theorem truncation_at_cube_root (hA : OpenAITheoremA) (h : ArithmeticInputs)
    {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ => (classCount (conductor h) X : ℝ) -
      mobiusTruncatedSum (conductor h ∘ PrimitiveModel.classOf) X (X ^ (1 / 3 : ℝ))) =O[atTop]
        fun X => X ^ (7 / 9 + ε) := by
  obtain ⟨C, _, he⟩ := mobiusTruncation_of_theoremA hA h hε
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with X hX h₁
  have hpos : 0 < X := zero_lt_one.trans_le h₁
  have hQ₁ : 1 ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow h₁ (by norm_num)
  have hQ₂ : X ^ (1 / 3 : ℝ) ≤ X ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  have hb := hX _ hQ₁ hQ₂
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  rwa [mul_div_assoc, ← Real.rpow_mul hpos.le, ← Real.rpow_sub hpos,
    show (5 / 6 + ε - 1 / 3 * (1 / 6) : ℝ) = 7 / 9 + ε by ring] at hb

/-- Glue the truncation estimate to the remaining main-term estimate for the
truncated sum at Q = X^(1/3). The limit already proved for v2 identifies K. -/
theorem conductorAsymptoticWithError_of_truncated_main_term (hA : OpenAITheoremA)
    (h : ArithmeticInputs) (hAsymptotic : ConductorAsymptotic h) (K : ℝ)
    (hMain : ∀ ε : ℝ, 0 < ε →
      (fun X : ℝ => mobiusTruncatedSum (conductor h ∘ PrimitiveModel.classOf) X
        (X ^ (1 / 3 : ℝ)) - K * mainScale X) =O[atTop] fun X => X ^ (7 / 9 + ε)) :
    ConductorAsymptoticWithError h := by
  let N (X : ℝ) : ℝ := classCount (conductor h) X
  have hcount (ε : ℝ) (hε : 0 < ε) :
      (fun X => N X - K * mainScale X) =O[atTop] fun X => X ^ (7 / 9 + ε) := by
    have hsum := (truncation_at_cube_root hA h hε).add (hMain ε hε)
    refine hsum.congr_left fun X => ?_
    simp only [N]
    ring
  have hdecay := tendsto_div_mainScale_of_isBigO (by norm_num : (7 / 9 + 1 / 36 : ℝ) < 5 / 6)
    (hcount (1 / 36) (by norm_num))
  have hNK : Tendsto (fun X => N X / mainScale X) atTop (𝓝 K) := by
    refine (by simpa using hdecay.add_const K : Tendsto
      (fun X => (N X - K * mainScale X) / mainScale X + K) atTop (𝓝 K)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hn : mainScale X ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
    field_simp
    ring
  obtain ⟨hf, hc, he⟩ := hAsymptotic
  have hNZ : ∀ᶠ X in atTop, allConstant h * mainScale X ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono (fun X hX => mul_ne_zero hc.ne'
      (Real.rpow_pos_of_pos hX _).ne')
  have hNC : Tendsto (fun X => N X / mainScale X) atTop (𝓝 (allConstant h)) := by
    have ht := (isEquivalent_iff_tendsto_one hNZ).mp he
    have hl := ht.const_mul (allConstant h)
    simp only [mul_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    dsimp [N]
    have hn : mainScale X ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
    field_simp [hc.ne', hn]
  have hk : K = allConstant h := tendsto_nhds_unique hNK hNC
  exact ⟨hf, hc, fun ε hε => by simpa only [N, hk] using hcount ε hε⟩

/-- The current main theorem reduced to the uniform arithmetic row conditions.
The existing Euler product supplies the explicit positive leading constant. -/
theorem conductorAsymptoticWithError_of_rowCongruences (hA : OpenAITheoremA)
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (hr : RowCongruences (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p))) :
    ConductorAsymptoticWithError (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) := by
  let h : ArithmeticInputs := fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)
  exact conductorAsymptoticWithError_of_truncated_main_term hA h
    (conductorAsymptotic_of_theoremA_and_formulas hA ho hb hs) (rowMainConstant h)
    (mobiusTruncatedSum_isBigO_of_rowCongruences h hs hr)

/-- The conductor counting theorem with the manuscript's power-saving error.
The wild local inputs are the potentially multiplicative formula and
compatibility of the conductor with the weighted unit change. -/
theorem conductorAsymptoticWithError_of_theoremA_and_formulas (hA : OpenAITheoremA)
    (ho : ∀ (p : ℕ) [Fact p.Prime], Local.OggFormula p)
    (hb : ∀ (p : ℕ) [Fact p.Prime], Local.BrumerKramerBound p)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p)
    (hpm : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) → Local.PotentiallyMultiplicativeInput p)
    (hu : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) →
      Local.UnitScaleInput p (fun q _ => Local.arithmeticInput_of_formulas q (ho q) (hb q))) :
    ConductorAsymptoticWithError (fun p _ => Local.arithmeticInput_of_formulas p (ho p) (hb p)) :=
  conductorAsymptoticWithError_of_rowCongruences hA ho hb hs
    (rowCongruences_of_wild _ hs hpm hu)

end Conductor
