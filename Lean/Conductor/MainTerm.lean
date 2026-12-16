module

public import Conductor.Classes
public import Conductor.Exceptional
public import Conductor.Tail
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
The final implication of v2, §4.3, in the variable X. The hypotheses display
the arithmetic estimates still to be proved for the actual conductor, volume
and Haar densities. The theorem uses the same exponent 2/97 in both errors.
-/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Topology

namespace Conductor

variable (μ : Nat.Primes → ℕ → ℝ)

/-- Density of the conditions at fixed q. Only positive q contribute to the sum. -/
def fixedDensity (q : ℕ) : ℝ := ∏' p : Nat.Primes, μ p (q.factorization p.val)

/-- The prime factors include 2 and 3 and incorporate local primitivity. -/
def densityProduct : ℝ :=
  ∏' p : Nat.Primes, ∑' k : ℕ, (p.val : ℝ) ^ (5 * (k : ℝ) / 6) * μ p k

/-- Formula (10), with V the volume of the open real discriminant region. -/
def mainConstant (V : ℝ) : ℝ := (16 : ℝ) ^ (-(5 / 6 : ℝ)) * V * densityProduct μ

theorem mainConstant_pos {V : ℝ} (hV : 0 < V) (hp : 0 < densityProduct μ) :
    0 < mainConstant μ V :=
  mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hV) hp

/-- Extracting the factor 16 from each fixed-q limit gives exactly (10). -/
theorem sum_fixed_masses (V : ℝ)
    (hMass : HasSum (fun q : ℕ => mainScale q * fixedDensity μ q) (densityProduct μ)) :
    (∑' q : ℕ, V * mainScale ((q : ℝ) / 16) * fixedDensity μ q) = mainConstant μ V := by
  unfold mainConstant
  rw [← (hMass.mul_left ((16 : ℝ) ^ (-(5 / 6 : ℝ)) * V)).tsum_eq]
  refine tsum_congr fun q => ?_
  rw [mainScale, mainScale, Real.div_rpow (Nat.cast_nonneg _) (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv]
  ring

open PrimitiveModel

/-- Reduction of the rational-class asymptotic to the height moment, exceptional
families, large-q estimate, fixed-q limits, majorant and local mass formula. -/
theorem asymptotic_of_estimates (N : RationalClass → ℕ) (V : ℝ) (bound : ℕ → ℝ)
    (hd : ∀ E : PrimitiveModel, N E.classOf ∣ E.val.equationDiscriminant.natAbs)
    (hMoment : Summable (regularWeight (N ∘ classOf) (99 / 97)))
    (hAdd : ∀ (E : PrimitiveModel) (p : ℕ), p.Prime → 5 ≤ p →
      (p : ℤ) ∣ E.val.A → (p : ℤ) ∣ E.val.B → p ^ 2 ∣ N E.classOf)
    (hAxes : (fun X => ((exceptional (N ∘ classOf) X).ncard : ℝ)) =O[atTop]
      fun X : ℝ => X ^ (1 / 2 + 2 / 97 : ℝ))
    (hLarge : (fun X => ((large (N ∘ classOf) X).ncard : ℝ)) =O[atTop] fun X : ℝ =>
      X ^ ((13 / 2 + 2 / 97) / 8 : ℝ))
    (hFixed : ∀ q : ℕ, 0 < q →
      Tendsto (fun X => (fiber (N ∘ classOf) X q).ncard / mainScale X) atTop
        (𝓝 (V * mainScale ((q : ℝ) / 16) * fixedDensity μ q)))
    (hSummable : Summable bound)
    (hBound : ∀ᶠ X in atTop, ∀ q : ℕ, (q : ℝ) ≤ X ^ (1 / 8 : ℝ) →
      ‖(fiber (N ∘ classOf) X q).ncard / mainScale X‖ ≤ bound q)
    (hMass : HasSum (fun q : ℕ => mainScale q * fixedDensity μ q) (densityProduct μ))
    (hV : 0 < V) (hp : 0 < densityProduct μ) :
    (∀ X : ℝ, {c | (N c : ℝ) < X}.Finite) ∧ 0 < mainConstant μ V ∧
    ((fun X => (classCount N X : ℝ)) ~[atTop] (fun X => mainConstant μ V * mainScale X)) := by
  let n := N ∘ classOf
  have hn : ∀ E, 0 < n E := fun E => conductor_pos n E (hd E)
  have hAxesFinite : ∀ᶠ X in atTop, (exceptional n X).Finite :=
    Filter.Eventually.of_forall fun X => exceptional_finite_of_tame n X hn hAdd
  obtain ⟨hFinite, hHigh⟩ := high_estimates_of_moment n hn hMoment hAxesFinite hAxes
  refine ⟨?_, mainConstant_pos μ hV hp, ?_⟩
  · intro X
    obtain ⟨Y, hY, hXY⟩ := (hFinite.and (eventually_ge_atTop X)).exists
    have hClasses := (classOf_bijOn_below N Y).finite_iff_finite.mp
      (finite_below_of_finite_high n Y hY)
    exact hClasses.subset fun c hc => lt_of_lt_of_le hc hXY
  have hLimit : Tendsto (fun X => (below n X).ncard / mainScale X)
      atTop (𝓝 (mainConstant μ V)) := by
    rw [← sum_fixed_masses μ V hMass]
    refine tendsto_normalized_count _ (fun X => (high n X).ncard) (fun X => (large n X).ncard)
      (fun X q => (fiber n X q).ncard) _ bound (fun X => X ^ (1 / 8 : ℝ))
      (hFinite.mono fun X hX => count_partition n X hX)
      (tendsto_high_div_mainScale hHigh)
      (tendsto_div_mainScale_of_isBigO (by norm_num) hLarge) ?_
      (tendsto_rpow_atTop (by norm_num)) hSummable hBound
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [fiber_zero n hd, mainScale, Real.zero_rpow (by norm_num : (5 / 6 : ℝ) ≠ 0)]
    · exact hFixed q hq
  apply isEquivalent_of_tendsto_one
  have hRatio := hLimit.div_const (mainConstant μ V)
  rw [div_self (mainConstant_pos μ hV hp).ne'] at hRatio
  refine hRatio.congr fun X => ?_
  rw [Pi.div_apply, classCount_eq, div_div, mul_comm (mainScale X)]

end Conductor
