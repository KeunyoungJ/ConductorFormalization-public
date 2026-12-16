module

public import Conductor.AxisCount
public import Conductor.EulerMass
import Mathlib.Tactic.NormNum

/-! The remaining estimates for v2 with the verified real and local masses,
uniform congruence covers and exceptional-axis estimate substituted. -/

@[expose] public noncomputable section

open Filter Asymptotics
open scoped Topology
namespace Conductor

open PrimitiveModel

structure CountingEstimates (h : ArithmeticInputs) (C : ℝ) : Prop where
  moment : Summable (regularWeight (conductor h ∘ classOf) (99 / 97))
  largeRatio : (fun X => ((large (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
    fun X : ℝ => X ^ ((13 / 2 + 2 / 97) / 8 : ℝ)
  fixed : ∀ q : ℕ, 0 < q →
    Tendsto (fun X => (fiber (conductor h ∘ classOf) X q).ncard / mainScale X) atTop
      (𝓝 (realVolume * mainScale ((q : ℝ) / 16) * fixedDensity (localDensity h) q))
  majorant : ∀ᶠ X in atTop, ∀ q : ℕ, (q : ℝ) ≤ X ^ (1 / 8 : ℝ) →
    ‖(fiber (conductor h ∘ classOf) X q).ncard / mainScale X‖ ≤ C * weightedCover h (5/6) q

theorem conductorAsymptotic_of_countingEstimates (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], Local.StabilityInput p) {C : ℝ}
    (e : CountingEstimates h C) : ConductorAsymptotic h :=
  conductorAsymptotic_of_estimates h
    ⟨e.moment, exceptional_conductor_isBigO h (by norm_num), e.largeRatio, e.fixed,
      (summable_weighted_coverMass h (by norm_num : 0 < (5/6 : ℝ)) (by norm_num)).mul_left C,
      e.majorant, hasSum_fixedDensity h hs, (densityProduct_hasProd_pos h hs).2⟩

end Conductor
