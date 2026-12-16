module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

open Filter
open scoped Topology

namespace Conductor

/-- The main-term scale in the conductor asymptotic. -/
noncomputable def mainScale (X : ℝ) : ℝ := X ^ (5 / 6 : ℝ)

/-- Sum the fixed-ratio limits under a uniform summable bound, and absorb the
large-ratio and high-height errors. This is the final limit in the English v2
manuscript, Section 4.3. -/
theorem tendsto_normalized_count
    (count high large : ℝ → ℝ) (fiber : ℝ → ℕ → ℝ) (mass bound : ℕ → ℝ)
    (cutoff : ℝ → ℝ)
    (hDecomposition : ∀ᶠ X in atTop,
      count X = (∑' q : ℕ, if (q : ℝ) ≤ cutoff X then fiber X q else 0) + large X + high X)
    (hHigh : Tendsto (fun X => high X / mainScale X) atTop (𝓝 0))
    (hLarge : Tendsto (fun X => large X / mainScale X) atTop (𝓝 0))
    (hFiber : ∀ q, Tendsto (fun X => fiber X q / mainScale X) atTop (𝓝 (mass q)))
    (hCutoff : Tendsto cutoff atTop atTop)
    (hSummable : Summable bound)
    (hBound : ∀ᶠ X in atTop, ∀ q : ℕ, (q : ℝ) ≤ cutoff X →
      ‖fiber X q / mainScale X‖ ≤ bound q) :
    Tendsto (fun X => count X / mainScale X) atTop (𝓝 (∑' q, mass q)) := by
  let normalized : ℝ → ℕ → ℝ := fun X q =>
    if (q : ℝ) ≤ cutoff X then fiber X q / mainScale X else 0
  have hEventuallyIncluded (q : ℕ) : ∀ᶠ X in atTop, (q : ℝ) ≤ cutoff X :=
    hCutoff.eventually_ge_atTop (q : ℝ)
  have hBoundNonneg (q : ℕ) : 0 ≤ bound q := by
    have hq : ∀ᶠ X in atTop, ‖fiber X q / mainScale X‖ ≤ bound q := by
      filter_upwards [hBound, hEventuallyIncluded q] with X hX hq
      exact hX q hq
    obtain ⟨X, hX⟩ := hq.exists
    exact (norm_nonneg _).trans hX
  have hTerm (q : ℕ) : Tendsto (fun X => normalized X q) atTop (𝓝 (mass q)) := by
    refine (hFiber q).congr' ?_
    filter_upwards [hEventuallyIncluded q] with X hX
    simp [normalized, hX]
  have hDominated : ∀ᶠ X in atTop, ∀ q, ‖normalized X q‖ ≤ bound q := by
    filter_upwards [hBound] with X hX
    intro q
    by_cases hq : (q : ℝ) ≤ cutoff X
    · simpa [normalized, hq] using hX q hq
    · simpa [normalized, hq] using hBoundNonneg q
  have hSum : Tendsto (fun X => ∑' q, normalized X q) atTop (𝓝 (∑' q, mass q)) :=
    tendsto_tsum_of_dominated_convergence hSummable hTerm hDominated
  have hSumWithErrors : Tendsto
      (fun X => (∑' q, normalized X q) + large X / mainScale X + high X / mainScale X)
      atTop (𝓝 (∑' q, mass q)) := by
    simpa only [add_zero] using (hSum.add hLarge).add hHigh
  refine hSumWithErrors.congr' ?_
  filter_upwards [hDecomposition] with X hX
  have hNormalizeSum : (∑' q, normalized X q) =
      (∑' q : ℕ, if (q : ℝ) ≤ cutoff X then fiber X q else 0) / mainScale X := by
    rw [← tsum_div_const]
    simp only [normalized, ite_div, zero_div]
  rw [hNormalizeSum, hX, add_div, add_div]

end Conductor
