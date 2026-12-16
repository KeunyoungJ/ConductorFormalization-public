module

public import Conductor.LocalStrata
public import Conductor.MainTerm
public import Conductor.RealVolume
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Measures, the asymptotic of v2, and the quantitative goal of the current manuscript. -/

@[expose] public noncomputable section

open MeasureTheory Filter Asymptotics
open scoped Topology

namespace Conductor

namespace Local

variable (p : ℕ) [Fact p.Prime]

scoped instance : MeasurableSpace ℤ_[p] := borel _
scoped instance : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- Normalize the whole compact additive group, before imposing primitivity. -/
def haarProbability : Measure (Pair p) := Measure.addHaarMeasure ⊤

instance : IsProbabilityMeasure (haarProbability p) where
  measure_univ := Measure.addHaarMeasure_self (K₀ := ⊤)

instance : (haarProbability p).IsAddHaarMeasure := by
  unfold haarProbability
  infer_instance

theorem measurableSet_stratum (h : ArithmeticInput p) (hs : StabilityInput p) (k : ℕ) :
    MeasurableSet (stratum p h k) :=
  (stratum_clopen p h hs k).isOpen.measurableSet

end Local

open Local PrimitiveModel

/-- Local factor for the given prime, including 2 and 3. -/
def localDensity (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (haarProbability p.val).real (stratum p.val (h p.val) k)

def allConstant (h : ArithmeticInputs) : ℝ := mainConstant (localDensity h) realVolume

/-- The asymptotic in the fixed v2 manuscript, with only the arithmetic input as a parameter. -/
def ConductorAsymptotic (h : ArithmeticInputs) : Prop :=
  (∀ X : ℝ, {c | (conductor h c : ℝ) < X}.Finite) ∧ 0 < allConstant h ∧
    ((fun X => (classCount (conductor h) X : ℝ)) ~[atTop] (fun X => allConstant h * mainScale X))

/-- The current manuscript's main theorem, including its error for every positive ε. -/
def ConductorAsymptoticWithError (h : ArithmeticInputs) : Prop :=
  (∀ X : ℝ, {c | (conductor h c : ℝ) < X}.Finite) ∧ 0 < allConstant h ∧
    ∀ ε : ℝ, 0 < ε →
      (fun X => (classCount (conductor h) X : ℝ) - allConstant h * mainScale X) =O[atTop]
        fun X : ℝ => X ^ (7 / 9 + ε)

/-- Remaining estimates for the specific conductor and measures. In particular
neither divisibility of N nor its behaviour on additive primes is an input. -/
structure Estimates (h : ArithmeticInputs) (bound : ℕ → ℝ) : Prop where
  moment : Summable (regularWeight (conductor h ∘ classOf) (99 / 97))
  axes : (fun X => ((exceptional (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
    fun X : ℝ => X ^ (1 / 2 + 2 / 97 : ℝ)
  largeRatio : (fun X => ((large (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
    fun X : ℝ => X ^ ((13 / 2 + 2 / 97) / 8 : ℝ)
  fixed : ∀ q : ℕ, 0 < q →
    Tendsto (fun X => (fiber (conductor h ∘ classOf) X q).ncard / mainScale X) atTop
      (𝓝 (realVolume * mainScale ((q : ℝ) / 16) * fixedDensity (localDensity h) q))
  summable : Summable bound
  majorant : ∀ᶠ X in atTop, ∀ q : ℕ, (q : ℝ) ≤ X ^ (1 / 8 : ℝ) →
    ‖(fiber (conductor h ∘ classOf) X q).ncard / mainScale X‖ ≤ bound q
  mass : HasSum (fun q : ℕ => mainScale q * fixedDensity (localDensity h) q)
    (densityProduct (localDensity h))
  product_pos : 0 < densityProduct (localDensity h)

theorem conductorAsymptotic_of_estimates (h : ArithmeticInputs) {bound : ℕ → ℝ}
    (e : Estimates h bound) : ConductorAsymptotic h :=
  asymptotic_of_estimates (localDensity h) (conductor h) realVolume bound
    (conductor_dvd h) e.moment (sq_dvd_conductor h) e.axes e.largeRatio e.fixed
    e.summable e.majorant e.mass realVolume_pos e.product_pos

end Conductor
