module

public import Conductor.GraphReduction
import Mathlib.Tactic.Ring

/-! The concrete comparison for v2 §2. The three height combinations
are written in the ambient projective factors. Verifying that they
represent K, D and a big L on a smooth SNC pair is a separate requirement
for applying Theorem A. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

variable {n : ℕ}

def baseHeight (P : Rational n) : ℝ :=
  ∑ i, Height.logHeight₁ ((P.base i).getD 0)

def directionHeight (P : Rational n) : ℝ :=
  Height.logHeight P.dirs.zero + Height.logHeight P.dirs.pole +
    Height.logHeight P.dirs.one

/-- The tensor combination (n-1)L - (A₀ + A∞ + A₁) - (n-2)B,
where A and B are the four projective hyperplane classes. -/
def canonicalHeight (P : Rational n) : ℝ :=
  ((n : ℝ) - 1) * baseHeight P - directionHeight P -
    ((n : ℝ) - 2) * Height.logHeight P.dirs.diagonal

/-- The tensor combination 3L - (n-1)(3L - (A₀ + A∞ + A₁)). -/
def boundaryHeight (P : Rational n) : ℝ :=
  3 * baseHeight P - ((n : ℝ) - 1) * (3 * baseHeight P - directionHeight P)

def data (n : ℕ) : HeightData (Model n) where
  Point := Rational n
  point := Rational.point
  boundary := boundary n
  canonical := canonicalHeight
  divisor := boundaryHeight
  big := baseHeight
  contact P := contactPrimes (fun i => (P.base i).getD 0)
  prime P p h := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    rw [← primeFactors_ratRadical] at hi
    exact (Nat.mem_primeFactors.mp hi).1

theorem data_contact (P : Rational n) (hP : P.point ∉ boundary n)
    {p : ℕ} [Fact p.Prime] :
    p ∈ (data n).contact P ↔
      ∃ r : PrimitiveRep P.vector, marked (r.modP p) := by
  constructor
  · intro h
    obtain ⟨r⟩ := primitiveRep_exists _ P.nz
    exact ⟨r,(reduction_marked_iff P r hP).mpr h⟩
  · rintro ⟨r,h⟩
    exact (reduction_marked_iff P r hP).mp h

variable [NeZero n]

theorem baseHeight_lift (x : {x : Fin n → ℚ // OpenTuple x}) :
    baseHeight (lift x) = productHeight x.val := by
  exact Finset.sum_congr rfl fun i _ => Rat.logHeight₁_eq_log_max (x.val i)

theorem canonicalHeight_lift (x : {x : Fin n → ℚ // OpenTuple x}) :
    canonicalHeight (lift x) = -2 * productHeight x.val +
      ((n : ℝ) - 1) * markedHeight x.val + ((n : ℝ) - 2) * exceptionalHeight x.val := by
  rw [canonicalHeight, baseHeight_lift,
    show directionHeight (lift x) = _ from firstHeight_eq x.property,
    show Height.logHeight (lift x).dirs.diagonal = _ from minorHeight_eq x.property,
    exceptionalHeight]
  ring

theorem boundaryHeight_lift (x : {x : Fin n → ℚ // OpenTuple x}) :
    boundaryHeight (lift x) = 3 * productHeight x.val - ((n : ℝ) - 1) * markedHeight x.val := by
  rw [boundaryHeight, baseHeight_lift,
    show directionHeight (lift x) = _ from firstHeight_eq x.property]
  ring

/-- The comparison is exact, with no discarded primes or height error. -/
def comparison (hn : 2 ≤ n) : ChartComparison (data n) n where
  lift := lift
  dense := dense hn
  principal := principal
  bad := ∅
  contact x p h _ := by
    have hp := (data n).prime _ p h
    change p ∈ contactPrimes x.val at h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i,(meetsMark_iff hp (x.property.1 i).1 (x.property.1 i).2).mpr hi⟩
  error := 0
  big x := by simp only [data,baseHeight_lift, sub_self,abs_zero,le_refl]
  canonical x := by simp only [data,canonicalHeight_lift,sub_self,abs_zero,le_refl]
  divisor x := by simp only [data,boundaryHeight_lift,sub_self,abs_zero,le_refl]

theorem diagonalBound (hn : 3 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hA : TruncatedInequality (data n) τ) : DiagonalBound n τ :=
  diagonalBound_of_truncated (comparison (by omega)) hn hτ hA

end Conductor.Diagonal.Graph
