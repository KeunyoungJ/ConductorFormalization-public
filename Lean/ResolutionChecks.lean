module

import Conductor.BlowupChart
import Hironaka.Scheme.BlowUp.CoordinateSubspace.Smooth
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.GlobalCharts

/-! Compatibility checks for the Resolution Lean coordinate-subspace
blowup. See resolution_lean.md for the pinned revision and the two Lean
4.36 compatibility edits. -/

noncomputable section

namespace Conductor.Diagonal

open AlgebraicGeometry CategoryTheory MvPolynomial

/-- The normal coordinate map used for the Jacobian is the first chart
of Resolution Lean's blowup of the coordinate origin. -/
theorem normalMap_eq_coordinateBlowUp (r : ℕ) [NeZero r] (i : Fin r) :
    affineBlowUpAlgebra.chartSubst ℤ (CoordinateSubspace.center r r) 0 (X i) =
      normalMap i := by
  rw [CoordinateSubspace.chartSubst_X, normalMap]
  by_cases h : i = 0
  · simp [h]
  · simp [i.isLt,h,mul_comm]

/-- Resolution Lean gives smoothness in dimension r for the model at
the first marked center. -/
theorem coordinateBlowUp_smooth (r : ℕ) :
    SmoothOfRelativeDimension r
      (affineBlowUp.π (CoordinateSubspace.centerIdeal ℚ r r) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin r) ℚ)))) :=
  CoordinateSubspace.smoothOfRelativeDimension_modelBlowUp ℚ r r

/-- The model for the strict diagonal center has one tangent coordinate. -/
theorem diagonalBlowUp_smooth (r : ℕ) :
    SmoothOfRelativeDimension (r + 1)
      (affineBlowUp.π (CoordinateSubspace.centerIdeal ℚ (r + 1) r) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin (r + 1)) ℚ)))) :=
  CoordinateSubspace.smoothOfRelativeDimension_modelBlowUp ℚ (r + 1) r

end Conductor.Diagonal

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.blowUp.iUnion_range_chart_of_span_eq
#print axioms Conductor.Diagonal.normalMap_eq_coordinateBlowUp
#print axioms Conductor.Diagonal.coordinateBlowUp_smooth
#print axioms Conductor.Diagonal.diagonalBlowUp_smooth
