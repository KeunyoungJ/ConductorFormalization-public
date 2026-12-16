module

public import Conductor.NormalCrossings
public import Conductor.GraphMixedChart
import Mathlib.Tactic.Ring

/-! Boundary rows on the three kinds of chart in the projective cover.
The common and reciprocal charts have the same boundary polynomial.
The mixed charts use the usual marked pair on each affine line. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial

variable {n : ℕ}

def mixedBoundary (n : ℕ) : TriangularBoundary n where
  row i := X i * (X i - 1)
  level _ := 0
  triangular i j hij _ := by simp [pderiv_X,hij]
  transverse := variable_pair_transverse

namespace Pivot

variable (p : Pivot n)

def boundaryRow (a : Fin n) : PolynomialRing n :=
  if a = p.i then X a * (X a - 1) else p.w X a * p.u X a

def boundaryLevel (a : Fin n) : ℕ := if a = p.i then 0 else if a = p.j then 1 else 2

theorem triangular_row (a b : Fin n) (hab : a ≠ b)
    (hle : p.boundaryLevel a ≤ p.boundaryLevel b) : pderiv b (p.boundaryRow a) = 0 := by
  by_cases ha : a = p.i
  · simp [boundaryRow,ha,pderiv_X,ha ▸ hab]
  have hbi : p.i ≠ b := by
    rintro rfl
    simp [boundaryLevel,ha] at hle
    split at hle <;> omega
  have hbj : p.j ≠ b := by
    rintro rfl
    simp [boundaryLevel,ha,hab,p.ne.symm] at hle
  by_cases hj : a = p.j <;> simp [boundaryRow,ha,w,u,e,hj,pderiv_X,hbi,hbj,hab,p.ne.symm]

theorem transverse_row (a : Fin n) :
    IsCoprime (p.boundaryRow a) (pderiv a (p.boundaryRow a)) := by
  by_cases hi : a = p.i
  · rw [boundaryRow,ite_eq_left hi]
    exact variable_pair_transverse _
  rw [boundaryRow,ite_eq_right hi]
  apply coprime_derivative_mul
  · exact ⟨X p.i,1 - X p.i,by unfold w u; ring⟩
  · refine ⟨1,-X a,?_⟩
    by_cases hj : a = p.j
    · subst a
      simp [w,pderiv_X,p.ne]
      ring
    · simp [w,e,hi,hj,pderiv_X,Ne.symm hi,Ne.symm hj]
      ring
  · refine ⟨1,-X a,?_⟩
    by_cases hj : a = p.j
    · subst a
      simp [u,pderiv_X,p.ne]
      ring
    · simp [u,e,hi,hj,pderiv_X,Ne.symm hi,Ne.symm hj]
      ring

def chartBoundary : TriangularBoundary n :=
  ⟨p.boundaryRow,p.boundaryLevel,p.triangular_row,p.transverse_row⟩

theorem chartBoundary_equation :
    p.chartBoundary.equation = p.boundaryEquation X := by
  change ∏ a, p.boundaryRow a = _
  rw [← mul_prod_erase _ _ (mem_univ p.i),boundaryEquation,residual]
  congr 1
  · simp [boundaryRow]
  · exact prod_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1

end Pivot

def chartRows : SchemeChartIndex n → TriangularBoundary n
  | .inl p | .inr (.inl p) => p.chartBoundary
  | .inr (.inr _) => mixedBoundary n

theorem chartRows_radical (i : SchemeChartIndex n) :
    (Ideal.span {(chartRows i).equation}).IsRadical :=
  (chartRows i).radical

theorem chartRows_crossings (i : SchemeChartIndex n) (P : PrimeSpectrum (PolynomialRing n)) :
    CrossingsAt (chartRows i).equation P :=
  (chartRows i).crossings P

end Conductor.Diagonal.Graph
