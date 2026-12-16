module

public import Conductor.GraphGenericFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cartier data in the field of rational functions. The local form is
the coefficient of the pullback of the affine volume form. The boundary
uses its reduced equations. Units belong to the *chart rings*. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset Parametrization

variable {n : ℕ}

/-- Exponents for the base, the three marked directions together,
and the direction of the minors. -/
structure ProjectiveWeight where
  base : ℤ
  lines : ℤ
  minor : ℤ

def ProjectiveWeight.pivot (w : ProjectiveWeight) (i : SchemeChartIndex n) : FunctionField n :=
  let k := (chartFrame i).key
  baseKey k ^ w.base * linesKey k ^ w.lines * minorKey k ^ w.minor

theorem ProjectiveWeight.pivot_ne (w : ProjectiveWeight) (i : SchemeChartIndex n) :
    w.pivot i ≠ 0 := by
  obtain ⟨hb,hl,hm⟩ := key_ne i
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hb) (zpow_ne_zero _ hl)) (zpow_ne_zero _ hm)

def ProjectiveWeight.height (w : ProjectiveWeight) (P : Rational n) : ℝ :=
  w.base * baseHeight P + w.lines * directionHeight P + w.minor * Height.logHeight P.dirs.diagonal

def canonicalWeight (n : ℕ) : ProjectiveWeight :=
  ⟨↑(n - 1 : ℕ),-1,-↑(n - 2 : ℕ)⟩

def boundaryWeight (n : ℕ) : ProjectiveWeight :=
  ⟨3 - 3 * ↑(n - 1 : ℕ),↑(n - 1 : ℕ),0⟩

def baseWeight : ProjectiveWeight := ⟨1,0,0⟩

theorem projective_heights (hn : 2 ≤ n) (P : Rational n) :
    (canonicalWeight n).height P = (schemeData n).canonical P ∧
    (boundaryWeight n).height P = (schemeData n).divisor P ∧
    baseWeight.height P = (schemeData n).big P := by
  have h : 1 ≤ n := by omega
  simp [ProjectiveWeight.height,canonicalWeight,boundaryWeight,baseWeight,schemeData,data,
    canonicalHeight,boundaryHeight,Nat.cast_sub h,Nat.cast_sub hn]
  constructor <;> ring

/-- Coefficient of dx₁ ∧ ... ∧ dxₙ in the chart coordinates. -/
def volumeCoefficient (i : SchemeChartIndex n) : FunctionField n :=
  chartValue i (chartFrame i).differential.det / (∏ a, baseScale i a) ^ 2

def reducedCoefficient (i : SchemeChartIndex n) : FunctionField n :=
  chartValue i (chartRows i).equation

def genericMarks (n : ℕ) := ∏ a, genericX n a * (genericX n a - 1)

/-- After multiplication by the selected projective frame and a
regular unit the local coefficients give the same rational section. -/
def Presents (w : ProjectiveWeight) (f : SchemeChartIndex n → FunctionField n) (g : FunctionField n) :
    Prop := g ≠ 0 ∧ ∀ i, ∃ u : (ChartRing i)ˣ, f i * w.pivot i * chartEmbedding i u = g

theorem canonical_presentation (hn : 2 ≤ n) :
    Presents (n := n) (canonicalWeight n) volumeCoefficient 1 := by
  refine ⟨one_ne_zero,fun i => ?_⟩
  obtain ⟨u,hu⟩ := (chart_divisor_equations i).2
  have h : chartValue i (chartFrame i).differential.det * chartEmbedding i u =
      chartValue i (chartFrame i).linesPivot * chartValue i (chartFrame i).minorPivot ^ (n - 2) := by
    simpa only [chartValue,RingHom.comp_apply,map_mul,map_pow] using congrArg (chartEmbedding i) hu
  obtain ⟨hb,hl,hm⟩ := key_ne i
  refine ⟨u,?_⟩
  rw [volumeCoefficient,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_right_comm,h,
    chartValue_lines,chartValue_minor,baseScale_prod]
  simp only [canonicalWeight,ProjectiveWeight.pivot,zpow_natCast,zpow_neg,zpow_one,
    show n - 1 = n - 2 + 1 by omega,pow_succ',mul_pow,inv_pow]
  field_simp

theorem reducedCoefficient_ne (i : SchemeChartIndex n) : reducedCoefficient i ≠ 0 := by
  have hi := IsLocalization.injective (ChartRing i)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartDenominator_ne i))
  exact (map_ne_zero_iff (chartValue i) ((chartEmbedding_injective i).comp hi)).mpr
    (chartRows i).squarefree.ne_zero

theorem genericMarks_ne (n : ℕ) : genericMarks n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro a _
  have hi : Function.Injective (polynomialInField n) := IsFractionRing.injective _ _
  apply mul_ne_zero
  · exact (map_ne_zero_iff _ hi).mpr (MvPolynomial.X_ne_zero _)
  · apply sub_ne_zero.mpr
    intro he
    have he' := hi (he.trans (map_one (polynomialInField n)).symm)
    have h := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : ℚ))) he'
    simp at h

theorem boundary_presentation (n : ℕ) :
    Presents (boundaryWeight n) reducedCoefficient (genericMarks n) := by
  refine ⟨genericMarks_ne n,fun i => ?_⟩
  obtain ⟨u,hu⟩ := (chart_divisor_equations i).1.symm
  have h : chartValue i (chartFrame i).linesPivot ^ (n - 1) * reducedCoefficient i *
      chartEmbedding i u = chartValue i (chartFrame i).marks := by
    simpa only [chartValue,reducedCoefficient,RingHom.comp_apply,map_mul,map_pow] using
      congrArg (chartEmbedding i) hu
  rw [chartValue_marks,chartValue_lines,mul_pow] at h
  obtain ⟨hb,hl,hm⟩ := key_ne i
  refine ⟨u,?_⟩
  simp only [boundaryWeight,ProjectiveWeight.pivot,zpow_sub₀ hb,zpow_mul,zpow_natCast,
    zpow_ofNat]
  simp only [inv_pow] at h
  unfold genericMarks
  field_simp at h ⊢
  exact h

end Conductor.Diagonal.Graph
