module

public import Conductor.GraphSNC
import Mathlib.Tactic.Ring

/-! Polynomial formulas for the reduced boundary and the canonical form.
Use the two homogeneous coordinates in each copy of the projective line
so no division is needed at a pole or an exceptional fiber. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial

variable {n : ℕ}

/-- Coordinates of the base on an affine chart, with the selected
projective indices in the four direction factors. -/
structure BaseFrame (n : ℕ) where
  a : Fin n → BaseRing n
  b : Fin n → BaseRing n
  key : Index n

namespace BaseFrame

variable (F : BaseFrame n)

def marks := ∏ i, F.a i * F.b i * (F.a i - F.b i)

def linesPivot : BaseRing n :=
  let v := rawDirections F.a F.b
  v.zero F.key.2.1 * v.pole F.key.2.2.1 * v.one F.key.2.2.2.1

def minorPivot : BaseRing n :=
  (rawDirections F.a F.b).diagonal F.key.2.2.2.2

/-- Numerator of the determinant for xᵢ = aᵢ / bᵢ. The denominator
of the top form is the square of the product of the bᵢ. -/
def differential : Matrix (Fin n) (Fin n) (BaseRing n) :=
  Matrix.of fun i j => F.b i * pderiv j (F.a i) - F.a i * pderiv j (F.b i)

def flip : BaseFrame n := ⟨F.b,F.a,reciprocal F.key⟩

theorem flip_marks : Associated F.flip.marks F.marks := by
  apply Associated.prod
  intro i _
  change Associated (F.b i * F.a i * (F.b i - F.a i)) _
  rw [mul_comm (F.b i),← neg_sub (F.a i),mul_neg]
  exact (Associated.refl _).neg_left

theorem flip_lines : F.flip.linesPivot = -F.linesPivot := by
  simp only [flip,linesPivot,reciprocal,rawDirections,flipLine,padding_flip]
  ring

theorem flip_minor : F.flip.minorPivot = -F.minorPivot := by
  simp only [flip,minorPivot,reciprocal,rawDirections,flipMinor,padding_flip]
  ring

theorem flip_differential : Associated F.flip.differential.det F.differential.det := by
  have he : F.flip.differential = -F.differential := by
    ext i j
    simp only [flip,differential,Matrix.of_apply,Matrix.neg_apply,neg_sub]
  rw [he,Matrix.det_neg]
  simpa only [one_mul] using (associated_one_iff_isUnit.mpr
    ((isUnit_one.neg : IsUnit (-1 : BaseRing n)).pow (Fintype.card (Fin n)))).mul_right
      F.differential.det

end BaseFrame

namespace Pivot

variable (p : Pivot n)

def finiteFrame : BaseFrame n := ⟨p.down X,fun _ => 1,p.pivot⟩

theorem finite_lines :
    p.finiteFrame.linesPivot = X p.i * (X p.i - 1) := by
  simp [finiteFrame,BaseFrame.linesPivot,rawDirections,padding,pivot,key,blank,down,w]

theorem finite_minor :
    p.finiteFrame.minorPivot = X p.i * (X p.i - 1) * X p.j := by
  simp only [finiteFrame,BaseFrame.minorPivot,rawDirections,padding,pivot,key,blank,
    Bool.false_eq_true,↓reduceIte,prod_const_one,mul_one]
  rw [down_sub,e_j,e_i,sub_zero,mul_one]

theorem finite_marks :
    p.finiteFrame.marks = p.finiteFrame.linesPivot ^ (n - 1) * p.chartBoundary.equation := by
  rw [finite_lines,chartBoundary_equation,← total_boundary]
  simp only [BaseFrame.marks,finiteFrame,mul_one]

theorem finite_differential :
    p.finiteFrame.differential.det =
      p.finiteFrame.linesPivot * p.finiteFrame.minorPivot ^ (n - 2) := by
  let φ := MvPolynomial.map (σ := Fin n) (Int.castRingHom ℚ)
  have hm : p.finiteFrame.differential = p.jacobian.map φ := by
    apply Matrix.ext
    intro i j
    simp only [finiteFrame,BaseFrame.differential,Matrix.of_apply,Derivation.map_one_eq_zero,mul_zero,one_mul,
      sub_zero,Matrix.map_apply,jacobian,φ,← pderiv_map]
    simp only [down,w,e,map_mul,map_add,map_sub,map_X,map_one,map_zero,
      apply_ite (MvPolynomial.map (Int.castRingHom ℚ))]
  have hn : n - 1 = n - 2 + 1 := by
    have h : 1 < n := by
      by_contra! h
      exact p.ne (Fin.ext (by omega))
    omega
  rw [hm]
  change (φ.mapMatrix p.jacobian).det = _
  rw [← RingHom.map_det,p.jacobian_det,finite_lines,finite_minor,hn,pow_succ']
  simp only [φ,map_mul,map_sub,map_one,map_X,map_pow,mul_pow,mul_assoc]

end Pivot

def mixedFrame (k : Index n) : BaseFrame n :=
  ⟨mixedNumerator k.1 X,mixedDenominator k.1 X,k⟩

theorem mixedFrame_marks (k : Index n) :
    Associated (mixedFrame k).marks (mixedBoundary n).equation := by
  apply Associated.prod
  intro i _
  cases hi : k.1 i <;>
    simp only [mixedFrame,mixedNumerator,mixedDenominator,hi,Bool.false_eq_true,↓reduceIte,
      mixedBoundary,mul_one,one_mul]
  · exact Associated.refl _
  · rw [← neg_sub (X i),mul_neg]
    exact (Associated.refl _).neg_left

theorem mixedFrame_differential (k : Index n) :
    IsUnit (mixedFrame k).differential.det := by
  let d (i : Fin n) : BaseRing n := if k.1 i then -1 else 1
  have he : (mixedFrame k).differential = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      cases hi : k.1 i <;> simp [BaseFrame.differential,mixedFrame,mixedNumerator,mixedDenominator,hi,d]
    · cases hi : k.1 i <;>
        simp [BaseFrame.differential,mixedFrame,mixedNumerator,mixedDenominator,hi,hij,pderiv_X]
  rw [he,Matrix.det_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => by unfold d; split <;> simp

theorem mixedFrame_pivot (k : Index n) :
    (mixedFrame k).linesPivot * (mixedFrame k).minorPivot = mixedPivotPolynomial k := by
  have hb : (∏ i, if k.1 i then mixedNumerator k.1 (X (R := ℚ)) i
      else mixedDenominator k.1 X i) = 1 :=
    prod_eq_one fun i _ => by cases hi : k.1 i <;> simp [hi,mixedNumerator,mixedDenominator]
  rw [mixedPivotPolynomial,mixedPolynomial,mixedVector,segre,hb,one_mul]
  rfl

/-- Work up to multiplication by units in the chart ring. The first
relation computes the excess in the total transform of the marked
divisor. The second computes the canonical numerator. -/
def BaseFrame.DivisorEquations (F : BaseFrame n) {S : Type} [CommRing S]
    (φ : BaseRing n →+* S) (B : BaseRing n) : Prop :=
  Associated (φ F.marks) (φ F.linesPivot ^ (n - 1) * φ B) ∧
  Associated (φ F.differential.det) (φ F.linesPivot * φ F.minorPivot ^ (n - 2))

theorem BaseFrame.DivisorEquations.flip {F : BaseFrame n} {S : Type} [CommRing S]
    {φ : BaseRing n →+* S} {B : BaseRing n} (h : F.DivisorEquations φ B) :
    F.flip.DivisorEquations φ B := by
  have hl : Associated (φ F.linesPivot) (φ F.flip.linesPivot) := by
    rw [flip_lines,map_neg]
    exact (Associated.refl _).neg_right
  have hm : Associated (φ F.minorPivot) (φ F.flip.minorPivot) := by
    rw [flip_minor,map_neg]
    exact (Associated.refl _).neg_right
  exact ⟨(Associated.map φ F.flip_marks).trans (h.1.trans (hl.pow_pow.mul_right _)),
    (Associated.map φ F.flip_differential).trans (h.2.trans (hl.mul_mul hm.pow_pow))⟩

theorem Pivot.finite_equations (p : Pivot n) {S : Type} [CommRing S] (φ : BaseRing n →+* S) :
    p.finiteFrame.DivisorEquations φ p.chartBoundary.equation := by
  unfold BaseFrame.DivisorEquations
  rw [p.finite_marks,p.finite_differential,map_mul,map_mul,map_pow,map_pow]
  exact ⟨Associated.refl _,Associated.refl _⟩

theorem mixedFrame_equations (k : Index n) :
    (mixedFrame k).DivisorEquations (algebraMap _ (MixedBase k)) (mixedBoundary n).equation := by
  let φ := algebraMap (BaseRing n) (MixedBase k)
  have hu : IsUnit (φ ((mixedFrame k).linesPivot * (mixedFrame k).minorPivot)) := by
    rw [mixedFrame_pivot]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul,IsUnit.mul_iff] at hu
  constructor
  · apply (Associated.map φ (mixedFrame_marks k)).trans
    simpa only [one_mul] using ((associated_one_iff_isUnit.mpr
      (hu.1.pow (n - 1))).symm.mul_right (φ (mixedBoundary n).equation))
  · exact (associated_one_iff_isUnit.mpr ((mixedFrame_differential k).map φ)).trans
      (associated_one_iff_isUnit.mpr (hu.1.mul (hu.2.pow (n - 2)))).symm

abbrev chartFrame : SchemeChartIndex n → BaseFrame n
  | .inl p => p.finiteFrame
  | .inr (.inl p) => p.finiteFrame.flip
  | .inr (.inr k) => mixedFrame k.val

abbrev ChartRing (i : SchemeChartIndex n) := Localization.Away (chartDenominator i)

theorem chart_divisor_equations (i : SchemeChartIndex n) :
    (chartFrame i).DivisorEquations (algebraMap _ (ChartRing i)) (chartRows i).equation := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact p.finite_equations _
  · exact (p.finite_equations _).flip
  · exact mixedFrame_equations k

end Conductor.Diagonal.Graph
