module

public import Conductor.NormalCrossings
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Algebra.MvPolynomial.CommRing

/-! A polynomial map is étale on the open set where its Jacobian
determinant is invertible. Use the presentation with relations
yᵢ(t) − Xᵢ and compose it with the presentation of an away localization. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open MvPolynomial Algebra

variable {n : ℕ}

-- Keep the target algebra distinct from the coefficient ring during
-- instance search. Its underlying ring is the same polynomial ring.
private def CoordinateTarget (n : ℕ) := PolynomialRing n

private instance (n : ℕ) : CommRing (CoordinateTarget n) :=
  inferInstanceAs (CommRing (PolynomialRing n))

private def targetX (i : Fin n) : CoordinateTarget n := (X i : PolynomialRing n)

private def targetEquiv (n : ℕ) : PolynomialRing n ≃+* CoordinateTarget n :=
  RingEquiv.refl _

private abbrev coordinateAlgebra (y : Fin n → PolynomialRing n) :
    Algebra (PolynomialRing n) (CoordinateTarget n) :=
  (bind₁ y).toRingHom.toAlgebra

private def liftCoeffs (n : ℕ) :
    PolynomialRing n →+* MvPolynomial (Fin n) (PolynomialRing n) :=
  MvPolynomial.map C

private def coordRelation (y : Fin n → PolynomialRing n) (i : Fin n) :
    MvPolynomial (Fin n) (PolynomialRing n) :=
  liftCoeffs n (y i) - C (X i)

private theorem liftCoeffs_aeval (y : Fin n → PolynomialRing n) :
    let := coordinateAlgebra y
    ((aeval (R := PolynomialRing n) targetX).toRingHom.comp (liftCoeffs n)) =
      (targetEquiv n).toRingHom := by
  let := coordinateAlgebra y
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only [liftCoeffs,RingHom.comp_apply,map_C,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,
      aeval_C]
    change bind₁ y (C q) = C q
    exact bind₁_C_right y q
  · intro i
    simp only [liftCoeffs,RingHom.comp_apply,map_X,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]
    rfl

private theorem coordRelation_ker (y : Fin n → PolynomialRing n) :
    let := coordinateAlgebra y
    Ideal.span (Set.range (coordRelation y)) =
      RingHom.ker (aeval (R := PolynomialRing n) targetX).toRingHom := by
  let := coordinateAlgebra y
  let A := PolynomialRing n
  let I := Ideal.span (Set.range (coordRelation y))
  let e : MvPolynomial (Fin n) A →+* CoordinateTarget n := (aeval (R := A) targetX).toRingHom
  let s : CoordinateTarget n →+* MvPolynomial (Fin n) A :=
    (liftCoeffs n).comp (targetEquiv n).symm.toRingHom
  let p := Ideal.Quotient.mk I
  have he (f : A) : e (liftCoeffs n f) = f := RingHom.congr_fun (liftCoeffs_aeval y) f
  have hc (f : A) : e (C f) = bind₁ y f := aeval_C _ _
  have hrel (i : Fin n) : p (liftCoeffs n (y i)) = p (C (X i)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have hC : p.comp C = ((p.comp s).comp e).comp C := by
    apply MvPolynomial.ringHom_ext
    · intro q
      change p (C (C q)) = p (s (e (C (C q))))
      rw [hc,bind₁_C_right]
      change p (C (C q)) = p (MvPolynomial.map C (C q))
      rw [map_C]
    · intro i
      change p (C (X i)) = p (s (e (C (X i))))
      rw [hc,bind₁_X_right]
      exact (hrel i).symm
  have hp : p = (p.comp s).comp e := by
    apply MvPolynomial.ringHom_ext
    · exact RingHom.congr_fun hC
    · intro i
      change p (X i) = p (s ((aeval (R := A) targetX) (X i)))
      rw [aeval_X]
      change p (X i) = p (MvPolynomial.map C (X i))
      rw [map_X]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro f ⟨i,rfl⟩
    change e (liftCoeffs n (y i) - C (X i)) = 0
    rw [map_sub,he,hc,bind₁_X_right]
    exact sub_self (y i : CoordinateTarget n)
  · intro f hf
    have hz : e f = 0 := hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    show p f = 0
    rw [hp,RingHom.comp_apply,hz,map_zero]

private def coordinatePresentation (y : Fin n → PolynomialRing n) :
    let := coordinateAlgebra y
    PreSubmersivePresentation (PolynomialRing n) (CoordinateTarget n) (Fin n) (Fin n) := by
  let := coordinateAlgebra y
  let P : Presentation (PolynomialRing n) (CoordinateTarget n) (Fin n) (Fin n) :=
    { val := targetX
      σ' := (liftCoeffs n).comp (targetEquiv n).symm.toRingHom
      aeval_val_σ' := fun q => RingHom.congr_fun (liftCoeffs_aeval y) ((targetEquiv n).symm q)
      algebra := (aeval (R := PolynomialRing n) targetX).toAlgebra
      relation := coordRelation y
      span_range_relation_eq_ker := coordRelation_ker y }
  exact ⟨P,id,Function.injective_id⟩

private theorem coordinatePresentation_jacobian (y : Fin n → PolynomialRing n) :
    let := coordinateAlgebra y
    (coordinatePresentation y).jacobian = targetEquiv n (jacobianDet y) := by
  let := coordinateAlgebra y
  let P := coordinatePresentation y
  have e : (P.jacobiMatrix.map (algebraMap P.Ring (CoordinateTarget n))) =
      (Matrix.of fun i j => targetEquiv n (pderiv j (y i))).transpose := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply,P.jacobiMatrix_apply,P.algebraMap_apply,Matrix.transpose_apply,Matrix.of_apply]
    change aeval targetX (pderiv i (liftCoeffs n (y j) - C (X j))) = _
    rw [map_sub,pderiv_C,sub_zero]
    change aeval targetX (pderiv i (MvPolynomial.map C (y j))) = _
    rw [pderiv_map]
    exact RingHom.congr_fun (liftCoeffs_aeval y) _
  rw [P.jacobian_eq_jacobiMatrix_det]
  change algebraMap P.Ring (CoordinateTarget n) P.jacobiMatrix.det = _
  rw [RingHom.map_det]
  change (P.jacobiMatrix.map (algebraMap P.Ring (CoordinateTarget n))).det = _
  rw [e,Matrix.det_transpose]
  exact (RingEquiv.map_det (targetEquiv n) _).symm

/-- The polynomial map with coordinates `y` is étale after any
principal localization on which its Jacobian determinant is a unit. -/
theorem coordinateMap_etale (y : Fin n → PolynomialRing n)
    (s : PolynomialRing n) {S : Type} [CommRing S] [baseAlgebra : Algebra (PolynomialRing n) S]
    [hLoc : IsLocalization.Away s S]
    (h : IsUnit (algebraMap (PolynomialRing n) S (jacobianDet y))) :
    ((algebraMap (PolynomialRing n) S).comp (bind₁ y).toRingHom).Etale := by
  let a := coordinateAlgebra y
  let b : Algebra (CoordinateTarget n) S := baseAlgebra
  let f := (algebraMap (PolynomialRing n) S).comp (bind₁ y).toRingHom
  let c := f.toAlgebra
  let tower : @IsScalarTower (PolynomialRing n) (CoordinateTarget n) S a.toSMul b.toSMul c.toSMul :=
    @IsScalarTower.of_algebraMap_eq' _ _ _ _ _ _ a b c rfl
  let P := coordinatePresentation y
  let Q := @PreSubmersivePresentation.localizationAway (CoordinateTarget n) S _ _ b s hLoc
  let T := @PreSubmersivePresentation.comp (PolynomialRing n) (CoordinateTarget n) _ _ _ _ a
    _ _ S _ c b tower Q P
  have he := @PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian
    (PolynomialRing n) (CoordinateTarget n) _ _ _ _ a _ _ S _ c b tower Q P _ _
  have hJ : IsUnit (@PreSubmersivePresentation.jacobian _ _ _ _ _ _ c T _) := by
    change IsUnit (T.jacobian) at *
    rw [he]
    have hp : P.jacobian = targetEquiv n (jacobianDet y) := coordinatePresentation_jacobian y
    have hq : Q.jacobian = @algebraMap (CoordinateTarget n) S _ _ b s :=
      @PreSubmersivePresentation.localizationAway_jacobian _ _ _ _ b s hLoc
    rw [hp,hq,@Algebra.smul_def (CoordinateTarget n) S _ _ b]
    exact h.mul (@IsLocalization.Away.algebraMap_isUnit (PolynomialRing n) _ S _ baseAlgebra s hLoc)
  let T' := @SubmersivePresentation.mk _ _ _ _ _ _ c _ T hJ
  have hdim : T'.dimension = 0 := Nat.sub_self _
  let : Algebra (PolynomialRing n) S := c
  have hS := T'.isStandardSmoothOfRelativeDimension hdim
  exact (@RingHom.etale_algebraMap _ _ _ _ c).mpr
    ((@Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero _ _ _ _ c).mpr hS)

end Conductor.Diagonal
