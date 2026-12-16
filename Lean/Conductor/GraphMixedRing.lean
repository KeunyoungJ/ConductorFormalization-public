module

public import Conductor.GraphMixedParametrization

/-! Localizing the normalized graph ring at the selected mixed pivot
polynomial gives the corresponding localization of the polynomial base. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset HomogeneousLocalization MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

abbrev BaseRing (n : ℕ) := MvPolynomial (Fin n) ℚ

abbrev mixedPivotPolynomial (k : Index n) : BaseRing n := mixedPolynomial k.1 k

def mixedFrameRing (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) : Subring (FunctionField n) :=
  (functionChartEval (mixedPolynomial k.1) k hk).range

def mixedFrameEval (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    DegreeZero k →+* mixedFrameRing k hk :=
  (functionChartEval (mixedPolynomial k.1) k hk).rangeRestrict

theorem mixedFrameEval_surjective (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    Function.Surjective (mixedFrameEval k hk) :=
  RingHom.rangeRestrict_surjective _

theorem mixedFrameEval_comp (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    (mixedFrameRing k hk).subtype.comp (mixedFrameEval k hk) =
      functionChartEval (mixedPolynomial k.1) k hk := rfl

def degreeZeroCoordinate (k l : Index n) : DegreeZero k :=
  Away.mk _ (pivot_mem k) 1 (X l) (by simpa using pivot_mem l)

theorem mixedFrameEval_base (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) (i : Fin n) :
    (mixedFrameEval k hk (degreeZeroCoordinate k (substitute k (.inl i) (!k.1 i))) : FunctionField n) =
      polynomialInField n (X i) := by
  change functionChartEval (mixedPolynomial k.1) k hk (degreeZeroCoordinate k _) = _
  have hne : polynomialInField n (mixedPivotPolynomial k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk
  rw [degreeZeroCoordinate,functionChartEval_mk _ _ _ 1 _ (isHomogeneous_X _ _),pow_one,
    bind₁_X_right,mixedPolynomial,mixed_base_coordinate,map_mul,mul_left_comm]
  change _ * ((polynomialInField n (mixedPivotPolynomial k))⁻¹ *
    polynomialInField n (mixedPivotPolynomial k)) = _
  rw [inv_mul_cancel₀ hne,mul_one]

theorem polynomialInField_mem_mixedFrameRing (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (f : BaseRing n) : polynomialInField n f ∈ mixedFrameRing k hk := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Away.mk _ (pivot_mem k) 0 (C c) (by simp),?_⟩
    rw [functionChartEval_mk _ _ _ 0 _ (isHomogeneous_C (Index n) c),pow_zero,one_mul,bind₁_C_right]
  | add f g hf hg =>
    rw [map_add]
    exact (mixedFrameRing k hk).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    exact (mixedFrameRing k hk).mul_mem hf
      (mixedFrameEval_base k hk i ▸ (mixedFrameEval k hk
        (degreeZeroCoordinate k (substitute k (.inl i) (!k.1 i)))).property)

def polynomialInMixedFrame (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    BaseRing n →+* mixedFrameRing k hk :=
  (polynomialInField n).toRingHom.codRestrict _ (polynomialInField_mem_mixedFrameRing k hk)

abbrev mixedFrameDenominator (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) : mixedFrameRing k hk :=
  polynomialInMixedFrame k hk (mixedPivotPolynomial k)

abbrev LocalizedMixedFrame (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :=
  Localization.Away (mixedFrameDenominator k hk)

abbrev MixedBase (k : Index n) := Localization.Away (mixedPivotPolynomial k)

def mixedBaseToLocalizedFrame (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    MixedBase k →+* LocalizedMixedFrame k hk :=
  IsLocalization.Away.map _ _ (polynomialInMixedFrame k hk) (mixedPivotPolynomial k)

theorem mixedBaseToLocalizedFrame_injective (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    Function.Injective (mixedBaseToLocalizedFrame k hk) := by
  apply (IsLocalization.Away.map_injective_iff _ _ _).mpr
  intro a ha
  have hzero : polynomialInField n a = 0 := congrArg Subtype.val ha
  have he : a = 0 := by
    change algebraMap _ (FunctionField n) a = 0 at hzero
    exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp hzero
  exact ⟨0,by rw [he,mul_zero]⟩

theorem mixedBaseToLocalizedFrame_surjective (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    Function.Surjective (mixedBaseToLocalizedFrame k hk) := by
  apply (IsLocalization.Away.map_surjective_iff _ _ _ _).mpr
  intro a
  obtain ⟨z,rfl⟩ := mixedFrameEval_surjective k hk a
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Index n) ℚ) (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  refine ⟨bind₁ (mixedPolynomial k.1) f,d,Subtype.ext ?_⟩
  change polynomialInField n (bind₁ (mixedPolynomial k.1) f) =
    (polynomialInField n (mixedPivotPolynomial k))^d * functionChartEval (mixedPolynomial k.1) k hk _
  have hne : polynomialInField n (mixedPivotPolynomial k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk
  rw [functionChartEval_mk _ _ _ d _ hhom,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ hne,one_pow,one_mul]

def mixedBaseEquiv (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    MixedBase k ≃+* LocalizedMixedFrame k hk :=
  RingEquiv.ofBijective (mixedBaseToLocalizedFrame k hk)
    ⟨mixedBaseToLocalizedFrame_injective k hk,mixedBaseToLocalizedFrame_surjective k hk⟩

end Conductor.Diagonal.Graph
