module

public import Conductor.GraphIntegralModel
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Boundary contact on a single projective integral model and agreement
of its equations and sections with the rational graph. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Graded HomogeneousIdeal MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable {n : ℕ}

def integralCubic (i : Fin n) (k : Index n) : MvPolynomial (Index n) ℤ := test X i k

theorem integralCubic_homogeneous (i : Fin n) (k : Index n) :
    (integralCubic i k).IsHomogeneous 3 :=
  ((isHomogeneous_X ℤ _).mul (isHomogeneous_X ℤ _)).mul
    ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _))

def integralBoundary (n : ℕ) : Set (integralScheme n) :=
  ⋃ i : Fin n, (integralEmbedding n) ⁻¹'
    ProjectiveSpectrum.zeroLocus _ (Set.range (integralCubic i))

theorem integralBoundary_closed (n : ℕ) : IsClosed (integralBoundary n) :=
  isClosed_iUnion_of_finite fun _ =>
    (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage (integralEmbedding n).continuous

def integralBoundaryIdeal (n : ℕ) : (integralScheme n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨_,integralBoundary_closed n⟩

theorem integralBoundary_range (n : ℕ) :
    Set.range (integralBoundaryIdeal n).subschemeι = integralBoundary n :=
  (integralBoundaryIdeal n).range_subschemeι

def primePoint (p : ℕ) [Fact p.Prime] : integerBase :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod p))) (IsLocalRing.closedPoint (ZMod p))

theorem mem_primePoint (p : ℕ) [Fact p.Prime] (a : ℤ) :
    a ∈ (primePoint p).asIdeal ↔ (a : ZMod p) = 0 := by
  change (a : ZMod p) ∈ (IsLocalRing.closedPoint (ZMod p)).asIdeal ↔ _
  change (a : ZMod p) ∈ IsLocalRing.maximalIdeal (ZMod p) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]

theorem Rational.integralSection_contact (P : Rational n) (r : PrimitiveRep P.vector)
    (p : ℕ) [Fact p.Prime] :
    P.integralSection r (primePoint p) ∈ integralBoundary n ↔ marked (r.modP p) := by
  have h := congrArg (fun f : integerBase ⟶ integralAmbient n => f (primePoint p))
    (P.integralSection_ambient r)
  change (integralEmbedding n) (P.integralSection r (primePoint p)) =
    r.integralAmbientSection (primePoint p) at h
  rw [integralBoundary,Set.mem_iUnion]
  apply exists_congr
  intro i
  change Set.range (integralCubic i) ⊆
    ((integralEmbedding n) (P.integralSection r (primePoint p))).asHomogeneousIdeal ↔ _
  rw [h,Set.range_subset_iff]
  apply forall_congr'
  intro k
  refine (r.integralAmbientSection_mem_homogeneous (primePoint p)
    (integralCubic_homogeneous i k)).trans ((mem_primePoint p _).trans ?_)
  simp only [integralCubic,test,map_mul,map_sub,eval_X,Int.cast_mul,Int.cast_sub,PrimitiveRep.modP,
    Function.comp_apply,Int.coe_castRingHom]

def ambientGeneric (n : ℕ) : ambient n ⟶ integralAmbient n :=
  Proj.map (coeffGraded (Int.castRingHom ℚ)) (coeffGraded_irrelevant _)

theorem integralIdeal_extension (n : ℕ) :
    (integralIdeal n).map (coeffGraded (Int.castRingHom ℚ)) = equations (parametrization n) := by
  let ι := Index n
  apply HomogeneousIdeal.ext
  change Ideal.map (algebraMap (MvPolynomial ι ℤ) (MvPolynomial ι ℚ))
    ((equations (parametrization n)).toIdeal.under (MvPolynomial ι ℤ)) = _
  exact IsLocalization.map_under ((nonZeroDivisors ℤ).map (C (σ := ι))) _
    (equations (parametrization n)).toIdeal

theorem ambientGeneric_support (n : ℕ) :
    ambientGeneric n ⁻¹' (integralSupport n : Set (integralAmbient n)) = support n := by
  ext x
  change (integralIdeal n).toIdeal ≤ x.asHomogeneousIdeal.toIdeal.comap
    (coeffGraded (Int.castRingHom ℚ)) ↔ (equations (parametrization n)).toIdeal ≤
      x.asHomogeneousIdeal.toIdeal
  rw [← Ideal.map_le_iff_le_comap,← HomogeneousIdeal.toIdeal_map,integralIdeal_extension]

def genericBase : rationalBase ⟶ integerBase := Spec.map (CommRingCat.ofHom (Int.castRingHom ℚ))

theorem section_generic_point (P : Rational n) (r : PrimitiveRep P.vector) :
    (genericBase ≫ r.integralAmbientSection) (IsLocalRing.closedPoint ℚ) =
      (P.toMorphism ≫ embedding n ≫ ambientGeneric n) (IsLocalRing.closedPoint ℚ) := by
  let q : rationalBase := IsLocalRing.closedPoint ℚ
  change r.integralAmbientSection (genericBase q) =
    ambientGeneric n ((embedding n) (P.toMorphism q))
  rw [P.toMorphism_apply]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  ext f
  change f ∈ (r.integralAmbientSection (genericBase q)).asHomogeneousIdeal ↔
    MvPolynomial.map (Int.castRingHom ℚ) f ∈ (point P.vector P.nz).asHomogeneousIdeal
  have hmem (I : HomogeneousIdeal (homogeneousSubmodule (Index n) ℤ)) :
      f ∈ I ↔ ∀ d, homogeneousComponent d f ∈ I :=
    mem_iff_homogeneousComponent_mem I.isHomogeneous f
  let I := (point P.vector P.nz).asHomogeneousIdeal.comap (coeffGraded (Int.castRingHom ℚ))
  change f ∈ _ ↔ f ∈ I
  rw [hmem _,hmem I]
  apply forall_congr'
  intro d
  let g := homogeneousComponent d f
  have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  change g ∈ (r.integralAmbientSection (genericBase q)).asHomogeneousIdeal ↔
    MvPolynomial.map (Int.castRingHom ℚ) g ∈ (point P.vector P.nz).asHomogeneousIdeal
  refine (r.integralAmbientSection_mem_homogeneous (genericBase q) hg).trans
    (?_ : _ ↔ _)
  rw [point_mem_iff _ _ (hg.map _)]
  change (Int.castRingHom ℚ) (eval r.z g) ∈ IsLocalRing.maximalIdeal ℚ ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot,eval₂_comp,← eval_map]
  change eval (((↑) : ℤ → ℚ) ∘ r.z) (MvPolynomial.map (Int.castRingHom ℚ) g) = 0 ↔ _
  rw [r.represents,eval_scale (hg.map _)]
  exact mul_eq_zero_iff_left (pow_ne_zero _ r.nonzero)

theorem Rational.section_generic (P : Rational n) (r : PrimitiveRep P.vector) :
    genericBase ≫ P.integralSection r ≫ integralEmbedding n =
      P.toMorphism ≫ embedding n ≫ ambientGeneric n := by
  rw [P.integralSection_ambient]
  exact ratPoint_ext (section_generic_point P r)

/-- Contact of the integral section in the fiber over p is the same
condition used in the counting argument. -/
theorem contact_on_integralScheme [NeZero n] (P : Rational n) (r : PrimitiveRep P.vector)
    (hP : P.point ∉ boundary n) (p : ℕ) [hp : Fact p.Prime] :
    P.integralSection r (primePoint p) ∈ Set.range (integralBoundaryIdeal n).subschemeι ↔
      p ∈ (schemeData n).contact P := by
  rw [integralBoundary_range,P.integralSection_contact]
  exact (and_iff_right hp.out).symm.trans (contact_set_iff P hP r p).symm

end Conductor.Diagonal.Graph
