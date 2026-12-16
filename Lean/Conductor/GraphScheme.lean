module

public import Conductor.GraphComparison
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! The reduced closed subscheme of projective space attached to the
Segre equations. Its underlying space is the one used for the height data. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Degree-zero coordinates of ordinary projective space over Q. -/
def constants (ι : Type) : ℚ ≃+* ↥(homogeneousSubmodule ι ℚ 0) :=
  RingEquiv.ofBijective (algebraMap ℚ _) (by
    constructor
    · intro x y he
      exact C_injective ι ℚ (congrArg Subtype.val he)
    · intro f
      refine ⟨f.val.coeff 0, Subtype.ext ?_⟩
      change C (f.val.coeff 0) = f.val
      rw [← homogeneousComponent_zero,homogeneousComponent_eq_self
        (show f.val.IsHomogeneous 0 from f.property)])

def projection (ι : Type) : Proj (homogeneousSubmodule ι ℚ) ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero _ ≫ Spec.map (constants ι).toCommRingCatIso.hom

theorem projection_proper (ι : Type) [Finite ι] : IsProper (projection ι) := by
  have := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := ↥(homogeneousSubmodule ι ℚ 0))
    (A := MvPolynomial ι ℚ) rfl
  have : Algebra.FiniteType (homogeneousSubmodule ι ℚ 0) (MvPolynomial ι ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  unfold projection
  infer_instance

theorem vanish_reduced {Y : Scheme.{0}} (Z : TopologicalSpace.Closeds Y) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ I.subschemeCover.openCover).mpr
  intro U
  apply (affine_isReduced_iff (I.subschemeCover.X U)).mpr
  change _root_.IsReduced (_ ⧸ I.ideal U)
  change Y.affineOpens at U
  unfold I
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)

abbrev ambient (n : ℕ) : Scheme.{0} := Proj (homogeneousSubmodule (Index n) ℚ)

def support (n : ℕ) : TopologicalSpace.Closeds (ambient n) :=
  ⟨Parametrization.locus (parametrization n),closed n⟩

def scheme (n : ℕ) : Scheme.{0} :=
  (Scheme.IdealSheafData.vanishingIdeal (support n)).subscheme

def embedding (n : ℕ) : scheme n ⟶ ambient n :=
  (Scheme.IdealSheafData.vanishingIdeal (support n)).subschemeι

theorem closedImmersion (n : ℕ) : IsClosedImmersion (embedding n) := by
  exact inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.vanishingIdeal (support n)).subschemeι)

def toSpec (n : ℕ) : scheme n ⟶ Spec (CommRingCat.of ℚ) :=
  embedding n ≫ projection (Index n)

theorem proper (n : ℕ) : IsProper (toSpec n) := by
  have hι := closedImmersion n
  have := projection_proper (Index n)
  unfold toSpec
  infer_instance

/-- The topology in Graph.data is the underlying scheme topology. -/
def underlying (n : ℕ) : ↥(scheme n) ≃ₜ Model n := Homeomorph.refl _

theorem reduced_scheme (n : ℕ) : AlgebraicGeometry.IsReduced (scheme n) :=
  vanish_reduced (support n)

/-- The reduced boundary is constructed from its support. Smoothness and
the local normal-crossings equations are further geometric obligations. -/
def boundaryIdeal (n : ℕ) : (scheme n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨boundary n,boundary_closed n⟩

theorem boundary_reduced (n : ℕ) : AlgebraicGeometry.IsReduced (boundaryIdeal n).subscheme :=
  vanish_reduced (Y := scheme n) ⟨boundary n,boundary_closed n⟩

theorem boundary_embedding (n : ℕ) : IsClosedImmersion (boundaryIdeal n).subschemeι :=
  inferInstance

/-- The same projective height functions on the underlying scheme. -/
abbrev schemeData (n : ℕ) : HeightData (scheme n) := data n

theorem boundary_range (n : ℕ) :
    Set.range (boundaryIdeal n).subschemeι = (schemeData n).boundary :=
  (boundaryIdeal n).range_subschemeι

variable {n : ℕ} [NeZero n]

def schemeComparison (hn : 2 ≤ n) : ChartComparison (schemeData n) n := comparison hn

theorem irreducible (hn : 2 ≤ n) : IsIrreducible (Parametrization.locus (parametrization n)) := by
  obtain ⟨x,hx,_⟩ := exists_openTuple_eval_ne_zero hn
    (one_ne_zero : (1 : MvPolynomial (Fin n) ℚ) ≠ 0)
  let q := (lift ⟨x,hx⟩).point
  let η : Parametrization.Ambient (Index n) :=
    ⟨_,equations_prime n,fun h => q.val.not_irrelevant_le (le_trans h q.property)⟩
  have he : Parametrization.locus (parametrization n) = closure {η} := by
    ext y
    rw [← ProjectiveSpectrum.le_iff_mem_closure]
    rfl
  rw [he]
  exact isIrreducible_singleton.closure

theorem integral (hn : 2 ≤ n) : AlgebraicGeometry.IsIntegral (scheme n) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  exact ⟨Subtype.irreducibleSpace (irreducible hn),reduced_scheme _⟩

end Conductor.Diagonal.Graph
