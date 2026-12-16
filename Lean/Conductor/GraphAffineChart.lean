module

public import Conductor.GraphScheme
public import Conductor.ProjectiveChart
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The common-pivot chart as an actual affine open of the graph. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

section StandardOpen

variable {n : ℕ} (k : Index n)

abbrev ambientPivotOpen : (ambient n).affineOpens :=
  ⟨Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k),
    Proj.isAffineOpen_basicOpen _ _ (pivot_mem k) Nat.zero_lt_one⟩

def pivotSectionIso : CommRingCat.of (DegreeZero k) ≅ Γ(ambient n, (ambientPivotOpen k).1) :=
  Proj.basicOpenIsoAway _ _ (pivot_mem k) Nat.zero_lt_one

theorem pivotSectionIso_fromSpec :
    Spec.map (pivotSectionIso k).hom ≫ (ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι =
      (ambientPivotOpen k).2.fromSpec := by
  have h : (ambientPivotOpen k).2.isoSpec.hom ≫ Spec.map (pivotSectionIso k).hom =
      (ambientChartIso k).hom := rfl
  have hh : Spec.map (pivotSectionIso k).hom ≫ (ambientChartIso k).inv =
      (ambientPivotOpen k).2.isoSpec.inv := by
    rw [← (ambientPivotOpen k).2.isoSpec.inv_hom_id_assoc (Spec.map (pivotSectionIso k).hom), h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc,hh]
  exact (ambientPivotOpen k).2.isoSpec_inv_ι

variable {S : Type} [CommRing S]
variable (φ : DegreeZero k →+* S)
variable (hφ : ∀ x : (ambientPivotOpen k).1.toScheme, x.val ∈ locus (parametrization n) ↔
  (ambientChartIso k).hom x ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ : Set (DegreeZero k)))

def pivotSectionEval : Γ(ambient n, (ambientPivotOpen k).1) →+* S :=
  φ.comp (pivotSectionIso k).inv.hom

include hφ in
theorem pivotSection_support_iff (q : PrimeSpectrum Γ(ambient n, (ambientPivotOpen k).1)) :
    (ambientPivotOpen k).2.fromSpec q ∈ Parametrization.locus (parametrization n) ↔
      q ∈ PrimeSpectrum.zeroLocus
        (RingHom.ker (pivotSectionEval k φ) : Set Γ(ambient n, (ambientPivotOpen k).1)) := by
  let v := (Spec.map (pivotSectionIso k).hom) q
  let x := (ambientChartIso k).inv v
  have hbase : x.val = (ambientPivotOpen k).2.fromSpec q := by
    exact congrArg (fun f : Spec Γ(ambient n, (ambientPivotOpen k).1) ⟶ ambient n => f q)
      (pivotSectionIso_fromSpec k)
  rw [← hbase,hφ]
  have hx : (ambientChartIso k).hom x = v := by
    dsimp only [x]
    rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id]
    rfl
  rw [hx]
  constructor
  · intro h f hf
    have hzero : φ ((pivotSectionIso k).inv.hom f) = 0 := RingHom.mem_ker.mp (show _ ∈ RingHom.ker (pivotSectionEval k φ) from hf)
    have hv := h (show (pivotSectionIso k).inv.hom f ∈ (RingHom.ker φ : Set _) from RingHom.mem_ker.mpr hzero)
    change (pivotSectionIso k).hom.hom ((pivotSectionIso k).inv.hom f) ∈ q.asIdeal at hv
    simpa using hv
  · intro h f hf
    change (pivotSectionIso k).hom.hom f ∈ q.asIdeal
    apply h
    have hz := RingHom.mem_ker.mp (show _ ∈ RingHom.ker φ from hf)
    change φ ((pivotSectionIso k).inv.hom ((pivotSectionIso k).hom.hom f)) = 0
    simpa using hz

variable [IsDomain S]

include hφ in
theorem pivot_sheafIdeal :
    (Scheme.IdealSheafData.vanishingIdeal (support n)).ideal (ambientPivotOpen k) =
      RingHom.ker (pivotSectionEval k φ) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have h : (ambientPivotOpen k).2.fromSpec ⁻¹' (support n : Set (ambient n)) =
      PrimeSpectrum.zeroLocus (RingHom.ker (pivotSectionEval k φ) : Set Γ(ambient n, (ambientPivotOpen k).1)) :=
    Set.ext (pivotSection_support_iff k φ hφ)
  refine (congrArg PrimeSpectrum.vanishingIdeal h).trans ?_
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
    (RingHom.ker_isPrime (pivotSectionEval k φ)).isRadical.radical]

abbrev pivotOpen : (scheme n).Opens := (embedding n) ⁻¹ᵁ (ambientPivotOpen k).1

include hφ in
/-- The schematic graph on a standard open is the spectrum of a
surjective affine presentation whose kernel cuts out the graph there. -/
def pivotChartIso (hs : Function.Surjective φ) :
    (pivotOpen k).toScheme ≅ Spec (CommRingCat.of S) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (support n)
  let f := I.subschemeCover.f (ambientPivotOpen k)
  have hf : IsOpenImmersion f := I.subschemeCover.map_prop (ambientPivotOpen k)
  let e : (Γ(ambient n, (ambientPivotOpen k).1) ⧸ I.ideal (ambientPivotOpen k)) ≃+* _ :=
    (Ideal.quotEquivOfEq (pivot_sheafIdeal k φ hφ)).trans
      (RingHom.quotientKerEquivOfSurjective (f := pivotSectionEval k φ)
        (hs.comp (pivotSectionIso k).symm.commRingCatIsoToRingEquiv.surjective))
  let U := pivotOpen k
  have hr : Set.range U.ι = Set.range f := by
    rw [Scheme.Opens.range_ι]
    exact congrArg (fun V : (scheme n).Opens => (V : Set (scheme n)))
      (I.opensRange_subschemeCover_map (ambientPivotOpen k)).symm
  exact @IsOpenImmersion.isoOfRangeEq _ _ _ U.ι f inferInstance hf hr ≪≫
    Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

set_option backward.isDefEq.respectTransparency false in
include hφ in
theorem pivotChartIso_ambient (hs : Function.Surjective φ) :
    (pivotChartIso k φ hφ hs).hom ≫ Spec.map (CommRingCat.ofHom φ) ≫
        (ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι =
      (pivotOpen k).ι ≫ embedding n := by
  have hφcomp :
      φ = (pivotSectionEval k φ).comp (pivotSectionIso k).hom.hom := by
    ext f
    simp [pivotSectionEval]
  let I := Scheme.IdealSheafData.vanishingIdeal (support n)
  let U := ambientPivotOpen k
  let e : (Γ(ambient n, U.1) ⧸ I.ideal U) ≃+* S :=
    (Ideal.quotEquivOfEq (pivot_sheafIdeal k φ hφ)).trans
      (RingHom.quotientKerEquivOfSurjective (f := pivotSectionEval k φ)
        (hs.comp (pivotSectionIso k).symm.commRingCatIsoToRingEquiv.surjective))
  have he : e.toRingHom.comp (Ideal.Quotient.mk (I.ideal U)) = pivotSectionEval k φ := by
    ext f
    rfl
  have hm : Spec.map (CommRingCat.ofHom φ) ≫ (ambientChartIso k).inv ≫ U.1.ι =
      Spec.map (CommRingCat.ofHom (pivotSectionEval k φ)) ≫ U.2.fromSpec := by
    conv_lhs => rw [hφcomp]
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom (pivotSectionEval k φ)) ≫ g)
      (pivotSectionIso_fromSpec k)
  rw [hm]
  have he' : (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ e.toCommRingCatIso.hom =
      CommRingCat.ofHom (pivotSectionEval k φ) := CommRingCat.hom_ext he
  unfold pivotChartIso
  simp only [Iso.trans_hom,Category.assoc]
  change _ ≫ Spec.map e.toCommRingCatIso.inv ≫
      Spec.map (CommRingCat.ofHom (pivotSectionEval k φ)) ≫ U.2.fromSpec = _
  rw [← he', Spec.map_comp, Category.assoc, ← Spec.map_comp_assoc, Iso.hom_inv_id,
    Spec.map_id, Category.id_comp, ← Scheme.IdealSheafData.glueDataObjι_ι,
    ← Scheme.IdealSheafData.subschemeCover_map_subschemeι]
  dsimp only [I,U]
  rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  rfl

end StandardOpen

/-- A polynomial parametrization that presents a chart of the graph. -/
structure AffineParametrization (n : ℕ) where
  pivot : Index n
  coordinates : Index n → MvPolynomial (Fin n) ℚ
  pivot_value : coordinates pivot = 1
  surjective : Function.Surjective (bind₁ coordinates)
  equations_eq : equations (parametrization n) = equations coordinates

namespace AffineParametrization

variable {n : ℕ} (p : AffineParametrization n)

abbrev ambientOpen := ambientPivotOpen p.pivot
abbrev sectionIso := pivotSectionIso p.pivot

def sectionEval : Γ(ambient n, p.ambientOpen.1) →+* MvPolynomial (Fin n) ℚ :=
  pivotSectionEval p.pivot (chartEval p.coordinates p.pivot p.pivot_value)

theorem eval_surjective :
    Function.Surjective (chartEval p.coordinates p.pivot p.pivot_value) :=
  chartEval_surjective _ _ p.pivot_value p.surjective

theorem sectionEval_surjective : Function.Surjective p.sectionEval :=
  p.eval_surjective.comp p.sectionIso.symm.commRingCatIsoToRingEquiv.surjective

abbrev sectionIso_fromSpec := pivotSectionIso_fromSpec p.pivot

theorem chart_support (x : p.ambientOpen.1.toScheme) :
    x.val ∈ locus (parametrization n) ↔
      (ambientChartIso p.pivot).hom x ∈ PrimeSpectrum.zeroLocus
        (RingHom.ker (chartEval p.coordinates p.pivot p.pivot_value) : Set (DegreeZero p.pivot)) := by
  have heq : locus (parametrization n) = locus p.coordinates := by
    unfold locus
    rw [p.equations_eq]
  rw [heq]
  exact chartPrime_iff p.coordinates p.pivot p.pivot_value x

abbrev section_support_iff :=
  pivotSection_support_iff p.pivot _ p.chart_support

abbrev chart_sheafIdeal :=
  pivot_sheafIdeal p.pivot _ p.chart_support

abbrev openChart := pivotOpen p.pivot

def affineChartIso :
    p.openChart.toScheme ≅ Spec (CommRingCat.of (MvPolynomial (Fin n) ℚ)) :=
  pivotChartIso p.pivot _ p.chart_support p.eval_surjective

theorem affineChart_over :
    p.affineChartIso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin n) ℚ))) =
      p.openChart.ι ≫ toSpec n := by
  have uniq (f g : Spec (CommRingCat.of (MvPolynomial (Fin n) ℚ)) ⟶ Spec (CommRingCat.of ℚ)) :
      f = g := by
    apply Spec.preimage_injective
    apply CommRingCat.hom_ext
    exact RingHom.ext_rat _ _
  rw [← Iso.eq_inv_comp]
  symm
  rw [← Category.assoc]
  exact uniq _ _

theorem smooth_affineChart : SmoothOfRelativeDimension n (p.openChart.ι ≫ toSpec n) := by
  have h : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin n) ℚ)))) := by
    have hi := AffineSpace.SpecIso_inv_over (n := Fin n) (CommRingCat.of ℚ)
    change SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (C (σ := Fin n) (R := ℚ))))
    rw [← hi]
    have h₀ := AffineSpace.smoothOfRelativeDimension_of_card_eq (n := Fin n)
      (Spec (CommRingCat.of ℚ)) (m := n) (by simp)
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n)
        (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℚ)).inv _)
  rw [← p.affineChart_over]
  simpa only [Nat.zero_add] using
    (smoothOfRelativeDimension_comp (n := 0) (m := n) p.affineChartIso.hom _)

end AffineParametrization

namespace Pivot

variable {n : ℕ} (p : Pivot n)

def affineParametrization : AffineParametrization n :=
  ⟨p.pivot,p.coordinates,p.chart_pivot X,p.coordinates_surjective,p.same_equations⟩

abbrev ambientOpen := p.affineParametrization.ambientOpen
abbrev sectionIso := p.affineParametrization.sectionIso
abbrev sectionEval := p.affineParametrization.sectionEval
abbrev sectionEval_surjective := p.affineParametrization.sectionEval_surjective
abbrev sectionIso_fromSpec := p.affineParametrization.sectionIso_fromSpec
abbrev section_support_iff := p.affineParametrization.section_support_iff
abbrev chart_sheafIdeal := p.affineParametrization.chart_sheafIdeal
abbrev openChart := p.affineParametrization.openChart
abbrev affineChartIso := p.affineParametrization.affineChartIso
abbrev affineChart_over := p.affineParametrization.affineChart_over
abbrev smooth_affineChart := p.affineParametrization.smooth_affineChart

/-- Every tuple in the open affine parameter space lands in one of
the common-pivot opens. -/
theorem exists_openChart_lift [NeZero n] (x : {x : Fin n → ℚ // OpenTuple x}) :
    ∃ p : Pivot n, (lift x).point ∈ p.openChart := by
  have he : ∃ j : Fin n, x.val j ≠ x.val 0 := by
    obtain ⟨a,b,hab⟩ := x.property.2
    by_contra! hz
    exact hab ((hz a).trans (hz b).symm)
  obtain ⟨j,hj⟩ := he
  let p : Pivot n := ⟨0,j,fun h => hj (congrArg x.val h.symm)⟩
  refine ⟨p,?_⟩
  change X p.pivot ∉ (Parametrization.point (lift x).vector (lift x).nz).asHomogeneousIdeal
  rw [Parametrization.point_mem_iff _ _ (isHomogeneous_X ℚ _),eval_X]
  change (frame x.val).vector p.pivot ≠ 0
  rw [frame_vector,value_eq]
  simp [affine,segre,directions,Directions.tensor,lines,minors,sections,
    pivot,key,blank,p,sub_eq_zero,hj, (x.property.1 0).1, (x.property.1 0).2]

end Pivot

end Conductor.Diagonal.Graph
