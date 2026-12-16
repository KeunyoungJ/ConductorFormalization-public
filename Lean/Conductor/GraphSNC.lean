module

public import Conductor.GraphBoundaryChart

/-! Simple normal crossings on the reduced graph boundary. The local
ideals are computed in the actual affine rings, also on the mixed opens. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open AlgebraicGeometry CategoryTheory

variable {n : ℕ}

abbrev principalPatch (s : PolynomialRing n) :=
  Spec (CommRingCat.of (Localization.Away s))

/-- The Jacobian formulation on a cover by open subsets of affine space.
The vanishing ideal specifies the reduced closed structure on the patch. -/
def HasCrossingCharts {W : Scheme.{0}} (D : Set W) (n : ℕ) : Prop :=
  ∀ x : W, ∃ (s B : PolynomialRing n) (j : principalPatch s ⟶ W),
    IsOpenImmersion j ∧ x ∈ Set.range j ∧
    algebraMap _ (Localization.Away s) B ∈ nonZeroDivisors (Localization.Away s) ∧
    PrimeSpectrum.vanishingIdeal (j ⁻¹' D) =
      Ideal.span {algebraMap _ (Localization.Away s) B} ∧
    ∀ P : PrimeSpectrum (PolynomialRing n), s ∉ P.asIdeal → CrossingsAt B P

theorem TriangularBoundary.local_equation (T : TriangularBoundary n)
    (s : PolynomialRing n) (hs : s ≠ 0)
    (Z : Set (PrimeSpectrum (Localization.Away s)))
    (hZ : ∀ P : PrimeSpectrum (Localization.Away s), P ∈ Z ↔
      algebraMap _ (Localization.Away s) T.equation ∈ P.asIdeal) :
    algebraMap _ (Localization.Away s) T.equation ∈ nonZeroDivisors (Localization.Away s) ∧
    PrimeSpectrum.vanishingIdeal Z = Ideal.span {algebraMap _ (Localization.Away s) T.equation} := by
  have hM := powers_le_nonZeroDivisors_of_noZeroDivisors hs
  let := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away s) hM
  constructor
  · exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (IsLocalization.injective _ hM)).mpr T.squarefree.ne_zero)
  · have he : Z = PrimeSpectrum.zeroLocus {algebraMap _ (Localization.Away s) T.equation} := by
      ext P
      rw [hZ,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
      rfl
    have hr := IsLocalization.map_radical (Submonoid.powers s) (Localization.Away s)
      (Ideal.span {T.equation})
    rw [T.radical.radical,Ideal.map_span,Set.image_singleton] at hr
    rw [he,← PrimeSpectrum.zeroLocus_span,PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,← hr]

namespace Graph

def affinePatchIso (n : ℕ) : principalPatch (1 : BaseRing n) ≅ Spec (CommRingCat.of (BaseRing n)) :=
  Scheme.Spec.mapIso (IsLocalization.atOne (BaseRing n)
    (Localization.Away (1 : BaseRing n))).toRingEquiv.toCommRingCatIso.op

def mixedPatchIso (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    principalPatch (mixedPivotPolynomial k) ≅ (mixedRestrict k hk).toScheme :=
  (Scheme.Spec.mapIso (mixedBaseEquiv k hk).toCommRingCatIso.op).symm ≪≫
    (basicOpenIsoSpecAway (R := CommRingCat.of (mixedFrameRing k hk))
      (mixedFrameDenominator k hk)).symm

theorem mixedPatchIso_over (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    (mixedPatchIso k hk).hom ≫ (mixedRestrict k hk).ι ≫
        Spec.map (CommRingCat.ofHom (polynomialInMixedFrame k hk)) =
      Spec.map (CommRingCat.ofHom (algebraMap (BaseRing n) (MixedBase k))) := by
  rw [← Iso.eq_inv_comp]
  let e := basicOpenIsoSpecAway (R := CommRingCat.of (mixedFrameRing k hk))
    (mixedFrameDenominator k hk)
  change (mixedRestrict k hk).ι ≫ _ =
    (e.hom ≫ Spec.map (mixedBaseEquiv k hk).toCommRingCatIso.hom) ≫ _
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (mixedFrameRing k hk))
    (mixedFrameDenominator k hk),Category.assoc,Category.assoc,← Spec.map_comp,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change algebraMap _ (LocalizedMixedFrame k hk) (polynomialInMixedFrame k hk f) =
    mixedBaseToLocalizedFrame k hk (algebraMap _ (MixedBase k) f)
  rw [mixedBaseToLocalizedFrame,IsLocalization.Away.map,IsLocalization.map_eq]

abbrev chartDenominator : SchemeChartIndex n → BaseRing n
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr k) => mixedPivotPolynomial k.val

theorem chartDenominator_ne (i : SchemeChartIndex n) : chartDenominator i ≠ 0 := by
  rcases i with p | (p | k)
  · exact one_ne_zero
  · exact one_ne_zero
  · exact k.property

def affinePatch (p : AffineParametrization n) : principalPatch (1 : BaseRing n) ⟶ scheme n :=
  (affinePatchIso n).hom ≫ p.affineChartIso.inv ≫ p.openChart.ι

def mixedPatch (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    principalPatch (mixedPivotPolynomial k) ⟶ scheme n :=
  (mixedPatchIso k hk).hom ≫ (mixedRestrict k hk).ι ≫ (mixedFrameIso k hk).inv ≫ (pivotOpen k).ι

def chartMap : (i : SchemeChartIndex n) → principalPatch (chartDenominator i) ⟶ scheme n
  | .inl p => affinePatch p.affineParametrization
  | .inr (.inl p) => affinePatch p.reciprocalChart
  | .inr (.inr ⟨k,hk⟩) => mixedPatch k hk

theorem chartMap_open (i : SchemeChartIndex n) : IsOpenImmersion (chartMap i) := by
  rcases i with p | (p | ⟨k,hk⟩) <;>
    simp only [chartMap,affinePatch,mixedPatch] <;> infer_instance

private theorem range_iso_comp {X Y Z : Scheme.{0}} (e : X ≅ Y) (f : Y ⟶ Z) :
    Set.range (e.hom ≫ f) = Set.range f := by
  change Set.range (⇑f ∘ ⇑e.hom) = _
  exact Function.Surjective.range_comp e.hom.surjective f

theorem chartMap_range (i : SchemeChartIndex n) :
    Set.range (chartMap i) = (schemeChart n i : Set (scheme n)) := by
  rcases i with p | (p | ⟨k,hk⟩)
  · rw [chartMap,affinePatch,range_iso_comp]
    exact (range_iso_comp p.affineChartIso.symm p.openChart.ι).trans (Scheme.Opens.range_ι _)
  · rw [chartMap,affinePatch,range_iso_comp]
    exact (range_iso_comp p.reciprocalChart.affineChartIso.symm p.reciprocalChart.openChart.ι).trans
      (Scheme.Opens.range_ι _)
  · rw [chartMap,mixedPatch,range_iso_comp]
    rfl

private theorem inv_hom_point {X Y : Scheme.{0}} (e : X ≅ Y) (P : Y) :
    e.hom (e.inv P) = P := by
  have h := congrArg (fun f : Y ⟶ Y => f P) e.inv_hom_id
  rw [Scheme.Hom.comp_apply] at h
  exact h

theorem affinePatch_boundary (p : AffineParametrization n) (B : BaseRing n)
    (h : ∀ x : p.openChart.toScheme, x.val ∈ boundary n ↔ B ∈ (p.affineChartIso.hom x).asIdeal)
    (P : PrimeSpectrum (Localization.Away (1 : BaseRing n))) :
    affinePatch p P ∈ boundary n ↔ algebraMap _ (Localization.Away (1 : BaseRing n)) B ∈ P.asIdeal := by
  change (p.affineChartIso.inv ((affinePatchIso n).hom P)).val ∈ boundary n ↔ _
  rw [h,inv_hom_point]
  rfl

theorem mixedPatch_boundary (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (P : PrimeSpectrum (MixedBase k)) :
    mixedPatch k hk P ∈ boundary n ↔
      algebraMap _ (MixedBase k) (mixedBoundary n).equation ∈ P.asIdeal := by
  let y := (mixedPatchIso k hk).hom P
  have h : mixedFrameDenominator k hk ∉
      ((mixedFrameIso k hk).hom ((mixedFrameIso k hk).inv y.val)).asIdeal := by
    rw [inv_hom_point]
    exact y.property
  change ((mixedFrameIso k hk).inv y.val).val ∈ boundary n ↔ _
  rw [mixed_boundary_iff k hk _ h,inv_hom_point]
  change (mixedBoundary n).equation ∈ ((Spec.map (CommRingCat.ofHom
      (polynomialInMixedFrame k hk))) ((mixedRestrict k hk).ι ((mixedPatchIso k hk).hom P))).asIdeal ↔ _
  have he := congrArg (fun f : principalPatch (mixedPivotPolynomial k) ⟶
    Spec (CommRingCat.of (BaseRing n)) => f P) (mixedPatchIso_over k hk)
  exact iff_of_eq (congrArg (fun Q : Spec (CommRingCat.of (BaseRing n)) =>
    (mixedBoundary n).equation ∈ Q.asIdeal) he)

theorem chartMap_boundary (i : SchemeChartIndex n)
    (P : PrimeSpectrum (Localization.Away (chartDenominator i))) :
    chartMap i P ∈ boundary n ↔
      algebraMap _ (Localization.Away (chartDenominator i)) (chartRows i).equation ∈ P.asIdeal := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact affinePatch_boundary p.affineParametrization _ p.boundary_iff P
  · exact affinePatch_boundary p.reciprocalChart _ p.reciprocal_boundary_iff P
  · exact mixedPatch_boundary k hk P

/-- On every patch of the smooth cover the reduced boundary is cut out
by a nonzerodivisor. Its factors pass the Jacobian test at every prime. -/
theorem boundary_hasCrossingCharts (n : ℕ) [NeZero n] :
    HasCrossingCharts (W := scheme n) (Set.range (boundaryIdeal n).subschemeι) n := by
  rw [boundary_range]
  intro x
  have hx : x ∈ ⨆ i, schemeChart n i := by rw [schemeChart_cover]; exact trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have he := (chartRows i).local_equation (chartDenominator i) (chartDenominator_ne i)
    ((chartMap i) ⁻¹' (schemeData n).boundary) (chartMap_boundary i)
  exact ⟨_,_,chartMap i,chartMap_open i,by rw [chartMap_range]; exact hi,he.1,he.2,
    fun P _ => chartRows_crossings i P⟩

end Graph

end Conductor.Diagonal
