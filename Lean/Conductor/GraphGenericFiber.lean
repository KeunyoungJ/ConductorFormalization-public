module

public import Conductor.GraphIntegralCharts
import Mathlib.RingTheory.LocalProperties.Reduced

/-! The rational graph is the generic fiber of the integral projective
model. Its reduced boundary is the base change of the closed boundary. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem int_affine_generic_reduced (R : CommRingCat) [_root_.IsReduced R]
    (f : Spec R ⟶ integerBase) : IsReduced (pullback f genericBase) := by
  let h := (Spec.preimage f).hom
  let M := (nonZeroDivisors ℤ).map h
  let S := Localization M
  let u : ℚ →+* S := IsLocalization.lift
    (S := ℚ) (g := (algebraMap (↑R : Type) S).comp h)
    (fun m : nonZeroDivisors ℤ =>
      IsLocalization.map_units S ⟨h m,Submonoid.mem_map_of_mem h m.property⟩)
  let := u.toAlgebra
  have he := CommRingCat.isPushout_of_isLocalization (R := ℤ) (Rₘ := ℚ) (S := ↑R) (Sₘ := S)
    h u (RingHom.ext_int _ _) (nonZeroDivisors ℤ)
  have H : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap (↑R : Type) S)))
      (Spec.map (CommRingCat.ofHom u)) f genericBase := by
    have hf : Spec.map (CommRingCat.ofHom h) = f := Spec.map_preimage f
    rw [← hf]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ he
  have : IsReduced (Spec (CommRingCat.of S)) := inferInstance
  exact isReduced_of_isOpenImmersion H.isoPullback.inv

private theorem int_generic_reduced {Y : Scheme.{0}} [IsReduced Y]
    (f : Y ⟶ integerBase) : IsReduced (pullback f genericBase) := by
  let cover := Scheme.Pullback.openCoverOfLeft Y.affineOpenCover.openCover f genericBase
  apply (IsReduced.iff_of_openCover _ cover).mpr
  intro i
  let k : Y.affineOpenCover.I₀ := i
  let R := Y.affineOpenCover.X k
  let j : Spec R ⟶ Y := Y.affineOpenCover.f k
  let : IsOpenImmersion j := Y.affineOpenCover.openCover.map_prop k
  let : _root_.IsReduced R := (affine_isReduced_iff R).mp (isReduced_of_isOpenImmersion j)
  exact int_affine_generic_reduced R (j ≫ f)

/-- The kernel of a morphism from a reduced scheme is determined by
the closure of its image. -/
private theorem reduced_ker {X Y : Scheme.{0}} [IsReduced X] (f : X ⟶ Y) :
    f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
  have h : Scheme.IdealSheafData.vanishingIdeal (X := X) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  have he : f.ker = Scheme.IdealSheafData.vanishingIdeal (.closure (f '' (⊤ : TopologicalSpace.Closeds X))) := by
    rw [← Scheme.IdealSheafData.map_bot,← h,Scheme.IdealSheafData.map_vanishingIdeal]
  rw [he]
  congr 1

variable {n : ℕ}

instance integralEmbedding_closed (n : ℕ) : IsClosedImmersion (integralEmbedding n) :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)

instance integralScheme_reduced (n : ℕ) : IsReduced (integralScheme n) :=
  vanish_reduced (integralSupport n)

theorem integralEmbedding_range (n : ℕ) : Set.range (integralEmbedding n) = integralSupport n :=
  (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).range_subschemeι

private theorem genericClosed_pullback {X Y A B : Scheme.{0}}
    {f : X ⟶ Y} {q : X ⟶ rationalBase} {p : Y ⟶ integerBase}
    (H : IsPullback f q p genericBase)
    (a : A ⟶ X) (b : B ⟶ Y) [IsClosedImmersion a] [IsClosedImmersion b]
    [IsReduced A] [IsReduced B] (hr : f ⁻¹' Set.range b = Set.range a) :
    ∃ g : A ⟶ B, IsPullback a g f b := by
  let Z := pullback f b
  let i : Z ⟶ X := pullback.fst _ _
  let j : Z ⟶ B := pullback.snd _ _
  have hp : IsPullback j (i ≫ q) (b ≫ p) genericBase :=
    ((IsPullback.of_hasPullback f b).paste_horiz H.flip).flip
  have : IsReduced (pullback (b ≫ p) genericBase) := int_generic_reduced _
  have : IsReduced Z := isReduced_of_isOpenImmersion hp.isoPullback.hom
  have hker : i.ker = a.ker := by
    rw [reduced_ker i,reduced_ker a]
    congr 1
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker,Scheme.Hom.support_ker]
    exact congrArg closure ((Scheme.Pullback.range_fst f b).trans hr)
  let e : A ⟶ Z := IsClosedImmersion.lift i a hker.le
  have he : e ≫ i = a := IsClosedImmersion.lift_fac _ _ _
  refine ⟨e ≫ j,isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_⟩
  · rw [← he,Category.assoc,show i ≫ f = j ≫ b from pullback.condition,← Category.assoc]
  · rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    exact hker

theorem genericEmbedding_exists (n : ℕ) :
    ∃ g : scheme n ⟶ integralScheme n, IsPullback (embedding n) g (ambientGeneric n)
      (integralEmbedding n) := by
  let : IsClosedImmersion (embedding n) := closedImmersion n
  let : IsReduced (scheme n) := reduced_scheme n
  apply genericClosed_pullback (ambientGeneric_pullback n)
  rw [integralEmbedding_range,ambientGeneric_support]
  exact (Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal (support n))).symm

/-- The rational-to-integral morphism given by the coefficient map. -/
def genericEmbedding (n : ℕ) : scheme n ⟶ integralScheme n :=
  (genericEmbedding_exists n).choose

theorem genericEmbedding_pullback (n : ℕ) :
    IsPullback (embedding n) (genericEmbedding n) (ambientGeneric n) (integralEmbedding n) :=
  (genericEmbedding_exists n).choose_spec

theorem genericEmbedding_ambient (n : ℕ) :
    genericEmbedding n ≫ integralEmbedding n = embedding n ≫ ambientGeneric n :=
  (genericEmbedding_pullback n).w.symm

theorem genericFiber_pullback (n : ℕ) :
    IsPullback (genericEmbedding n) (toSpec n) (integralToSpec n) genericBase :=
  ((genericEmbedding_pullback n).paste_horiz (ambientGeneric_pullback n).flip).flip

theorem Rational.integralSection_generic (P : Rational n) (r : PrimitiveRep P.vector) :
    genericBase ≫ P.integralSection r = P.toMorphism ≫ genericEmbedding n := by
  apply (cancel_mono (integralEmbedding n)).mp
  rw [Category.assoc,Category.assoc,genericEmbedding_ambient,P.section_generic]

theorem genericEmbedding_boundary (n : ℕ) :
    genericEmbedding n ⁻¹' integralBoundary n = boundary n := by
  ext x
  change genericEmbedding n x ∈ ⋃ i, _ ↔ (show Model n from x) ∈ boundary n
  rw [Set.mem_iUnion,boundary,Set.mem_iUnion]
  apply exists_congr
  intro i
  have h : integralEmbedding n (genericEmbedding n x) = ambientGeneric n (embedding n x) :=
    congrArg (fun f : scheme n ⟶ integralAmbient n => f x) (genericEmbedding_ambient n)
  change Set.range (integralCubic i) ⊆ (integralEmbedding n (genericEmbedding n x)).asHomogeneousIdeal ↔
    Set.range (cubic i) ⊆ (embedding n x).asHomogeneousIdeal
  rw [h,Set.range_subset_iff,Set.range_subset_iff]
  apply forall_congr'
  intro k
  change MvPolynomial.map (Int.castRingHom ℚ) (integralCubic i k) ∈ (embedding n x).asHomogeneousIdeal ↔ _
  simp only [integralCubic,cubic,test,map_mul,map_sub,MvPolynomial.map_X]
  rfl

theorem genericBoundary_pullback (n : ℕ) :
    ∃ g : (boundaryIdeal n).subscheme ⟶ (integralBoundaryIdeal n).subscheme,
      IsPullback (boundaryIdeal n).subschemeι g (genericEmbedding n)
        (integralBoundaryIdeal n).subschemeι := by
  let : IsReduced (boundaryIdeal n).subscheme := boundary_reduced n
  let : IsReduced (integralBoundaryIdeal n).subscheme :=
    vanish_reduced ⟨_,integralBoundary_closed n⟩
  apply genericClosed_pullback (genericFiber_pullback n)
  rw [integralBoundary_range,genericEmbedding_boundary,boundary_range]
  rfl

theorem Rational.integralSection_unique (P : Rational n) (r : PrimitiveRep P.vector)
    (s : integerBase ⟶ integralScheme n)
    (hs : s ≫ integralToSpec n = 𝟙 integerBase)
    (hg : genericBase ≫ s = P.toMorphism ≫ genericEmbedding n) :
    s = P.integralSection r := by
  let : IsProper (integralToSpec n) := integral_proper n
  let : IsDominant genericBase := (isDominant_iff _).mpr (by
    change DenseRange (PrimeSpectrum.comap (Int.castRingHom ℚ))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp Int.cast_injective]
    exact bot_le)
  exact ext_of_isDominant_of_isSeparated (integralToSpec n)
    (hs.trans (P.integralSection_over r).symm) genericBase
    (hg.trans (P.integralSection_generic r).symm)

/-- The chart equation describes the pullback of the ideal sheaf of
the reduced boundary. An open immersion preserves its reduced structure. -/
theorem boundaryIdeal_chart (i : SchemeChartIndex n) :
    (boundaryIdeal n).comap (chartMap i) =
      Scheme.IdealSheafData.vanishingIdeal
        ⟨(chartMap i) ⁻¹' boundary n,(boundary_closed n).preimage (chartMap i).continuous⟩ := by
  let : IsOpenImmersion (chartMap i) := chartMap_open i
  let : IsReduced (boundaryIdeal n).subscheme := boundary_reduced n
  let f := pullback.fst (chartMap i) (boundaryIdeal n).subschemeι
  let g := pullback.snd (chartMap i) (boundaryIdeal n).subschemeι
  let : IsOpenImmersion g := MorphismProperty.of_isPullback (IsPullback.of_hasPullback
    (chartMap i) (boundaryIdeal n).subschemeι) (chartMap_open i)
  let : IsReduced (pullback (chartMap i) (boundaryIdeal n).subschemeι) := isReduced_of_isOpenImmersion g
  change f.ker = _
  rw [reduced_ker f]
  congr 1
  apply TopologicalSpace.Closeds.ext
  have : QuasiCompact f := inferInstance
  rw [Scheme.Hom.support_ker]
  change closure (Set.range ⇑(pullback.fst (chartMap i) (boundaryIdeal n).subschemeι)) = _
  rw [Scheme.Pullback.range_fst,boundary_range]
  exact ((boundary_closed n).preimage (chartMap i).continuous).closure_eq

def chartBoundarySection (i : SchemeChartIndex n) : Γ(principalPatch (chartDenominator i), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (ChartRing i))).inv.hom
    (algebraMap _ (ChartRing i) (chartRows i).equation)

theorem boundaryIdeal_chartTop (i : SchemeChartIndex n) :
    let U := (⟨⊤,isAffineOpen_top (principalPatch (chartDenominator i))⟩ :
      (principalPatch (chartDenominator i)).affineOpens)
    ((boundaryIdeal n).comap (chartMap i)).ideal U = Ideal.span {chartBoundarySection i} := by
  intro U
  rw [boundaryIdeal_chart,Scheme.IdealSheafData.vanishingIdeal_ideal]
  let R := CommRingCat.of (ChartRing i)
  let e := Scheme.ΓSpecIso R
  let a : R := algebraMap _ (ChartRing i) (chartRows i).equation
  have he := ((chartRows i).local_equation _ (chartDenominator_ne i) ((chartMap i) ⁻¹' boundary n)
    (chartMap_boundary i)).2
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (chartMap i) ⁻¹' boundary n) =
    Ideal.span {e.inv.hom a}
  have hU : U.2.fromSpec = Spec.map e.inv := by
    change (isAffineOpen_top (Spec R)).fromSpec = _
    rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv]
  rw [hU]
  ext b
  rw [PrimeSpectrum.mem_vanishingIdeal,Ideal.mem_span_singleton]
  constructor
  · intro hb
    have hv : e.hom.hom b ∈ PrimeSpectrum.vanishingIdeal ((chartMap i) ⁻¹' boundary n) := by
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro x hx
      have h' := hb (Spec.map e.hom x) (by
        change chartMap i (Spec.map e.inv (Spec.map e.hom x)) ∈ boundary n
        have heq : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 (Spec R) := by
          rw [← Spec.map_comp,e.inv_hom_id,Spec.map_id]
        have hh : Spec.map e.inv (Spec.map e.hom x) = x :=
          congrArg (fun f : Spec R ⟶ Spec R => f x) heq
        exact hh.symm ▸ hx)
      exact h'
    have hdiv : a ∣ e.hom.hom b := Ideal.mem_span_singleton.mp (he ▸ hv)
    obtain ⟨c,hc⟩ := hdiv
    refine ⟨e.inv.hom c,?_⟩
    have hid : e.inv.hom (e.hom.hom b) = b :=
      congrArg (fun f : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) => f.hom b) e.hom_inv_id
    exact hid ▸ ((congrArg e.inv.hom hc).trans (map_mul _ _ _))
  · rintro ⟨c,rfl⟩ x hx
    have hc := (PrimeSpectrum.mem_vanishingIdeal _ _).mp
      (he.symm ▸ Ideal.mem_span_singleton_self a) (Spec.map e.inv x) hx
    exact x.asIdeal.mul_mem_right c hc

theorem chartBoundarySection_regular (i : SchemeChartIndex n) :
    chartBoundarySection i ∈ nonZeroDivisors Γ(principalPatch (chartDenominator i), ⊤) := by
  let R := CommRingCat.of (ChartRing i)
  let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have h := ((chartRows i).local_equation _ (chartDenominator_ne i) ((chartMap i) ⁻¹' boundary n)
    (chartMap_boundary i)).1
  have hm : (nonZeroDivisors (ChartRing i)).map e = nonZeroDivisors Γ(Spec R, ⊤) :=
    MulEquivClass.map_nonZeroDivisors e
  rw [← hm]
  exact ⟨_,h,rfl⟩

end Conductor.Diagonal.Graph
