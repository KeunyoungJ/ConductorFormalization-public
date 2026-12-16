module

public import Conductor.GraphMixedRing
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Scheme charts for the locus where the original direction sections
are defined, with the base coordinate choices made independently. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset HomogeneousLocalization MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem mixedPivotPolynomial_ne_zero (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal) : mixedPivotPolynomial k ≠ 0 := by
  intro h
  apply hk
  apply q.property
  rw [← mixed_equations k.1]
  refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,isHomogeneous_X _ _⟩ ?_
  simpa only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bind₁_X_right] using h

theorem mixedFrame_support (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (x : (ambientPivotOpen k).1.toScheme) :
    x.val ∈ locus (parametrization n) ↔
      (ambientChartIso k).hom x ∈ PrimeSpectrum.zeroLocus
        (RingHom.ker (mixedFrameEval k hk) : Set (DegreeZero k)) := by
  have he : locus (parametrization n) = locus (mixedPolynomial k.1) := by
    unfold locus
    rw [mixed_equations]
  rw [he,functionChartPrime_iff (mixedPolynomial k.1) k hk x]
  have hker : RingHom.ker (functionChartEval (mixedPolynomial k.1) k hk) =
      RingHom.ker (mixedFrameEval k hk) := by
    ext z
    change (functionChartEval (mixedPolynomial k.1) k hk) z = 0 ↔ mixedFrameEval k hk z = 0
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  rw [hker]

def mixedFrameIso (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    (pivotOpen k).toScheme ≅ Spec (CommRingCat.of (mixedFrameRing k hk)) :=
  pivotChartIso k _ (mixedFrame_support k hk) (mixedFrameEval_surjective k hk)

abbrev mixedRestrict (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    (Spec (CommRingCat.of (mixedFrameRing k hk))).Opens :=
  PrimeSpectrum.basicOpen (mixedFrameDenominator k hk)

def mixedOpen (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) : (scheme n).Opens :=
  ((mixedRestrict k hk).ι ≫ (mixedFrameIso k hk).inv ≫ (pivotOpen k).ι).opensRange

abbrev mixedTargetOpen (k : Index n) : (Spec (CommRingCat.of (BaseRing n))).Opens :=
  PrimeSpectrum.basicOpen (mixedPivotPolynomial k)

def mixedOpenIso (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    (mixedOpen k hk).toScheme ≅ (mixedTargetOpen k).toScheme := by
  let f := (mixedRestrict k hk).ι ≫ (mixedFrameIso k hk).inv ≫ (pivotOpen k).ι
  have hr : Set.range (mixedOpen k hk).ι = Set.range f := by
    rw [Scheme.Opens.range_ι]
    rfl
  calc
    _ ≅ (mixedRestrict k hk).toScheme := IsOpenImmersion.isoOfRangeEq _ f hr
    _ ≅ Spec (CommRingCat.of (LocalizedMixedFrame k hk)) :=
      basicOpenIsoSpecAway (R := CommRingCat.of (mixedFrameRing k hk)) (mixedFrameDenominator k hk)
    _ ≅ Spec (CommRingCat.of (MixedBase k)) :=
      Scheme.Spec.mapIso (mixedBaseEquiv k hk).toCommRingCatIso.op
    _ ≅ _ := (basicOpenIsoSpecAway (R := CommRingCat.of (BaseRing n)) (mixedPivotPolynomial k)).symm

theorem mixedOpen_smooth (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    SmoothOfRelativeDimension n ((mixedOpen k hk).ι ≫ toSpec n) := by
  let P := CommRingCat.of (BaseRing n)
  let Q := CommRingCat.of ℚ
  let U := mixedTargetOpen k
  let f := U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ P))
  have h₀ : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ P))) := by
    change SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (C (σ := Fin n) (R := ℚ))))
    rw [← AffineSpace.SpecIso_inv_over (n := Fin n) Q]
    have := AffineSpace.smoothOfRelativeDimension_of_card_eq (n := Fin n) (Spec Q) (m := n) (by simp)
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n) (AffineSpace.SpecIso (Fin n) Q).inv _)
  have hf : SmoothOfRelativeDimension n f := by
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (n := 0) (m := n) U.ι _)
  have he : (mixedOpenIso k hk).hom ≫ f = (mixedOpen k hk).ι ≫ toSpec n := by
    rw [← Iso.eq_inv_comp]
    symm
    let e := basicOpenIsoSpecAway (R := CommRingCat.of (BaseRing n)) (mixedPivotPolynomial k)
    apply (cancel_epi e.inv).mp
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  rw [← he]
  simpa only [Nat.zero_add] using
    (smoothOfRelativeDimension_comp (n := 0) (m := n) (mixedOpenIso k hk).hom f)

theorem map_mixedVector {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (β : Choice n) (t : Fin n → R) (l : Index n) :
    φ (mixedVector β t l) = mixedVector β (φ ∘ t) l := by
  simp only [mixedVector,mixedNumerator,mixedDenominator,segre,rawDirections,padding,Directions.tensor,
    map_prod,map_mul,map_sub,map_one,Function.comp_apply,apply_ite φ]

def mixedSection (k : Index n) : DegreeZero k :=
  mixedVector k.1 (fun i => degreeZeroCoordinate k (substitute k (.inl i) (!k.1 i))) k

theorem mixedFrameEval_section (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    mixedFrameEval k hk (mixedSection k) = mixedFrameDenominator k hk := by
  apply Subtype.ext
  change (functionChartEval (mixedPolynomial k.1) k hk) (mixedSection k) =
    polynomialInField n (mixedVector k.1 X k)
  change _ = (polynomialInField n).toRingHom (mixedVector k.1 X k)
  rw [mixedSection,map_mixedVector,map_mixedVector (polynomialInField n).toRingHom]
  congr 1
  exact funext (mixedFrameEval_base k hk)

def pointChartEval (q : Model n) (k : Index n) (hk : X k ∉ q.val.asHomogeneousIdeal) :
    DegreeZero k →+* pointField q.val :=
  fractionEval k (aeval (coordinatesAt q.val k)).toRingHom (by
    rw [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,coordinatesAt_pivot q.val hk])

theorem pointChartEval_coordinate (q : Model n) (k : Index n) (hk : X k ∉ q.val.asHomogeneousIdeal)
    (l : Index n) : pointChartEval q k hk (degreeZeroCoordinate k l) = coordinatesAt q.val k l := by
  rw [pointChartEval,degreeZeroCoordinate,fractionEval_mk _ _ _ 1 _ (isHomogeneous_X _ _)]
  exact aeval_X _ _

theorem pointChartEval_zero_iff (q : Model n) (k : Index n) (hk : X k ∉ q.val.asHomogeneousIdeal)
    (z : DegreeZero k) :
    pointChartEval q k hk z = 0 ↔
      z ∈ ((ambientChartIso k).hom ⟨q.val,hk⟩).asIdeal := by
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Index n) ℚ) (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  let x : (ambientPivotOpen k).1.toScheme := ⟨q.val,hk⟩
  change pointChartEval q k hk _ = 0 ↔ _ ∈ ((ambientChartIso k).hom x).asIdeal
  rw [fraction_mem_chartPrime k x d f hhom,pointChartEval,fractionEval_mk _ _ _ d f hhom]
  change aeval (coordinatesAt q.val k) f = 0 ↔ _
  rw [aeval_def,← eval_map,show coordinatesAt q.val k =
    (toPointField q.val (X k))⁻¹ • (toPointField q.val ∘ X) from rfl,
    Graph.eval_scale (hhom.map _),eval_map,← aeval_def,← aeval_unique,mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero (mt (toPointField_eq_zero q.val _).mp hk))),
    toPointField_eq_zero]

theorem pointChartEval_section_ne_zero (q : Model n) (k : Index n)
    (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hd : ∀ d : DirectionFactor, selectDirection (rawAt (slicesAt q k)) d (pack k (.inr d)) ≠ 0) :
    pointChartEval q k hk (mixedSection k) ≠ 0 := by
  rw [mixedSection,map_mixedVector]
  let t (i : Fin n) := factorAt q k (.inl i) (!k.1 i)
  have ht : pointChartEval q k hk ∘ (fun i => degreeZeroCoordinate k (substitute k (.inl i) (!k.1 i))) = t :=
    funext fun i => pointChartEval_coordinate q k hk _
  rw [ht]
  have ha : mixedNumerator k.1 t = slicesAt q k ∘ numeratorSlice := by
    funext i
    have h := factorAt_pivot q hk (.inl i)
    change factorAt q k (.inl i) (k.1 i) = 1 at h
    cases hi : k.1 i <;> simp [mixedNumerator,t,slicesAt,numeratorSlice,hi] at h ⊢
    exact h.symm
  have hb : mixedDenominator k.1 t = slicesAt q k ∘ denominatorSlice := by
    funext i
    have h := factorAt_pivot q hk (.inl i)
    change factorAt q k (.inl i) (k.1 i) = 1 at h
    cases hi : k.1 i <;> simp [mixedDenominator,t,slicesAt,denominatorSlice,hi] at h ⊢
    exact h.symm
  let a := slicesAt q k ∘ numeratorSlice
  let b := slicesAt q k ∘ denominatorSlice
  rw [mixedVector,ha,hb]
  have he : segre a b (rawDirections a b) k = ∏ d, factorValue a b (rawDirections a b) d (pack k d) := by
    simpa only [unpack_pack] using segre_factor a b (rawDirections a b) (pack k)
  change segre a b (rawDirections a b) k ≠ 0
  rw [he,prod_ne_zero_iff]
  rintro (i | d) _
  · have h := factorAt_pivot q hk (.inl i)
    change (if k.1 i then a i else b i) ≠ 0
    cases hi : k.1 i
    · exact (show b i = 1 from by
        simpa only [pack,hi,b,Function.comp_apply,slicesAt,denominatorSlice] using h).trans_ne one_ne_zero
    · exact (show a i = 1 from by
        simpa only [pack,hi,a,Function.comp_apply,slicesAt,numeratorSlice] using h).trans_ne one_ne_zero
  · change factorValue a b (rawAt (slicesAt q k)) (.inr d) _ ≠ 0
    cases d
    · exact hd .zero
    · exact hd .pole
    · exact hd .one
    · exact hd .diagonal

theorem mem_mixedOpen (q : Model n) (k : Index n) (hk : X k ∉ q.val.asHomogeneousIdeal)
    (hpoly : mixedPivotPolynomial k ≠ 0)
    (hd : ∀ d : DirectionFactor, selectDirection (rawAt (slicesAt q k)) d (pack k (.inr d)) ≠ 0) :
    q ∈ mixedOpen k hpoly := by
  let x : (pivotOpen k).toScheme := ⟨q,hk⟩
  let y : (ambientPivotOpen k).1.toScheme := ⟨q.val,hk⟩
  let p := (mixedFrameIso k hpoly).hom x
  have hp : (Spec.map (CommRingCat.ofHom (mixedFrameEval k hpoly))) p =
      (ambientChartIso k).hom y := by
    apply (ambientChartIso k).inv.isEmbedding.injective
    apply (ambientPivotOpen k).1.ι.isEmbedding.injective
    have he := congrArg (fun f : (pivotOpen k).toScheme ⟶ ambient n => f x)
      (pivotChartIso_ambient k _ (mixedFrame_support k hpoly) (mixedFrameEval_surjective k hpoly))
    have hy := congrArg (fun f : (ambientPivotOpen k).1.toScheme ⟶ (ambientPivotOpen k).1.toScheme => f y)
      (ambientChartIso k).hom_inv_id
    simp only [Scheme.Hom.comp_apply] at hy he
    rw [hy]
    exact he
  have hrs : mixedFrameDenominator k hpoly ∉ p.asIdeal := by
    intro he
    rw [← mixedFrameEval_section] at he
    have hmem : mixedSection k ∈
        ((Spec.map (CommRingCat.ofHom (mixedFrameEval k hpoly))) p).asIdeal := he
    rw [hp] at hmem
    exact pointChartEval_section_ne_zero q k hk hd ((pointChartEval_zero_iff q k hk _).mpr hmem)
  refine ⟨⟨p,hrs⟩,?_⟩
  change (pivotOpen k).ι ((mixedFrameIso k hpoly).inv p) = q
  change (pivotOpen k).ι ((mixedFrameIso k hpoly).inv ((mixedFrameIso k hpoly).hom x)) = (q : scheme n)
  have hx := congrArg (fun f : (pivotOpen k).toScheme ⟶ (pivotOpen k).toScheme => f x)
    (mixedFrameIso k hpoly).hom_inv_id
  simp only [Scheme.Hom.comp_apply] at hx
  rw [hx]
  rfl

abbrev SchemeChartIndex (n : ℕ) :=
  Pivot n ⊕ Pivot n ⊕ {k : Index n // mixedPivotPolynomial k ≠ 0}

def schemeChart (n : ℕ) : SchemeChartIndex n → (scheme n).Opens
  | .inl p => p.openChart
  | .inr (.inl p) => p.reciprocalChart.openChart
  | .inr (.inr ⟨k,hk⟩) => mixedOpen k hk

theorem schemeChart_cover (n : ℕ) [NeZero n] : (⨆ i, schemeChart n i) = ⊤ := by
  apply top_unique
  intro q _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  rcases exists_chart_pivot (show Model n from q) with ⟨p,hp⟩ | ⟨p,hp⟩ | ⟨k,hk,hd⟩
  · exact ⟨.inl p,hp⟩
  · exact ⟨.inr (.inl p),hp⟩
  · let hpoly := mixedPivotPolynomial_ne_zero q hk
    exact ⟨.inr (.inr ⟨k,hpoly⟩),mem_mixedOpen q k hk hpoly hd⟩

theorem schemeChart_smooth (n : ℕ) (i : SchemeChartIndex n) :
    SmoothOfRelativeDimension n ((schemeChart n i).ι ≫ toSpec n) := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact p.smooth_affineChart
  · exact p.reciprocalChart.smooth_affineChart
  · exact mixedOpen_smooth k hk

/-- The whole projective graph, including its boundary and exceptional
fibers, is smooth of relative dimension n over the rationals. -/
theorem smooth_toSpec (n : ℕ) [NeZero n] : SmoothOfRelativeDimension n (toSpec n) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension n : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension n)
    (schemeChart n) (schemeChart_cover n) (schemeChart_smooth n)

end Conductor.Diagonal.Graph
