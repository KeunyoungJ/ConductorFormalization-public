module

public import Conductor.GraphIntegralContact
public import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Changing coefficients from Z to Q in the degree-zero rings of the
projective coordinate charts is localization at the nonzero integers. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Graded HomogeneousLocalization MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable {ι : Type} {n : ℕ}

abbrev IntDegreeZero (k : ι) := Away (homogeneousSubmodule ι ℤ) (X k)

def chartCoefficientMap (k : ι) : IntDegreeZero k →+* DegreeZero k :=
  HomogeneousLocalization.map (coeffGraded (Int.castRingHom ℚ)) (by
    rintro _ ⟨m,rfl⟩
    exact ⟨m,((map_pow (coeffGraded (ι := ι) (Int.castRingHom ℚ)) _ _).trans
      (congrArg (· ^ m) (map_X (Int.castRingHom ℚ) k))).symm⟩)

lemma int_pivot_mem (k : ι) : (X k : MvPolynomial ι ℤ) ∈ homogeneousSubmodule ι ℤ 1 :=
  isHomogeneous_X ℤ k

theorem chartCoefficientMap_mk (k : ι) (d : ℕ) (f : MvPolynomial ι ℤ)
    (hf : f.IsHomogeneous d) :
    chartCoefficientMap k (Away.mk _ (int_pivot_mem k) d f (by simpa using hf)) =
      Away.mk _ (pivot_mem k) d (MvPolynomial.map (Int.castRingHom ℚ) f)
        (by simpa using hf.map (Int.castRingHom ℚ)) := by
  apply HomogeneousLocalization.val_injective
  simp only [chartCoefficientMap,Away.mk,HomogeneousLocalization.map_mk,val_mk]
  congr 1
  apply Subtype.ext
  exact (map_pow _ _ _).trans (congrArg (· ^ d) (map_X _ _))

theorem chartCoefficientMap_injective (k : ι) : Function.Injective (chartCoefficientMap k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (int_pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [chartCoefficientMap_mk k d f hhom] at hz
  have he := congrArg HomogeneousLocalization.val hz
  rw [Away.val_mk,val_zero,Localization.mk_eq_mk',IsLocalization.mk'_eq_zero_iff] at he
  have hm : MvPolynomial.map (Int.castRingHom ℚ) f = 0 := by
    obtain ⟨⟨s,m,hm⟩,hs⟩ := he
    exact (mul_eq_zero.mp hs).resolve_left (hm ▸ pow_ne_zero m (X_ne_zero _))
  have hf0 : f = 0 := (injective_iff_map_eq_zero _).mp
    (MvPolynomial.map_injective _ Int.cast_injective) _ hm
  subst f
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk,val_zero,Localization.mk_zero]

private theorem clear_homogeneous_denominators (f : MvPolynomial ι ℚ) {d : ℕ}
    (hf : f.IsHomogeneous d) :
    ∃ q : MvPolynomial ι ℤ, ∃ m : nonZeroDivisors ℤ, q.IsHomogeneous d ∧
      MvPolynomial.map (Int.castRingHom ℚ) q = f * C (m.val : ℚ) := by
  let S := (nonZeroDivisors ℤ).map (C (σ := ι))
  obtain ⟨⟨q,⟨_,m,hm,rfl⟩⟩,he⟩ := IsLocalization.surj S f
  change f * MvPolynomial.map (Int.castRingHom ℚ) (C m) =
    MvPolynomial.map (Int.castRingHom ℚ) q at he
  rw [map_C] at he
  change f * C (m : ℚ) = _ at he
  refine ⟨q,⟨m,hm⟩,?_,he.symm⟩
  intro a ha
  have he' : (f * C (m : ℚ)).IsHomogeneous d := by simpa only [add_zero] using hf.mul (isHomogeneous_C ι (m : ℚ))
  apply he'
  rw [he,coeff_map]
  exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr ha

theorem chartCoefficientMap_localization (k : ι) :
    let := (chartCoefficientMap k).toAlgebra
    IsLocalization ((nonZeroDivisors ℤ).map (Int.castRingHom (IntDegreeZero k))) (DegreeZero k) := by
  let := (chartCoefficientMap k).toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,m,hm,rfl⟩
    change IsUnit (chartCoefficientMap k (m : IntDegreeZero k))
    rw [map_intCast]
    let φ : ℚ →+* DegreeZero k :=
      (algebraMap ↥(homogeneousSubmodule ι ℚ 0) (DegreeZero k)).comp (constants ι).toRingHom
    rw [← map_intCast φ]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hm))).map φ
  · intro z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    obtain ⟨g,m,hg,he⟩ := clear_homogeneous_denominators f hhom
    refine ⟨⟨Away.mk _ (int_pivot_mem k) d g (by simpa using hg),
      ⟨(m.val : IntDegreeZero k),m.val,m.property,rfl⟩⟩,?_⟩
    change Away.mk _ (pivot_mem k) d f hf * chartCoefficientMap k (m.val : IntDegreeZero k) =
      chartCoefficientMap k _
    rw [map_intCast,chartCoefficientMap_mk k d g hg]
    apply HomogeneousLocalization.val_injective
    let R := MvPolynomial ι ℚ
    let T := Localization.Away (X k : R)
    have hc : (m.val : T) = algebraMap R T (C (m.val : ℚ)) := by rw [map_intCast,map_intCast]
    simp only [val_mul,Away.val_mk,map_intCast,Localization.mk_eq_mk',he]
    rw [show (val (m.val : DegreeZero k) : T) = (m.val : T) from
      map_intCast (algebraMap (DegreeZero k) T) m.val,hc]
    rw [← IsLocalization.mk'_one (M := Submonoid.powers (X k : R)),← IsLocalization.mk'_mul]
    congr 1
    exact mul_one _
  · intro x y h
    refine ⟨1,?_⟩
    simpa only [Submonoid.coe_one,one_mul] using chartCoefficientMap_injective k h

def integralPivot (k : Index n) : Spec (CommRingCat.of (IntDegreeZero k)) ⟶ integralAmbient n :=
  Proj.awayι _ _ (int_pivot_mem k) Nat.zero_lt_one

def rationalPivot (k : Index n) : Spec (CommRingCat.of (DegreeZero k)) ⟶ ambient n :=
  Proj.awayι _ _ (pivot_mem k) Nat.zero_lt_one

theorem pivot_generic (k : Index n) :
    rationalPivot k ≫ ambientGeneric n =
      Spec.map (CommRingCat.ofHom (chartCoefficientMap k)) ≫ integralPivot k := by
  have h := Proj.awayι_comp_map (coeffGraded (ι := Index n) (Int.castRingHom ℚ))
    (coeffGraded_irrelevant _) Nat.zero_lt_one (X k) (int_pivot_mem k)
  -- Use a dependent congruence to replace the image of Xₖ by Xₖ.
  have he (f : MvPolynomial (Index n) ℚ)
      (hf : f ∈ homogeneousSubmodule (Index n) ℚ 1)
      (hM : Submonoid.powers (X k : MvPolynomial (Index n) ℤ) ≤
        (Submonoid.powers f).comap (coeffGraded (Int.castRingHom ℚ))) (e : f = X k) :
      (Proj.awayι _ f hf Nat.zero_lt_one ≫ ambientGeneric n =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map
          (coeffGraded (Int.castRingHom ℚ)) hM)) ≫ integralPivot k) →
      rationalPivot k ≫ ambientGeneric n =
        Spec.map (CommRingCat.ofHom (chartCoefficientMap k)) ≫ integralPivot k := by
    subst f
    exact id
  exact he _ _ _ (map_X (Int.castRingHom ℚ) k) h

private theorem pivot_projection (k : Index n) :
    rationalPivot k ≫ projection (Index n) =
      Spec.map (CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom _ _).comp
        (constants (Index n)).toRingHom)) := by
  rw [rationalPivot,projection,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
  rfl

private theorem integralPivot_projection (k : Index n) :
    integralPivot k ≫ integralProjection n =
      Spec.map (CommRingCat.ofHom (Int.castRingHom (IntDegreeZero k))) := by
  rw [integralPivot,integralProjection,Proj.awayι_toSpecZero_assoc,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext_int _ _

private theorem chart_generic_pullback (k : Index n) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartCoefficientMap k)))
      (rationalPivot k ≫ projection (Index n)) (integralPivot k ≫ integralProjection n) genericBase := by
  let R := IntDegreeZero k
  let S := DegreeZero k
  let g : ℚ →+* S := (HomogeneousLocalization.fromZeroRingHom _ _).comp
    (constants (Index n)).toRingHom
  let := (chartCoefficientMap k).toAlgebra
  let := g.toAlgebra
  have : IsLocalization ((nonZeroDivisors ℤ).map (Int.castRingHom R)) S :=
    chartCoefficientMap_localization k
  have h := CommRingCat.isPushout_of_isLocalization (R := ℤ) (Rₘ := ℚ) (S := R) (Sₘ := S)
    (Int.castRingHom R) g (RingHom.ext_int _ _) (nonZeroDivisors ℤ)
  rw [pivot_projection,integralPivot_projection]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ h

private theorem pivot_pullback (k : Index n) :
    IsPullback (rationalPivot k) (Spec.map (CommRingCat.ofHom (chartCoefficientMap k)))
      (ambientGeneric n) (integralPivot k) := by
  let : IsOpenImmersion (rationalPivot k) := inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ (pivot_mem k) Nat.zero_lt_one))
  let : IsOpenImmersion (integralPivot k) := inferInstanceAs (IsOpenImmersion (Proj.awayι _ _ (int_pivot_mem k) Nat.zero_lt_one))
  refine (IsOpenImmersion.isPullback _ _ _ _ (pivot_generic k) ?_).flip
  change ambientGeneric n ⁻¹ᵁ (Proj.awayι _ _ (int_pivot_mem k) Nat.zero_lt_one).opensRange =
    (Proj.awayι _ _ (pivot_mem k) Nat.zero_lt_one).opensRange
  rw [Proj.opensRange_awayι,Proj.opensRange_awayι,ambientGeneric,Proj.map_preimage_basicOpen]
  exact congrArg (Proj.basicOpen _) (map_X (Int.castRingHom ℚ) k)

def integralPivotCover (n : ℕ) : (integralAmbient n).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan _ X (m := fun _ : Index n => 1)
    int_pivot_mem (fun _ => Nat.zero_lt_one) (by rw [irrelevant_idealOfVars])

theorem ambientGeneric_pullback (n : ℕ) :
    IsPullback (ambientGeneric n) (projection (Index n)) (integralProjection n) genericBase := by
  let 𝒰 := (integralPivotCover n).openCover
  apply Scheme.isPullback_of_openCover _ _ _ _ 𝒰
  intro k
  let H := pivot_pullback (show Index n from k)
  let e := H.isoPullback
  have h1 : e.hom ≫ (𝒰.pullbackHom (ambientGeneric n) k) =
      Spec.map (CommRingCat.ofHom (chartCoefficientMap k)) := H.isoPullback_hom_snd
  have h2 : e.hom ≫ (𝒰.pullback₁ (ambientGeneric n)).f k = rationalPivot k :=
    H.isoPullback_hom_fst
  refine (chart_generic_pullback k).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans h1.symm
  · exact (Category.comp_id _).trans ((congrArg (fun f : Spec (CommRingCat.of (DegreeZero k)) ⟶ ambient n =>
      f ≫ projection (Index n)) h2.symm).trans (Category.assoc _ _ _))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Conductor.Diagonal.Graph
