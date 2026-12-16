module

public import Conductor.GraphPointHeight
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.Localization

/-! The integral projective closure of the graph and the sections over
Spec Z obtained from primitive integral Segre coordinates. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset Graded HomogeneousIdeal MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def coeffGraded {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    homogeneousSubmodule ι R →+*ᵍ homogeneousSubmodule ι S :=
  ⟨MvPolynomial.map φ,fun {_ _} h => (show IsHomogeneous _ _ from h).map φ⟩

theorem irrelevant_idealOfVars (ι R : Type) [CommRing R] :
    (irrelevant (homogeneousSubmodule ι R)).toIdeal = idealOfVars ι R := by
  apply le_antisymm
  · rw [irrelevant_eq_span]
    apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_iUnion,SetLike.mem_coe] at hf
    obtain ⟨d,hd,hf⟩ := hf
    change f ∈ idealOfVars ι R
    rw [← pow_one (idealOfVars ι R),mem_pow_idealOfVars_iff]
    intro m hm
    rw [Finsupp.degree_eq_weight_one]
    exact (Nat.succ_le_of_lt hd).trans_eq ((show f.IsHomogeneous d from hf) (mem_support_iff.mp hm)).symm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X R i)

theorem coeffGraded_irrelevant {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    irrelevant (homogeneousSubmodule ι S) ≤
      (irrelevant (homogeneousSubmodule ι R)).map (coeffGraded φ) := by
  change (irrelevant (homogeneousSubmodule ι S)).toIdeal ≤
    (irrelevant (homogeneousSubmodule ι R)).toIdeal.map (coeffGraded φ)
  rw [irrelevant_idealOfVars,irrelevant_idealOfVars,idealOfVars,idealOfVars,Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Ideal.subset_span ⟨X i,Set.mem_range_self _,map_X φ i⟩

abbrev integerBase : Scheme := Spec (CommRingCat.of ℤ)
abbrev integralAmbient (n : ℕ) : Scheme := Proj (homogeneousSubmodule (Index n) ℤ)

def integralIdeal (n : ℕ) : HomogeneousIdeal (homogeneousSubmodule (Index n) ℤ) :=
  (equations (parametrization n)).comap (coeffGraded (Int.castRingHom ℚ))

theorem integralIdeal_mem (f : MvPolynomial (Index n) ℤ) :
    f ∈ integralIdeal n ↔ integralEquation f := Iff.rfl

def integralSupport (n : ℕ) : TopologicalSpace.Closeds (integralAmbient n) :=
  ⟨ProjectiveSpectrum.zeroLocus _ (integralIdeal n : Set (MvPolynomial (Index n) ℤ)),
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

def integralScheme (n : ℕ) : Scheme :=
  (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subscheme

def integralEmbedding (n : ℕ) : integralScheme n ⟶ integralAmbient n :=
  (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι

def integerConstants (ι : Type) : ℤ ≃+* ↥(homogeneousSubmodule ι ℤ 0) :=
  RingEquiv.ofBijective (algebraMap ℤ _) (by
    constructor
    · intro x y he
      exact C_injective ι ℤ (congrArg Subtype.val he)
    · intro f
      refine ⟨f.val.coeff 0, Subtype.ext ?_⟩
      change C (f.val.coeff 0) = f.val
      rw [← homogeneousComponent_zero,homogeneousComponent_eq_self
        (show f.val.IsHomogeneous 0 from f.property)])

def integralProjection (n : ℕ) : integralAmbient n ⟶ integerBase :=
  Proj.toSpecZero _ ≫ Spec.map (integerConstants (Index n)).toCommRingCatIso.hom

def integralToSpec (n : ℕ) : integralScheme n ⟶ integerBase :=
  integralEmbedding n ≫ integralProjection n

theorem integral_proper (n : ℕ) : IsProper (integralToSpec n) := by
  have := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := ↥(homogeneousSubmodule (Index n) ℤ 0))
    (A := MvPolynomial (Index n) ℤ) rfl
  have : Algebra.FiniteType (homogeneousSubmodule (Index n) ℤ 0) (MvPolynomial (Index n) ℤ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ _
  have h : IsProper (integralProjection n) := by
    unfold integralProjection
    infer_instance
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  let : IsProper (integralEmbedding n) := inferInstance
  unfold integralToSpec
  exact MorphismProperty.comp_mem @IsProper _ _ (by assumption) h

private theorem int_gcd_mem {ι : Type} (I : Ideal ℤ) (s : Finset ι) (v : ι → ℤ)
    (h : ∀ i ∈ s, v i ∈ I) : s.gcd v ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.gcd_insert]
    change ((Int.gcd (v i) (s.gcd v) : ℕ) : ℤ) ∈ I
    rw [Int.gcd_eq_gcd_ab]
    exact I.add_mem (I.mul_mem_right _ (h i (mem_insert_self _ _)))
      (I.mul_mem_right _ (ih fun j hj => h j (mem_insert_of_mem hj)))

def PrimitiveRep.globalEval {v : Index n → ℚ} (r : PrimitiveRep v) :
    MvPolynomial (Index n) ℤ →+* Γ(integerBase, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv.hom.comp (eval r.z)

theorem PrimitiveRep.globalEval_irrelevant {v : Index n → ℚ} (r : PrimitiveRep v) :
    (irrelevant (homogeneousSubmodule (Index n) ℤ)).toIdeal.map r.globalEval = ⊤ := by
  have h : (idealOfVars (Index n) ℤ).map (eval r.z) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← r.primitive]
    apply int_gcd_mem
    intro i _
    rw [← eval_X (f := r.z) (n := i)]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))
  rw [irrelevant_idealOfVars,PrimitiveRep.globalEval,← Ideal.map_map,h,Ideal.map_top]

def PrimitiveRep.integralAmbientSection {v : Index n → ℚ} (r : PrimitiveRep v) :
    integerBase ⟶ integralAmbient n :=
  Proj.fromOfGlobalSections _ r.globalEval r.globalEval_irrelevant

theorem PrimitiveRep.integralAmbientSection_mem {v : Index n → ℚ} (r : PrimitiveRep v)
    (p : PrimeSpectrum ℤ) {f : MvPolynomial (Index n) ℤ} {d : ℕ}
    (hd : 0 < d) (hf : f.IsHomogeneous d) :
    f ∈ (r.integralAmbientSection p).asHomogeneousIdeal ↔ eval r.z f ∈ p.asIdeal := by
  apply not_iff_not.mp
  change p ∈ r.integralAmbientSection ⁻¹ᵁ Proj.basicOpen _ f ↔ _
  rw [PrimitiveRep.integralAmbientSection,Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ hd hf,
    ← Scheme.toSpecΓ_preimage_basicOpen]
  change _ ↔ p ∈ PrimeSpectrum.basicOpen (eval r.z f)
  change p ∈ integerBase.toSpecΓ ⁻¹ᵁ
    (Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv) ⁻¹ᵁ
      (show integerBase.Opens from PrimeSpectrum.basicOpen (eval r.z f)) ↔ _
  rw [← Scheme.Hom.comp_preimage,toSpecΓ_SpecMap_ΓSpecIso_inv]
  rfl

theorem PrimitiveRep.integralAmbientSection_mem_homogeneous {v : Index n → ℚ} (r : PrimitiveRep v)
    (p : PrimeSpectrum ℤ) {f : MvPolynomial (Index n) ℤ} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (r.integralAmbientSection p).asHomogeneousIdeal ↔ eval r.z f ∈ p.asIdeal := by
  have h1 : ∃ k, r.z k ∉ p.asIdeal := by
    by_contra! he
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (r.primitive ▸ int_gcd_mem p.asIdeal univ r.z
      (fun i _ => he i)))
  obtain ⟨k,hk⟩ := h1
  have hX := r.integralAmbientSection_mem p Nat.zero_lt_one (isHomogeneous_X ℤ k)
  have hX' : X k ∉ (r.integralAmbientSection p).asHomogeneousIdeal :=
    fun h => hk (by simpa using hX.mp h)
  have h := r.integralAmbientSection_mem p (Nat.zero_lt_succ d) (hf.mul (isHomogeneous_X ℤ k))
  rw [map_mul,eval_X,p.isPrime.mul_mem_iff_mem_or_mem,or_iff_left hk] at h
  change f * X k ∈ (r.integralAmbientSection p).asHomogeneousIdeal.toIdeal ↔ _ at h
  exact (r.integralAmbientSection p).isPrime.mul_mem_iff_mem_or_mem.trans
    (or_iff_left hX') |>.symm.trans h

theorem PrimitiveRep.integralAmbientSection_mem_iff {v : Index n → ℚ} (r : PrimitiveRep v)
    (p : PrimeSpectrum ℤ) (f : MvPolynomial (Index n) ℤ) :
    f ∈ (r.integralAmbientSection p).asHomogeneousIdeal ↔
      ∀ d, eval r.z (homogeneousComponent d f) ∈ p.asIdeal := by
  refine (mem_iff_homogeneousComponent_mem
    (r.integralAmbientSection p).asHomogeneousIdeal.isHomogeneous f).trans ?_
  exact forall_congr' fun d => r.integralAmbientSection_mem_homogeneous p
    (homogeneousComponent_isHomogeneous d f)

theorem integral_section_ker (P : Rational n) (r : PrimitiveRep P.vector) :
    (integralEmbedding n).ker ≤ r.integralAmbientSection.ker := by
  let I := Scheme.IdealSheafData.vanishingIdeal (integralSupport n)
  change I.subschemeι.ker ≤ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  change Scheme.IdealSheafData.vanishingIdeal (integralSupport n) ≤ _
  have hred : Scheme.IdealSheafData.vanishingIdeal (X := integerBase) ⊤ = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top,Scheme.nilradical_eq_bot]
  rw [← Scheme.IdealSheafData.map_bot,← hred,Scheme.IdealSheafData.map_vanishingIdeal]
  apply Scheme.IdealSheafData.gc.monotone_u
  apply TopologicalSpace.Closeds.closure_le.mpr
  rintro _ ⟨p,_,rfl⟩
  intro f hf
  apply (r.integralAmbientSection_mem_iff p f).mpr
  intro d
  have hmem := (mem_iff_homogeneousComponent_mem (integralIdeal n).isHomogeneous f).mp hf d
  rw [integral_eval_zero P r _ (integralIdeal_mem _ |>.mp hmem)]
  exact p.asIdeal.zero_mem

def Rational.integralSection (P : Rational n) (r : PrimitiveRep P.vector) :
    integerBase ⟶ integralScheme n := by
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  exact IsClosedImmersion.lift (integralEmbedding n) r.integralAmbientSection (integral_section_ker P r)

theorem Rational.integralSection_ambient (P : Rational n) (r : PrimitiveRep P.vector) :
    P.integralSection r ≫ integralEmbedding n = r.integralAmbientSection := by
  let : IsClosedImmersion (integralEmbedding n) :=
    inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal (integralSupport n)).subschemeι)
  exact IsClosedImmersion.lift_fac _ _ _

theorem Rational.integralSection_over (P : Rational n) (r : PrimitiveRep P.vector) :
    P.integralSection r ≫ integralToSpec n = 𝟙 integerBase := by
  unfold integralToSpec integralProjection
  rw [← Category.assoc,P.integralSection_ambient,← Category.assoc,
    PrimitiveRep.integralAmbientSection,Proj.fromOfGlobalSections_toSpecZero,Category.assoc,
    ← Spec.map_comp]
  have h : (integerConstants (Index n)).toCommRingCatIso.hom ≫
    CommRingCat.ofHom (r.globalEval.comp (algebraMap _ _)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℤ)).inv :=
    CommRingCat.hom_ext (RingHom.ext_int _ _)
  rw [h,toSpecΓ_SpecMap_ΓSpecIso_inv]

end Conductor.Diagonal.Graph
