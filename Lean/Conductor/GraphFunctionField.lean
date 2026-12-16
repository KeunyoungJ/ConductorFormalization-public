module

public import Conductor.GraphChartCoordinates

/-! All chart rings inside the same rational function field. The
normalization is fixed by the original homogeneous parametrization. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

private theorem pivot_ne_of_eq {F : Index n → BaseRing n}
    (he : equations F = equations (parametrization n)) {k : Index n} (hk : F k ≠ 0) :
    parametrization n k ≠ 0 := by
  intro h
  have hm : X k ∈ equations F := by
    rw [he]
    refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨1,isHomogeneous_X _ _⟩ ?_
    simpa only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bind₁_X_right] using h
  apply hk
  simpa only [RingHom.mem_ker,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,bind₁_X_right] using
    Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ F)) hm

theorem AffineParametrization.pivot_ne (p : AffineParametrization n) :
    parametrization n p.pivot ≠ 0 :=
  pivot_ne_of_eq p.equations_eq.symm (p.pivot_value.trans_ne one_ne_zero)

theorem mixed_key_ne (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    parametrization n k ≠ 0 := pivot_ne_of_eq (mixed_equations k.1) hk

theorem chart_key_ne (i : SchemeChartIndex n) : parametrization n (chartFrame i).key ≠ 0 := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact p.affineParametrization.pivot_ne
  · exact p.reciprocalChart.pivot_ne
  · exact mixed_key_ne k hk

/-- A surjection with the right kernel, followed by a principal localization,
gives an injection into the field. -/
private theorem localized_descent {A S K : Type} [CommRing A] [CommRing S] [IsDomain S] [Field K]
    (f : A →+* S) (hf : Function.Surjective f) (g : A →+* K)
    (he : ∀ x, f x = 0 ↔ g x = 0) (s : S) (hs : s ≠ 0) :
    ∃ ρ : Localization.Away s →+* K, Function.Injective ρ ∧
      ∀ x, ρ (algebraMap _ _ (f x)) = g x := by
  let u := RingHom.liftOfSurjective f hf ⟨g,fun {x} h => (he x).mp h⟩
  have hu (x : A) : u (f x) = g x := RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hi : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨x,rfl⟩ := hf y
    rw [hu]
    exact (he x).mpr
  have hs' := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr hs)
  refine ⟨IsLocalization.Away.lift s hs',?_,fun x => by rw [IsLocalization.Away.lift_eq,hu]⟩
  unfold IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  have hin := IsLocalization.injective (Localization.Away s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  exact fun x y => hin.eq_iff.trans hi.eq_iff.symm

theorem affinePull_embedding (p : AffineParametrization n) :
    ∃ ρ : Localization.Away (1 : BaseRing n) →+* FunctionField n, Function.Injective ρ ∧
      ∀ z, ρ (affinePull p z) = functionChartEval (parametrization n) p.pivot p.pivot_ne z := by
  refine localized_descent _ p.eval_surjective _ ?_ 1 one_ne_zero
  intro z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem p.pivot) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [chartEval_mk _ _ _ d f hhom,functionChartEval_zero_iff _ _ _ d f hhom,p.equations_eq]
  exact ⟨fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hhom⟩ h,
    fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ p.coordinates)) h⟩

theorem mixedPull_localized (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) (z : DegreeZero k) :
    mixedBaseEquiv k hk (mixedPull k hk z) =
      algebraMap _ (LocalizedMixedFrame k hk) (mixedFrameEval k hk z) := by
  let e := basicOpenIsoSpecAway (R := CommRingCat.of (mixedFrameRing k hk))
    (mixedFrameDenominator k hk)
  let d := Scheme.Spec.mapIso (mixedBaseEquiv k hk).toCommRingCatIso.op
  have he : Spec.preimage ((mixedPatchIso k hk).hom ≫ (mixedRestrict k hk).ι) ≫
      (mixedBaseEquiv k hk).toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap (mixedFrameRing k hk) (LocalizedMixedFrame k hk)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    change d.hom ≫ (d.inv ≫ e.inv) ≫ _ = _
    rw [← Category.assoc,← Category.assoc,d.hom_inv_id,Category.id_comp]
    rw [Iso.inv_comp_eq]
    exact (basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of (mixedFrameRing k hk))
      (mixedFrameDenominator k hk)).symm
  exact congrArg (fun g : CommRingCat.of (mixedFrameRing k hk) ⟶
    CommRingCat.of (LocalizedMixedFrame k hk) => g.hom (mixedFrameEval k hk z)) he

theorem mixedPull_embedding (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    ∃ ρ : MixedBase k →+* FunctionField n, Function.Injective ρ ∧
      ∀ z, ρ (mixedPull k hk z) =
        functionChartEval (parametrization n) k (mixed_key_ne k hk) z := by
  have hs : mixedFrameDenominator k hk ≠ 0 := by
    intro h
    exact ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk)
      (show polynomialInField n (mixedPivotPolynomial k) = 0 from congrArg Subtype.val h)
  have he (z : DegreeZero k) : mixedFrameEval k hk z = 0 ↔
      functionChartEval (parametrization n) k (mixed_key_ne k hk) z = 0 := by
    have he' : mixedFrameEval k hk z = 0 ↔ functionChartEval (mixedPolynomial k.1) k hk z = 0 :=
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [he']
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    rw [functionChartEval_zero_iff _ _ _ d f hhom,functionChartEval_zero_iff _ _ _ d f hhom,
      mixed_equations]
  obtain ⟨ρ,hρ,h⟩ := localized_descent _ (mixedFrameEval_surjective k hk) _ he _ hs
  refine ⟨ρ.comp (mixedBaseEquiv k hk).toRingHom,hρ.comp (mixedBaseEquiv k hk).injective,?_⟩
  intro z
  change ρ (mixedBaseEquiv k hk (mixedPull k hk z)) = _
  rw [mixedPull_localized,h]

theorem chartPull_embedding (i : SchemeChartIndex n) :
    ∃ ρ : ChartRing i →+* FunctionField n, Function.Injective ρ ∧
      ∀ z, ρ (chartPull i z) =
        functionChartEval (parametrization n) (chartFrame i).key (chart_key_ne i) z := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact affinePull_embedding p.affineParametrization
  · exact affinePull_embedding p.reciprocalChart
  · exact mixedPull_embedding k hk

def chartEmbedding (i : SchemeChartIndex n) : ChartRing i →+* FunctionField n :=
  (chartPull_embedding i).choose

theorem chartEmbedding_injective (i : SchemeChartIndex n) : Function.Injective (chartEmbedding i) :=
  (chartPull_embedding i).choose_spec.1

theorem chartEmbedding_coordinate (i : SchemeChartIndex n) (l : Index n) :
    chartEmbedding i (chartPull i (degreeZeroCoordinate (chartFrame i).key l)) =
      functionCoordinates (parametrization n) (chartFrame i).key l := by
  rw [chartEmbedding,(chartPull_embedding i).choose_spec.2,degreeZeroCoordinate,
    functionChartEval_mk _ _ _ 1 _ (isHomogeneous_X _ _),pow_one,bind₁_X_right]
  rfl

end Conductor.Diagonal.Graph
