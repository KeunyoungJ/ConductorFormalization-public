module

public import Conductor.GraphDivisor

/-! The frames for the differential calculation are pullbacks of the
Segre coordinate ratios under the very same open immersions as for SNC. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def affinePull (p : AffineParametrization n) :
    DegreeZero p.pivot →+* Localization.Away (1 : BaseRing n) :=
  (algebraMap _ _).comp (chartEval p.coordinates p.pivot p.pivot_value)

def mixedPull (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    DegreeZero k →+* MixedBase k :=
  (Spec.preimage ((mixedPatchIso k hk).hom ≫ (mixedRestrict k hk).ι)).hom.comp
    (mixedFrameEval k hk)

def chartPull : (i : SchemeChartIndex n) → DegreeZero (chartFrame i).key →+* ChartRing i
  | .inl p => affinePull p.affineParametrization
  | .inr (.inl p) => affinePull p.reciprocalChart
  | .inr (.inr ⟨k,hk⟩) => mixedPull k hk

theorem affinePull_ambient (p : AffineParametrization n) :
    Spec.map (CommRingCat.ofHom (affinePull p)) ≫ (ambientChartIso p.pivot).inv ≫
      (ambientPivotOpen p.pivot).1.ι = affinePatch p ≫ embedding n := by
  have he := pivotChartIso_ambient p.pivot _ p.chart_support p.eval_surjective
  rw [← Iso.eq_inv_comp] at he
  rw [affinePull,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc,he,affinePatch,
    Category.assoc,Category.assoc]
  rfl

theorem mixedPull_ambient (k : Index n) (hk : mixedPivotPolynomial k ≠ 0) :
    Spec.map (CommRingCat.ofHom (mixedPull k hk)) ≫ (ambientChartIso k).inv ≫
      (ambientPivotOpen k).1.ι = mixedPatch k hk ≫ embedding n := by
  have he := pivotChartIso_ambient k _ (mixedFrame_support k hk) (mixedFrameEval_surjective k hk)
  rw [← Iso.eq_inv_comp] at he
  rw [mixedPull,CommRingCat.ofHom_comp,CommRingCat.ofHom_hom,Spec.map_comp,Spec.map_preimage,
    Category.assoc,he,mixedPatch]
  simp only [Category.assoc,mixedFrameIso]

theorem chartPull_ambient (i : SchemeChartIndex n) :
    Spec.map (CommRingCat.ofHom (chartPull i)) ≫ (ambientChartIso (chartFrame i).key).inv ≫
      (ambientPivotOpen (chartFrame i).key).1.ι = chartMap i ≫ embedding n := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact affinePull_ambient p.affineParametrization
  · exact affinePull_ambient p.reciprocalChart
  · exact mixedPull_ambient k hk

theorem segre_replace {R : Type} [CommRing R] (a b : Fin n → R)
    (v : Directions n R) (k : Index n) (i : Factor n) (c : Coord n i) :
    segre a b v (substitute k i c) * factorValue a b v i (pack k i) =
      segre a b v k * factorValue a b v i c := by
  let f := factorValue a b v
  have h (c' : Coord n i) : segre a b v (substitute k i c') =
      f i c' * ∏ j ∈ univ.erase i, f j (pack k j) := by
    rw [substitute,segre_factor,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  have hp := h (pack k i)
  rw [substitute_self] at hp
  rw [h,hp]
  unfold f
  ac_rfl

theorem Pivot.chart_base (p : Pivot n) (i : Fin n) (c : Bool) :
    p.coordinates (substitute p.pivot (.inl i) c) =
      if c then p.down X i else 1 := by
  let t : Fin n → BaseRing n := X
  let x := p.down t
  let v : Directions n (BaseRing n) :=
    ⟨lines x (p.w t),lines x (fun _ => 1),lines x (p.u t),
     sections (fun ij => {ij.1,ij.2}) (fun ij => p.e t ij.1 - p.e t ij.2) x⟩
  have he := segre_replace x (fun _ => 1) v p.pivot (.inl i) c
  change p.chart t _ * 1 = p.chart t p.pivot * (if c then x i else 1) at he
  rw [mul_one,chart_pivot,one_mul] at he
  exact he

theorem affinePull_coordinate (p : AffineParametrization n) (l : Index n) :
    affinePull p (degreeZeroCoordinate p.pivot l) =
      algebraMap _ (Localization.Away (1 : BaseRing n)) (p.coordinates l) := by
  rw [affinePull,RingHom.comp_apply,degreeZeroCoordinate,
    chartEval_mk _ _ _ 1 _ (isHomogeneous_X _ _),bind₁_X_right]

theorem mixedPull_base (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (i : Fin n) (c : Bool) :
    mixedPull k hk (degreeZeroCoordinate k (substitute k (.inl i) c)) =
      algebraMap _ (MixedBase k) (if c then (mixedFrame k).a i else (mixedFrame k).b i) := by
  let f := (mixedPatchIso k hk).hom ≫ (mixedRestrict k hk).ι
  have h : polynomialInMixedFrame k hk (if c then (mixedFrame k).a i else (mixedFrame k).b i) =
      mixedFrameEval k hk (degreeZeroCoordinate k (substitute k (.inl i) c)) := by
    by_cases hc : c = k.1 i
    · subst c
      have h1 : (if k.1 i then (mixedFrame k).a i else (mixedFrame k).b i) = 1 := by
        cases hi : k.1 i <;> simp [mixedFrame,mixedNumerator,mixedDenominator,hi]
      rw [h1,map_one,show substitute k (.inl i) (k.1 i) = k from substitute_self k _]
      apply Subtype.ext
      change (1 : FunctionField n) = functionChartEval (mixedPolynomial k.1) k hk _
      rw [degreeZeroCoordinate,functionChartEval_mk _ _ _ 1 _ (isHomogeneous_X _ _),
        bind₁_X_right,pow_one,inv_mul_cancel₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk
    · have he : c = !k.1 i := by cases c <;> cases h : k.1 i <;> simp_all
      rw [he,show (if !k.1 i then (mixedFrame k).a i else (mixedFrame k).b i) = X i from by
        cases hi : k.1 i <;> simp [mixedFrame,mixedNumerator,mixedDenominator,hi]]
      exact Subtype.ext (mixedFrameEval_base k hk i).symm
  have he : CommRingCat.ofHom (polynomialInMixedFrame k hk) ≫ Spec.preimage f =
      CommRingCat.ofHom (algebraMap (BaseRing n) (MixedBase k)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    exact (Category.assoc _ _ _).trans (mixedPatchIso_over k hk)
  rw [mixedPull,RingHom.comp_apply,← h]
  exact congrArg (fun g : CommRingCat.of (BaseRing n) ⟶ CommRingCat.of (MixedBase k) =>
    g.hom (if c then (mixedFrame k).a i else (mixedFrame k).b i)) he

theorem chartPull_base (i : SchemeChartIndex n) (a : Fin n) (c : Bool) :
    chartPull i (degreeZeroCoordinate (chartFrame i).key
      (substitute (chartFrame i).key (.inl a) c)) =
    algebraMap _ (ChartRing i) (if c then (chartFrame i).a a else (chartFrame i).b a) := by
  rcases i with p | (p | ⟨k,hk⟩)
  · exact (affinePull_coordinate p.affineParametrization (substitute p.pivot (.inl a) c)).trans
      (congrArg (algebraMap (BaseRing n) (Localization.Away (1 : BaseRing n))) (p.chart_base a c))
  · refine (affinePull_coordinate p.reciprocalChart (substitute (reciprocal p.pivot) (.inl a) c)).trans ?_
    change algebraMap (BaseRing n) (Localization.Away (1 : BaseRing n)) (p.coordinates (reciprocal (substitute (reciprocal p.pivot) (.inl a) c))) = _
    rw [reciprocal_substitute_base,reciprocal_reciprocal,p.chart_base]
    cases c <;> rfl
  · exact mixedPull_base k hk a c

end Conductor.Diagonal.Graph
