module

public import Conductor.GraphCrossings
import Mathlib.Tactic.Ring

/-! Relate the homogeneous boundary cubics to the affine equations at all
scheme points. The residue domains suffice, including at nonclosed points. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset HomogeneousLocalization MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def cubicFraction (k : Index n) (i : Fin n) (l : Index n) : DegreeZero k :=
  Away.mk _ (pivot_mem k) 3 (cubic i l) (by simpa using cubic_homogeneous i l)

theorem pivot_boundary_iff {S : Type} [CommRing S] [IsDomain S]
    (k : Index n) (φ : DegreeZero k →+* S)
    (hφ : ∀ x : (ambientPivotOpen k).1.toScheme, x.val ∈ locus (parametrization n) ↔
      (ambientChartIso k).hom x ∈ PrimeSpectrum.zeroLocus (RingHom.ker φ : Set (DegreeZero k)))
    (hs : Function.Surjective φ) (x : (pivotOpen k).toScheme) :
    x.val ∈ boundary n ↔
      ∃ i, ∀ l, φ (cubicFraction k i l) ∈ ((pivotChartIso k φ hφ hs).hom x).asIdeal := by
  let y : (ambientPivotOpen k).1.toScheme := ⟨(embedding n) x.val,x.property⟩
  let P := (pivotChartIso k φ hφ hs).hom x
  have hp : Spec.map (CommRingCat.ofHom φ) P = (ambientChartIso k).hom y := by
    apply (ambientChartIso k).inv.isEmbedding.injective
    apply (ambientPivotOpen k).1.ι.isEmbedding.injective
    have he := congrArg (fun f : (pivotOpen k).toScheme ⟶ ambient n => f x)
      (pivotChartIso_ambient k φ hφ hs)
    have hy := congrArg (fun f : (ambientPivotOpen k).1.toScheme ⟶ (ambientPivotOpen k).1.toScheme => f y)
      (ambientChartIso k).hom_inv_id
    simp only [Scheme.Hom.comp_apply] at hy he
    rw [hy]
    exact he
  change (show Model n from x.val) ∈ boundary n ↔ _
  rw [boundary,Set.mem_iUnion]
  apply exists_congr
  intro i
  change Set.range (cubic i) ⊆ (y.val.asHomogeneousIdeal : Set _) ↔ _
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro l
  change _ ↔ cubicFraction k i l ∈ (Spec.map (CommRingCat.ofHom φ) P).asIdeal
  rw [hp]
  exact (fraction_mem_chartPrime k y 3 _ (cubic_homogeneous i l)).symm

theorem bind_cubic (v : Index n → PolynomialRing n) (i : Fin n) (l : Index n) :
    bind₁ v (cubic i l) = test v i l := by
  simp only [cubic,test,map_mul,map_sub,bind₁_X_right]

theorem map_test {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Index n → R) (i : Fin n) (l : Index n) :
    φ (test v i l) = test (φ ∘ v) i l := by
  simp only [test,map_mul,map_sub,Function.comp_apply]

theorem AffineParametrization.boundary_iff (p : AffineParametrization n)
    (x : p.openChart.toScheme) :
    x.val ∈ boundary n ↔
      marked (Ideal.Quotient.mk (p.affineChartIso.hom x).asIdeal ∘ p.coordinates) := by
  rw [pivot_boundary_iff p.pivot _ p.chart_support p.eval_surjective x]
  apply exists_congr
  intro i
  apply forall_congr'
  intro l
  rw [cubicFraction,chartEval_mk _ _ _ 3 _ (cubic_homogeneous i l),bind_cubic,
    ← map_test,Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem reciprocal_slice (k : Index n) (i : Fin n) (c : Bool) :
    reciprocal (slice k i c) = slice (reciprocal k) i (!c) := by
  unfold reciprocal slice
  congr 1
  funext j
  by_cases h : j = i <;> simp [flipChoice,h]

theorem marked_reciprocal {R : Type} [CommRing R] (v : Index n → R) :
    marked (v ∘ reciprocal) ↔ marked v := by
  have he (i : Fin n) (l : Index n) : test (v ∘ reciprocal) i l = -test v i (reciprocal l) := by
    simp only [test,Function.comp_apply,reciprocal_slice,Bool.not_true,Bool.not_false]
    ring
  simp only [marked,he,neg_eq_zero]
  exact exists_congr fun i => ⟨fun h l => by simpa using h (reciprocal l),fun h l => h _⟩

theorem Pivot.marked_coordinates (p : Pivot n) (P : PrimeSpectrum (PolynomialRing n)) :
    marked (Ideal.Quotient.mk P.asIdeal ∘ p.coordinates) ↔
      p.chartBoundary.equation ∈ P.asIdeal := by
  let φ := Ideal.Quotient.mk P.asIdeal
  have hc : φ ∘ p.coordinates = p.chart (φ ∘ X) := by
    funext l
    simp only [Function.comp_apply,coordinates,chart,segre,Directions.tensor,lines,sections,
      down,w,u,e,map_prod,map_mul,map_sub,map_add,apply_ite φ,map_one,map_zero]
  have hb : φ (p.boundaryEquation X) = p.boundaryEquation (φ ∘ X) := by
    simp only [Function.comp_apply,boundaryEquation,residual,w,u,e,map_prod,map_mul,
      map_sub,map_add,apply_ite φ,map_one,map_zero]
  rw [hc,p.boundary_support,← hb,p.chartBoundary_equation,Ideal.Quotient.eq_zero_iff_mem]

theorem Pivot.boundary_iff (p : Pivot n) (x : p.openChart.toScheme) :
    x.val ∈ boundary n ↔ p.chartBoundary.equation ∈ (p.affineChartIso.hom x).asIdeal :=
  (p.affineParametrization.boundary_iff x).trans (p.marked_coordinates _)

theorem Pivot.reciprocal_boundary_iff (p : Pivot n) (x : p.reciprocalChart.openChart.toScheme) :
    x.val ∈ boundary n ↔ p.chartBoundary.equation ∈ (p.reciprocalChart.affineChartIso.hom x).asIdeal := by
  rw [p.reciprocalChart.boundary_iff]
  exact (marked_reciprocal (_ ∘ p.coordinates)).trans (p.marked_coordinates _)

theorem mixedFrameEval_cubic (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (i : Fin n) (l : Index n) :
    (mixedFrameDenominator k hk)^3 * mixedFrameEval k hk (cubicFraction k i l) =
      polynomialInMixedFrame k hk (test (mixedPolynomial k.1) i l) := by
  apply Subtype.ext
  change (polynomialInField n (mixedPivotPolynomial k))^3 *
    functionChartEval (mixedPolynomial k.1) k hk (cubicFraction k i l) = polynomialInField n _
  have hne : polynomialInField n (mixedPivotPolynomial k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk
  rw [cubicFraction,functionChartEval_mk _ _ _ 3 _ (cubic_homogeneous i l),bind_cubic,
    ← mul_assoc,← mul_pow,mul_inv_cancel₀ hne,one_pow,one_mul]

theorem mixed_marked {R : Type} [CommRing R] [IsDomain R] (k : Index n)
    (φ : BaseRing n →+* R) (h : φ (mixedPivotPolynomial k) ≠ 0) :
    marked (φ ∘ mixedPolynomial k.1) ↔ φ (mixedBoundary n).equation = 0 := by
  have hc : φ ∘ mixedPolynomial k.1 = mixedVector k.1 (φ ∘ X) :=
    funext (map_mixedVector φ k.1 X)
  have hn : mixedVector k.1 (φ ∘ X) ≠ 0 := by
    rw [← hc]
    exact fun he => h (congrFun he k)
  rw [hc,mixedVector,marked_segre_iff _ _ _ hn,TriangularBoundary.equation,
    map_prod,Finset.prod_eq_zero_iff]
  apply exists_congr
  intro i
  cases hi : k.1 i <;> simp [mixedNumerator,mixedDenominator,hi,mixedBoundary,
    sub_eq_zero]
  exact or_congr_right eq_comm

theorem mixed_boundary_iff (k : Index n) (hk : mixedPivotPolynomial k ≠ 0)
    (x : (pivotOpen k).toScheme)
    (hs : mixedFrameDenominator k hk ∉ ((mixedFrameIso k hk).hom x).asIdeal) :
    x.val ∈ boundary n ↔ polynomialInMixedFrame k hk (mixedBoundary n).equation ∈
      ((mixedFrameIso k hk).hom x).asIdeal := by
  let P : PrimeSpectrum (mixedFrameRing k hk) := (mixedFrameIso k hk).hom x
  let φ := (Ideal.Quotient.mk P.asIdeal).comp (polynomialInMixedFrame k hk)
  have hn : φ (mixedPivotPolynomial k) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hs
  rw [pivot_boundary_iff k _ (mixedFrame_support k hk) (mixedFrameEval_surjective k hk) x]
  change _ ↔ polynomialInMixedFrame k hk _ ∈ P.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change _ ↔ φ (mixedBoundary n).equation = 0
  rw [← mixed_marked k φ hn]
  apply exists_congr
  intro i
  apply forall_congr'
  intro l
  rw [← map_test,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,← mixedFrameEval_cubic]
  have h3 : (mixedFrameDenominator k hk)^3 ∉ P.asIdeal :=
    fun h => hs (P.isPrime.mem_of_pow_mem 3 h)
  exact ⟨fun h => Ideal.mul_mem_left _ _ h,fun h => (P.isPrime.mem_or_mem h).resolve_left h3⟩

end Conductor.Diagonal.Graph
