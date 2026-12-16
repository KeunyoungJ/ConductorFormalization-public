module

public import Conductor.GraphCartier

/-! Regularity of the projective frame changes. Inverting the target
Segre coordinate makes each of the factor ratios invertible, even if
the target chart is further restricted to a mixed open. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

def pivotRatio (i j : SchemeChartIndex n) : ChartRing i :=
  chartPull i (degreeZeroCoordinate (chartFrame i).key (chartFrame j).key)

theorem pivotRatio_open (i j : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i)) :
    chartMap i P ∈ pivotOpen (chartFrame j).key ↔ pivotRatio i j ∉ P.asIdeal := by
  let k := (chartFrame i).key
  let l := (chartFrame j).key
  let z := Spec.map (CommRingCat.ofHom (chartPull i)) P
  let y := (ambientChartIso k).inv z
  have he : (embedding n) (chartMap i P) = (ambientPivotOpen k).1.ι y :=
    congrArg (fun f : principalPatch (chartDenominator i) ⟶ ambient n => f P)
      (chartPull_ambient i).symm
  have hz : (ambientChartIso k).hom y = z :=
    congrArg (fun f : Spec (CommRingCat.of (DegreeZero k)) ⟶
      Spec (CommRingCat.of (DegreeZero k)) => f z) (ambientChartIso k).inv_hom_id
  change (embedding n) (chartMap i P) ∈ (ambientPivotOpen l).1 ↔ _
  rw [he]
  change X l ∉ y.val.asHomogeneousIdeal ↔ degreeZeroCoordinate k l ∉ z.asIdeal
  have hm := fraction_mem_chartPrime k y 1 (X l) (isHomogeneous_X _ _)
  rw [hz] at hm
  exact not_congr hm.symm

theorem chartMap_pivot (j : SchemeChartIndex n) (Q : PrimeSpectrum (ChartRing j)) :
    chartMap j Q ∈ pivotOpen (chartFrame j).key := by
  rw [pivotRatio_open]
  have h : pivotRatio j j = 1 := by
    apply chartEmbedding_injective j
    rw [pivotRatio,chartEmbedding_coordinate,map_one,functionCoordinates_pivot _ (chart_key_ne j)]
  rw [h]
  exact fun hm => Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hm)

theorem overlap_pivotRatio (i j : SchemeChartIndex n) (P : PrimeSpectrum (ChartRing i))
    (h : chartMap i P ∈ schemeChart n j) : pivotRatio i j ∉ P.asIdeal := by
  apply (pivotRatio_open i j P).mp
  obtain ⟨Q,hQ⟩ := (show chartMap i P ∈ Set.range (chartMap j) from by
    rw [chartMap_range]; exact h)
  rw [← hQ]
  exact chartMap_pivot j Q

def factorRatio (i j : SchemeChartIndex n) (d : Factor n) : ChartRing i :=
  chartFactor i d (pack (chartFrame j).key d)

theorem factorRatio_value (i j : SchemeChartIndex n) (d : Factor n) :
    chartEmbedding i (factorRatio i j d) =
      pivotFactor (chartFrame j).key d / pivotFactor (chartFrame i).key d :=
  chartFactor_ratio _ _ _

theorem pivotRatio_product (i j : SchemeChartIndex n) :
    pivotRatio i j = ∏ d, factorRatio i j d := by
  apply chartEmbedding_injective i
  rw [pivotRatio,chartEmbedding_coordinate,functionCoordinates,map_prod,generic_product,generic_product]
  simp only [factorRatio_value,prod_div_distrib]
  rw [div_eq_mul_inv,mul_comm]

abbrev TransitionRing (i j : SchemeChartIndex n) := Localization.Away (pivotRatio i j)

theorem pivotRatio_ne (i j : SchemeChartIndex n) : pivotRatio i j ≠ 0 := by
  apply (map_ne_zero_iff _ (chartEmbedding_injective i)).mp
  rw [pivotRatio,chartEmbedding_coordinate,functionCoordinates]
  exact mul_ne_zero (inv_ne_zero (generic_ne i)) (generic_ne j)

def transitionEmbedding (i j : SchemeChartIndex n) : TransitionRing i j →+* FunctionField n :=
  IsLocalization.Away.lift (pivotRatio i j) (g := chartEmbedding i)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (chartEmbedding_injective i)).mpr (pivotRatio_ne i j)))

theorem factorRatio_unit (i j : SchemeChartIndex n) (d : Factor n) :
    IsUnit (algebraMap _ (TransitionRing i j) (factorRatio i j d)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := TransitionRing i j) (pivotRatio i j)
  have he := congrArg (algebraMap (ChartRing i) (TransitionRing i j)) (pivotRatio_product i j)
  rw [he,map_prod,IsUnit.prod_univ_iff] at h
  exact h d

def transitionUnit (i j : SchemeChartIndex n) (d : Factor n) : (TransitionRing i j)ˣ :=
  (factorRatio_unit i j d).unit

theorem transitionUnit_value (i j : SchemeChartIndex n) (d : Factor n) :
    transitionEmbedding i j (transitionUnit i j d) =
      pivotFactor (chartFrame j).key d / pivotFactor (chartFrame i).key d := by
  change IsLocalization.Away.lift _ _ (algebraMap _ (TransitionRing i j) (factorRatio i j d)) = _
  rw [IsLocalization.Away.lift_eq,factorRatio_value]

def ProjectiveWeight.transition (w : ProjectiveWeight) (i j : SchemeChartIndex n) :
    (TransitionRing i j)ˣ :=
  let u := transitionUnit i j
  (∏ a, u (.inl a)) ^ w.base *
    (u (.inr .zero) * u (.inr .pole) * u (.inr .one)) ^ w.lines *
    u (.inr .diagonal) ^ w.minor

private theorem unit_zpow {R K : Type} [CommRing R] [Field K]
    (φ : R →+* K) (u : Rˣ) (m : ℤ) :
    φ (↑(u ^ m) : R) = φ u ^ m := by
  change (↑(Units.map φ.toMonoidHom (u ^ m)) : K) = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

theorem ProjectiveWeight.transition_value (w : ProjectiveWeight) (i j : SchemeChartIndex n) :
    transitionEmbedding i j (w.transition i j) = w.pivot j / w.pivot i := by
  have he : (↑(∏ a, transitionUnit i j (.inl a)) : TransitionRing i j) =
      ∏ a, (↑(transitionUnit i j (.inl a)) : TransitionRing i j) :=
    map_prod (Units.coeHom (TransitionRing i j)) _ _
  simp only [transition,Units.val_mul,map_mul,unit_zpow,he,map_prod,transitionUnit_value,
    prod_div_distrib,div_mul_div_comm,div_zpow,pivot,baseKey,linesKey,minorKey]

theorem ProjectiveWeight.transition_cocycle (w : ProjectiveWeight) (i j k : SchemeChartIndex n) :
    transitionEmbedding j k (w.transition j k) * transitionEmbedding i j (w.transition i j) =
      transitionEmbedding i k (w.transition i k) := by
  rw [transition_value,transition_value,transition_value,div_mul_div_cancel₀ (w.pivot_ne j)]

end Conductor.Diagonal.Graph
