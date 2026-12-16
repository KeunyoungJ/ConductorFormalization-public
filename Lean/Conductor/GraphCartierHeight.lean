module

public import Conductor.CartierHeight
public import Conductor.GraphGenericPoint
public import Conductor.GraphSchemeTruncation

/-! The base and the four auxiliary directions as generated line bundles
on the closed graph. Their signed tensor powers have the prescribed
frames, section ratios and scheme-point heights. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Finset MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem chartEmbedding_fractions (i : SchemeChartIndex n) (z : FunctionField n) :
    ∃ a b, chartEmbedding i b ≠ 0 ∧ chartEmbedding i a / chartEmbedding i b = z := by
  let := (chartValue i).toAlgebra
  let : @IsFractionRing (BaseRing n) _ (FunctionField n) _ (chartValue i).toAlgebra :=
    chartValue_fraction i
  obtain ⟨p,q,hq,he⟩ := IsFractionRing.div_surjective (BaseRing n) z
  exact ⟨algebraMap _ _ p,algebraMap _ _ q,
    (map_ne_zero_iff _ (chartValue_injective i)).mpr (nonZeroDivisors.ne_zero hq),he⟩

variable (n) [NeZero n]

def atlas : CartierAtlas (scheme n) (FunctionField n) (SchemeChartIndex n) n where
  denom := chartDenominator
  incl := chartMap
  immersion := chartMap_open
  cover x := by
    have hx : x ∈ ⨆ i, schemeChart n i := by rw [schemeChart_cover]; exact trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i,by rw [chartMap_range]; exact hi⟩
  ρ := chartEmbedding
  injective := chartEmbedding_injective
  fractions := chartEmbedding_fractions
  glue := chartEmbedding_glues

variable {n}

def factorSystem (d : Factor n) : (atlas n).System (Coord n d) where
  sectionValue := projectiveFactor d
  pivot i := pack (chartFrame i).key d
  ne i := pivotFactor_ne i d
  entry i := chartFactor i d
  ratio i := chartFactor_ratio i d

def ProjectiveWeight.exponent (w : ProjectiveWeight) : Factor n → ℤ
  | .inl _ => w.base
  | .inr .diagonal => w.minor
  | .inr _ => w.lines

def ProjectiveWeight.bundle (w : ProjectiveWeight) (n : ℕ) [NeZero n] :
    (atlas n).Presentation (Factor n) (Coord n) :=
  ⟨factorSystem,w.exponent⟩

theorem ProjectiveWeight.bundle_frame (w : ProjectiveWeight) (i : SchemeChartIndex n) :
    (w.bundle n).frame i = w.pivot i := by
  change ∏ d, pivotFactor (chartFrame i).key d ^ w.exponent d = _
  rw [Fintype.prod_sum_type]
  have hu : (univ : Finset DirectionFactor) = {.zero,.pole,.one,.diagonal} := rfl
  simp [hu,exponent,pivot,baseKey,linesKey,minorKey,prod_zpow,mul_zpow,mul_assoc]

theorem ProjectiveWeight.bundle_regular (w : ProjectiveWeight) (s : FunctionField n) :
    (atlas n).Regular (w.bundle n).frame s ↔ RegularSection w s := by
  simp only [CartierAtlas.Regular,w.bundle_frame]
  rfl

theorem base_bundle_big (n : ℕ) [NeZero n] : (atlas n).BigBySections (baseWeight.bundle n).frame := by
  simp only [CartierAtlas.BigBySections,ProjectiveWeight.bundle_regular]
  exact base_big_by_ratios n

theorem Rational.chart_key (P : Rational n) (p : (atlas n).Lift P.toMorphism) :
    P.vector (chartFrame p.index).key ≠ 0 := by
  let i := p.index
  let k := (chartFrame i).key
  let y := Spec.map (CommRingCat.ofHom p.eval) rationalOrigin
  have he : chartMap i y = P.toMorphism rationalOrigin :=
    congrArg (fun f : rationalBase ⟶ scheme n => f rationalOrigin) p.over
  have hp := chartMap_pivot i y
  rw [he,P.toMorphism_apply] at hp
  change X k ∉ (Parametrization.point P.vector P.nz).asHomogeneousIdeal at hp
  rwa [point_mem_iff _ _ (isHomogeneous_X ℚ _),eval_X] at hp

theorem Rational.chart_pivotMap (P : Rational n) (p : (atlas n).Lift P.toMorphism) :
    Spec.map (CommRingCat.ofHom p.eval) ≫ Spec.map (CommRingCat.ofHom (chartPull p.index)) =
      P.pivotMap (chartFrame p.index).key (P.chart_key p) := by
  let i := p.index
  let k := (chartFrame i).key
  have he : Spec.map (CommRingCat.ofHom p.eval) ≫ chartMap i = P.toMorphism := p.over
  apply (cancel_mono ((ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι)).mp
  erw [Category.assoc,chartPull_ambient,← Category.assoc,he,P.pivotMap_ambient]

theorem Rational.chart_factor (P : Rational n) (p : (atlas n).Lift P.toMorphism) (d : Factor n) :
    (factorSystem d).vector p =
      P.factorFromPivot (chartFrame p.index).key (P.chart_key p) d := by
  funext c
  rw [Rational.factorFromPivot,← P.chart_pivotMap p,← Spec.map_comp,Spec.preimage_map]
  rfl

theorem ProjectiveWeight.bundle_height (w : ProjectiveWeight) (P : Rational n) :
    (w.bundle n).height P.toMorphism = w.height P := by
  let p := (atlas n).liftPoint P.toMorphism
  let k := (chartFrame p.index).key
  have hk := P.chart_key p
  rw [CartierAtlas.Presentation.height_on_chart _ p,← w.evaluatedHeight_eq P k hk]
  change ∑ d, (w.exponent d : ℝ) * Height.logHeight ((factorSystem d).vector p) = _
  have he (d : Factor n) : Height.logHeight ((factorSystem d).vector p) =
      (P.projectiveFactorFromPivot k hk d).logHeight := by
    rw [P.chart_factor p,Rational.projectiveFactorFromPivot,Projectivization.logHeight_mk]
  simp only [he,Fintype.sum_sum_type]
  have hu : (univ : Finset DirectionFactor) = {.zero,.pole,.one,.diagonal} := rfl
  simp [hu,exponent,evaluatedHeight,Finset.mul_sum,mul_add,add_assoc]

end Conductor.Diagonal.Graph
