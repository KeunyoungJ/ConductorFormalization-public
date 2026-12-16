module

public import Conductor.GraphFunctionField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Projective pivot factors in the common function field and the
normalization of each base frame. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

variable {n : ℕ}

def genericX (n : ℕ) (a : Fin n) : FunctionField n := polynomialInField n (X a)

def genericDirections (n : ℕ) : Directions n (FunctionField n) :=
  rawDirections (genericX n) (fun _ => 1)

def projectiveFactor (d : Factor n) (c : Coord n d) : FunctionField n :=
  factorValue (genericX n) (fun _ => 1) (genericDirections n) d c

def pivotFactor (k : Index n) (d : Factor n) : FunctionField n :=
  projectiveFactor d (pack k d)

def baseKey (k : Index n) := ∏ a, pivotFactor k (.inl a)
def linesKey (k : Index n) :=
  pivotFactor k (.inr .zero) * pivotFactor k (.inr .pole) * pivotFactor k (.inr .one)
def minorKey (k : Index n) := pivotFactor k (.inr .diagonal)

theorem generic_segre (k : Index n) :
    polynomialInField n (parametrization n k) =
      segre (genericX n) (fun _ => 1) (genericDirections n) k := by
  simp only [parametrization,affine,genericDirections,rawDirections_affine,genericX,segre,
    Directions.tensor,directions,lines,minors,sections,map_prod,map_mul,map_sub,map_one,
    apply_ite (polynomialInField n)]

theorem generic_product (k : Index n) :
    polynomialInField n (parametrization n k) = ∏ d, pivotFactor k d := by
  rw [generic_segre]
  exact segre_factor _ _ _ (pack k)

theorem generic_keys (k : Index n) :
    polynomialInField n (parametrization n k) = baseKey k * (linesKey k * minorKey k) :=
  generic_segre k

theorem generic_ne (i : SchemeChartIndex n) :
    polynomialInField n (parametrization n (chartFrame i).key) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (chart_key_ne i)

theorem key_ne (i : SchemeChartIndex n) :
    baseKey (chartFrame i).key ≠ 0 ∧ linesKey (chartFrame i).key ≠ 0 ∧
      minorKey (chartFrame i).key ≠ 0 := by
  simpa only [generic_keys,mul_ne_zero_iff] using generic_ne i

theorem pivotFactor_ne (i : SchemeChartIndex n) (d : Factor n) :
    pivotFactor (chartFrame i).key d ≠ 0 := by
  have h := generic_ne i
  rw [generic_product] at h
  exact prod_ne_zero_iff.mp h d (mem_univ _)

def chartFactor (i : SchemeChartIndex n) (d : Factor n) (c : Coord n d) : ChartRing i :=
  chartPull i (degreeZeroCoordinate (chartFrame i).key (substitute (chartFrame i).key d c))

theorem chartFactor_ratio (i : SchemeChartIndex n) (d : Factor n) (c : Coord n d) :
    chartEmbedding i (chartFactor i d c) =
      projectiveFactor d c / pivotFactor (chartFrame i).key d := by
  rw [chartFactor,chartEmbedding_coordinate,functionCoordinates,eq_div_iff (pivotFactor_ne i d),
    generic_segre,generic_segre,mul_assoc]
  have h := generic_ne i
  rw [generic_segre] at h
  rw [pivotFactor,projectiveFactor,projectiveFactor,segre_replace,← mul_assoc,inv_mul_cancel₀ h,one_mul]

def chartValue (i : SchemeChartIndex n) : BaseRing n →+* FunctionField n :=
  (chartEmbedding i).comp (algebraMap _ (ChartRing i))

def baseScale (i : SchemeChartIndex n) (a : Fin n) : FunctionField n :=
  chartValue i ((chartFrame i).b a)

theorem chartValue_base (i : SchemeChartIndex n) (a : Fin n) (c : Bool) :
    chartValue i (if c then (chartFrame i).a a else (chartFrame i).b a) =
      (if c then genericX n a else 1) / pivotFactor (chartFrame i).key (.inl a) := by
  rw [chartValue,RingHom.comp_apply,← chartPull_base]
  exact chartFactor_ratio i (.inl a) c

theorem baseScale_ne (i : SchemeChartIndex n) (a : Fin n) : baseScale i a ≠ 0 := by
  change chartValue i (if false then (chartFrame i).a a else (chartFrame i).b a) ≠ 0
  rw [chartValue_base]
  exact div_ne_zero one_ne_zero (pivotFactor_ne _ _)

theorem baseScale_prod (i : SchemeChartIndex n) :
    ∏ a, baseScale i a = (baseKey (chartFrame i).key)⁻¹ := by
  rw [baseKey,← prod_inv_distrib]
  apply prod_congr rfl
  intro a _
  simpa only [Bool.false_eq_true,↓reduceIte,one_div,baseScale] using chartValue_base i a false

theorem chartValue_numerators (i : SchemeChartIndex n) :
    chartValue i ∘ (chartFrame i).a = baseScale i * genericX n := by
  funext a
  have h := chartValue_base i a true
  have h' := chartValue_base i a false
  simp only [Bool.false_eq_true,↓reduceIte,div_eq_mul_inv,one_mul] at h h'
  rw [Function.comp_apply,h,Pi.mul_apply,baseScale,h',mul_comm]

theorem genericX_ratio (i : SchemeChartIndex n) (a : Fin n) :
    genericX n a = chartValue i ((chartFrame i).a a) / chartValue i ((chartFrame i).b a) := by
  apply (eq_div_iff (baseScale_ne i a)).mpr
  rw [mul_comm]
  exact (congrFun (chartValue_numerators i) a).symm

theorem chartValue_marks (i : SchemeChartIndex n) :
    chartValue i (chartFrame i).marks =
      (baseKey (chartFrame i).key)⁻¹ ^ 3 * ∏ a, genericX n a * (genericX n a - 1) := by
  rw [BaseFrame.marks,map_prod,← baseScale_prod,← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  have ha : chartValue i ((chartFrame i).a a) = baseScale i a * genericX n a :=
    congrFun (chartValue_numerators i) a
  rw [map_mul,map_mul,map_sub,ha]
  unfold baseScale
  ring

theorem chartValue_direction (i : SchemeChartIndex n) (d : DirectionFactor) :
    chartValue i (selectDirection (rawDirections (chartFrame i).a (chartFrame i).b)
      d (pack (chartFrame i).key (.inr d))) =
    (baseKey (chartFrame i).key)⁻¹ * pivotFactor (chartFrame i).key (.inr d) := by
  let c := pack (chartFrame i).key (.inr d)
  have hb : chartValue i ∘ (chartFrame i).b = baseScale i * (fun _ => 1) := by
    funext a
    rw [Pi.mul_apply,mul_one]
    rfl
  have he : chartValue i (selectDirection (rawDirections (chartFrame i).a (chartFrame i).b) d c) =
      selectDirection (rawDirections (chartValue i ∘ (chartFrame i).a)
        (chartValue i ∘ (chartFrame i).b)) d c := by
    cases d <;> simp only [selectDirection,factorValue,rawDirections,padding,Function.comp_apply,
      map_prod,map_mul,map_sub,apply_ite (chartValue i)]
  rw [he,chartValue_numerators,hb,rawDirections_scale,baseScale_prod]
  cases d <;> rfl

theorem chartValue_lines (i : SchemeChartIndex n) :
    chartValue i (chartFrame i).linesPivot =
      (baseKey (chartFrame i).key)⁻¹ ^ 3 * linesKey (chartFrame i).key := by
  let F := chartFrame i
  let v := rawDirections F.a F.b
  let u := (baseKey F.key)⁻¹
  have hz : chartValue i (v.zero F.key.2.1) = u * pivotFactor F.key (.inr .zero) :=
    chartValue_direction i .zero
  have hp : chartValue i (v.pole F.key.2.2.1) = u * pivotFactor F.key (.inr .pole) :=
    chartValue_direction i .pole
  have ho : chartValue i (v.one F.key.2.2.2.1) = u * pivotFactor F.key (.inr .one) :=
    chartValue_direction i .one
  change chartValue i (v.zero F.key.2.1 * v.pole F.key.2.2.1 * v.one F.key.2.2.2.1) =
    u ^ 3 * linesKey F.key
  rw [map_mul,map_mul,hz,hp,ho,linesKey]
  ring

theorem chartValue_minor (i : SchemeChartIndex n) :
    chartValue i (chartFrame i).minorPivot =
      (baseKey (chartFrame i).key)⁻¹ * minorKey (chartFrame i).key :=
  chartValue_direction i .diagonal

end Conductor.Diagonal.Graph
