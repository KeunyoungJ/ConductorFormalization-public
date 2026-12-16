module

public import Conductor.GraphLogCanonical
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! Interpret the chart determinant as the coefficient of the rational
top differential in the basis of Kähler differentials of the chart
coordinates. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Algebra Module Finset MvPolynomial KaehlerDifferential Parametrization
open scoped TensorProduct

variable {n : ℕ}

theorem chartValue_injective (i : SchemeChartIndex n) : Function.Injective (chartValue i) :=
  (chartEmbedding_injective i).comp (IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartDenominator_ne i)))

theorem chartValue_fraction (i : SchemeChartIndex n) :
    let := (chartValue i).toAlgebra
    IsFractionRing (BaseRing n) (FunctionField n) := by
  let f : FunctionField n →+* FunctionField n := IsFractionRing.lift (chartValue_injective i)
  have hf (g : BaseRing n) : f (algebraMap (BaseRing n) (FunctionField n) g) = chartValue i g :=
    IsFractionRing.lift_algebraMap (chartValue_injective i) g
  have ht : f.fieldRange = ⊤ := by
    apply chartEmbedding_generates i
    intro g
    obtain ⟨q,t,rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (chartDenominator i)) g
    have ht : chartValue i t.val ≠ 0 := by
      obtain ⟨m,hm⟩ := t.property
      exact (map_ne_zero_iff _ (chartValue_injective i)).mpr (hm ▸ pow_ne_zero m (chartDenominator_ne i))
    have he : chartEmbedding i (IsLocalization.mk' _ q t) =
        chartValue i q / chartValue i t.val := by
      apply (eq_div_iff ht).mpr
      change chartEmbedding i _ * chartEmbedding i (algebraMap (BaseRing n) (ChartRing i) t.val) =
        chartEmbedding i (algebraMap (BaseRing n) (ChartRing i) q)
      rw [← map_mul,IsLocalization.mk'_spec]
    rw [he,← hf,← hf,← map_div₀]
    exact RingHom.mem_fieldRange.mpr ⟨_,rfl⟩
  have hs : Function.Surjective f := fun z => RingHom.mem_fieldRange.mp (by rw [ht]; trivial)
  have hz (z : FunctionField n) :
      ∃ p q : BaseRing n, q ∈ nonZeroDivisors (BaseRing n) ∧ chartValue i p / chartValue i q = z := by
    obtain ⟨w,rfl⟩ := hs z
    obtain ⟨p,q,hq,hw⟩ := IsFractionRing.div_surjective (BaseRing n) w
    refine ⟨p,q,hq,?_⟩
    rw [← hf,← hf,← map_div₀,hw]
  let := (chartValue i).toAlgebra
  apply (isLocalization_iff _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro q
    exact isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (chartValue_injective i)).mpr (nonZeroDivisors.ne_zero q.property))
  · intro z
    obtain ⟨p,q,hq,he⟩ := hz z
    refine ⟨⟨p,⟨q,hq⟩⟩,?_⟩
    exact ((div_eq_iff ((map_ne_zero_iff _ (chartValue_injective i)).mpr (nonZeroDivisors.ne_zero hq))).mp he).symm
  · intro x y hxy
    exact ⟨1,by simpa only [Submonoid.coe_one,one_mul] using chartValue_injective i hxy⟩

def localizedDifferentialBasis (n : ℕ) (T : Type) [CommRing T]
    [Algebra ℚ T] [Algebra (BaseRing n) T] [IsScalarTower ℚ (BaseRing n) T]
    [FormallyEtale (BaseRing n) T] :
    Basis (Fin n) T Ω[T⁄ℚ] :=
  ((mvPolynomialBasis ℚ (Fin n)).baseChange T).map
    (tensorKaehlerEquivOfFormallyEtale ℚ (BaseRing n) T)

private theorem localizedDifferentialBasis_repr {T : Type} [CommRing T]
    [Algebra ℚ T] [Algebra (BaseRing n) T] [IsScalarTower ℚ (BaseRing n) T]
    [FormallyEtale (BaseRing n) T] (g : BaseRing n) (j : Fin n) :
    (localizedDifferentialBasis n T).repr (D ℚ T (algebraMap (BaseRing n) T g)) j =
      algebraMap (BaseRing n) T (pderiv j g) := by
  rw [localizedDifferentialBasis,Basis.map_repr,LinearEquiv.trans_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,Basis.baseChange_repr_tmul,
    mvPolynomialBasis_repr_apply,Algebra.smul_def,mul_one]

theorem chartValue_tower (i : SchemeChartIndex n) :
    @IsScalarTower ℚ (BaseRing n) (FunctionField n) _
      (chartValue i).toAlgebra.toSMul (inferInstance : Algebra ℚ (FunctionField n)).toSMul :=
  @IsScalarTower.of_algebraMap_eq' ℚ (BaseRing n) (FunctionField n) _ _ _ _
    (chartValue i).toAlgebra _ (RingHom.ext_rat _ _)

theorem chartValue_formallyEtale (i : SchemeChartIndex n) :
    @FormallyEtale (BaseRing n) (FunctionField n) _ _ (chartValue i).toAlgebra := by
  let := (chartValue i).toAlgebra
  let : @IsFractionRing (BaseRing n) _ (FunctionField n) _ (chartValue i).toAlgebra :=
    chartValue_fraction i
  exact FormallyEtale.of_isLocalization (nonZeroDivisors (BaseRing n))

/-- Basis of the generic cotangent space from the specified affine chart.
The fraction field uses its fixed Q-algebra structure. -/
def chartDifferentialBasis (i : SchemeChartIndex n) :
    Basis (Fin n) (FunctionField n) Ω[FunctionField n⁄ℚ] :=
  @localizedDifferentialBasis n (FunctionField n) _ _ (chartValue i).toAlgebra
    (chartValue_tower i) (chartValue_formallyEtale i)

theorem chartDifferentialBasis_repr (i : SchemeChartIndex n) (g : BaseRing n) (j : Fin n) :
    (chartDifferentialBasis i).repr (D ℚ (FunctionField n) (chartValue i g)) j =
      chartValue i (pderiv j g) :=
  @localizedDifferentialBasis_repr n (FunctionField n) _ _ (chartValue i).toAlgebra
    (chartValue_tower i) (chartValue_formallyEtale i) g j

theorem chartDifferentialBasis_repr_genericX (i : SchemeChartIndex n) (a j : Fin n) :
    (chartDifferentialBasis i).repr (D ℚ (FunctionField n) (genericX n a)) j =
      (baseScale i a)⁻¹ ^ 2 * chartValue i ((chartFrame i).differential a j) := by
  rw [genericX_ratio i a,Derivation.leibniz_div,map_smul,map_sub,map_smul,map_smul,
    Finsupp.smul_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    chartDifferentialBasis_repr,chartDifferentialBasis_repr]
  rw [BaseFrame.differential,Matrix.of_apply,map_sub,map_mul,map_mul]
  rfl

/-- The rational volume form in the affine coordinates of the base. -/
def genericVolume (n : ℕ) : ⋀[FunctionField n]^n Ω[FunctionField n⁄ℚ] :=
  exteriorPower.ιMulti _ _ (D ℚ (FunctionField n) ∘ genericX n)

/-- Read the coefficient of a rational top differential using the wedge
of the affine chart's coordinate differentials as generator. -/
def chartVolumeCoordinate (i : SchemeChartIndex n) :
    (⋀[FunctionField n]^n Ω[FunctionField n⁄ℚ]) →ₗ[FunctionField n] FunctionField n :=
  exteriorPower.alternatingMapLinearEquiv (chartDifferentialBasis i).det

@[simp]
theorem chartVolumeCoordinate_basis (i : SchemeChartIndex n) :
    chartVolumeCoordinate i (exteriorPower.ιMulti _ _ (chartDifferentialBasis i)) = 1 := by
  unfold chartVolumeCoordinate
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Basis.det_self]

theorem chartVolumeCoordinate_genericVolume (i : SchemeChartIndex n) :
    chartVolumeCoordinate i (genericVolume n) = volumeCoefficient i := by
  rw [chartVolumeCoordinate,genericVolume,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Basis.det_apply]
  let M := ((chartFrame i).differential.map (chartValue i)).transpose
  have hM : (chartDifferentialBasis i).toMatrix (D ℚ (FunctionField n) ∘ genericX n) =
      Matrix.of (fun a b => (baseScale i b)⁻¹ ^ 2 * M a b) := by
    apply Matrix.ext
    intro a b
    rw [Basis.toMatrix_apply,Function.comp_apply,chartDifferentialBasis_repr_genericX]
    rfl
  rw [hM,Matrix.det_mul_row]
  change (∏ a, (baseScale i a)⁻¹ ^ 2) *
    ((chartFrame i).differential.map (chartValue i)).transpose.det = _
  rw [Matrix.det_transpose,prod_pow,prod_inv_distrib]
  change (∏ a, baseScale i a)⁻¹ ^ 2 *
    ((chartValue i).mapMatrix (chartFrame i).differential).det = _
  rw [← RingHom.map_det,volumeCoefficient,div_eq_mul_inv,inv_pow,mul_comm]

theorem genericVolume_eq_smul_chartBasis (i : SchemeChartIndex n) :
    genericVolume n = volumeCoefficient i • exteriorPower.ιMulti _ _ (chartDifferentialBasis i) := by
  let b := chartDifferentialBasis i
  let K := FunctionField n
  let M := ⋀[K]^n Ω[K⁄ℚ]
  let v : M := exteriorPower.ιMulti _ _ b
  let l : M →ₗ[K] M := (LinearMap.id (R := K) (M := K)).smulRight v ∘ₗ chartVolumeCoordinate i
  have hl : l = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    apply Basis.ext_alternating b
    intro σ hσ
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    change (l.compAlternatingMap (exteriorPower.ιMulti K n)) (b ∘ e) =
      (LinearMap.id.compAlternatingMap (exteriorPower.ιMulti K n)) (b ∘ e)
    rw [AlternatingMap.map_perm,AlternatingMap.map_perm]
    congr 1
    change chartVolumeCoordinate i v • v = v
    rw [show v = exteriorPower.ιMulti K n (chartDifferentialBasis i) from rfl,
      chartVolumeCoordinate_basis,one_smul]
  have he : l (genericVolume n) = genericVolume n := DFunLike.congr_fun hl _
  change chartVolumeCoordinate i (genericVolume n) • v = genericVolume n at he
  rw [chartVolumeCoordinate_genericVolume] at he
  exact he.symm

theorem localizedDifferentialBasis_apply {T : Type} [CommRing T]
    [Algebra ℚ T] [Algebra (BaseRing n) T] [IsScalarTower ℚ (BaseRing n) T]
    [FormallyEtale (BaseRing n) T] (a : Fin n) :
    localizedDifferentialBasis n T a = D ℚ T (algebraMap (BaseRing n) T (X a)) := by
  rw [localizedDifferentialBasis,Basis.map_apply,Basis.baseChange_apply,
    tensorKaehlerEquivOfFormallyEtale_apply,mapBaseChange_tmul,one_smul,
    mvPolynomialBasis_apply,map_D]

/-- A regular basis of differentials on the affine open of the graph. -/
def regularDifferentialBasis (i : SchemeChartIndex n) :
    Basis (Fin n) (ChartRing i) Ω[ChartRing i⁄ℚ] := by
  letI : FormallyEtale (BaseRing n) (ChartRing i) :=
    FormallyEtale.of_isLocalization (Submonoid.powers (chartDenominator i))
  exact localizedDifferentialBasis n (ChartRing i)

theorem regularDifferentialBasis_apply (i : SchemeChartIndex n) (a : Fin n) :
    regularDifferentialBasis i a =
      D ℚ (ChartRing i) (algebraMap (BaseRing n) (ChartRing i) (X a)) :=
  localizedDifferentialBasis_apply a

theorem chartDifferentialBasis_apply (i : SchemeChartIndex n) (a : Fin n) :
    chartDifferentialBasis i a = D ℚ (FunctionField n) (chartValue i (X a)) :=
  @localizedDifferentialBasis_apply n (FunctionField n) _ _ (chartValue i).toAlgebra
    (chartValue_tower i) (chartValue_formallyEtale i) a

theorem chartDifferentialBasis_fromRegular (i : SchemeChartIndex n) (a : Fin n) :
    let := (chartEmbedding i).toAlgebra
    let := @IsScalarTower.of_algebraMap_eq' ℚ (ChartRing i) (FunctionField n) _ _ _ _
      (chartEmbedding i).toAlgebra _ (RingHom.ext_rat _ _)
    KaehlerDifferential.map ℚ ℚ (ChartRing i) (FunctionField n) (regularDifferentialBasis i a) =
      chartDifferentialBasis i a := by
  intro A T
  rw [regularDifferentialBasis_apply,chartDifferentialBasis_apply,map_D]
  rfl

/-- The logarithmic form obtained by dividing the affine volume form by
the product of the marked linear factors. -/
def genericLogVolume (n : ℕ) : ⋀[FunctionField n]^n Ω[FunctionField n⁄ℚ] :=
  (genericMarks n)⁻¹ • genericVolume n

theorem canonical_differential_presentation (hn : 2 ≤ n) :
    Presents (canonicalWeight n) (fun i => chartVolumeCoordinate i (genericVolume n)) 1 := by
  simpa only [chartVolumeCoordinate_genericVolume] using canonical_presentation hn

/-- The log volume form multiplied by a local equation of the reduced
boundary presents the same divisor class as the given projective weight. -/
theorem log_differential_presentation (hn : 2 ≤ n) :
    Presents (logWeight n) (fun i => chartVolumeCoordinate i (genericLogVolume n) *
      reducedCoefficient i) 1 := by
  refine ⟨one_ne_zero,fun i => ?_⟩
  obtain ⟨u,hu⟩ := (log_presentation hn).2 i
  change volumeCoefficient i * reducedCoefficient i * (logWeight n).pivot i *
    chartEmbedding i u = genericMarks n at hu
  refine ⟨u,?_⟩
  dsimp only [genericLogVolume]
  rw [map_smul,chartVolumeCoordinate_genericVolume]
  change ((genericMarks n)⁻¹ * volumeCoefficient i) * reducedCoefficient i *
    (logWeight n).pivot i * chartEmbedding i u = 1
  calc
    _ = (genericMarks n)⁻¹ * (volumeCoefficient i * reducedCoefficient i *
        (logWeight n).pivot i * chartEmbedding i u) := by ac_rfl
    _ = 1 := by rw [hu,inv_mul_cancel₀ (genericMarks_ne n)]

/-- Change of regular generators of the top differential on two
charts, computed in their common function field. -/
theorem chartBasis_transition (i j : SchemeChartIndex n) :
    volumeCoefficient i = volumeCoefficient j *
      (chartDifferentialBasis i).det (chartDifferentialBasis j) := by
  have h := congrArg (chartVolumeCoordinate i) (genericVolume_eq_smul_chartBasis j)
  rw [chartVolumeCoordinate_genericVolume,map_smul] at h
  change volumeCoefficient i = volumeCoefficient j *
    chartVolumeCoordinate i (exteriorPower.ιMulti _ _ (chartDifferentialBasis j)) at h
  rwa [chartVolumeCoordinate,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at h

/-- The change of canonical generators agrees with the projective
transition up to the ratio of units on the two original charts. -/
theorem canonical_transition (hn : 2 ≤ n) (i j : SchemeChartIndex n) :
    ∃ (u : (ChartRing i)ˣ) (v : (ChartRing j)ˣ),
      (chartDifferentialBasis i).det (chartDifferentialBasis j) =
        transitionEmbedding i j ((canonicalWeight n).transition i j) *
          (chartEmbedding j v / chartEmbedding i u) := by
  let w := canonicalWeight n
  obtain ⟨u,hu⟩ := (canonical_presentation hn).2 i
  obtain ⟨v,hv⟩ := (canonical_presentation hn).2 j
  change volumeCoefficient i * w.pivot i * chartEmbedding i u = 1 at hu
  change volumeCoefficient j * w.pivot j * chartEmbedding j v = 1 at hv
  have hu0 := (IsUnit.map (chartEmbedding i) u.isUnit).ne_zero
  have hvolj : volumeCoefficient j ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at hv
    exact zero_ne_one hv
  refine ⟨u,v,?_⟩
  rw [ProjectiveWeight.transition_value]
  change (chartDifferentialBasis i).det (chartDifferentialBasis j) =
    w.pivot j / w.pivot i * (chartEmbedding j v / chartEmbedding i u)
  have hden := mul_ne_zero (w.pivot_ne i) hu0
  apply mul_right_cancel₀ hden
  apply mul_left_cancel₀ hvolj
  have h₁ : volumeCoefficient j * ((chartDifferentialBasis i).det (chartDifferentialBasis j) *
      (w.pivot i * chartEmbedding i u)) = 1 := by
    rw [← mul_assoc,← chartBasis_transition,← mul_assoc,hu]
  have h₂ : volumeCoefficient j * (w.pivot j / w.pivot i *
      (chartEmbedding j v / chartEmbedding i u) * (w.pivot i * chartEmbedding i u)) = 1 := by
    rw [div_mul_div_comm,div_mul_cancel₀ _ hden,← mul_assoc,hv]
  exact h₁.trans h₂.symm

end Conductor.Diagonal.Graph
