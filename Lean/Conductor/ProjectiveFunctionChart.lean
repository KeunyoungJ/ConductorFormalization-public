module

public import Conductor.ProjectiveChart
public import Mathlib.RingTheory.Localization.FractionRing
import Conductor.GraphReduction

/-! The coordinate ring of any nonempty standard open of a projective
graph embeds in its parametrizing function field. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Parametrization

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type} {n : ℕ}

abbrev FunctionField (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℚ)

def polynomialInField (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] FunctionField n :=
  IsScalarTower.toAlgHom ℚ _ _

def functionCoordinates (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (i : ι) : FunctionField n :=
  (polynomialInField n (F k))⁻¹ * polynomialInField n (F i)

theorem functionCoordinates_pivot (F : ι → MvPolynomial (Fin n) ℚ) {k : ι} (hk : F k ≠ 0) :
    functionCoordinates F k k = 1 := by
  apply inv_mul_cancel₀
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk

def functionChartEval (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k ≠ 0) :
    DegreeZero k →+* FunctionField n :=
  fractionEval k (aeval (functionCoordinates F k)).toRingHom
    (by rw [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,functionCoordinates_pivot F hk])

theorem functionChartEval_mk (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k ≠ 0)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    functionChartEval F k hk (Away.mk _ (pivot_mem k) d f (by simpa using hf)) =
      (polynomialInField n (F k))⁻¹ ^ d * polynomialInField n (bind₁ F f) := by
  rw [functionChartEval, fractionEval_mk _ _ _ d f hf]
  change aeval (functionCoordinates F k) f = _
  rw [aeval_def, ← eval_map,show functionCoordinates F k =
    (polynomialInField n (F k))⁻¹ • (polynomialInField n ∘ F) from rfl,
    Diagonal.Graph.eval_scale (hf.map _), eval_map, ← aeval_def]
  have he : aeval (polynomialInField n ∘ F) = (polynomialInField n).comp (bind₁ F) := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,bind₁_X_right]
    rfl
  rw [he,AlgHom.comp_apply]

theorem functionChartEval_zero_iff (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k ≠ 0)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    functionChartEval F k hk (Away.mk _ (pivot_mem k) d f (by simpa using hf)) = 0 ↔
      f ∈ equations F := by
  have hn : polynomialInField n (F k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk
  rw [functionChartEval_mk F k hk d f hf, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hn))]
  change algebraMap _ (FunctionField n) (bind₁ F f) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact ⟨fun h => Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hf⟩ h,
    fun h => Ideal.toIdeal_homogeneousCore_le _ (RingHom.ker (bind₁ F)) h⟩

theorem functionChartPrime_iff (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k ≠ 0)
    (x : (Proj.basicOpen (homogeneousSubmodule ι ℚ) (X k)).toScheme) :
    x.val ∈ locus F ↔
      (ambientChartIso k |>.hom x) ∈ PrimeSpectrum.zeroLocus
        (RingHom.ker (functionChartEval F k hk) : Set (DegreeZero k)) := by
  constructor
  · intro hx z hz
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι ℚ) (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
    exact (fraction_mem_chartPrime k x d f hhom).mpr
      (hx ((functionChartEval_zero_iff F k hk d f hhom).mp (RingHom.mem_ker.mp hz)))
  · intro hx f hf
    apply (mem_iff_homogeneousComponent_mem x.val.asHomogeneousIdeal.isHomogeneous f).mpr
    intro d
    have hhom := homogeneousComponent_isHomogeneous d f
    exact (fraction_mem_chartPrime k x d _ hhom).mp
      (hx (RingHom.mem_ker.mpr ((functionChartEval_zero_iff F k hk d _ hhom).mpr
        ((mem_iff_homogeneousComponent_mem (equations F).isHomogeneous f).mp hf d))))

end Conductor.Diagonal.Parametrization
