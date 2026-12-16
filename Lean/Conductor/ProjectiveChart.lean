module

public import Conductor.ChartRing
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Evaluate degree-zero fractions on a polynomial chart whose pivot is 1.
This uses the homogeneous localization of Mathlib's Proj. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Parametrization

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ} {ι : Type}

abbrev DegreeZero (k : ι) :=
  Away (homogeneousSubmodule ι ℚ) (X k)

lemma pivot_mem (k : ι) : (X k : MvPolynomial ι ℚ) ∈ homogeneousSubmodule ι ℚ 1 :=
  isHomogeneous_X ℚ k

/-- Evaluating the pivot at 1 lets substitution extend to degree-zero fractions. -/
def fractionEval {R : Type} [CommRing R] (k : ι) (φ : MvPolynomial ι ℚ →+* R)
    (hk : φ (X k) = 1) : DegreeZero k →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away (X k : MvPolynomial ι ℚ))
    (g := φ) (X k) (hk ▸ isUnit_one)).comp
    (algebraMap (DegreeZero k) (Localization.Away (X k : MvPolynomial ι ℚ)))

theorem fractionEval_mk {R : Type} [CommRing R] (k : ι) (φ : MvPolynomial ι ℚ →+* R)
    (hk : φ (X k) = 1) (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    fractionEval k φ hk (Away.mk _ (pivot_mem k) d f (by simpa using hf)) = φ f := by
  simp only [fractionEval, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [hk]

def chartEval (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k = 1) :
    DegreeZero k →+* MvPolynomial (Fin n) ℚ :=
  fractionEval k (bind₁ F) (by simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, bind₁_X_right]
    using hk)

theorem chartEval_mk (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k = 1)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    chartEval F k hk (Away.mk (homogeneousSubmodule ι ℚ) (pivot_mem k) d f (by simpa using hf)) = bind₁ F f := by
  simp only [chartEval,fractionEval,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simp [bind₁_X_right,hk,RingHom.coe_coe]

theorem chartEval_surjective (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k = 1)
    (hF : Function.Surjective (bind₁ F)) :
    Function.Surjective (chartEval F k hk) := by
  intro f
  obtain ⟨g,rfl⟩ := hF f
  refine ⟨∑ d ∈ Finset.range (g.totalDegree+1),
    Away.mk (homogeneousSubmodule ι ℚ) (pivot_mem k) d (homogeneousComponent d g)
      (by simpa only [smul_eq_mul,mul_one] using
        homogeneousComponent_mem d g), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← sum_homogeneousComponent g, map_sum]
  -- Compare the summands using the chosen homogeneous numerator.
  apply Finset.sum_congr rfl
  intro d _
  exact chartEval_mk F k hk d _ (homogeneousComponent_isHomogeneous d g)

/-- The ambient chart is Mathlib's basic open of a degree-one element. -/
def ambientChartIso (k : ι) :
    (Proj.basicOpen (homogeneousSubmodule ι ℚ) (X k)).toScheme ≅
      Spec (CommRingCat.of (DegreeZero k)) :=
  Proj.basicOpenIsoSpec _ _ (pivot_mem k) Nat.zero_lt_one

theorem fraction_mem_chartPrime (k : ι)
    (x : (Proj.basicOpen (homogeneousSubmodule ι ℚ) (X k)).toScheme)
    (d : ℕ) (f : MvPolynomial ι ℚ) (hf : f.IsHomogeneous d) :
    Away.mk (homogeneousSubmodule ι ℚ) (pivot_mem k) d f (by simpa using hf) ∈
        (ambientChartIso k |>.hom x).asIdeal ↔
      f ∈ x.val.asHomogeneousIdeal := by
  unfold ambientChartIso
  rw [Proj.basicOpenIsoSpec_hom]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply _ x _

/-- The intersection with the graph in an ambient basic open is the
zero locus of the kernel of the degree-zero substitution map. -/
theorem chartPrime_iff (F : ι → MvPolynomial (Fin n) ℚ) (k : ι) (hk : F k = 1)
    (x : (Proj.basicOpen (homogeneousSubmodule ι ℚ) (X k)).toScheme) :
    x.val ∈ locus F ↔
      (ambientChartIso k |>.hom x) ∈ PrimeSpectrum.zeroLocus
        (RingHom.ker (chartEval F k hk) : Set (DegreeZero k)) := by
  constructor
  · intro hx z hz
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule ι ℚ) (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      have h := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using h
    have hz' := RingHom.mem_ker.mp (show _ ∈ RingHom.ker (chartEval F k hk) from hz)
    rw [chartEval_mk F k hk _ _ hhom] at hz'
    exact (fraction_mem_chartPrime k x d f hhom).mpr
      (hx (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hhom⟩ hz'))
  · intro hx f hf
    apply (mem_iff_homogeneousComponent_mem x.val.asHomogeneousIdeal.isHomogeneous f).mpr
    intro d
    have hhom := homogeneousComponent_isHomogeneous d f
    apply (fraction_mem_chartPrime k x d _ hhom).mp
    apply hx
    apply RingHom.mem_ker.mpr
    rw [chartEval_mk F k hk _ _ hhom]
    exact Ideal.toIdeal_homogeneousCore_le _ _ ((mem_iff_homogeneousComponent_mem
      (equations F).isHomogeneous f).mp hf d)

end Conductor.Diagonal.Parametrization
