module

public import Conductor.GraphScheme
public import Conductor.ProjectiveChart
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! Interpret a rational frame as an actual scheme-valued point. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory MvPolynomial Parametrization HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

abbrev rationalBase : Scheme := Spec (CommRingCat.of ℚ)

theorem eval_normalized (v : Index n → ℚ) (k : Index n) (hk : v k ≠ 0) :
    eval ((v k)⁻¹ • v) (X k) = 1 := by
  simp [hk]

/-- The usual normalized coordinate evaluation on an ambient projective chart. -/
def Rational.ambientMap (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0) :
    rationalBase ⟶ ambient n :=
  Spec.map (CommRingCat.ofHom
      (fractionEval k (eval ((P.vector k)⁻¹ • P.vector)) (eval_normalized _ _ hk))) ≫
    (ambientChartIso k).inv ≫ (Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k)).ι

theorem Rational.ambientMap_apply (P : Rational n) (k : Index n)
    (hk : P.vector k ≠ 0) (q : rationalBase) :
    P.ambientMap k hk q = P.point.val := by
  let x : (Proj.basicOpen (homogeneousSubmodule (Index n) ℚ) (X k)).toScheme :=
    ⟨P.point.val, by
      change X k ∉ (Parametrization.point P.vector P.nz).asHomogeneousIdeal
      rw [point_mem_iff _ _ (isHomogeneous_X ℚ _),eval_X]
      exact hk⟩
  let φ := fractionEval k (eval ((P.vector k)⁻¹ • P.vector)) (eval_normalized _ _ hk)
  have he : Spec.map (CommRingCat.ofHom φ) q = (ambientChartIso k).hom x := by
    apply PrimeSpectrum.ext
    ext z
    obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective (homogeneousSubmodule (Index n) ℚ)
      (pivot_mem k) z
    have hhom : f.IsHomogeneous d := by
      have h := (mem_homogeneousSubmodule _ _).mp hf
      simpa only [Nat.nsmul_eq_mul,mul_one] using h
    rw [fraction_mem_chartPrime k x d f hhom]
    change φ _ ∈ q.asIdeal ↔ f ∈ (Parametrization.point P.vector P.nz).asHomogeneousIdeal
    rw [point_mem_iff _ P.nz hhom]
    have hq : q.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top q.asIdeal with h | h
      · exact h
      · exact (q.isPrime.ne_top h).elim
    rw [hq, Ideal.mem_bot, fractionEval_mk k _ _ _ _ hhom, eval_scale hhom]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hk))
  simp only [Rational.ambientMap,Scheme.Hom.comp_apply, he]
  change ((ambientChartIso k).inv ((ambientChartIso k).hom x)).val = _
  rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id]
  rfl

theorem Rational.ker_le (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0) :
    (embedding n).ker ≤ (P.ambientMap k hk).ker := by
  let I := Scheme.IdealSheafData.vanishingIdeal (support n)
  change I.subschemeι.ker ≤ _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  change Scheme.IdealSheafData.vanishingIdeal (support n) ≤ _
  have he : (Scheme.IdealSheafData.vanishingIdeal (X := rationalBase) ⊤) = ⊥ := by
    rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot]
  rw [← Scheme.IdealSheafData.map_bot,← he,Scheme.IdealSheafData.map_vanishingIdeal]
  have h : TopologicalSpace.Closeds.closure
      (P.ambientMap k hk '' (⊤ : TopologicalSpace.Closeds rationalBase)) ≤ support n := by
    apply TopologicalSpace.Closeds.closure_le.mpr
    rintro _ ⟨q,_,rfl⟩
    exact (P.ambientMap_apply k hk q).symm ▸ P.mem
  exact Scheme.IdealSheafData.gc.monotone_u (show _ ≤ _ from h)

/-- Forget the chosen projective frame and get the represented rational point. -/
def Rational.toMorphism (P : Rational n) : rationalBase ⟶ scheme n := by
  let k := (Function.ne_iff.mp P.nz).choose
  have hk : P.vector k ≠ 0 := (Function.ne_iff.mp P.nz).choose_spec
  have := closedImmersion n
  exact IsClosedImmersion.lift (embedding n) (P.ambientMap k hk) (P.ker_le k hk)

theorem Rational.toMorphism_apply (P : Rational n) (q : rationalBase) :
    P.toMorphism q = P.point := by
  have := closedImmersion n
  apply (embedding n).isEmbedding.injective
  let k := (Function.ne_iff.mp P.nz).choose
  have hk : P.vector k ≠ 0 := (Function.ne_iff.mp P.nz).choose_spec
  have hm : P.toMorphism ≫ embedding n = P.ambientMap k hk :=
    IsClosedImmersion.lift_fac _ _ _
  exact (congrArg (fun f : rationalBase ⟶ ambient n => f q) hm).trans
    (P.ambientMap_apply k hk q)

theorem Rational.toMorphism_over (P : Rational n) :
    P.toMorphism ≫ toSpec n = 𝟙 rationalBase := by
  apply Spec.preimage_injective
  exact CommRingCat.hom_ext (RingHom.ext_rat _ _)

end Conductor.Diagonal.Graph
