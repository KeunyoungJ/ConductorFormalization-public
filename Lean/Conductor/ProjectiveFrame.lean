module

public import Conductor.ChartRing
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! A normalized vector at an arbitrary point of the projective spectrum.
Its entries are taken in the fraction field of the homogeneous prime
quotient. Polynomial identities on a normalized dense chart extend to
all points in that chart by homogenization. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Parametrization

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type} {n : ℕ}

theorem exists_pivot (q : Ambient ι) : ∃ k : ι, X k ∉ q.asHomogeneousIdeal := by
  by_contra! h
  apply q.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι ℚ)).toIdeal ≤
    q.asHomogeneousIdeal.toIdeal
  rw [HomogeneousIdeal.irrelevant_eq_span]
  apply Ideal.span_le.mpr
  simp only [Set.iUnion_subset_iff]
  intro d hd f hf
  have hspan : idealOfVars ι ℚ ≤ q.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  apply hspan
  rw [← pow_one (idealOfVars ι ℚ), mem_pow_idealOfVars_iff]
  intro i hi
  have hhom : f.IsHomogeneous d := hf
  rw [Finsupp.degree_eq_weight_one]
  exact (Nat.succ_le_of_lt hd).trans_eq (hhom (mem_support_iff.mp hi)).symm

abbrev pointField (q : Ambient ι) :=
  FractionRing (MvPolynomial ι ℚ ⧸ q.asHomogeneousIdeal.toIdeal)

def toPointField (q : Ambient ι) : MvPolynomial ι ℚ →ₐ[ℚ] pointField q :=
  (IsScalarTower.toAlgHom ℚ _ _).comp (Ideal.Quotient.mkₐ ℚ q.asHomogeneousIdeal.toIdeal)

theorem toPointField_eq_zero (q : Ambient ι) (f : MvPolynomial ι ℚ) :
    toPointField q f = 0 ↔ f ∈ q.asHomogeneousIdeal := by
  change algebraMap _ (pointField q) (Ideal.Quotient.mk q.asHomogeneousIdeal.toIdeal f) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  rfl

def coordinatesAt (q : Ambient ι) (k : ι) (i : ι) : pointField q :=
  (toPointField q (X k))⁻¹ * toPointField q (X i)

theorem coordinatesAt_pivot (q : Ambient ι) {k : ι} (hk : X k ∉ q.asHomogeneousIdeal) :
    coordinatesAt q k k = 1 := by
  unfold coordinatesAt
  exact inv_mul_cancel₀ (mt (toPointField_eq_zero q _).mp hk)

theorem coordinatesAt_ne_zero (q : Ambient ι) {k : ι} (hk : X k ∉ q.asHomogeneousIdeal)
    (i : ι) : coordinatesAt q k i ≠ 0 ↔ X i ∉ q.asHomogeneousIdeal := by
  have hn : (toPointField q (X k))⁻¹ ≠ 0 :=
    inv_ne_zero (mt (toPointField_eq_zero q _).mp hk)
  rw [coordinatesAt, mul_ne_zero_iff, and_iff_right hn]
  exact not_congr (toPointField_eq_zero q (X i))

theorem coordinatesAt_rebase (q : Ambient ι) {k l : ι}
    (hl : X l ∉ q.asHomogeneousIdeal) (m : ι) :
    coordinatesAt q l m * coordinatesAt q k l = coordinatesAt q k m := by
  let a := toPointField q (X k)
  let b := toPointField q (X l)
  let c := toPointField q (X m)
  have hb : b ≠ 0 := mt (toPointField_eq_zero q _).mp hl
  change b⁻¹ * c * (a⁻¹ * b) = a⁻¹ * c
  calc
    _ = (b⁻¹ * b) * (a⁻¹ * c) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hb,one_mul]

variable (F : ι → MvPolynomial (Fin n) ℚ)

/-- A polynomial identity in normalized coordinates is valid everywhere in
the chart if it holds at the generic point of the parametrization. -/
theorem coordinatesAt_identity (q : locus F) {k : ι} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (f : MvPolynomial ι ℚ)
    (h : ∀ x : Fin n → ℚ, value F x k ≠ 0 →
      eval ((value F x k)⁻¹ • value F x) f = 0) :
    aeval (coordinatesAt q.val k) f = 0 := by
  let d := f.totalDegree
  let g := ∑ j ∈ Finset.range (d+1), homogeneousComponent j f * X k ^ (d-j)
  have hg : g.IsHomogeneous d := by
    refine IsHomogeneous.sum _ _ _ fun j hj => ?_
    have hm := (homogeneousComponent_isHomogeneous j f).mul (isHomogeneous_X_pow k (d-j))
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at hm
  have hsub (R : Type) [CommRing R] (φ : MvPolynomial ι ℚ →+* R) (hs : φ (X k) = 1) :
      φ g = φ f := by
    unfold g
    simp only [map_sum,map_mul,map_pow,hs,one_pow,mul_one]
    rw [← map_sum,sum_homogeneousComponent]
  have hFk : F k ≠ 0 := by
    intro he
    apply hk
    apply q.property
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem
      ⟨1,isHomogeneous_X ℚ k⟩ (RingHom.mem_ker.mpr (by simpa using he))
  have hzero : bind₁ F g = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hFk
    apply MvPolynomial.funext
    intro x
    rw [map_mul,eval_subst,map_zero]
    by_cases hx : value F x k = 0
    · exact mul_eq_zero_of_left hx _
    · have he := hsub ℚ (eval ((value F x k)⁻¹ • value F x))
        (by simp [hx])
      rw [h x hx,Graph.eval_scale hg, mul_eq_zero] at he
      exact mul_eq_zero_of_right _ (he.resolve_left (pow_ne_zero _ (inv_ne_zero hx)))
  have hmem : g ∈ q.val.asHomogeneousIdeal :=
    q.property (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d,hg⟩ hzero)
  let ψ := (aeval (coordinatesAt q.val k) : MvPolynomial ι ℚ →ₐ[ℚ] pointField q.val)
  change ψ.toRingHom f = 0
  have hψ : ψ.toRingHom (X k) = 1 := by
    change aeval (coordinatesAt q.val k) (X k) = 1
    rw [aeval_X, coordinatesAt_pivot q.val hk]
  rw [← hsub _ ψ.toRingHom hψ]
  change aeval (coordinatesAt q.val k) g = 0
  rw [aeval_def, ← eval_map, show coordinatesAt q.val k =
    (toPointField q.val (X k))⁻¹ • (toPointField q.val ∘ X) from rfl,
    Graph.eval_scale (hg.map _), eval_map, ← aeval_def, ← aeval_unique]
  exact mul_eq_zero_of_right _ ((toPointField_eq_zero _ _).mpr hmem)

end Conductor.Diagonal.Parametrization
