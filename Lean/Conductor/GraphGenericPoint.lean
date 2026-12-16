module

public import Conductor.GraphDifferential

/-! The chart embeddings define the same morphism from the generic
field, including on the mixed charts. We compare the two Proj maps on
the basic open of the product of their pivots. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Parametrization

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι : Type} {n : ℕ}

private def unscaled (F : ι → MvPolynomial (Fin n) ℚ) :=
  ((polynomialInField n).comp (bind₁ F)).toRingHom

private def onProduct (F : ι → MvPolynomial (Fin n) ℚ) (x : MvPolynomial ι ℚ)
    (hx : unscaled F x ≠ 0) :
    Away (homogeneousSubmodule ι ℚ) x →+* FunctionField n :=
  (IsLocalization.Away.lift (S := Localization.Away x) x (g := unscaled F)
    (isUnit_iff_ne_zero.mpr hx)).comp (algebraMap _ (Localization.Away x))

private theorem onProduct_comp (F : ι → MvPolynomial (Fin n) ℚ) (k l : ι)
    (hk : F k ≠ 0) (x : MvPolynomial ι ℚ) (he : x = X k * X l)
    (hx : unscaled F x ≠ 0) :
    (onProduct F x hx).comp (awayMap _ (pivot_mem l) he) = functionChartEval F k hk := by
  ext1 z
  obtain ⟨d,f,hf,rfl⟩ := Away.mk_surjective _ (pivot_mem k) z
  have hhom : f.IsHomogeneous d := by
    simpa only [Nat.nsmul_eq_mul,mul_one] using (mem_homogeneousSubmodule _ _).mp hf
  rw [RingHom.comp_apply,awayMap_mk,functionChartEval_mk _ _ _ d f hhom]
  simp only [onProduct,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
    Away.val_mk,Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  have hk' := (map_ne_zero_iff (polynomialInField n) (IsFractionRing.injective _ _)).mpr hk
  simp only [unscaled,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,AlgHom.comp_apply,
    he,map_pow,map_mul,bind₁_X_right,mul_pow,inv_pow]
  field_simp

theorem functionChartEval_glues (F : ι → MvPolynomial (Fin n) ℚ) (k l : ι)
    (hk : F k ≠ 0) (hl : F l ≠ 0) :
    Spec.map (CommRingCat.ofHom (functionChartEval F k hk)) ≫
      Proj.awayι _ (X k) (pivot_mem k) Nat.zero_lt_one =
    Spec.map (CommRingCat.ofHom (functionChartEval F l hl)) ≫
      Proj.awayι _ (X l) (pivot_mem l) Nat.zero_lt_one := by
  have hx : unscaled F (X k * X l) ≠ 0 := by
    simp only [unscaled,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,AlgHom.comp_apply,map_mul,
      bind₁_X_right]
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hk)
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hl)
  rw [← onProduct_comp F k l hk _ rfl hx,← onProduct_comp F l k hl _ (mul_comm _ _) hx,
    CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,Spec.map_comp,Spec.map_comp,
    Category.assoc,Category.assoc,Proj.SpecMap_awayMap_awayι,Proj.SpecMap_awayMap_awayι]

end Conductor.Diagonal.Parametrization

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem chartEmbedding_glues (i j : SchemeChartIndex n) :
    Spec.map (CommRingCat.ofHom (chartEmbedding i)) ≫ chartMap i =
    Spec.map (CommRingCat.ofHom (chartEmbedding j)) ≫ chartMap j := by
  have : IsClosedImmersion (embedding n) := closedImmersion n
  have he (a : SchemeChartIndex n) : (chartEmbedding a).comp (chartPull a) =
      functionChartEval (parametrization n) (chartFrame a).key (chart_key_ne a) :=
    RingHom.ext (chartPull_embedding a).choose_spec.2
  apply (cancel_mono (embedding n)).mp
  rw [Category.assoc,Category.assoc,← chartPull_ambient,← chartPull_ambient,
    ← Category.assoc,← Category.assoc (Spec.map (CommRingCat.ofHom (chartEmbedding j))),
    ← Spec.map_comp,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp,he,he]
  exact functionChartEval_glues _ _ _ _ _

end Conductor.Diagonal.Graph
