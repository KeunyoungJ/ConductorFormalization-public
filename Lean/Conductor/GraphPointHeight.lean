module

public import Conductor.GraphLogCanonical
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Projective heights from the affine coordinate evaluations of the
scheme-valued point, with any nonvanishing Segre coordinate as pivot. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry CategoryTheory MvPolynomial Parametrization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {n : ℕ}

theorem ratFieldHom_ext {K : Type} [Field K] (f g : K →+* ℚ) :
    f = g := by
  ext1 x
  have hx : ((g x : ℚ) : K) = x := g.injective (map_ratCast g _)
  calc
    f x = f ((g x : ℚ) : K) := congrArg f hx.symm
    _ = g x := map_ratCast f _

theorem ratPoint_ext {Y : Scheme.{0}} {f g : rationalBase ⟶ Y}
    (h : f (IsLocalRing.closedPoint ℚ) = g (IsLocalRing.closedPoint ℚ)) : f = g := by
  apply (Scheme.SpecToEquivOfField ℚ Y).injective
  apply Scheme.SpecToEquivOfField_eq_iff.mpr
  exact ⟨h,CommRingCat.hom_ext (ratFieldHom_ext _ _)⟩

theorem Rational.toMorphism_ambient (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0) :
    P.toMorphism ≫ embedding n = P.ambientMap k hk := by
  apply ratPoint_ext
  let q : rationalBase := IsLocalRing.closedPoint ℚ
  change (embedding n) (P.toMorphism q) = P.ambientMap k hk q
  rw [P.toMorphism_apply,P.ambientMap_apply]
  rfl

def Rational.pivotMap (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0) :
    rationalBase ⟶ Spec (CommRingCat.of (DegreeZero k)) :=
  Spec.map (CommRingCat.ofHom
    (fractionEval k (eval ((P.vector k)⁻¹ • P.vector)) (eval_normalized _ _ hk)))

theorem Rational.pivotMap_ambient (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0) :
    P.pivotMap k hk ≫ (ambientChartIso k).inv ≫ (ambientPivotOpen k).1.ι =
      P.toMorphism ≫ embedding n :=
  (P.toMorphism_ambient k hk).symm

theorem Rational.pivotMap_eval (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (l : Index n) :
    (Spec.preimage (P.pivotMap k hk)).hom (degreeZeroCoordinate k l) =
      (P.vector k)⁻¹ * P.vector l := by
  rw [pivotMap,Spec.preimage_map]
  change fractionEval k (eval ((P.vector k)⁻¹ • P.vector)) (eval_normalized _ _ hk)
    (degreeZeroCoordinate k l) = _
  rw [degreeZeroCoordinate,fractionEval_mk _ _ _ 1 _ (isHomogeneous_X _ _),eval_X]
  rfl

def Rational.factorVector (P : Rational n) (d : Factor n) : Coord n d → ℚ :=
  factorValue (fun i => (P.base i).getD 1) (fun i => if (P.base i).isSome then 1 else 0)
    P.dirs d

theorem Rational.factorVector_pivot_ne (P : Rational n) {k : Index n} (hk : P.vector k ≠ 0)
    (d : Factor n) : P.factorVector d (pack k d) ≠ 0 := by
  have he : P.vector k = ∏ d, P.factorVector d (pack k d) := by
    simpa only [unpack_pack,Frame.vector,factorVector] using segre_factor _ _ P.dirs (pack k)
  rw [he] at hk
  exact Finset.prod_ne_zero_iff.mp hk d (Finset.mem_univ _)

def Rational.factorFromPivot (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (d : Factor n) (c : Coord n d) : ℚ :=
  (Spec.preimage (P.pivotMap k hk)).hom (degreeZeroCoordinate k (substitute k d c))

theorem Rational.factorFromPivot_eq (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (d : Factor n) :
    P.factorFromPivot k hk d = (P.factorVector d (pack k d))⁻¹ • P.factorVector d := by
  funext c
  unfold factorFromPivot
  rw [P.pivotMap_eval]
  have h := segre_replace (fun i => (P.base i).getD 1)
    (fun i => if (P.base i).isSome then 1 else 0) P.dirs k d c
  change P.vector (substitute k d c) * P.factorVector d (pack k d) =
    P.vector k * P.factorVector d c at h
  change _ = (P.factorVector d (pack k d))⁻¹ * P.factorVector d c
  calc
    _ = (P.vector k)⁻¹ * (P.vector (substitute k d c) * P.factorVector d (pack k d)) *
        (P.factorVector d (pack k d))⁻¹ := by
          rw [mul_assoc,mul_assoc,mul_inv_cancel₀ (P.factorVector_pivot_ne hk d),mul_one]
    _ = _ := by rw [h,← mul_assoc, inv_mul_cancel₀ hk,one_mul,mul_comm]

theorem Rational.factorFromPivot_ne (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (d : Factor n) : P.factorFromPivot k hk d ≠ 0 := by
  intro h
  have he := congrFun h (pack k d)
  simp only [P.factorFromPivot_eq,Pi.smul_apply,smul_eq_mul,
    inv_mul_cancel₀ (P.factorVector_pivot_ne hk d),Pi.zero_apply,one_ne_zero] at he

instance finiteCoord (d : Factor n) : Finite (Coord n d) := by
  rcases d with a | (_ | _ | _ | _)
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite (LineIndex n))
  · exact inferInstanceAs (Finite (LineIndex n))
  · exact inferInstanceAs (Finite (LineIndex n))
  · exact inferInstanceAs (Finite (MinorIndex n))

def Rational.projectiveFactorFromPivot (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (d : Factor n) : Projectivization ℚ (Coord n d → ℚ) :=
  Projectivization.mk ℚ _ (P.factorFromPivot_ne k hk d)

theorem Rational.projectiveFactorFromPivot_eq (P : Rational n) {k l : Index n}
    (hk : P.vector k ≠ 0) (hl : P.vector l ≠ 0) (d : Factor n) :
    P.projectiveFactorFromPivot k hk d = P.projectiveFactorFromPivot l hl d := by
  have hv : P.factorVector d ≠ 0 :=
    fun h => P.factorVector_pivot_ne hk d (congrFun h (pack k d))
  have he (m : Index n) (hm : P.vector m ≠ 0) :
      P.projectiveFactorFromPivot m hm d = Projectivization.mk ℚ _ hv :=
    (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨_,(P.factorFromPivot_eq m hm d).symm⟩
  exact (he k hk).trans (he l hl).symm

theorem Rational.projectiveFactorHeight (P : Rational n) (k : Index n) (hk : P.vector k ≠ 0)
    (d : Factor n) :
    (P.projectiveFactorFromPivot k hk d).logHeight = Height.logHeight (P.factorVector d) := by
  rw [projectiveFactorFromPivot,Projectivization.logHeight_mk,P.factorFromPivot_eq,
    Height.logHeight_smul_eq_logHeight _ (inv_ne_zero (P.factorVector_pivot_ne hk d))]

theorem Rational.baseFactorHeight (P : Rational n) (i : Fin n) :
    Height.logHeight (P.factorVector (.inl i)) = Height.logHeight₁ ((P.base i).getD 0) := by
  let e : Fin 2 ≃ Bool := ⟨fun j => j == 0,fun b => if b then 0 else 1,
    by intro j; fin_cases j <;> decide,by intro b; cases b <;> decide⟩
  rw [← Height.logHeight_comp_equiv e (P.factorVector (.inl i))]
  change Height.logHeight (P.factorVector (.inl i) ∘ e) = _
  cases h : P.base i with
  | none =>
    have hv : P.factorVector (.inl i) ∘ e = (![1,0] : Fin 2 → ℚ) := by
      funext j
      fin_cases j <;> simp [e,factorVector,factorValue,h]
    rw [hv,← Height.logHeight₁_div_eq_logHeight]
    simp
  | some x =>
    have hv : P.factorVector (.inl i) ∘ e = ![x,1] := by
      funext j
      fin_cases j <;> simp [e,factorVector,factorValue,h]
    rw [hv,← Height.logHeight₁_eq_logHeight]
    simp

theorem ProjectiveWeight.height_fromPivot (w : ProjectiveWeight) (P : Rational n)
    (k : Index n) (hk : P.vector k ≠ 0) :
    w.height P =
      w.base * (∑ i, (P.projectiveFactorFromPivot k hk (.inl i)).logHeight) +
      w.lines * ((P.projectiveFactorFromPivot k hk (.inr .zero)).logHeight +
        (P.projectiveFactorFromPivot k hk (.inr .pole)).logHeight +
        (P.projectiveFactorFromPivot k hk (.inr .one)).logHeight) +
      w.minor * (P.projectiveFactorFromPivot k hk (.inr .diagonal)).logHeight := by
  simp only [P.projectiveFactorHeight,P.baseFactorHeight,ProjectiveWeight.height,baseHeight,
    directionHeight]
  rfl

end Conductor.Diagonal.Graph
