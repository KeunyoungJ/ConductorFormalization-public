module

public import Conductor.Counting
public import Conductor.Weierstrass

@[expose] public section

namespace Conductor

abbrev RationalEquation := {W : WeierstrassCurve ℚ // W.IsElliptic}

/-- Two rational equations are equivalent if an admissible rational change relates them. -/
def rationalEquationSetoid : Setoid RationalEquation where
  r W W' := ∃ C : WeierstrassCurve.VariableChange ℚ, C • W.val = W'.val
  iseqv := {
    refl := fun W => ⟨1, one_smul _ W.val⟩
    symm := by
      rintro W W' ⟨C, hC⟩
      refine ⟨C⁻¹, ?_⟩
      rw [← hC, inv_smul_smul]
    trans := by
      rintro W W' W'' ⟨C, hC⟩ ⟨D, hD⟩
      refine ⟨D * C, ?_⟩
      rw [mul_smul, hC, hD] }

/-- Rational isomorphism classes of elliptic Weierstrass equations. -/
abbrev RationalClass := Quotient rationalEquationSetoid

namespace PrimitiveModel

/-- The rational isomorphism class represented by a primitive integer short equation. -/
def classOf (E : PrimitiveModel) : RationalClass :=
  Quotient.mk rationalEquationSetoid ⟨E.val.toCurve, E.val.toCurve_isElliptic_iff.mpr E.property.2⟩

theorem classOf_bijective : Function.Bijective classOf := by
  constructor
  · intro E E' h
    obtain ⟨C, hC⟩ : ∃ C : WeierstrassCurve.VariableChange ℚ, C • E.val.toCurve = E'.val.toCurve :=
      Quotient.exact h
    exact Subtype.ext (ShortModel.eq_of_isPrimitive_of_variableChange E.property.1 E'.property.1 hC)
  · intro c
    refine Quotient.inductionOn c ?_
    intro W
    let : W.val.IsElliptic := W.property
    obtain ⟨E, ⟨hEp, hEn, C, hC⟩, _⟩ := ShortModel.existsUnique_primitive_variableChange W.val
    refine ⟨⟨E, hEp, hEn⟩, Eq.symm ?_⟩
    exact Quotient.sound ⟨C, hC⟩

theorem classOf_bijOn_below (N : RationalClass → ℕ) (X : ℝ) :
    Set.BijOn classOf (below (N ∘ classOf) X) {c | (N c : ℝ) < X} := by
  refine ⟨fun _ h => h, classOf_bijective.1.injOn, ?_⟩
  intro c hc
  obtain ⟨E, hE⟩ := classOf_bijective.2 c
  refine ⟨E, ?_, hE⟩
  change (N E.classOf : ℝ) < X
  rw [hE]
  exact hc

end PrimitiveModel

/-- The number of rational classes with conductor strictly below the cutoff. -/
noncomputable def classCount (N : RationalClass → ℕ) (X : ℝ) : ℕ :=
  {c | (N c : ℝ) < X}.ncard

theorem classCount_eq (N : RationalClass → ℕ) (X : ℝ) :
    classCount N X = (PrimitiveModel.below (N ∘ PrimitiveModel.classOf) X).ncard :=
  (PrimitiveModel.classOf_bijOn_below N X).ncard_eq.symm

end Conductor
