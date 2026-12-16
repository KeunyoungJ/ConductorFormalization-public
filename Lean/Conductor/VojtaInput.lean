module

public import Conductor.CartierDifference
public import Conductor.GraphEtaleCrossings
public import Conductor.LogCanonicalBundle

/-! OpenAI, Theorem A (1.1), p. 2, version 2026-12-11. Only the
projective case over Q, r = 1, S = S₀ = {∞}, with rational tolerance
is needed. This file defines a proposition, never an axiom. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open AlgebraicGeometry CategoryTheory MvPolynomial Graph

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Vojta

variable {W : Scheme.{0}}

/-- Smooth integral projective input with reduced normal crossings
boundary. The local Cartier equations occur in IsLogCanonical. -/
structure ProjectivePair (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ) : Prop where
  integral : IsIntegral W
  proper : IsProper π
  projective : ∃ (J : Type) (_ : Finite J) (e : W ⟶ Proj (homogeneousSubmodule J ℚ)),
    IsClosedImmersion e ∧ e ≫ projection J = π
  smooth : SmoothOfRelativeDimension n π
  reduced : IsReduced B.subscheme
  crossings : HasEtaleCrossingCharts π (Set.range B.subschemeι) n

/-- A proper model over Z and a closed subscheme whose generic fibre
is the prescribed boundary. -/
structure Model (π : W ⟶ rationalBase) (B : W.IdealSheafData) where
  space : Scheme.{0}
  base : space ⟶ integerBase
  proper : IsProper base
  generic : W ⟶ space
  fibre : IsPullback generic π base genericBase
  divisor : space.IdealSheafData
  boundary : ∃ g : B.subscheme ⟶ divisor.subscheme,
    IsPullback B.subschemeι g generic divisor.subschemeι

variable {π : W ⟶ rationalBase} {B : W.IdealSheafData}

/-- One test per prime, also at a crossing or a nontransverse contact. -/
def Model.Contact (M : Model π B) (s : integerBase ⟶ M.space) (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, s (@primePoint p hp) ∈ Set.range M.divisor.subschemeι

/-- The exceptional set and positive integer constant precede the point.
The finite set T is the exact support of the contact test, not a bound.
The rational point has absolute discriminant 1. -/
def Inequality (M : Model π B) (hLog hBig : (rationalBase ⟶ W) → ℝ) (ε : ℚ) : Prop :=
  ∃ (Z : Set W) (C : ℕ), IsClosed Z ∧ Z ≠ Set.univ ∧ Set.range B.subschemeι ⊆ Z ∧ 0 < C ∧
    ∀ P : rationalBase ⟶ W, P ≫ π = 𝟙 rationalBase → P rationalOrigin ∉ Z →
      ∀ s : integerBase ⟶ M.space, s ≫ M.base = 𝟙 integerBase →
        genericBase ≫ s = P ≫ M.generic →
          ∀ T : Finset ℕ, (∀ p, p ∈ T ↔ M.Contact s p) →
            hLog P ≤ primeSum T + (ε : ℝ) * hBig P + C

end Vojta

/-- Explicit external input. We restrict to varieties with a finite
rational atlas and a big bundle witnessed by degree-one sections.
Both heights are differences of two projective heights from finite
generating systems. No assertion of effectivity is used. -/
def OpenAITheoremA : Prop :=
  ∀ {W : Scheme.{0}} (π : W ⟶ rationalBase) (B : W.IdealSheafData) (n : ℕ),
    Vojta.ProjectivePair π B n → ∀ M : Vojta.Model π B,
    ∀ {K : Type} [Field K] [Algebra ℚ K] {I : Type} [Finite I]
      (A : CartierAtlas W K I n) (H L : A.Difference),
      A.IsLogCanonical H.frame B → A.BigBySections L.frame →
        ∀ ε : ℚ, 0 < ε → Vojta.Inequality M H.height L.height ε

end Conductor.Diagonal
