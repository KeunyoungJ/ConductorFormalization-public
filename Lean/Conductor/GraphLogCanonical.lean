module

public import Conductor.GraphBig
public import Conductor.GraphRationalPoint
import Mathlib.Tactic.Ring

/-! v2 §2, eq:vojta. Translate the arithmetic interface into a statement
about the specified projective heights, scheme points and reductions.
This file does not postulate the inequality. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry Parametrization

variable {n : ℕ}

def ProjectiveWeight.tensor (v w : ProjectiveWeight) : ProjectiveWeight :=
  ⟨v.base + w.base,v.lines + w.lines,v.minor + w.minor⟩

theorem ProjectiveWeight.tensor_pivot (v w : ProjectiveWeight) (i : SchemeChartIndex n) :
    (v.tensor w).pivot i = v.pivot i * w.pivot i := by
  obtain ⟨hb,hl,hm⟩ := key_ne i
  simp only [tensor,pivot,zpow_add₀ hb,zpow_add₀ hl,zpow_add₀ hm]
  ac_rfl

theorem ProjectiveWeight.tensor_height (v w : ProjectiveWeight) (P : Rational n) :
    (v.tensor w).height P = v.height P + w.height P := by
  simp only [tensor,height,Int.cast_add]
  ring

theorem Presents.tensor {v w : ProjectiveWeight} {f f' : SchemeChartIndex n → FunctionField n}
    {g g' : FunctionField n} (h : Presents v f g) (h' : Presents w f' g') :
    Presents (v.tensor w) (f * f') (g * g') := by
  refine ⟨mul_ne_zero h.1 h'.1,fun i => ?_⟩
  obtain ⟨u,hu⟩ := h.2 i
  obtain ⟨u',hu'⟩ := h'.2 i
  refine ⟨u * u',?_⟩
  rw [Pi.mul_apply,ProjectiveWeight.tensor_pivot,Units.val_mul,map_mul,← hu,← hu']
  ac_rfl

def logWeight (n : ℕ) := (canonicalWeight n).tensor (boundaryWeight n)

theorem log_presentation (hn : 2 ≤ n) :
    Presents (logWeight n) (volumeCoefficient * reducedCoefficient) (genericMarks n) := by
  simpa only [logWeight,one_mul] using (canonical_presentation hn).tensor (boundary_presentation n)

theorem logWeight_formula (hn : 2 ≤ n) :
    logWeight n = ⟨1 - 2 * ((n : ℤ) - 2), (n : ℤ) - 2, -((n : ℤ) - 2)⟩ := by
  simp only [logWeight,ProjectiveWeight.tensor,canonicalWeight,boundaryWeight]
  congr 1 <;> omega

theorem log_height (hn : 2 ≤ n) (P : Rational n) :
    (logWeight n).height P = (schemeData n).canonical P + (schemeData n).divisor P := by
  rw [logWeight,ProjectiveWeight.tensor_height,(projective_heights hn P).1,
    (projective_heights hn P).2.1]

theorem contact_set_iff [NeZero n] (P : Rational n) (hP : P.point ∉ boundary n)
    (r : PrimitiveRep P.vector) (p : ℕ) :
    p ∈ (schemeData n).contact P ↔ p.Prime ∧ marked (r.modP p) := by
  constructor
  · intro h
    have hp := (schemeData n).prime P p h
    let _ : Fact p.Prime := ⟨hp⟩
    exact ⟨hp,(reduction_marked_iff P r hP).mpr h⟩
  · rintro ⟨hp,h⟩
    let _ : Fact p.Prime := ⟨hp⟩
    exact (reduction_marked_iff P r hP).mp h

def rationalOrigin : rationalBase := (⟨⊥,inferInstance⟩ : PrimeSpectrum ℚ)

/-- The concrete target for the external theorem. The exceptional set
and constant are fixed before the rational point or its primitive frame.
Each prime of contact occurs once. -/
def ProjectiveTruncation (n : ℕ) (τ : ℝ) : Prop :=
  ∃ (Z : Set (scheme n)) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
    Set.range (boundaryIdeal n).subschemeι ⊆ Z ∧
    ∀ P : Rational n, P.toMorphism rationalOrigin ∉ Z →
      ∀ r : PrimitiveRep P.vector, ∃ T : Finset ℕ,
        (∀ p, p ∈ T ↔ p.Prime ∧ marked (r.modP p)) ∧
        (logWeight n).height P ≤ primeSum T + τ * baseWeight.height P + C

theorem projectiveTruncation_iff [NeZero n] (hn : 2 ≤ n) (τ : ℝ) :
    ProjectiveTruncation n τ ↔ TruncatedInequality (schemeData n) τ := by
  unfold ProjectiveTruncation
  rw [boundary_range]
  constructor
  · rintro ⟨Z,C,hZ,hne,hD,h⟩
    refine ⟨Z,C,hZ,hne,hD,fun P hP => ?_⟩
    change Rational n at P
    obtain ⟨r⟩ := primitiveRep_exists P.vector P.nz
    obtain ⟨T,hT,he⟩ := h P (by rw [P.toMorphism_apply]; exact hP) r
    have ht : T = (schemeData n).contact P := Finset.ext fun p =>
      (hT p).trans (contact_set_iff P (fun hp => hP (hD hp)) r p).symm
    rw [ht,log_height hn,(projective_heights hn P).2.2] at he
    exact he
  · rintro ⟨Z,C,hZ,hne,hD,h⟩
    refine ⟨Z,C,hZ,hne,hD,fun P hP r => ?_⟩
    rw [P.toMorphism_apply] at hP
    refine ⟨(schemeData n).contact P,contact_set_iff P (fun hp => hP (hD hp)) r,?_⟩
    rw [log_height hn,(projective_heights hn P).2.2]
    exact h P hP

end Conductor.Diagonal.Graph
