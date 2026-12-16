module

public import Conductor.GraphGenericFiber

/-! Express the truncation with heights evaluated from scheme-valued
points and contacts on the fixed projective model over Z. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open AlgebraicGeometry Finset

variable {n : ℕ}

def ProjectiveWeight.evaluatedHeight (w : ProjectiveWeight) (P : Rational n)
    (k : Index n) (hk : P.vector k ≠ 0) : ℝ :=
  w.base * (∑ i, (P.projectiveFactorFromPivot k hk (.inl i)).logHeight) +
    w.lines * ((P.projectiveFactorFromPivot k hk (.inr .zero)).logHeight +
      (P.projectiveFactorFromPivot k hk (.inr .pole)).logHeight +
      (P.projectiveFactorFromPivot k hk (.inr .one)).logHeight) +
    w.minor * (P.projectiveFactorFromPivot k hk (.inr .diagonal)).logHeight

theorem ProjectiveWeight.evaluatedHeight_eq (w : ProjectiveWeight) (P : Rational n)
    (k : Index n) (hk : P.vector k ≠ 0) :
    w.evaluatedHeight P k hk = w.height P :=
  (w.height_fromPivot P k hk).symm

def IntegralContact (P : Rational n) (r : PrimitiveRep P.vector) (p : ℕ) : Prop :=
  ∃ hp : Fact p.Prime, P.integralSection r (@primePoint p hp) ∈
    Set.range (integralBoundaryIdeal n).subschemeι

theorem integralContact_iff [NeZero n] (P : Rational n) (r : PrimitiveRep P.vector)
    (hP : P.point ∉ boundary n) (p : ℕ) :
    IntegralContact P r p ↔ p ∈ (schemeData n).contact P := by
  constructor
  · rintro ⟨hp,h⟩
    exact (contact_on_integralScheme P r hP p).mp h
  · intro h
    let : Fact p.Prime := ⟨(schemeData n).prime P p h⟩
    exact ⟨inferInstance,(contact_on_integralScheme P r hP p).mpr h⟩

/-- The degree-one inequality on the specified projective model. The
finite set S of primes can be chosen freely, with infinity excluded
from the sum by construction. -/
def IntegralTruncation (n : ℕ) (τ : ℝ) (S : Finset ℕ) : Prop :=
  ∃ (Z : Set (scheme n)) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
    (schemeData n).boundary ⊆ Z ∧
    ∀ (P : Rational n), P.toMorphism rationalOrigin ∉ Z →
      ∀ (k : Index n) (hk : P.vector k ≠ 0) (r : PrimitiveRep P.vector),
        ∃ T : Finset ℕ, (∀ p, p ∈ T ↔ IntegralContact P r p ∧ p ∉ S) ∧
          (logWeight n).evaluatedHeight P k hk ≤
            primeSum T + τ * baseWeight.evaluatedHeight P k hk + C

theorem integralTruncation_iff [NeZero n] (hn : 2 ≤ n) (τ : ℝ) (S : Finset ℕ) :
    IntegralTruncation n τ S ↔ TruncatedInequality (schemeData n) τ := by
  classical
  constructor
  · rintro ⟨Z,C,hZ,hne,hD,h⟩
    refine ⟨Z,C,hZ,hne,hD,fun P hP => ?_⟩
    change Rational n at P
    obtain ⟨k,hk⟩ := Function.ne_iff.mp P.nz
    obtain ⟨r⟩ := primitiveRep_exists P.vector P.nz
    obtain ⟨T,hT,he⟩ := h P (by rw [P.toMorphism_apply]; exact hP) k hk r
    have hN : P.point ∉ boundary n := fun hb => hP (hD hb)
    have hle : T ⊆ (schemeData n).contact P :=
      fun p hp => (integralContact_iff P r hN p).mp ((hT p).mp hp).1
    have hsum : primeSum T ≤ primeSum ((schemeData n).contact P) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hle
      intro p _ _
      exact Real.log_natCast_nonneg p
    rw [ProjectiveWeight.evaluatedHeight_eq,ProjectiveWeight.evaluatedHeight_eq,
      log_height hn,(projective_heights hn P).2.2] at he
    linarith
  · rintro ⟨Z,C,hZ,hne,hD,h⟩
    refine ⟨Z,C + primeSum S,hZ,hne,hD,fun P hP k hk r => ?_⟩
    rw [P.toMorphism_apply] at hP
    have hN : P.point ∉ boundary n := fun hb => hP (hD hb)
    let B := (schemeData n).contact P
    refine ⟨B \ S,fun p => ?_,?_⟩
    · exact mem_sdiff.trans (and_congr_left' (integralContact_iff P r hN p).symm)
    · have hs : primeSum B ≤ primeSum (B \ S) + primeSum S := by
        have hsum : primeSum (B \ S) + primeSum (B ∩ S) = primeSum B := by
          unfold primeSum
          have he : B \ (B ∩ S) = B \ S := by
            ext p
            simp only [mem_sdiff,mem_inter]
            tauto
          rw [← he]
          exact Finset.sum_sdiff (inter_subset_left : B ∩ S ⊆ B)
        have hle : primeSum (B ∩ S) ≤ primeSum S := by
          apply Finset.sum_le_sum_of_subset_of_nonneg inter_subset_right
          intro p _ _
          exact Real.log_natCast_nonneg p
        linarith
      rw [ProjectiveWeight.evaluatedHeight_eq,ProjectiveWeight.evaluatedHeight_eq,
        log_height hn,(projective_heights hn P).2.2]
      have he := h P hP
      change _ ≤ primeSum B + τ * (schemeData n).big P + C at he
      linarith

end Conductor.Diagonal.Graph
