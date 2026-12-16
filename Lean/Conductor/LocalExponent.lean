module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-!
Local conductor at a prime of ℚ. The Swan term is specified by an exact
integer equality, using the full division field, including y-coordinates.
See Brumer–Kramer (1994), (2.1), (2.3), (6.1). The journal inputs below
are propositions. No existence or bound is postulated as a Lean axiom.
-/

@[expose] public noncomputable section

open WeierstrassCurve Filter IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open scoped Classical

namespace Conductor.Local

variable (p : ℕ) [Fact p.Prime]

/-- Auxiliary prime distinct from the residue characteristic. -/
def auxPrime (p : ℕ) : ℕ := if p = 2 then 3 else 2

theorem auxPrime_spec (p : ℕ) : (auxPrime p).Prime ∧ auxPrime p ≠ p := by
  by_cases h : p = 2
  · subst p
    decide
  · exact ⟨by simpa [auxPrime, h] using Nat.prime_two, by simp [auxPrime, h, Ne.symm h]⟩

/-- All coordinates of nonzero geometric ℓ-torsion points. -/
def torsionCoordinates (W : WeierstrassCurve ℚ_[p]) : Set (AlgebraicClosure ℚ_[p]) :=
  {z | ∃ x y, ∃ h : (W.toAffine.baseChange (AlgebraicClosure ℚ_[p])).Nonsingular x y,
    auxPrime p • Affine.Point.some x y h = 0 ∧ (z = x ∨ z = y)}

def divisionField (W : WeierstrassCurve ℚ_[p]) :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] (torsionCoordinates p W)

section Ramification

variable (L : Type) [Field L] [Algebra ℚ_[p] L]

/-- The integers of L, with the algebra structure induced by ℤₚ → ℚₚ → L. -/
def integers : Subring L :=
  letI : Algebra ℤ_[p] L := ((algebraMap ℚ_[p] L).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  (integralClosure ℤ_[p] L).toSubring

/-- Lower numbering. For a finite extension of ℚₚ the Jacobson radical of
its ring of integers is its unique maximal ideal. In particular G₀ is inertia. -/
def lowerGroup (i : ℕ) : Set (L ≃ₐ[ℚ_[p]] L) :=
  {σ | ∀ x : integers p L, ∃ y : integers p L,
    y ∈ (Ideal.jacobson (⊥ : Ideal (integers p L))) ^ (i + 1) ∧
      (y : L) = σ x - x}

end Ramification

/-- ℓ-torsion over the full division field fixed by every element of Gᵢ.
The origin is included in the count. -/
def fixedTorsion (W : WeierstrassCurve ℚ_[p]) (i : ℕ) :
    Set (W.toAffine.baseChange (divisionField p W)).Point :=
  {P | auxPrime p • P = 0 ∧ ∀ σ ∈ lowerGroup p (divisionField p W) i,
    Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = P}

/-- Numerator of the ith summand. The fixed subspace has cardinality ℓ^d. -/
def swanTerm (W : WeierstrassCurve ℚ_[p]) (i : ℕ) : ℕ :=
  Nat.card (lowerGroup p (divisionField p W) i) *
    (2 - Nat.log (auxPrime p) (Nat.card (fixedTorsion p W i)))

/-- Swan conductor by (2.3). Partial sums start at i = 1 and stabilize at
|G₀| · s. This avoids division with rounding and an infinite sum defaulting to zero. -/
def IsSwan (W : WeierstrassCurve ℚ_[p]) (s : ℕ) : Prop :=
  let L := divisionField p W
  let g₀ := Nat.card (lowerGroup p L 0)
  FiniteDimensional ℚ_[p] L ∧ 0 < g₀ ∧
    (∀ i : ℕ, ∃ d : ℕ, d ≤ 2 ∧ Nat.card (fixedTorsion p W i) = auxPrime p ^ d) ∧
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, swanTerm p W (j + 1) = g₀ * s

theorem IsSwan.unique {W : WeierstrassCurve ℚ_[p]} {s t : ℕ}
    (hs : IsSwan p W s) (ht : IsSwan p W t) : s = t := by
  obtain ⟨_, h₀, _, hs⟩ := hs
  obtain ⟨_, _, _, ht⟩ := ht
  obtain ⟨_, a, b⟩ := (hs.and ht).exists
  exact Nat.eq_of_mul_eq_mul_left h₀ (a.symm.trans b)

/-- Elliptic conductor convention, tested on every minimal equation.
The original curve may be nonminimal. -/
def HasExponent (W : WeierstrassCurve ℚ_[p]) (f : ℕ) : Prop :=
  W.Δ ≠ 0 ∧ ∀ C : VariableChange ℚ_[p], (C • W).IsMinimal ℤ_[p] →
    ((C • W).HasGoodReduction ℤ_[p] → f = 0) ∧
    ((C • W).HasMultiplicativeReduction ℤ_[p] → f = 1) ∧
    ((C • W).HasAdditiveReduction ℤ_[p] → ∃ s, IsSwan p W s ∧ f = 2 + s)

theorem HasExponent.unique {W : WeierstrassCurve ℚ_[p]} {f g : ℕ}
    (hf : HasExponent p W f) (hg : HasExponent p W g) : f = g := by
  obtain ⟨C, hC⟩ := W.exists_isMinimal ℤ_[p]
  have a := hf.2 C hC
  have b := hg.2 C hC
  let := hC
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := C • W) ℤ_[p] with h | h | h
  · exact (a.1 h).trans (b.1 h).symm
  · exact (a.2.1 h).trans (b.2.1 h).symm
  · obtain ⟨s, hs, rfl⟩ := a.2.2 h
    obtain ⟨t, ht, rfl⟩ := b.2.2 h
    rw [IsSwan.unique p hs ht]

/-- Brumer–Kramer, Theorem 6.2, g = e = 1. Here d ≤ 2, so the only
possible nonzero contribution to λₚ(d) comes from the digit of weight p. -/
def conductorBound (p : ℕ) : ℕ :=
  let d := 2 / (p - 1)
  2 + (p * d + (p - 1) * (d / p * p))

theorem conductorBound_two : conductorBound 2 = 8 := by decide
theorem conductorBound_three : conductorBound 3 = 5 := by decide

theorem conductorBound_of_five_le {p : ℕ} (h : 5 ≤ p) : conductorBound p = 2 := by
  simp [conductorBound, Nat.div_eq_of_lt (show 2 < p - 1 by omega)]

private theorem minimal_ge (W : WeierstrassCurve ℚ_[p]) (C D : VariableChange ℚ_[p])
    (hc : (C • W).IsMinimal ℤ_[p]) (hd : (D • W).IsMinimal ℤ_[p]) :
    (maximalIdeal ℤ_[p]).valuation ℚ_[p] (D • W).Δ ≤
      (maximalIdeal ℤ_[p]).valuation ℚ_[p] (C • W).Δ := by
  have hi : ((D * C⁻¹) • (C • W)).IsIntegral ℤ_[p] := by
    rw [mul_smul, inv_smul_smul]
    infer_instance
  have h := hc.val_Δ_maximal.le hi
  rw [mul_smul, inv_smul_smul, one_smul] at h
  change (valuation_Δ_aux ℤ_[p] (D • W)).val ≤ (valuation_Δ_aux ℤ_[p] (C • W)).val at h
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h

/-- Two minimal changes have the same reduction type. This also covers c₄ = 0. -/
theorem minimal_reduction_iff (W : WeierstrassCurve ℚ_[p]) (hn : W.Δ ≠ 0)
    (C D : VariableChange ℚ_[p]) (hc : (C • W).IsMinimal ℤ_[p]) (hd : (D • W).IsMinimal ℤ_[p]) :
    ((C • W).HasGoodReduction ℤ_[p] ↔ (D • W).HasGoodReduction ℤ_[p]) ∧
    ((C • W).HasMultiplicativeReduction ℤ_[p] ↔ (D • W).HasMultiplicativeReduction ℤ_[p]) ∧
    ((C • W).HasAdditiveReduction ℤ_[p] ↔ (D • W).HasAdditiveReduction ℤ_[p]) := by
  let v := (maximalIdeal ℤ_[p]).valuation ℚ_[p]
  have he := le_antisymm (minimal_ge p W D C hd hc) (minimal_ge p W C D hc hd)
  have hu : v (↑C.u⁻¹ : ℚ_[p]) = v (↑D.u⁻¹ : ℚ_[p]) := by
    apply (pow_left_inj₀ zero_le zero_le (by decide : 12 ≠ 0)).mp
    apply mul_right_cancel₀ (v.ne_zero_iff.mpr hn)
    simpa only [variableChange_Δ, map_mul, map_pow, v] using he
  have h₄ : v (C • W).c₄ = v (D • W).c₄ := by
    rw [variableChange_c₄, variableChange_c₄, map_mul, map_mul, map_pow, map_pow, hu]
  unfold v at h₄
  simp only [hasGoodReduction_iff, hasMultiplicativeReduction_iff, hasAdditiveReduction_iff,
    hc, hd, he, h₄, iff_self, and_self]

/-- Only the wild term requires a witness. Independence of the reduction
from the chosen minimal equation is proved above. -/
theorem hasExponent_of_swan (W : WeierstrassCurve ℚ_[p]) (hn : W.Δ ≠ 0)
    (hs : ∃ s, IsSwan p W s) : ∃ f, HasExponent p W f := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨C, hc⟩ := W.exists_isMinimal ℤ_[p]
  refine ⟨if (C • W).HasGoodReduction ℤ_[p] then 0 else
    if (C • W).HasMultiplicativeReduction ℤ_[p] then 1 else 2 + s, hn, ?_⟩
  intro D hd
  obtain ⟨hg, hm, ha⟩ := minimal_reduction_iff p W hn C D hc hd
  refine ⟨fun h => ite_eq_left (hg.mpr h), fun h => ?_, fun h => ?_⟩
  · have a := hm.mpr h
    rw [ite_eq_right a.not_hasGoodReduction, ite_eq_left a]
  · have a := ha.mpr h
    exact ⟨s, hs, by rw [ite_eq_right a.not_hasGoodReduction, ite_eq_right a.not_hasMultiplicativeReduction]⟩

/-- External statements for elliptic equations over ℚₚ. The finite torsion
and Swan input is separate from Theorem 6.2 and the Ogg–Saito inequality. -/
structure ArithmeticInput (p : ℕ) [Fact p.Prime] : Prop where
  swanExists : ∀ W : WeierstrassCurve ℚ_[p], W.Δ ≠ 0 → ∃ s, IsSwan p W s
  brumerKramer : ∀ (W : WeierstrassCurve ℚ_[p]) (f : ℕ), HasExponent p W f → f ≤ conductorBound p
  oggSaito : ∀ (W : WeierstrassCurve ℚ_[p]) (f : ℕ), HasExponent p W f →
    ∀ C : VariableChange ℚ_[p], (C • W).IsMinimal ℤ_[p] →
      (f : ℤ) ≤ (C • W).Δ.valuation

/-- A total extension by zero on singular equations, excluded from every stratum. -/
def exponent (h : ArithmeticInput p) (W : WeierstrassCurve ℚ_[p]) : ℕ :=
  if hn : W.Δ ≠ 0 then (hasExponent_of_swan p W hn (h.swanExists W hn)).choose else 0

theorem exponent_spec (h : ArithmeticInput p) (W : WeierstrassCurve ℚ_[p]) (hn : W.Δ ≠ 0) :
    HasExponent p W (exponent p h W) ∧ exponent p h W ≤ conductorBound p := by
  rw [exponent, dite_eq_left hn]
  have hf := (hasExponent_of_swan p W hn (h.swanExists W hn)).choose_spec
  exact ⟨hf, h.brumerKramer _ _ hf⟩

end Conductor.Local
