module

public import Conductor.SwanSum

/-! Denominator-cleared journal inputs. Brumer–Kramer (1994), (2.3),
(6.1) and Theorem 6.2, and the Ogg–Saito equality for a minimal equation.
See local_conductor.md. The geometric component count is existentially
quantified since only positivity and integrality are used. -/

@[expose] public noncomputable section

namespace Conductor.Local

open WeierstrassCurve
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

/-- Tame term on a minimal equation. -/
def tame (V : WeierstrassCurve ℚ_[p]) : ℕ :=
  if V.HasGoodReduction ℤ_[p] then 0 else
    if V.HasMultiplicativeReduction ℤ_[p] then 1 else 2

def inertiaOrder (W : WeierstrassCurve ℚ_[p]) : ℕ :=
  Nat.card (lowerGroup p (divisionField p W) 0)

/-- The Swan sum is evaluated on the original curve. The minimal change
only selects the tame term. There is no integer division. -/
def scaledConductor (W : WeierstrassCurve ℚ_[p]) (C : VariableChange ℚ_[p]) : ℕ :=
  inertiaOrder p W * tame p (C • W) + swanNumerator p W

/-- The consequence of the Ogg formula after forgetting the identity of
the m geometric components. This uses the full finite torsion formula. -/
def OggFormula : Prop :=
  ∀ (W : WeierstrassCurve ℚ_[p]), W.Δ ≠ 0 →
    ∀ C : VariableChange ℚ_[p], (C • W).IsMinimal ℤ_[p] →
      ∃ m : ℕ, 0 < m ∧ (scaledConductor p W C : ℤ) =
        (inertiaOrder p W : ℤ) * ((C • W).Δ.valuation + 1 - (m : ℤ))

def BrumerKramerBound : Prop :=
  ∀ (W : WeierstrassCurve ℚ_[p]), W.Δ ≠ 0 →
    ∀ C : VariableChange ℚ_[p], (C • W).IsMinimal ℤ_[p] →
      scaledConductor p W C ≤ inertiaOrder p W * conductorBound p

theorem swan_integral_of_ogg (h : OggFormula p)
    (W : WeierstrassCurve ℚ_[p]) (hn : W.Δ ≠ 0) :
    inertiaOrder p W ∣ swanNumerator p W := by
  obtain ⟨C,hC⟩ := W.exists_isMinimal ℤ_[p]
  obtain ⟨m,_,hm⟩ := h W hn C hC
  have hd : (inertiaOrder p W : ℤ) ∣ (scaledConductor p W C : ℤ) := ⟨_,hm⟩
  apply Int.natCast_dvd_natCast.mp
  rw [scaledConductor,Nat.cast_add,Nat.cast_mul] at hd
  exact (dvd_add_right (dvd_mul_right (inertiaOrder p W : ℤ) (tame p (C • W) : ℤ))).mp hd

theorem exponent_le_scaled {W : WeierstrassCurve ℚ_[p]} {f : ℕ} (hf : HasExponent p W f)
    (C : VariableChange ℚ_[p]) (hc : (C • W).IsMinimal ℤ_[p]) :
    inertiaOrder p W * f ≤ scaledConductor p W C := by
  unfold scaledConductor tame
  have ha := hf.2 C hc
  let := hc
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
      (W := C • W) ℤ_[p] with hg | hm | hb
  · rw [ha.1 hg,ite_eq_left hg]
    exact Nat.le_add_right _ _
  · rw [ha.2.1 hm,ite_eq_right hm.not_hasGoodReduction,ite_eq_left hm]
    exact Nat.le_add_right _ _
  · obtain ⟨s,hs,rfl⟩ := ha.2.2 hb
    rw [ite_eq_right hb.not_hasGoodReduction,ite_eq_right hb.not_hasMultiplicativeReduction,
      (isSwan_iff p W hf.1 s).mp hs, Nat.mul_add]
    exact le_rfl

theorem arithmeticInput_of_formulas (ho : OggFormula p) (hb : BrumerKramerBound p) :
    ArithmeticInput p where
  swanExists W hn := (swanExists_iff_dvd p W hn).mpr (swan_integral_of_ogg p ho W hn)
  brumerKramer W f hf := by
    obtain ⟨C,hC⟩ := W.exists_isMinimal ℤ_[p]
    exact Nat.le_of_mul_le_mul_left
      ((exponent_le_scaled p hf C hC).trans (hb W hf.1 C hC)) (lowerGroup_pos p W 0)
  oggSaito W f hf C hC := by
    obtain ⟨m,hm,he⟩ := ho W hf.1 C hC
    have hle : (inertiaOrder p W : ℤ) * (f : ℤ) ≤ (scaledConductor p W C : ℤ) := by
      exact_mod_cast exponent_le_scaled p hf C hC
    rw [he] at hle
    have hp : 0 < (inertiaOrder p W : ℤ) := by exact_mod_cast lowerGroup_pos p W 0
    exact (le_of_mul_le_mul_left hle hp).trans (by omega)

end Conductor.Local
