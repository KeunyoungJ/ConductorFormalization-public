module

public import Conductor.LocalRows
public import Conductor.ResidueMeasure
import Mathlib.MeasureTheory.Measure.Real

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical

namespace Conductor.Local

variable (p : ℕ) [Fact p.Prime]

/-- The vertical residue set, its periodic width, and its normalized average. -/
def RowResidues (h : ArithmeticInput p) (k i m n : ℕ) [NeZero (p^m)] [NeZero (p^n)] : Prop :=
  ∃ (T : ZMod (p^n) → Finset (ZMod (p^n))) (w : ZMod (p^m) → ℝ),
    (∀ x, disc p x ≠ 0 → (rowCondition p h k i x ↔
      PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1))) ∧
    (∀ a : ℤ_[p], ((T (PadicInt.toZModPow n a)).card : ℝ) / (p : ℝ)^n =
      w (PadicInt.toZModPow m a)) ∧
    (∑ a, w a) / (p : ℝ)^m =
      (haarProbability p).real {x | disc p x ≠ 0 ∧ rowCondition p h k i x}

private theorem rowResidues_of_width (h : ArithmeticInput p) (k i m n : ℕ)
    [NeZero (p^m)] [NeZero (p^n)]
    (T : ZMod (p^n) → Finset (ZMod (p^n))) (w : ZMod (p^m) → ℝ)
    (hT : ∀ x, disc p x ≠ 0 → (rowCondition p h k i x ↔
      PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1)))
    (hw : ∀ a : ℤ_[p], ((T (PadicInt.toZModPow n a)).card : ℝ) / (p : ℝ)^n =
      w (PadicInt.toZModPow m a)) : RowResidues p h k i m n := by
  refine ⟨T, w, hT, hw, ?_⟩
  rw [← haarProbability_row_average p n m T w hw]
  let U : Set (Pair p) := {x | PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1)}
  let D : Set (Pair p) := {x | disc p x = 0}
  have he : {x | disc p x ≠ 0 ∧ rowCondition p h k i x} = U \ D := by
    ext x
    change (disc p x ≠ 0 ∧ rowCondition p h k i x) ↔
      PadicInt.toZModPow n x.2 ∈ T (PadicInt.toZModPow n x.1) ∧ disc p x ≠ 0
    by_cases hx : disc p x = 0
    · simp [hx]
    · simp [hx, hT x hx]
  change (haarProbability p).real U = _
  rw [he, measureReal_sdiff_null (by simp [D, Measure.real_def, haarProbability_disc_zero])]

private theorem tameRow_left_congruence {k i : ℕ} (hk : 0 < k) (hi : i ≤ k)
    {a a' b : ℤ_[p]} (he : PadicInt.toZModPow (2*k) a = PadicInt.toZModPow (2*k) a') :
    tameRow p k i (a,b) ↔ tameRow p k i (a',b) := by
  have hb : residue p (2*k) (a,b) = residue p (2*k) (a',b) := Prod.ext he rfl
  by_cases ha : (p : ℤ_[p]) ∣ a
  · exact tameRow_congruent_nonunit p hk hi ha (congrArg Prod.fst (residue_mono p (by omega) hb))
  · have ha' : ¬ (p : ℤ_[p]) ∣ a' := by
      intro ha'
      apply ha
      rw [← pow_one (p : ℤ_[p]), ← reduce_eq_zero,
        show PadicInt.toZModPow 1 a = PadicInt.toZModPow 1 a' from
          congrArg Prod.fst (residue_mono p (by omega) hb), reduce_eq_zero, pow_one]
      exact ha'
    have hpr (u : ℤ_[p]) (hu : ¬ (p : ℤ_[p]) ∣ u) : primitiveAt p (u,b) :=
      fun h => hu ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h.1)
    simp only [tameRow, ha, ha', ite_false, hpr a ha, hpr a' ha', or_true, true_and]
    rw [← reduce_eq_zero, ← reduce_eq_zero, disc_reduce p (residue_mono p (by omega) hb)]

private theorem reduce_val {m : ℕ} [NeZero (p^m)] (a : ZMod (p^m)) :
    PadicInt.toZModPow m (a.val : ℤ_[p]) = a :=
  (map_natCast _ _).trans (ZMod.natCast_zmod_val _)

/-- Tame rows have horizontal period p^k and vertical modulus p^(2k). -/
theorem tame_rowResidues (h : ArithmeticInputs) (hs : StabilityInput p)
    (hp : 5 ≤ p) {k i : ℕ} (hk : 0 < k) (hi : i ≤ k) (hki : k ≤ i+1) :
    letI : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p^(2*k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    RowResidues p (h p) k i k (2*k) := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p^(2*k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T : ZMod (p^(2*k)) → Finset (ZMod (p^(2*k))) :=
    fun a => tameRowResidues p k i (a.val : ℤ_[p])
  let w : ZMod (p^k) → ℝ :=
    fun a => ((tameRowResidues p k i (a.val : ℤ_[p])).card : ℝ) / (p : ℝ)^(2*k)
  apply rowResidues_of_width p (h p) k i k (2*k) T w
  · intro x hx
    rw [tame_rowCondition_iff p h hs hp hk hki hx]
    change tameRow p k i (x.1,x.2) ↔ PadicInt.toZModPow (2*k) x.2 ∈
      tameRowResidues p k i ((PadicInt.toZModPow (2*k) x.1).val : ℤ_[p])
    rw [mem_tameRowResidues p hp hk hi]
    exact tameRow_left_congruence p hk hi (reduce_val p _).symm
  · intro a
    dsimp only [T, w]
    let a' : ℤ_[p] := ((PadicInt.toZModPow (2*k) a).val : ℤ_[p])
    have he : residue p (2*k) (a',0) = residue p (2*k) (a,0) :=
      Prod.ext (reduce_val p _) rfl
    have he' : PadicInt.toZModPow k a' = PadicInt.toZModPow k a :=
      congrArg Prod.fst (residue_mono p (by omega) he)
    rw [card_tameRowResidues_eq p hp hk hi (he'.trans (reduce_val p _).symm)]

/-- At each wild prime one precision loss works for every k and i. -/
theorem wild_rowResidues (h : ArithmeticInput p) (hs : StabilityInput p)
    (hp : p = 2 ∨ p = 3) (hpm : PotentiallyMultiplicativeInput p) :
    ∃ c : ℕ, 6 ≤ c ∧ ∀ k i,
      letI : NeZero (p^(k+c)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      RowResidues p h k i (k+c) (k+c) := by
  obtain ⟨c, hc, hR⟩ := wild_rowCondition_residues p h hs hp hpm
  refine ⟨c, hc, fun k i => ?_⟩
  let : NeZero (p^(k+c)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨S, hS, _⟩ := hR k i
  let T : ZMod (p^(k+c)) → Finset (ZMod (p^(k+c))) :=
    fun a => Finset.univ.filter fun b => (a,b) ∈ S
  apply rowResidues_of_width p h k i (k+c) (k+c) T (fun a => (T a).card / (p : ℝ)^(k+c))
  · intro x hx
    simpa [T, residue] using hS x hx
  · intro a
    rfl

end Conductor.Local
