module

public import Conductor.CoverSummability
public import Conductor.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real

/-! Common lattice interface for v2 §4.2–4.3. The height cap is Z, so
the manuscript's T and X give Z = T^9 = X^(9/8). -/

@[expose] public noncomputable section

namespace Conductor

open MeasureTheory Filter PrimitiveModel
open scoped ENNReal

def realBox (Z Y : ℝ) : Set (ℝ × ℝ) :=
  {x ∈ realDiscriminantRegion Y | max (4 * |x.1|^3) (27 * x.2^2) ≤ Z}

def residueBox (Z Y : ℝ) {M : ℕ} (S : Finset (ZMod M × ZMod M)) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ Z ∧ 0 < (E.F.natAbs : ℝ) ∧ (E.F.natAbs : ℝ) < Y ∧
    ((E.A : ZMod M), (E.B : ZMod M)) ∈ S}

theorem finite_shortHeightBox (Z : ℝ) : ({E : ShortModel | (E.height : ℝ) ≤ Z}).Finite := by
  let R : ℤ := ⌊Z⌋₊
  have hf := Set.finite_Icc (-R) R
  refine Set.Finite.of_injOn (f := fun E : ShortModel => (E.A,E.B)) ?_ ?_ (hf.prod hf)
  · intro E hE
    have h := Nat.le_floor (show (E.height : ℝ) ≤ Z from hE)
    have hb (a : ℤ) {k c : ℕ} (hk : k ≠ 0) (hc : 0 < c) (ha : c * a.natAbs^k ≤ ⌊Z⌋₊) :
        a ∈ Set.Icc (-R) R := by
      apply abs_le.mp
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ((Nat.le_self_pow hk _).trans ((Nat.le_mul_of_pos_left _ hc).trans ha))
    exact ⟨hb E.A (by decide : 3 ≠ 0) (by decide : 0 < 4) (le_of_max_le_left h),
      hb E.B (by decide : 2 ≠ 0) (by decide : 0 < 27) (le_of_max_le_right h)⟩
  · intro E _ D _ he
    exact congrArg₂ ShortModel.mk (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem finite_residueBox (Z Y : ℝ) {M : ℕ} (S : Finset (ZMod M × ZMod M)) :
    (residueBox Z Y S).Finite := (finite_shortHeightBox Z).subset fun _ h => h.1

theorem realBox_volume_le (Z : ℝ) {Y : ℝ} (hY : 0 < Y) :
    volume.real (realBox Z Y) ≤ realVolume * mainScale Y := by
  have hf : volume (realDiscriminantRegion Y) ≠ ∞ := by
    rw [volume_realDiscriminantRegion hY]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top realRegion_volume_lt_top.ne
  rw [mainScale, ← realVolume_discriminantRegion hY]
  exact measureReal_mono (fun _ hx => hx.1) hf

/-- The discrepancy to prove, summed over a finite set of residue classes.
The constant is absolute, in particular independent of Y, M and S. -/
def LatticeDiscrepancy (C : ℝ) : Prop :=
  ∀ Z Y : ℝ, 1 ≤ Z → 0 < Y → ∀ (M : ℕ), 0 < M → ∀ S : Finset (ZMod M × ZMod M),
    |((residueBox Z Y S).ncard : ℝ) - S.card / (M : ℝ)^2 * volume.real (realBox Z Y)| ≤
      S.card / (M : ℝ)^2 * (C * ((M : ℝ)^2 + M * Z^(1/2 : ℝ)))

theorem fiber_le_of_discrepancy (h : ArithmeticInputs) {C : ℝ} (hl : LatticeDiscrepancy C)
    {X : ℝ} (hX : 1 ≤ X) {q : ℕ} (hq : 0 < q) :
    ((fiber (conductor h ∘ classOf) X q).ncard : ℝ) ≤
      coverMass h q * (realVolume * mainScale ((q:ℝ)*X/16) +
        C * ((q:ℝ)^4 + (q:ℝ)^2 * (X^(9/8:ℝ))^(1/2:ℝ))) := by
  let Z := X^(9/8:ℝ)
  let Y := (q:ℝ)*X/16
  have hx := zero_lt_one.trans_le hX
  have hy : 0 < Y := by unfold Y; positivity
  obtain ⟨S,hS,hcover⟩ := exists_uniform_cover h hq
  have hm : Set.MapsTo Subtype.val (fiber (conductor h ∘ classOf) X q) (residueBox Z Y S) := by
    intro E hE
    obtain ⟨hp,ht⟩ := (conductor_lt_iff (conductor h ∘ classOf) E X (conductor_dvd h E)).mp hE.1.1
    rw [hE.2] at ht
    exact ⟨hE.1.2,hp,ht,hcover E (hE.2 ▸ dvd_rfl)⟩
  have hc := Set.ncard_le_ncard_of_injOn Subtype.val hm Subtype.val_injective.injOn
    (finite_residueBox Z Y S)
  have hb := (abs_le.mp (hl Z Y (Real.one_le_rpow hX (by norm_num)) hy _ (pow_pos hq 2) S)).2
  rw [Nat.cast_pow, ← pow_mul, show (2:ℕ)*2 = 4 by decide, hS] at hb
  refine ((Nat.cast_le (α := ℝ)).mpr hc).trans ?_
  rw [mul_add]
  exact (sub_le_iff_le_add'.mp hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left (realBox_volume_le Z hy) (coverMass_nonneg h q)) le_rfl)

private theorem errors_le {X q : ℝ} (hX : 1 ≤ X) (hq : 1 ≤ q) (hqX : q ≤ X^(1/8:ℝ)) :
    q^4 + q^2 * (X^(9/8:ℝ))^(1/2:ℝ) ≤ 2 * (q^(5/6:ℝ) * mainScale X) := by
  have hx := zero_le_one.trans hX
  have hp := zero_le_one.trans hq
  have h1 : q^4 ≤ mainScale X := by
    refine (pow_le_pow_left₀ hp hqX 4).trans ?_
    rw [← Real.rpow_mul_natCast hx]
    exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1/8:ℝ) * (4:ℕ) ≤ 5/6)
  have h2 : q^2 * (X^(9/8:ℝ))^(1/2:ℝ) ≤ mainScale X := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hqX 2) (by positivity)).trans ?_
    rw [← Real.rpow_mul_natCast hx, ← Real.rpow_mul hx, ← Real.rpow_add (zero_lt_one.trans_le hX)]
    exact Real.rpow_le_rpow_of_exponent_le hX
      (by norm_num : (1/8:ℝ) * (2:ℕ) + 9/8*(1/2) ≤ 5/6)
  have h3 : mainScale X ≤ q^(5/6:ℝ) * mainScale X :=
    le_mul_of_one_le_left (Real.rpow_nonneg hx _) (Real.one_le_rpow hq (by norm_num))
  rw [two_mul]
  exact add_le_add (h1.trans h3) (h2.trans h3)

/-- The majorant field of CountingEstimates follows solely from the
lattice estimate and the proved uniform cover. -/
theorem majorant_of_discrepancy (h : ArithmeticInputs) {C : ℝ} (hC : 0 ≤ C)
    (hl : LatticeDiscrepancy C) :
    ∀ᶠ X in atTop, ∀ q : ℕ, (q : ℝ) ≤ X ^ (1 / 8 : ℝ) →
      ‖(fiber (conductor h ∘ classOf) X q).ncard / mainScale X‖ ≤
        (realVolume + 2*C) * weightedCover h (5/6) q := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  intro q hqX
  have hx := zero_lt_one.trans_le hX
  have hm : 0 < mainScale X := Real.rpow_pos_of_pos hx _
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le), div_le_iff₀ hm]
  by_cases hq : q = 0
  · rw [hq, fiber_zero (conductor h ∘ classOf) (conductor_dvd h), Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg realVolume_pos.le (by positivity))
      (weightedCover_nonneg ..)) hm.le
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hy : mainScale ((q:ℝ)*X/16) ≤ (q:ℝ)^(5/6:ℝ) * mainScale X := by
    unfold mainScale
    rw [← Real.mul_rpow (Nat.cast_nonneg _) hx.le]
    exact Real.rpow_le_rpow (by positivity) (div_le_self (by positivity) (by norm_num))
      (by norm_num)
  refine (fiber_le_of_discrepancy h hl hX (Nat.pos_of_ne_zero hq)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hy realVolume_pos.le)
      (mul_le_mul_of_nonneg_left (errors_le hX hq1 hqX) hC)) (coverMass_nonneg h q)).trans_eq ?_
  unfold weightedCover
  ring

end Conductor
