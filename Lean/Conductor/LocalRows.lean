module

public import Conductor.CoverDensity
public import Conductor.ScaledResidues
public import Conductor.MobiusTruncation
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Conductor.Local

open WeierstrassCurve Polynomial
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private theorem isSquare_of_norm_sub_one (u : ℤ_[p])
    (hu : ‖u - 1‖ < ‖(2 : ℤ_[p])‖ ^ 2) : IsSquare u := by
  let f : Polynomial ℤ_[p] := X ^ 2 - C u
  have ha : f.aeval (1 : ℤ_[p]) = 1 - u := by simp [f]
  have hb : f.derivative.aeval (1 : ℤ_[p]) = 2 := by simp [f, one_add_one_eq_two]
  have hH : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [ha, hb, norm_sub_rev]
    exact hu
  obtain ⟨z, hz, _⟩ := hensels_lemma hH
  exact ⟨z, by simpa [f, pow_two, sub_eq_zero, eq_comm] using hz⟩

private theorem isSquare_of_cube_dvd_sub_one (hp : p = 2 ∨ p = 3)
    (u : ℤ_[p]) (hu : (p : ℤ_[p]) ^ 3 ∣ u - 1) : IsSquare u := by
  have hnorm : ‖u - 1‖ ≤ (p : ℝ) ^ (-(3 : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (Ideal.mem_span_singleton.mpr hu)
  have hlt : (p : ℝ) ^ (-(3 : ℤ)) < ‖(2 : ℤ_[p])‖ ^ 2 := by
    rcases hp with rfl | rfl
    · rw [show (2 : ℤ_[2]) = (↑(2 : ℕ) : ℤ_[2]) by norm_num,
        PadicInt.norm_eq_zpow_neg_valuation (NeZero.ne _), PadicInt.valuation_p]
      norm_num
    · have hn : ‖(2 : ℤ_[3])‖ = 1 := by
        rw [show (2 : ℤ_[3]) = (↑(2 : ℤ) : ℤ_[3]) by norm_num,
          PadicInt.norm_intCast_eq_one_iff]
        decide
      rw [hn]
      norm_num
  exact isSquare_of_norm_sub_one p u (hnorm.trans_lt hlt)

/-- Two nonzero coefficients that agree to three digits past the valuation
have the same square class over the local field at 2 and 3. -/
theorem isSquare_div_of_residue (hp : p = 2 ∨ p = 3)
    {a b : ℤ_[p]} {n : ℕ} (ha : a ≠ 0) (hn : a.valuation + 3 ≤ n)
    (he : PadicInt.toZModPow n a = PadicInt.toZModPow n b) :
    IsSquare ((b : ℚ_[p]) / (a : ℚ_[p])) := by
  have hdiv : (p : ℤ_[p]) ^ n ∣ b - a := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, ← he, sub_self]
  obtain ⟨t, ht⟩ := (pow_dvd_pow (p : ℤ_[p]) hn).trans hdiv
  let ua : ℤ_[p]ˣ := PadicInt.unitCoeff ha
  have hua : a = (p : ℤ_[p]) ^ a.valuation * ua := by
    rw [mul_comm]
    exact PadicInt.unitCoeff_spec ha
  let u : ℤ_[p] := 1 + (p : ℤ_[p]) ^ 3 * (↑ua⁻¹ * t)
  have hu : (p : ℤ_[p]) ^ 3 ∣ u - 1 := ⟨↑ua⁻¹ * t, by simp [u]⟩
  obtain ⟨z, hz⟩ := isSquare_of_cube_dvd_sub_one p hp u hu
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hu' : b = a * u := by
    have hsub : b - a = a * (u - 1) := by
      have hdiff : u - 1 = (p : ℤ_[p]) ^ 3 * (↑ua⁻¹ * t) := by
        dsimp [u]
        ring
      calc
        _ = (p : ℤ_[p]) ^ a.valuation * (p : ℤ_[p]) ^ 3 * t := by rw [ht, pow_add]
        _ = (p : ℤ_[p]) ^ a.valuation * (p : ℤ_[p]) ^ 3 * (↑ua * ↑ua⁻¹) * t := by simp
        _ = ((p : ℤ_[p]) ^ a.valuation * ↑ua) * (u - 1) := by rw [hdiff]; ring
        _ = _ := by rw [← hua]
    rw [mul_sub] at hsub
    exact (sub_left_inj.mp (by simpa only [mul_one] using hsub))
  apply (div_eq_iff (PadicInt.coe_ne_zero.mpr ha)).mpr
  rw [hu', hz]
  push_cast
  ring

private theorem valuation_intCast (z : ℤ) :
    (z : ℤ_[p]).valuation = z.natAbs.factorization p := by
  have hp : p.Prime := Fact.out
  have he := Padic.valuation_intCast (p := p) z
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe, padicValInt,
    ← Nat.factorization_def _ hp] at he
  exact Int.ofNat_inj.mp he

/-- The large-discriminant branches have nonzero, low-valuation coefficients
even for p-adic pairs. A primitive integral lift transfers the valuation bounds. -/
theorem coeff_valuation_of_large_disc (hp : p = 2 ∨ p = 3) {x : Pair p}
    (hprim : primitiveAt p x) (hx : disc p x ≠ 0) (hv : 24 ≤ (disc p x).valuation) :
    x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1.valuation ≤ 3 ∧ x.2.valuation ≤ 4 := by
  obtain ⟨E, he⟩ := exists_primitiveModel_residue p 24 (by decide) x hprim
  have hp' : p.Prime := Fact.out
  have hred : PadicInt.toZModPow 24 (disc p (ofModel p E.val)) = 0 := by
    rw [disc_reduce p he, reduce_eq_zero, ← Ideal.mem_span_singleton]
    exact (PadicInt.mem_span_pow_iff_le_valuation _ hx 24).mpr hv
  let F := E.val.F.natAbs
  have hF : F ≠ 0 := Int.natAbs_ne_zero.mpr E.property.2
  have hdisc : p ^ 24 ∣ 16 * F := by
    rw [disc_ofModel, reduce_eq_zero, PadicInt.pow_p_dvd_int_iff, ← Int.natAbs_dvd_natAbs,
      Int.natAbs_pow, Int.natAbs_natCast, ShortModel.equationDiscriminant, Int.natAbs_mul] at hred
    exact hred
  have hval := (hp'.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hF)).mp hdisc
  rw [Nat.factorization_mul (by decide) hF] at hval
  change 24 ≤ (16 : ℕ).factorization p + F.factorization p at hval
  have h16 : (16 : ℕ).factorization p ≤ 4 := by
    rcases hp with rfl | rfl
    · rw [show (16 : ℕ) = 2^4 by decide, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
    · exact (Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 16)).le.trans (by decide)
  have hF20 : (p : ℤ)^20 ∣ E.val.F := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hp'.pow_dvd_iff_le_factorization hF).mpr (by omega)
  obtain ⟨ha, hb, hcases⟩ := PrimitiveModel.wild_large_valuations E hp (by decide : 13 < 20) hF20
  have hA : E.val.A.natAbs.factorization p ≤ 3 := by
    rcases hp with rfl | rfl <;> simp at hcases
    all_goals rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hB : E.val.B.natAbs.factorization p ≤ 4 := by
    rcases hp with rfl | rfl <;> simp at hcases
    all_goals rcases hcases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hAn : (E.val.A : ℤ_[p]) ≠ 0 := by exact_mod_cast ha
  have hBn : (E.val.B : ℤ_[p]) ≠ 0 := by exact_mod_cast hb
  have hAa : (E.val.A : ℤ_[p]).valuation ≤ 3 := by rwa [valuation_intCast]
  have hBb : (E.val.B : ℤ_[p]).valuation ≤ 4 := by rwa [valuation_intCast]
  have ⟨hxA, heA⟩ := order_preserved p hAn (show (E.val.A : ℤ_[p]).valuation < 24 by omega)
    (congrArg Prod.fst he)
  have ⟨hxB, heB⟩ := order_preserved p hBn (show (E.val.B : ℤ_[p]).valuation < 24 by omega)
    (congrArg Prod.snd he)
  exact ⟨hxA, hxB, heA ▸ hAa, heB ▸ hBb⟩

private instance (x : Pair p) : (curve p x).IsShortNF := ⟨rfl, rfl, rfl⟩

/-- The consequence of Freitas–Siksek, Lemma 4.3, that is used for the wild rows.
On the locus of negative j-valuation the conductor depends on the square
class of -c₆/c₄. Any use of this input must be visible in the theorem statement. -/
def PotentiallyMultiplicativeInput : Prop :=
  ∀ W V : WeierstrassCurve ℚ_[p], W.Δ ≠ 0 → V.Δ ≠ 0 →
    W.c₄ ≠ 0 → V.c₄ ≠ 0 → W.c₆ ≠ 0 → V.c₆ ≠ 0 →
    3 * W.c₄.valuation < W.Δ.valuation → 3 * V.c₄.valuation < V.Δ.valuation →
    IsSquare ((-V.c₆ / V.c₄) / (-W.c₆ / W.c₄)) →
      ∀ f : ℕ, HasExponent p W f → HasExponent p V f

private theorem wild_exponent_congruent (h : ArithmeticInput p) (hp : p = 2 ∨ p = 3)
    (hpm : PotentiallyMultiplicativeInput p) (x y : Pair p)
    (hpx : primitiveAt p x) (hpy : primitiveAt p y) (hx : disc p x ≠ 0) (hy : disc p y ≠ 0)
    (hvx : 24 ≤ (disc p x).valuation) (hvy : 24 ≤ (disc p y).valuation)
    (he : residue p 7 x = residue p 7 y) :
    exponent p h (curve p x) = exponent p h (curve p y) := by
  have hc4 (z : Pair p) : (curve p z).c₄ = -48 * (z.1 : ℚ_[p]) :=
    c₄_of_isShortNF ..
  have hc6 (z : Pair p) : (curve p z).c₆ = -864 * (z.2 : ℚ_[p]) :=
    c₆_of_isShortNF ..
  obtain ⟨hxa, hxb, hva, hvb⟩ := coeff_valuation_of_large_disc p hp hpx hx hvx
  obtain ⟨hya, hyb, hvya, _⟩ := coeff_valuation_of_large_disc p hp hpy hy hvy
  have hax : (x.1 : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hxa
  have hay : (y.1 : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hya
  have hbx : (x.2 : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hxb
  have hby : (y.2 : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hyb
  have h48 : (-48 : ℚ_[p]).valuation ≤ 4 := by
    rw [show (-48 : ℚ_[p]) = ((-48 : ℤ) : ℚ_[p]) by norm_num, Padic.valuation_intCast]
    have hpv : padicValInt p (-48) ≤ 4 := by
      by_contra! htoo
      have hdvd : (p : ℤ)^5 ∣ (-48 : ℤ) :=
        (padicValInt_dvd_iff (p := p) 5 (-48)).mpr (Or.inr htoo)
      rcases hp with rfl | rfl
      · exact (by decide : ¬(2 : ℤ)^5 ∣ (-48 : ℤ)) hdvd
      · exact (by decide : ¬(3 : ℤ)^5 ∣ (-48 : ℤ)) hdvd
    exact_mod_cast hpv
  have hneg (z : Pair p) (hz : (z.1 : ℚ_[p]) ≠ 0) (ha : z.1.valuation ≤ 3)
      (hd : 24 ≤ (disc p z).valuation) :
      3 * (curve p z).c₄.valuation < (curve p z).Δ.valuation := by
    rw [hc4, curve_delta, Padic.valuation_mul (by norm_num) hz, PadicInt.valuation_coe,
      PadicInt.valuation_coe]
    omega
  have hsqa := isSquare_div_of_residue p hp hxa (by omega : x.1.valuation + 3 ≤ 7)
    (congrArg Prod.fst he)
  have hsqb := isSquare_div_of_residue p hp hxb (by omega : x.2.valuation + 3 ≤ 7)
    (congrArg Prod.snd he)
  have hsq : IsSquare ((-(curve p y).c₆ / (curve p y).c₄) /
      (-(curve p x).c₆ / (curve p x).c₄)) := by
    rw [hc4, hc6, hc4, hc6,
      show (-(-864 * (y.2 : ℚ_[p])) / (-48 * (y.1 : ℚ_[p]))) /
        (-(-864 * (x.2 : ℚ_[p])) / (-48 * (x.1 : ℚ_[p]))) =
        ((y.2 : ℚ_[p]) / (x.2 : ℚ_[p])) / ((y.1 : ℚ_[p]) / (x.1 : ℚ_[p])) by
          field_simp]
    exact hsqb.div hsqa
  have hΔx : (curve p x).Δ ≠ 0 := by rwa [curve_delta, Ne, PadicInt.coe_eq_zero]
  have hΔy : (curve p y).Δ ≠ 0 := by rwa [curve_delta, Ne, PadicInt.coe_eq_zero]
  apply HasExponent.unique p _ (exponent_spec p h _ hΔy).1
  exact hpm _ _ hΔx hΔy
    (by rw [hc4]; exact mul_ne_zero (by norm_num) hax)
    (by rw [hc4]; exact mul_ne_zero (by norm_num) hay)
    (by rw [hc6]; exact mul_ne_zero (by norm_num) hbx)
    (by rw [hc6]; exact mul_ne_zero (by norm_num) hby)
    (hneg x hax hva hvx) (hneg y hay hvya hvy) hsq _
    (exponent_spec p h _ hΔx).1

/-- At 2 and 3 the primitive ratio threshold is determined modulo p^(k+c)
for one fixed c. The potentially multiplicative formula supplies the
high-discriminant case. -/
theorem wild_primitiveRatioAtLeast_congruence (h : ArithmeticInput p) (hs : StabilityInput p)
    (hp : p = 2 ∨ p = 3) (hpm : PotentiallyMultiplicativeInput p) :
    ∃ c : ℕ, 6 ≤ c ∧ ∀ k x y, disc p x ≠ 0 → disc p y ≠ 0 →
      residue p (k + c) x = residue p (k + c) y →
      (primitiveRatioAtLeast p h k x ↔ primitiveRatioAtLeast p h k y) :=
  primitiveRatioAtLeast_congruence p h hs 24 7 (wild_exponent_congruent p h hp hpm)

/-- Local conditions for p^k dividing the ratio and local primitivity when p^4
divides d. The admissible exponents of d are k or k-1. -/
def rowCondition (h : ArithmeticInput p) (k i : ℕ) (x : Pair p) : Prop :=
  primitiveRatioAtLeast p h k x ∨ (¬primitiveAt p x ∧ i < 4)

/-- At 2 and 3 the full local condition respects an additive precision loss.
The two coordinates may be given at higher precision independently. -/
theorem wild_rowCondition_congruence (h : ArithmeticInput p) (hs : StabilityInput p)
    (hp : p = 2 ∨ p = 3) (hpm : PotentiallyMultiplicativeInput p) :
    ∃ c : ℕ, 6 ≤ c ∧ ∀ k i x y, disc p x ≠ 0 → disc p y ≠ 0 →
      residue p (k + c) x = residue p (k + c) y →
      (rowCondition p h k i x ↔ rowCondition p h k i y) := by
  obtain ⟨c, hc, h⟩ := wild_primitiveRatioAtLeast_congruence p h hs hp hpm
  refine ⟨c, hc, fun k i x y hx hy he => ?_⟩
  have hprim := primitiveAt_iff p (show 6 ≤ k + c by omega) he
  simp only [rowCondition, h k x y hx hy he, hprim]

open MeasureTheory in
/-- Finite residue sets for the wild rows, with the exact Haar mass. The
discriminant-zero locus is excluded from the row count and has measure zero. -/
theorem wild_rowCondition_residues (h : ArithmeticInput p) (hs : StabilityInput p)
    (hp : p = 2 ∨ p = 3) (hpm : PotentiallyMultiplicativeInput p) :
    ∃ c : ℕ, 6 ≤ c ∧ ∀ k i, ∃ S : Finset (ZMod (p^(k+c)) × ZMod (p^(k+c))),
      (∀ x, disc p x ≠ 0 → (rowCondition p h k i x ↔ residue p (k+c) x ∈ S)) ∧
      (haarProbability p).real {x | disc p x ≠ 0 ∧ rowCondition p h k i x} =
        (S.card : ℝ) / (p : ℝ)^(2*(k+c)) := by
  classical
  obtain ⟨c, hc, hR⟩ := wild_rowCondition_congruence p h hs hp hpm
  refine ⟨c, hc, fun k i => ?_⟩
  let : NeZero (p^(k+c)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T : Set (Pair p) := {x | disc p x ≠ 0 ∧ rowCondition p h k i x}
  let S := (Set.toFinite (residue p (k+c) '' T)).toFinset
  have hS (x : Pair p) (hx : disc p x ≠ 0) : rowCondition p h k i x ↔ residue p (k+c) x ∈ S := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨x, ⟨hx, h⟩, rfl⟩,
      fun ⟨y, hy, he⟩ => (hR k i y x hy.1 hx he).mp hy.2⟩
  refine ⟨S, hS, ?_⟩
  let V : Set (Pair p) := {x | residue p (k+c) x ∈ S}
  let D : Set (Pair p) := {x | disc p x = 0}
  have hset : T = V \ D := by
    ext x
    change (disc p x ≠ 0 ∧ rowCondition p h k i x) ↔
      residue p (k+c) x ∈ S ∧ disc p x ≠ 0
    by_cases hx : disc p x = 0
    · simp [hx]
    · simp only [hx, ne_eq, not_false_eq_true, true_and, and_true, hS x hx]
  change (haarProbability p).real T = _
  rw [hset, measureReal_sdiff_null (by simp [D, Measure.real_def, haarProbability_disc_zero]),
    show V = {x | residue p (k+c) x ∈ S} from rfl, haarProbability_residues]

open MeasureTheory in
/-- The Haar mass is bounded by the primitive cover and the nonprimitive mass
when the primitivity test is absent. -/
theorem rowCondition_mass_le (h : ArithmeticInputs)
    (hs : ∀ (q : ℕ) [Fact q.Prime], StabilityInput q) (k i : ℕ) :
    (haarProbability p).real {x | disc p x ≠ 0 ∧ rowCondition p (h p) k i x} ≤
      primeCoverMass h ⟨p, Fact.out⟩ k + (if i < 4 then (p : ℝ) ^ (-10 : ℤ) else 0) := by
  let P : Nat.Primes := ⟨p, Fact.out⟩
  let U : Set (Pair p) := {x | residue p (2 * k) x ∈ primeCover h P k}
  let V : Set (Pair p) := if i < 4 then {x | ¬primitiveAt p x} else ∅
  have hcover : {x | disc p x ≠ 0 ∧ rowCondition p (h p) k i x} ⊆ U ∪ V := by
    intro x hx
    obtain ⟨hn, hprim | ⟨hnot, hi⟩⟩ := hx
    · left
      obtain ⟨hpx, hv⟩ := hprim
      let j := (disc p x).valuation - exponent p (h p) (curve p x)
      have hj : k ≤ j := by omega
      have hmem : x ∈ stratum p (h p) j := ⟨hpx, hn,
        (Nat.sub_add_cancel (exponent_le_disc p (h p) hn)).symm⟩
      obtain ⟨n, hn'⟩ := stratum_congruence p (h p) (hs p) j
      let m := max 6 (max n (2*k))
      obtain ⟨E, he⟩ := exists_primitiveModel_residue p m (le_max_left ..) x hpx
      have he' := residue_mono p (show n ≤ m by unfold m; omega) he
      have hf := (ofModel_mem_stratum_iff p h E j).mp ((hn' _ _ he').mpr hmem)
      have hq : PrimitiveModel.discriminantRatio (conductor h ∘ PrimitiveModel.classOf) E ≠ 0 :=
        (PrimitiveModel.discriminantRatio_pos (conductor h ∘ PrimitiveModel.classOf)
          E (conductor_dvd h E)).ne'
      have hd := ((Fact.out : p.Prime).pow_dvd_iff_le_factorization hq).mpr (hf ▸ hj)
      have hm := (exists_prime_cover h P k).choose_spec.1 E hd
      change residue p (2*k) x ∈ primeCover h P k
      rw [← residue_mono p (show 2*k ≤ m by unfold m; omega) he]
      simpa only [residue, ofModel, map_intCast, primeCover, P] using hm
    · exact Or.inr (by simpa [V, hi] using hnot)
  have hu : (haarProbability p).real U = primeCoverMass h P k := by
    dsimp only [U, primeCoverMass]
    rw [haarProbability_residues, show 2 * (2*k) = 4*k by ring]
  have hv : (haarProbability p).real V = (if i < 4 then (p : ℝ) ^ (-10 : ℤ) else 0) := by
    split_ifs with hi
    · simpa [V, hi] using haarProbability_nonprimitive p
    · simp [V, hi]
  exact (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans_eq (by rw [hu, hv]))

private theorem tame_exponent_eq (h : ArithmeticInputs)
    (hs : StabilityInput p) (hp : 5 ≤ p) {x : Pair p}
    (hpx : primitiveAt p x) (hx : disc p x ≠ 0) :
    exponent p (h p) (curve p x) =
      if (p : ℤ_[p]) ∣ disc p x then (if (p : ℤ_[p]) ∣ x.1 then 2 else 1) else 0 := by
  classical
  obtain ⟨n, hn⟩ := hs x hx
  let m := max n 6
  obtain ⟨E, he⟩ := exists_primitiveModel_residue p m (le_max_right ..) x hpx
  have hΔx : (curve p x).Δ ≠ 0 := by rwa [curve_delta, Ne, PadicInt.coe_eq_zero]
  have hΔE : disc p (ofModel p E.val) ≠ 0 := by
    rw [disc_ofModel, Int.cast_ne_zero, ShortModel.equationDiscriminant]
    exact mul_ne_zero (by decide) E.property.2
  have hf := (exponent_spec p (h p) _ hΔx).1
  have hfE := hn _ hΔE (residue_mono p (le_max_left ..) he.symm) _ hf
  rw [curve_ofModel] at hfE
  rw [HasExponent.unique p hfE (E.localIndex_spec h p).1,
    E.localIndex_tame h (Fact.out : p.Prime) hp]
  have h₁ := residue_mono p (show 1 ≤ m by unfold m; omega) he
  have heA : PadicInt.toZModPow 1 (E.val.A : ℤ_[p]) = PadicInt.toZModPow 1 x.1 :=
    congrArg Prod.fst h₁
  have hA : ((p : ℤ) ∣ E.val.A) ↔ (p : ℤ_[p]) ∣ x.1 := by
    rw [← pow_one (p : ℤ), ← PadicInt.pow_p_dvd_int_iff, ← reduce_eq_zero, heA, reduce_eq_zero, pow_one]
  have hdisc : (p : ℤ_[p]) ∣ disc p x ↔ (p : ℤ) ∣ E.val.equationDiscriminant := by
    rw [← pow_one (p : ℤ_[p]), ← reduce_eq_zero, ← disc_reduce p h₁,
      disc_ofModel, reduce_eq_zero, PadicInt.pow_p_dvd_int_iff, pow_one]
  have h16 : ¬ (p : ℤ) ∣ (-16 : ℤ) := by
    intro hd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
    have htwo := (Fact.out : p.Prime).dvd_of_dvd_pow (show p ∣ 2^4 from hd)
    have := Nat.le_of_dvd (by decide) htwo
    omega
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have hF : (p : ℤ_[p]) ∣ disc p x ↔ (p : ℤ) ∣ E.val.F := by
    rw [hdisc, ShortModel.equationDiscriminant, hprime.dvd_mul, or_iff_right h16]
  simp only [hA, hF]

/-- At tame primes, the ratio condition on a primitive nonsingular pair is a
divisibility condition with exponent k+1 on unit rows and k+2 on the others. -/
theorem tame_primitiveRatioAtLeast_iff (h : ArithmeticInputs) (hs : StabilityInput p)
    (hp : 5 ≤ p) {k : ℕ} (hk : 0 < k) {x : Pair p} (hx : disc p x ≠ 0) :
    primitiveRatioAtLeast p (h p) k x ↔
      primitiveAt p x ∧ (p : ℤ_[p]) ^ (k + if (p : ℤ_[p]) ∣ x.1 then 2 else 1) ∣ disc p x := by
  classical
  simp only [primitiveRatioAtLeast]
  apply and_congr_right
  intro hprim
  have hpow (n : ℕ) : (p : ℤ_[p])^n ∣ disc p x ↔ n ≤ (disc p x).valuation := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hx]
  rw [tame_exponent_eq p h hs hp hprim hx, hpow]
  by_cases hd : (p : ℤ_[p]) ∣ disc p x
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd]
    have hz : (disc p x).valuation = 0 := by
      have hn : ¬ 1 ≤ (disc p x).valuation := by
        intro h
        exact hd (by simpa only [Ideal.mem_span_singleton, pow_one] using
          (PadicInt.mem_span_pow_iff_le_valuation _ hx 1).mpr h)
      omega
    omega

/-- The tame rows use a polynomial divisibility condition with a primitivity
test at primes whose exponent in d is at least four. -/
def tameRow (k i : ℕ) (x : Pair p) : Prop :=
  (i < 4 ∨ primitiveAt p x) ∧
    (p : ℤ_[p])^(k + if (p : ℤ_[p]) ∣ x.1 then 2 else 1) ∣ disc p x

theorem tame_rowCondition_iff (h : ArithmeticInputs) (hs : StabilityInput p)
    (hp : 5 ≤ p) {k i : ℕ} (hk : 0 < k) (hki : k ≤ i + 1)
    {x : Pair p} (hx : disc p x ≠ 0) :
    rowCondition p (h p) k i x ↔ tameRow p k i x := by
  rw [rowCondition, tame_primitiveRatioAtLeast_iff p h hs hp hk hx, tameRow]
  by_cases hprim : primitiveAt p x
  · simp only [hprim, true_and, not_true_eq_false, false_and, or_false, or_true]
  · have hdiv : i < 4 →
        (p : ℤ_[p])^(k + if (p : ℤ_[p]) ∣ x.1 then 2 else 1) ∣ disc p x := by
      intro hi
      have hAB : (p : ℤ_[p])^4 ∣ x.1 ∧ (p : ℤ_[p])^6 ∣ x.2 := by
        simpa only [primitiveAt, not_not] using hprim
      have hdA : (p : ℤ_[p])^12 ∣ x.1^3 := by
        simpa only [← pow_mul] using pow_dvd_pow_of_dvd hAB.1 3
      have hdB : (p : ℤ_[p])^12 ∣ x.2^2 := by
        simpa only [← pow_mul] using pow_dvd_pow_of_dvd hAB.2 2
      have h12 : (p : ℤ_[p])^12 ∣ disc p x :=
        dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hdA _) (dvd_mul_of_dvd_right hdB _)) _
      exact (pow_dvd_pow _ (by split <;> omega)).trans h12
    simp only [hprim, false_and, not_false_eq_true, true_and, false_or, or_false]
    exact ⟨fun hi => ⟨hi, hdiv hi⟩, And.left⟩

/-- On nonunit tame rows, changing A modulo p^k preserves the polynomial
row condition. Unit rows require a square-root change of the B coordinate. -/
theorem tameRow_congruent_nonunit {k i : ℕ} (hk : 0 < k) (hki : i ≤ k)
    {a a' b : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    (he : PadicInt.toZModPow k a = PadicInt.toZModPow k a') :
    tameRow p k i (a,b) ↔ tameRow p k i (a',b) := by
  have hdiff : (p : ℤ_[p])^k ∣ a' - a := by
    rw [← reduce_eq_zero, map_sub, ← he, sub_self]
  have ha' : (p : ℤ_[p]) ∣ a' := by
    have had := (pow_dvd_pow (p : ℤ_[p]) (show 1 ≤ k by omega)).trans hdiff
    rw [pow_one] at had
    simpa only [sub_add_cancel] using dvd_add had ha
  have hA4 (hi : 4 ≤ i) : ((p : ℤ_[p])^4 ∣ a) ↔ ((p : ℤ_[p])^4 ∣ a') := by
    rw [← reduce_eq_zero, ← reduce_eq_zero]
    have hsmall : residue p 4 (a,b) = residue p 4 (a',b) :=
      residue_mono p (hi.trans hki) (Prod.ext he rfl)
    rw [show PadicInt.toZModPow 4 a = PadicInt.toZModPow 4 a' from congrArg Prod.fst hsmall]
  have hd : (p : ℤ_[p])^(k+2) ∣ disc p (a',b) - disc p (a,b) := by
    have hquad : (p : ℤ_[p])^2 ∣ a'^2 + a'*a + a^2 := by
      rw [pow_two, pow_two, pow_two]
      exact dvd_add (dvd_add (mul_dvd_mul ha' ha') (mul_dvd_mul ha' ha)) (mul_dvd_mul ha ha)
    have hp : (p : ℤ_[p])^(k+2) ∣ (a' - a) * (a'^2 + a'*a + a^2) := by
      rw [pow_add]
      exact mul_dvd_mul hdiff hquad
    refine (dvd_mul_of_dvd_right hp (-64)).trans ?_
    apply dvd_of_eq
    dsimp [disc]
    ring
  have hD : (p : ℤ_[p])^(k+2) ∣ disc p (a,b) ↔ (p : ℤ_[p])^(k+2) ∣ disc p (a',b) := by
    exact ⟨fun h => by simpa only [sub_add_cancel] using dvd_add hd h,
      fun h => by simpa only [sub_sub_cancel] using dvd_sub h hd⟩
  simp only [tameRow, ha, ha', ite_true, hD]
  refine and_congr_left fun _ => ?_
  by_cases hi : i < 4
  · simp [hi]
  · simp only [hi, false_or, primitiveAt, hA4 (by omega)]

private theorem unit_of_not_dvd_prime {a : ℤ_[p]} (ha : ¬ (p : ℤ_[p]) ∣ a) : IsUnit a := by
  by_contra h
  exact ha ((PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h))

/-- Unit tame rows in the same first residue class are carried to one
another by multiplication of B by a p-adic unit. -/
theorem tameRow_unit_transport (hp : 5 ≤ p) (k i : ℕ) {a a' : ℤ_[p]}
    (ha : ¬ (p : ℤ_[p]) ∣ a) (he : PadicInt.toZModPow 1 a = PadicInt.toZModPow 1 a') :
    ∃ v : ℤ_[p]ˣ, ∀ b, tameRow p k i (a,b) ↔ tameRow p k i (a',(v : ℤ_[p])*b) := by
  have hdiff : (p : ℤ_[p]) ∣ a' - a := by
    rw [← pow_one (p : ℤ_[p]), ← reduce_eq_zero, map_sub, ← he, sub_self]
  have ha' : ¬ (p : ℤ_[p]) ∣ a' := fun hd => ha (by
    simpa only [sub_sub_cancel] using dvd_sub hd hdiff)
  obtain ⟨u, hu⟩ := unit_of_not_dvd_prime p ha
  obtain ⟨u', hu'⟩ := unit_of_not_dvd_prime p ha'
  let q : ℤ_[p]ˣ := u' * u⁻¹
  have hq : (q : ℤ_[p]) * a = a' := by rw [← hu, ← hu']; simp [q, mul_assoc]
  have hsub : (q : ℤ_[p]) - 1 = (a' - a) * (↑u⁻¹ : ℤ_[p]) := by
    rw [← hu, ← hu', sub_mul]
    simp [q]
  have hqdiv : (p : ℤ_[p]) ∣ (q : ℤ_[p]) - 1 := by
    rw [hsub]
    exact dvd_mul_of_dvd_left hdiff _
  have hq3 : (p : ℤ_[p]) ∣ (q : ℤ_[p])^3 - 1 := by
    rw [show (q : ℤ_[p])^3 - 1 = ((q : ℤ_[p]) - 1) * ((q : ℤ_[p])^2 + q + 1) by ring]
    exact dvd_mul_of_dvd_left hqdiv _
  have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
    rw [show (2 : ℤ_[p]) = (↑(2 : ℤ) : ℤ_[p]) by norm_num, PadicInt.norm_intCast_eq_one_iff]
    apply Nat.Coprime.isCoprime ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr (by omega))
  have hnorm : ‖(q : ℤ_[p])^3 - 1‖ < ‖(2 : ℤ_[p])‖^2 := by
    rw [h2, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr hq3
  obtain ⟨z, hz⟩ := isSquare_of_norm_sub_one _ _ hnorm
  have hqUnit : IsUnit ((q : ℤ_[p])^3) := by exact (q.isUnit.pow 3)
  have hzUnit : IsUnit z := isUnit_of_dvd_unit (dvd_mul_right _ _) (hz ▸ hqUnit)
  obtain ⟨v, hv⟩ := hzUnit
  have hv₂ : (v : ℤ_[p])^2 = (q : ℤ_[p])^3 := by rw [hv, hz, pow_two]
  refine ⟨v, fun b => ?_⟩
  have hprim (c : ℤ_[p]) (hc : ¬(p : ℤ_[p]) ∣ c) (b : ℤ_[p]) : primitiveAt p (c,b) :=
    fun he => hc ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans he.1)
  simp only [tameRow, hprim _ ha, hprim _ ha', or_true, true_and, ha, ha', ite_false]
  have hdisc : disc p (a',(v : ℤ_[p]) * b) = (q : ℤ_[p])^3 * disc p (a,b) := by
    rw [← hq]
    simp only [disc, mul_pow, hv₂]
    ring
  rw [hdisc]
  exact hqUnit.dvd_mul_left.symm

private theorem right_nonunit_row_one (hp : 5 ≤ p) {a b : ℤ_[p]}
    (ha : (p : ℤ_[p]) ∣ a) :
    (p : ℤ_[p])^3 ∣ disc p (a,b) ↔ (p : ℤ_[p])^2 ∣ b := by
  have hp' : p.Prime := Fact.out
  have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp').mpr (by omega)
  have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp').mpr (by omega)
  have hunit (n : ℕ) (hn : Nat.Coprime n p) : IsUnit (n : ℤ_[p]) := by
    rw [← Int.cast_natCast, PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
    exact hn.isCoprime
  have h16 : IsUnit (-16 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, norm_neg, ← PadicInt.isUnit_iff]
    exact hunit 16 (by rw [show (16 : ℕ) = 2^4 by decide]; exact h2.pow_left _)
  have h27 : IsUnit (27 : ℤ_[p]) := hunit 27 (by
    rw [show (27 : ℕ) = 3^3 by decide]
    exact h3.pow_left _)
  change _ ∣ (-16 : ℤ_[p]) * (4*a^3 + 27*b^2) ↔ _
  rw [h16.dvd_mul_left]
  have ha₃ : (p : ℤ_[p])^3 ∣ 4*a^3 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ha 3) _
  rw [dvd_add_right ha₃, h27.dvd_mul_left]
  by_cases hb : b = 0
  · simp [hb]
  have hpow (n : ℕ) (z : ℤ_[p]) (hz : z ≠ 0) : (p : ℤ_[p])^n ∣ z ↔ n ≤ z.valuation := by
    rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hz]
  rw [hpow _ _ (pow_ne_zero 2 hb), hpow _ _ hb, PadicInt.valuation_pow]
  omega

/-- The vertical residue can be taken modulo p^(2k), including k=1 on
nonunit rows. -/
theorem tameRow_right_congruence (hp : 5 ≤ p) {k i : ℕ} (hk : 0 < k) (hki : i ≤ k)
    {a b b' : ℤ_[p]} (he : PadicInt.toZModPow (2*k) b = PadicInt.toZModPow (2*k) b') :
    tameRow p k i (a,b) ↔ tameRow p k i (a,b') := by
  have he' : residue p (2*k) (a,b) = residue p (2*k) (a,b') := Prod.ext rfl he
  have hdiv (n : ℕ) (hn : n ≤ 2*k) :
      (p : ℤ_[p])^n ∣ disc p (a,b) ↔ (p : ℤ_[p])^n ∣ disc p (a,b') := by
    rw [← reduce_eq_zero, ← reduce_eq_zero, disc_reduce p (residue_mono p hn he')]
  unfold tameRow
  by_cases ha : (p : ℤ_[p]) ∣ a
  · simp only [ite_eq_left ha]
    by_cases hk1 : k = 1
    · subst k
      have hi : i < 4 := by omega
      simp only [hi, true_or, true_and]
      rw [right_nonunit_row_one p hp ha, right_nonunit_row_one p hp ha,
        ← reduce_eq_zero, ← reduce_eq_zero, he]
    · rw [hdiv (k+2) (by omega)]
      refine and_congr_left fun _ => ?_
      by_cases hi : i < 4
      · simp [hi]
      · rw [primitiveAt_iff p (by omega) he']
  · simp only [ite_eq_right ha, hdiv (k+1) (by omega)]
    have hpr (z : ℤ_[p]) : primitiveAt p (a,z) :=
      fun h => ha ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h.1)
    simp only [hpr, or_true, true_and]

/-- The allowed vertical residues in one tame row. -/
noncomputable def tameRowResidues (k i : ℕ) (a : ℤ_[p]) : Finset (ZMod (p^(2*k))) :=
  let : NeZero (p^(2*k)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  (Set.toFinite (PadicInt.toZModPow (2*k) '' {b | tameRow p k i (a,b)})).toFinset

theorem mem_tameRowResidues (hp : 5 ≤ p) {k i : ℕ} (hk : 0 < k) (hki : i ≤ k)
    (a b : ℤ_[p]) :
    PadicInt.toZModPow (2*k) b ∈ tameRowResidues p k i a ↔ tameRow p k i (a,b) := by
  rw [tameRowResidues, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨c, hc, he⟩ => (tameRow_right_congruence p hp hk hki he).mp hc,
    fun hb => ⟨b, hb, rfl⟩⟩

theorem card_tameRowResidues_eq (hp : 5 ≤ p) {k i : ℕ} (hk : 0 < k) (hki : i ≤ k)
    {a a' : ℤ_[p]} (he : PadicInt.toZModPow k a = PadicInt.toZModPow k a') :
    (tameRowResidues p k i a).card = (tameRowResidues p k i a').card := by
  by_cases ha : (p : ℤ_[p]) ∣ a
  · have hset : {b | tameRow p k i (a,b)} = {b | tameRow p k i (a',b)} := by
      ext b
      exact tameRow_congruent_nonunit p hk hki ha he
    simp only [tameRowResidues, hset]
  · have h₁ : PadicInt.toZModPow 1 a = PadicInt.toZModPow 1 a' :=
      congrArg Prod.fst (residue_mono p hk (x := (a,0)) (y := (a',0)) (Prod.ext he rfl))
    obtain ⟨v, hv⟩ := tameRow_unit_transport p hp k i ha h₁
    let u := Units.map (PadicInt.toZModPow (2*k)).toMonoidHom v
    have heq : (tameRowResidues p k i a).map (Units.mulLeft u).toEmbedding =
        tameRowResidues p k i a' := by
      ext b
      constructor
      · intro hb
        obtain ⟨b₀, hb₀, heb⟩ := Finset.mem_map.mp hb
        rw [tameRowResidues, Set.Finite.mem_toFinset] at hb₀
        obtain ⟨z, hz, rfl⟩ := hb₀
        have he' : PadicInt.toZModPow (2*k) ((v : ℤ_[p]) * z) = b := by
          rw [map_mul]
          change (u : ZMod (p^(2*k))) * PadicInt.toZModPow (2*k) z = b
          exact heb
        exact he' ▸ (mem_tameRowResidues p hp hk hki _ _).mpr ((hv z).mp hz)
      · intro hb
        rw [tameRowResidues, Set.Finite.mem_toFinset] at hb
        obtain ⟨z, hz, rfl⟩ := hb
        have he' : (v : ℤ_[p]) * ((↑v⁻¹ : ℤ_[p]) * z) = z := by simp [← mul_assoc]
        have hz₀ := (hv ((↑v⁻¹ : ℤ_[p]) * z)).mpr (he'.symm ▸ hz)
        refine Finset.mem_map.mpr ⟨_, (mem_tameRowResidues p hp hk hki _ _).mpr hz₀, ?_⟩
        change PadicInt.toZModPow (2*k) (v : ℤ_[p]) *
          PadicInt.toZModPow (2*k) ((↑v⁻¹ : ℤ_[p]) * z) = PadicInt.toZModPow (2*k) z
        rw [← map_mul, he']
    rw [← heq, Finset.card_map]

open PrimitiveModel ScaledModel in
/-- The conductor compatibility for the explicit weighted unit change of
coordinates. This comparison only concerns the wild primes. -/
def UnitScaleInput (h : ArithmeticInputs) : Prop :=
  ∀ (E : ScaledModel), ¬ p ∣ E.2.val →
    exponent p (h p) (curve p (ofModel p E.equation)) = localIndex h E.1 p

theorem primitiveAt_scaled_iff (E : ScaledModel) :
    primitiveAt p (ofModel p E.equation) ↔ ¬ p ∣ E.2.val := by
  have hp : p.Prime := Fact.out
  change ¬ ((p : ℤ_[p])^4 ∣ (E.equation.A : ℤ_[p]) ∧ (p : ℤ_[p])^6 ∣ (E.equation.B : ℤ_[p])) ↔ _
  rw [PadicInt.pow_p_dvd_int_iff, PadicInt.pow_p_dvd_int_iff]
  change ¬ ((p : ℤ)^4 ∣ (E.2.val : ℤ)^4 * E.1.val.A ∧
    (p : ℤ)^6 ∣ (E.2.val : ℤ)^6 * E.1.val.B) ↔ _
  constructor
  · intro h hd
    have hd' := Int.natCast_dvd_natCast.mpr hd
    exact h ⟨(pow_dvd_pow_of_dvd hd' 4).trans (dvd_mul_right _ _),
      (pow_dvd_pow_of_dvd hd' 6).trans (dvd_mul_right _ _)⟩
  · intro h hd
    have hcop : IsCoprime (p : ℤ) (E.2.val : ℤ) :=
      ((hp.coprime_iff_not_dvd).mpr h).isCoprime
    exact E.1.property.1 p hp
      ⟨hcop.pow_left.pow_right.dvd_of_dvd_mul_left hd.1,
       hcop.pow_left.pow_right.dvd_of_dvd_mul_left hd.2⟩

open PrimitiveModel in
theorem tame_unitScaleInput (h : ArithmeticInputs) (hs : StabilityInput p) (hp5 : 5 ≤ p) :
    UnitScaleInput p h := by
  intro E hpS
  have hp : p.Prime := Fact.out
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdS : ¬ (p : ℤ) ∣ (E.2.val : ℤ) := fun h => hpS (Int.natCast_dvd_natCast.mp h)
  have hD : disc p (ofModel p E.equation) ≠ 0 := by
    rw [disc_ofModel, Int.cast_ne_zero, ShortModel.equationDiscriminant]
    exact mul_ne_zero (by decide) E.equation_nonsingular
  rw [tame_exponent_eq p h hs hp5 ((primitiveAt_scaled_iff p E).mpr hpS) hD,
    E.1.localIndex_tame h hp hp5]
  have hcoeff : (p : ℤ_[p]) ∣ (ofModel p E.equation).1 ↔ (p : ℤ) ∣ E.1.val.A := by
    change (p : ℤ_[p]) ∣ (E.equation.A : ℤ_[p]) ↔ _
    rw [← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one]
    change (p : ℤ) ∣ (E.2.val : ℤ)^4 * E.1.val.A ↔ _
    rw [hprime.dvd_mul, or_iff_right (fun hd => hdS (hprime.dvd_of_dvd_pow hd))]
  have hd16 : ¬ (p : ℤ) ∣ (-16 : ℤ) := by
    intro h
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at h
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2^4 from h))
    omega
  have hdisc : (p : ℤ_[p]) ∣ disc p (ofModel p E.equation) ↔ (p : ℤ) ∣ E.1.val.F := by
    rw [disc_ofModel, ← pow_one (p : ℤ_[p]), PadicInt.pow_p_dvd_int_iff, pow_one,
      ShortModel.equationDiscriminant, hprime.dvd_mul, or_iff_right hd16,
      ScaledModel.equation, ShortModel.F_scale, hprime.dvd_mul,
      or_iff_right (fun hd => hdS (hprime.dvd_of_dvd_pow hd))]
  simp only [hcoeff, hdisc]

open PrimitiveModel ScaledModel in
/-- Relate the local row predicate to the actual positive integer ratio.
At primes of the scale, the primitivity condition forces k ≤ 4. Otherwise
the unit-scale compatibility transports the exponent from the primitive model. -/
theorem rowCondition_of_scaled_iff (h : ArithmeticInputs) (hu : UnitScaleInput p h)
    (E : ScaledModel) {k i : ℕ} (hki : k ≤ i + 1) :
    rowCondition p (h p) k i (ofModel p E.equation) ↔
      p^k ∣ ratio (conductor h ∘ classOf) E ∧ (i < 4 ∨ ¬ p ∣ E.2.val) := by
  let N := conductor h ∘ classOf
  have hp : p.Prime := Fact.out
  have hdvd := conductor_dvd h E.1
  have hq : discriminantRatio N E.1 ≠ 0 := (discriminantRatio_pos N E.1 hdvd).ne'
  have hr : ratio N E ≠ 0 := mul_ne_zero (pow_ne_zero _ E.2.property.ne') hq
  have hdisc : E.equation.equationDiscriminant.natAbs =
      ratio N E * N E.1 := by
    rw [ratio_mul N E hdvd, ShortModel.equationDiscriminant, Int.natAbs_mul]
    rfl
  have hval : (disc p (ofModel p E.equation)).valuation =
      (ratio N E).factorization p + localIndex h E.1 p := by
    rw [disc_ofModel, valuation_intCast, hdisc, Nat.factorization_mul hr
      (conductor_pos N E.1 hdvd).ne', Finsupp.add_apply]
    exact congrArg (_ + ·) (conductor_factorization h E.1 p)
  simp only [rowCondition, primitiveRatioAtLeast, primitiveAt_scaled_iff, hval]
  by_cases hpS : p ∣ E.2.val
  · simp only [hpS, not_true_eq_false, false_and, not_false_eq_true, true_and,
      false_or, or_false]
    refine ⟨fun hi => ⟨?_, hi⟩, And.right⟩
    have h12 : p^12 ∣ ratio N E := (pow_dvd_pow_of_dvd hpS 12).trans (dvd_mul_right _ _)
    exact (pow_dvd_pow _ (by omega)).trans h12
  · rw [hu E hpS, hp.pow_dvd_iff_le_factorization hr]
    simp only [hpS, not_false_eq_true, true_and, not_true_eq_false, false_and, or_false, or_true,
      Nat.add_le_add_iff_right, and_true]

end Conductor.Local
