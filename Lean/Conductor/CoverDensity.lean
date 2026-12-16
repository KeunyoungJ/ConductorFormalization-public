module

public import Conductor.CoverSummability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The uniform cover bounds the Haar mass of each exact conductor-ratio stratum. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical
namespace Conductor.Local

open PrimitiveModel

/-- Every finite congruence class containing a locally primitive pair contains a
globally primitive integer model. Choose a positive A and avoid the other prime
divisors of A by making B congruent to 1 there. -/
theorem exists_primitiveModel_residue (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 6 ≤ n)
    (x : Pair p) (hx : primitiveAt p x) :
    ∃ E : PrimitiveModel, residue p n (ofModel p E.val) = residue p n x := by
  have hp : p.Prime := Fact.out
  let : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let z := residue p n x
  let A := z.1.val + p^n
  let P := A.primeFactors.erase p
  let M := ∏ t ∈ P, t
  have hA : 0 < A := Nat.add_pos_right _ (pow_pos hp.pos _)
  have hc : (p^n).Coprime M := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨htp, htA⟩ := Finset.mem_erase.mp ht
    exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp htA).1).mpr
      (fun e => htp e.symm)
  let b := Nat.chineseRemainder hc z.2.val 1
  let E : ShortModel := ⟨A,b.val⟩
  have he : residue p n (ofModel p E) = residue p n x := by
    change residue p n (ofModel p E) = z
    refine Prod.ext ?_ ?_
    · change PadicInt.toZModPow n ((A : ℤ) : ℤ_[p]) = z.1
      rw [map_intCast, Int.cast_natCast]
      simp [A]
    · change PadicInt.toZModPow n ((b.val : ℤ) : ℤ_[p]) = z.2
      rw [map_intCast, Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr b.property.1,
        ZMod.natCast_zmod_val]
  have hpE := (primitiveAt_iff p hn he).mpr hx
  have hprim : E.IsPrimitive := by
    intro t ht hdiv
    by_cases htp : t = p
    · subst t
      apply hpE
      simpa only [ofModel, PadicInt.pow_p_dvd_int_iff] using hdiv
    · have htA : t ∣ A := by
        have h := (dvd_pow_self (t : ℤ) (by decide : (4 : ℕ) ≠ 0)).trans hdiv.1
        exact Int.natCast_dvd_natCast.mp h
      have htP : t ∈ P := Finset.mem_erase.mpr ⟨htp, Nat.mem_primeFactors.mpr ⟨ht, htA, hA.ne'⟩⟩
      have htM : t ∣ M := Finset.dvd_prod_of_mem id htP
      have htB : t ∣ b.val := by
        have h := (dvd_pow_self (t : ℤ) (by decide : (6 : ℕ) ≠ 0)).trans hdiv.2
        exact Int.natCast_dvd_natCast.mp h
      have hmod := b.property.2.of_dvd htM
      have hzero := (Nat.modEq_zero_iff_dvd.mpr htB).symm.trans hmod
      exact ht.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hzero.symm)
  have hns : E.IsNonsingular := by
    have hA' : 0 < (A : ℤ) := by exact_mod_cast hA
    change 4 * (A : ℤ)^3 + 27 * (b.val : ℤ)^2 ≠ 0
    positivity
  exact ⟨⟨E,hprim,hns⟩, he⟩

theorem stratum_subset_primeCover (h : ArithmeticInputs) (p : Nat.Primes)
    (hs : ∀ (r : ℕ) [Fact r.Prime], StabilityInput r) (k : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    stratum p.val (h p.val) k ⊆ {x | residue p.val (2*k) x ∈ primeCover h p k} := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨n, hn⟩ := stratum_congruence p.val (h p.val) (hs p.val) k
  let m := max 6 (max n (2*k))
  intro x hx
  obtain ⟨E, he⟩ := exists_primitiveModel_residue p.val m (by dsimp [m]; omega) x hx.1
  have hn' : residue p.val n (ofModel p.val E.val) = residue p.val n x :=
    residue_mono p.val (by dsimp [m]; omega) he
  have hq := (ofModel_mem_stratum_iff p.val h E k).mp ((hn _ _ hn').mpr hx)
  have hq0 := (discriminantRatio_pos (conductor h ∘ classOf) E (conductor_dvd h E)).ne'
  have hd := (p.property.pow_dvd_iff_le_factorization hq0).mpr hq.ge
  have hmem : ((E.val.A : ZMod (p.val^(2*k))), (E.val.B : ZMod (p.val^(2*k)))) ∈
      primeCover h p k := (exists_prime_cover h p k).choose_spec.1 E hd
  change residue p.val (2*k) x ∈ primeCover h p k
  rw [← residue_mono p.val (show 2*k ≤ m by dsimp [m]; omega) he]
  simpa only [residue, ofModel, map_intCast] using hmem

end Conductor.Local

namespace Conductor

theorem localDensity_le_primeCoverMass (h : ArithmeticInputs) (p : Nat.Primes)
    (hs : ∀ (r : ℕ) [Fact r.Prime], Local.StabilityInput r) (k : ℕ) :
    localDensity h p k ≤ primeCoverMass h p k := by
  let : Fact p.val.Prime := ⟨p.property⟩
  unfold localDensity primeCoverMass
  refine (measureReal_mono (μ := Local.haarProbability p.val)
    (Local.stratum_subset_primeCover h p hs k)).trans_eq ?_
  rw [Local.haarProbability_residues, show 2*(2*k) = 4*k by ring]

end Conductor
