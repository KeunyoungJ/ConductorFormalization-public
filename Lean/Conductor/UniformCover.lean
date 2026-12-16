module

public import Conductor.ScaledResidues
public import Conductor.ResidueCRT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The uniform congruence cover in v2, Lemma 4.1. -/

@[expose] public noncomputable section

open scoped Classical Function
namespace Conductor

open PrimitiveModel

theorem exists_prime_cover (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    ∃ S : Finset (ZMod (p.val^(2*k)) × ZMod (p.val^(2*k))),
      (∀ E : PrimitiveModel, p.val^k ∣ discriminantRatio (conductor h ∘ classOf) E →
        ((E.val.A : ZMod (p.val^(2*k))), (E.val.B : ZMod (p.val^(2*k)))) ∈ S) ∧
      (if k = 0 then S.card = 1
       else if 5 ≤ p.val then S.card ≤ 5*p.val^(3*k-1)
       else S.card ≤ p.val^17 * p.val^(3*k)) ∧
      (∀ (_hp5 : 5 ≤ p.val) (hk : k = 1),
        S = hk.symm ▸ (letI : NeZero (p.val^2) := ⟨pow_ne_zero _ p.property.ne_zero⟩
          discriminantResidues (p.val^2))) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨{(0,0)}, fun _ _ => ?_, Finset.card_singleton _, fun _ h => ?_⟩
    · have : Subsingleton (ZMod (p.val^(2*0))) := by simp; infer_instance
      rw [Finset.mem_singleton]
      exact Subsingleton.elim _ _
    · omega
  · by_cases hp5 : 5 ≤ p.val
    · obtain ⟨S,hcard,hmem,hone⟩ := exists_tame_cover h p.property hp5 (Nat.pos_of_ne_zero hk)
      exact ⟨S,hmem,by simp only [ite_eq_right hk, ite_eq_left hp5]; exact hcard, fun _ => hone⟩
    · have hp23 : p.val = 2 ∨ p.val = 3 := by
        have := p.property.two_le
        have h4 : p.val ≠ 4 := fun he => (show ¬Nat.Prime 4 by decide) (he ▸ p.property)
        omega
      obtain ⟨S,hcard,hmem⟩ := exists_wild_cover h hp23 (Nat.pos_of_ne_zero hk)
      exact ⟨S,hmem,by simpa [hk,hp5] using hcard, fun h5 _ => (hp5 h5).elim⟩

/-- The chosen local residue cover. It is independent of the integer curve being counted. -/
def primeCover (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :=
  (exists_prime_cover h p k).choose

/-- Proportion of the chosen classes at a single prime. -/
def primeCoverMass (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) : ℝ :=
  ((primeCover h p k).card : ℝ) / (p.val : ℝ) ^ (4*k)

theorem primeCoverMass_nonneg (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    0 ≤ primeCoverMass h p k := by
  unfold primeCoverMass
  positivity

theorem primeCoverMass_zero (h : ArithmeticInputs) (p : Nat.Primes) :
    primeCoverMass h p 0 = 1 := by
  have hs : (primeCover h p 0).card = 1 := (exists_prime_cover h p 0).choose_spec.2.1
  unfold primeCoverMass
  rw [hs]
  simp

theorem primeCoverMass_le (h : ArithmeticInputs) (p : Nat.Primes) {k : ℕ} (hk : 0 < k) :
    primeCoverMass h p k ≤
      if 5 ≤ p.val then 5 / (p.val : ℝ)^(k+1) else (p.val : ℝ)^17 / (p.val : ℝ)^k := by
  have hcard : (if k = 0 then (primeCover h p k).card = 1
    else if 5 ≤ p.val then (primeCover h p k).card ≤ 5*p.val^(3*k-1)
    else (primeCover h p k).card ≤ p.val^17 * p.val^(3*k)) :=
    (exists_prime_cover h p k).choose_spec.2.1
  simp only [ite_eq_right hk.ne'] at hcard
  unfold primeCoverMass
  have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  by_cases hh : 5 ≤ p.val
  · rw [ite_eq_left hh] at hcard ⊢
    have he : 4*k = (3*k-1) + (k+1) := by omega
    calc
      _ ≤ (5 * (p.val : ℝ)^(3*k-1)) / (p.val : ℝ)^(4*k) :=
        div_le_div_of_nonneg_right (by
          rw [← Nat.cast_pow, ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul]
          exact Nat.cast_le.mpr hcard) (pow_nonneg hp0.le _)
      _ = _ := by rw [he, pow_add]; field_simp
  · rw [ite_eq_right hh] at hcard ⊢
    calc
      _ ≤ ((p.val : ℝ)^17 * (p.val : ℝ)^(3*k)) / (p.val : ℝ)^(4*k) :=
        div_le_div_of_nonneg_right (by
          rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul]
          exact Nat.cast_le.mpr hcard) (pow_nonneg hp0.le _)
      _ = _ := by rw [show 4*k = 3*k+k by omega, pow_add]; field_simp

def coverFactor (h : ArithmeticInputs) (p k : ℕ) : ℝ :=
  if hp : p.Prime then primeCoverMass h ⟨p,hp⟩ k else 1

theorem coverFactor_zero (h : ArithmeticInputs) (p : ℕ) : coverFactor h p 0 = 1 := by
  unfold coverFactor
  split
  · apply primeCoverMass_zero
  · rfl

/-- The global proportion in the congruence cover at modulus r². -/
def coverMass (h : ArithmeticInputs) (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, coverFactor h p (r.factorization p)

theorem coverMass_one (h : ArithmeticInputs) : coverMass h 1 = 1 := by
  simp [coverMass, coverFactor_zero]

theorem coverMass_nonneg (h : ArithmeticInputs) (r : ℕ) : 0 ≤ coverMass h r := by
  apply Finset.prod_nonneg
  intro p _
  unfold coverFactor
  split
  · exact primeCoverMass_nonneg ..
  · exact zero_le_one

theorem coverMass_prime_pow (h : ArithmeticInputs) (p : Nat.Primes) (k : ℕ) :
    coverMass h (p.val^k) = primeCoverMass h p k := by
  by_cases hk : k = 0
  · subst k
    rw [pow_zero, coverMass_one, primeCoverMass_zero]
  · unfold coverMass
    rw [Nat.primeFactors_pow _ hk, p.property.primeFactors, Finset.prod_singleton,
      p.property.factorization_pow, Finsupp.single_eq_same, coverFactor, dite_eq_left p.property]
    cases p
    rfl

theorem coverMass_mul (h : ArithmeticInputs) {m n : ℕ} (hc : m.Coprime n) :
    coverMass h (m*n) = coverMass h m * coverMass h n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hc
    simp [hn, coverMass_one]
  by_cases hn : n = 0
  · subst n
    have he : m = 1 := by simpa using hc
    simp [he, coverMass_one]
  unfold coverMass
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hc.disjoint_primeFactors, Nat.factorization_mul_of_coprime hc]
  simp only [Finsupp.coe_add, Pi.add_apply]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    rw [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp
      (fun hn => Finset.disjoint_left.mp hc.disjoint_primeFactors hp hn), add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    rw [show m.factorization p = 0 from Finsupp.notMem_support_iff.mp
      (fun hm => Finset.disjoint_left.mp hc.disjoint_primeFactors hm hp), zero_add]

theorem exists_uniform_cover (h : ArithmeticInputs) {r : ℕ} (hr : 0 < r) :
    ∃ S : Finset (ZMod (r^2) × ZMod (r^2)),
      ((S.card : ℝ) / (r : ℝ)^4 = coverMass h r) ∧
      ∀ E : PrimitiveModel, r ∣ discriminantRatio (conductor h ∘ classOf) E →
        ((E.val.A : ZMod (r^2)), (E.val.B : ZMod (r^2))) ∈ S := by
  let ι := {p // p ∈ r.primeFactors}
  let P : Finset ι := r.primeFactors.attach
  let M (p : ι) := p.val^(2*r.factorization p.val)
  let Pr (p : ι) : Nat.Primes := ⟨p.val, (Nat.mem_primeFactors.mp p.property).1⟩
  let T (p : ι) : Finset (ZMod (M p) × ZMod (M p)) := primeCover h (Pr p) (r.factorization p.val)
  have hcop : Pairwise (Nat.Coprime on M) := by
    intro p q he
    exact ((Nat.coprime_primes (Pr p).property (Pr q).property).mpr
      (fun he' => he (Subtype.ext he'))).pow _ _
  have hprod : ∏ p ∈ P, M p = r^2 := by
    change (∏ p ∈ r.primeFactors.attach, (fun i : ℕ => i^(2*r.factorization i)) p.val) = _
    rw [Finset.prod_attach r.primeFactors (fun i : ℕ => i^(2*r.factorization i))]
    simp_rw [mul_comm 2, pow_mul]
    rw [Finset.prod_pow]
    exact congrArg (· ^ 2) (Nat.prod_primeFactors_pow_factorization hr.ne').symm
  have he := exists_combined_residues P M T hcop
  rw [hprod] at he
  obtain ⟨S,hmem,hfrac⟩ := he
  refine ⟨S, ?_, ?_⟩
  · rw [show (r : ℝ)^4 = (↑(r^2) : ℝ)^2 by push_cast; rw [← pow_mul], hfrac]
    unfold coverMass
    rw [← Finset.prod_attach r.primeFactors (fun i => coverFactor h i (r.factorization i))]
    apply Finset.prod_congr rfl
    intro p _
    simp only [T, M, coverFactor, dite_eq_left (Pr p).property, primeCoverMass, Pr, Nat.cast_pow, ← pow_mul]
    rw [show 2*r.factorization p.val*2 = 4*r.factorization p.val by omega]
  · intro E hq
    apply (hmem E.val.A E.val.B).mpr
    intro p _
    change _ ∈ primeCover h (Pr p) (r.factorization p.val)
    apply (exists_prime_cover h (Pr p) _).choose_spec.1
    exact ((Pr p).property.pow_dvd_iff_le_factorization hr.ne').mpr le_rfl |>.trans hq

end Conductor
