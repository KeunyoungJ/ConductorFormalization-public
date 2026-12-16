module

public import Conductor.LocalRowAverage
public import Conductor.RowEstimates
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Measure.Real

@[expose] public noncomputable section

open MeasureTheory
open scoped Classical Function

namespace Conductor

open PrimitiveModel ScaledModel Local

private theorem exponent_bounds {r d p : ℕ} (hr : r ≠ 0) (hd : d ∣ r)
    (hsf : Squarefree (r/d)) :
    d.factorization p ≤ r.factorization p ∧ r.factorization p ≤ d.factorization p + 1 := by
  have hd₀ := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hr)).ne'
  have he := Nat.div_mul_cancel hd
  have hf := congrArg (fun n : ℕ => n.factorization p) he
  rw [Nat.factorization_mul hsf.ne_zero hd₀, Finsupp.add_apply] at hf
  have hsf' := hsf.natFactorization_le_one p
  omega

private theorem rowConditions_iff (h : ArithmeticInputs) {r d : ℕ} (hr : r ≠ 0) (hd : d ∣ r)
    (hsf : Squarefree (r/d))
    (hu : ∀ p : ℕ, ∀ [Fact p.Prime], UnitScaleInput p h) (E : ScaledModel) :
    (∀ p : r.primeFactors,
      letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
      rowCondition p.val (h p.val) (r.factorization p.val) (d.factorization p.val)
        (ofModel p.val E.equation)) ↔
      r ∣ ratio (conductor h ∘ classOf) E ∧ divisorPrimitive E.equation d := by
  let q := ratio (conductor h ∘ classOf) E
  have hq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ E.2.property.ne')
    (discriminantRatio_pos _ _ (conductor_dvd h E.1)).ne'
  have hd₀ := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hr)).ne'
  have hprim (p : ℕ) [Fact p.Prime] :
      (¬ ((p : ℤ)^4 ∣ E.equation.A ∧ (p : ℤ)^6 ∣ E.equation.B)) ↔ ¬ p ∣ E.2.val := by
    have hh := primitiveAt_scaled_iff p E
    change (¬ ((p : ℤ_[p])^4 ∣ (E.equation.A : ℤ_[p]) ∧
      (p : ℤ_[p])^6 ∣ (E.equation.B : ℤ_[p]))) ↔ _ at hh
    rwa [PadicInt.pow_p_dvd_int_iff, PadicInt.pow_p_dvd_int_iff] at hh
  have hlocal (p : r.primeFactors) :
      letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
      rowCondition p.val (h p.val) (r.factorization p.val) (d.factorization p.val)
        (ofModel p.val E.equation) ↔
      p.val^(r.factorization p.val) ∣ q ∧ (d.factorization p.val < 4 ∨ ¬ p.val ∣ E.2.val) := by
    let : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    exact rowCondition_of_scaled_iff p.val h (hu p.val) E (exponent_bounds hr hd hsf).2
  simp_rw [hlocal]
  constructor
  · intro hh
    refine ⟨(Nat.factorization_prime_le_iff_dvd hr hq).mp ?_, ?_⟩
    · intro p hp
      by_cases hpR : p ∣ r
      · exact (hp.pow_dvd_iff_le_factorization hq).mp
          (hh ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpR, hr⟩⟩).1
      · rw [(Nat.factorization_eq_zero_iff r p).mpr (Or.inr (Or.inl hpR))]
        exact Nat.zero_le _
    · intro p hp hp4
      let : Fact p.Prime := ⟨hp⟩
      have hpD : p ∣ d := (dvd_pow_self p (by decide : 4 ≠ 0)).trans hp4
      have h4 := (hp.pow_dvd_iff_le_factorization hd₀).mp hp4
      have hpLocal := (hh ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpD.trans hd, hr⟩⟩).2
      exact (hprim p).mpr (hpLocal.resolve_left (not_lt.mpr h4))
  · rintro ⟨hqr, hpD⟩ p
    have hp := (Nat.mem_primeFactors.mp p.property).1
    let : Fact p.val.Prime := ⟨hp⟩
    refine ⟨((hp.pow_dvd_iff_le_factorization hr).mpr le_rfl).trans hqr, ?_⟩
    by_cases h4 : d.factorization p.val < 4
    · exact Or.inl h4
    · exact Or.inr ((hprim p.val).mp (hpD p.val hp
        ((hp.pow_dvd_iff_le_factorization hd₀).mpr (not_lt.mp h4))))

private theorem periodicRows_of_local (p : ℕ) [Fact p.Prime] (h : ArithmeticInput p)
    (k i m n : ℕ) [NeZero (p^m)] [NeZero (p^n)]
    (hR : RowResidues p h k i m n) :
    PeriodicRows (p^m) (p^n) (fun E => rowCondition p h k i (ofModel p E.equation))
      ((haarProbability p).real {x | disc p x ≠ 0 ∧ rowCondition p h k i x}) := by
  obtain ⟨T, w, hT, hw, hm⟩ := hR
  refine ⟨inferInstance, inferInstance, fun a => T (a : ZMod (p^n)), w, ?_, ?_, ?_, ?_⟩
  · intro a
    have hA := hw (a.val : ℤ_[p])
    rw [(map_natCast _ _).trans (ZMod.natCast_zmod_val a)] at hA
    rw [← hA]
    positivity
  · intro a
    simpa only [Nat.cast_pow, map_intCast] using hw (a : ℤ_[p])
  · intro E
    have hD : disc p (ofModel p E.equation) ≠ 0 := by
      rw [disc_ofModel, Int.cast_ne_zero]
      exact mul_ne_zero (by decide) E.equation_nonsingular
    simpa only [ofModel, map_intCast] using (hT _ hD).symm
  · simpa only [Nat.cast_pow] using hm

private def loss (c₂ c₃ p : ℕ) : ℕ :=
  if p = 2 then c₂ else if p = 3 then c₃ else 0

private theorem prod_loss_le (r c₂ c₃ : ℕ) :
    (∏ p ∈ r.primeFactors, p^(loss c₂ c₃ p)) ≤ 2^c₂ * 3^c₃ := by
  let s : Finset ℕ := {2,3}
  have he : (∏ p ∈ r.primeFactors, p^(loss c₂ c₃ p)) =
      ∏ p ∈ r.primeFactors ∩ s, p^(loss c₂ c₃ p) := by
    symm
    refine Finset.prod_subset (Finset.inter_subset_left) ?_
    intro p hp hn
    have hn' : p ∉ s := fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)
    have h₂ : p ≠ 2 := fun e => hn' (by simp [s,e])
    have h₃ : p ≠ 3 := fun e => hn' (by simp [s,e])
    simp [loss,h₂,h₃]
  rw [he]
  refine (Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right ?_).trans ?_
  · intro p hp _
    have hp' : p = 2 ∨ p = 3 := by simpa [s] using hp
    rcases hp' with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  · simp [s, loss]

/-- The manuscript's global row conditions follow from the two wild local inputs.
The tame row transports and the product of the local row averages are proved. -/
theorem rowCongruences_of_wild (h : ArithmeticInputs)
    (hs : ∀ (p : ℕ) [Fact p.Prime], StabilityInput p)
    (hpm : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) → PotentiallyMultiplicativeInput p)
    (hu : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3) → UnitScaleInput p h) :
    RowCongruences h := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c₂, _, h₂⟩ := wild_rowResidues 2 (h 2) (hs 2) (Or.inl rfl) (hpm 2 (Or.inl rfl))
  obtain ⟨c₃, _, h₃⟩ := wild_rowResidues 3 (h 3) (hs 3) (Or.inr rfl) (hpm 3 (Or.inr rfl))
  have ht (p : ℕ) [Fact p.Prime] (hp : ¬(p = 2 ∨ p = 3)) : 5 ≤ p := by
    have hp' := (Fact.out : p.Prime).two_le
    have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ (Fact.out : p.Prime))
    omega
  have hunit (p : ℕ) [Fact p.Prime] : UnitScaleInput p h := by
    by_cases hp : p = 2 ∨ p = 3
    · exact hu p hp
    · exact tame_unitScaleInput p h (hs p) (ht p hp)
  let C := 2^c₂ * 3^c₃
  refine ⟨C, by unfold C; positivity, fun r d hr hd hsf => ?_⟩
  let m (p : ℕ) := r.factorization p + loss c₂ c₃ p
  let n (p : ℕ) := (if p = 2 ∨ p = 3 then r.factorization p else 2*r.factorization p) + loss c₂ c₃ p
  let M (p : r.primeFactors) := p.val^(m p.val)
  let L (p : r.primeFactors) := p.val^(n p.val)
  let P (p : r.primeFactors) (E : ScaledModel) : Prop :=
    letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    rowCondition p.val (h p.val) (r.factorization p.val) (d.factorization p.val) (ofModel p.val E.equation)
  let ρ (p : r.primeFactors) : ℝ :=
    letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
    (haarProbability p.val).real {x | disc p.val x ≠ 0 ∧
      rowCondition p.val (h p.val) (r.factorization p.val) (d.factorization p.val) x}
  have hdata (p : r.primeFactors) : PeriodicRows (M p) (L p) (P p) (ρ p) := by
    obtain ⟨hp, hpR, _⟩ := Nat.mem_primeFactors.mp p.property
    let : Fact p.val.Prime := ⟨hp⟩
    let k := r.factorization p.val
    let i := d.factorization p.val
    let : NeZero (p.val^(m p.val)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let : NeZero (p.val^(n p.val)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    apply periodicRows_of_local p.val (h p.val) k i (m p.val) (n p.val)
    by_cases hpW : p.val = 2 ∨ p.val = 3
    · rcases hpW with he | he
      · simpa [m,n,k,i,loss,he] using h₂ (r.factorization 2) (d.factorization 2)
      · simpa [m,n,k,i,loss,he] using h₃ (r.factorization 3) (d.factorization 3)
    · obtain ⟨hi, hki⟩ := exponent_bounds (p := p.val) hr.ne' hd hsf
      have hk := hp.factorization_pos_of_dvd hr.ne' hpR
      have hp₂ : p.val ≠ 2 := fun e => hpW (Or.inl e)
      have hp₃ : p.val ≠ 3 := fun e => hpW (Or.inr e)
      simpa [m,n,loss,hpW,hp₂,hp₃] using tame_rowResidues p.val h (hs p.val) (ht p.val hpW) hk hi hki
  have hcop (f : ℕ → ℕ) : Pairwise (Nat.Coprime on fun p : r.primeFactors => p.val^(f p.val)) := by
    intro p q hpq
    exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp p.property).1
      (Nat.mem_primeFactors.mp q.property).1).mpr (fun e => hpq (Subtype.ext e))).pow _ _
  have hrows := periodicRows_finset Finset.univ M L P ρ (hcop m) (hcop n) (fun p _ => hdata p)
  have hLoss : (∏ p : r.primeFactors, p.val^(loss c₂ c₃ p.val)) =
      ∏ p ∈ r.primeFactors, p^(loss c₂ c₃ p) :=
    Finset.prod_coe_sort r.primeFactors (fun p => p^(loss c₂ c₃ p))
  have hM : ∏ p : r.primeFactors, M p ≤ C*r := by
    simp only [M, m, pow_add, Finset.prod_mul_distrib, ← Nat.prod_primeFactors_coe_pow_factorization hr.ne']
    rw [hLoss, mul_comm C r]
    exact Nat.mul_le_mul_left _ (prod_loss_le r c₂ c₃)
  have hL : ∏ p : r.primeFactors, L p ≤ C*r^2 := by
    calc
      _ ≤ ∏ p : r.primeFactors, p.val^(2*r.factorization p.val + loss c₂ c₃ p.val) := by
        apply Finset.prod_le_prod
        intro p _
        apply pow_le_pow_right₀ (Nat.mem_primeFactors.mp p.property).1.one_le
        unfold n
        split <;> omega
      _ = r^2 * ∏ p ∈ r.primeFactors, p^(loss c₂ c₃ p) := by
        simp only [pow_add, Finset.prod_mul_distrib, mul_comm 2 (r.factorization _), pow_mul]
        rw [Finset.prod_pow Finset.univ 2 (fun p : r.primeFactors => p.val^r.factorization p.val),
          ← Nat.prod_primeFactors_coe_pow_factorization hr.ne', hLoss]
      _ ≤ _ := by rw [mul_comm C]; exact Nat.mul_le_mul_left _ (prod_loss_le r c₂ c₃)
  refine ⟨_, _, hM, hL, ?_⟩
  obtain ⟨hM', hL', T, w, hw, hcard, hT, hm⟩ := hrows
  refine ⟨hM', hL', T, w, hw, hcard, fun E => ?_, ?_⟩
  · simpa only [Finset.mem_univ, true_implies, P] using
      (hT E).trans (by simpa only [Finset.mem_univ, true_implies, P] using
        rowConditions_iff h hr.ne' hd hsf hunit E)
  · simpa [rowMass, ρ] using hm

end Conductor
