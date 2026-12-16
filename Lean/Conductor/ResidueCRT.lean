module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Conductor.ResidueMeasure
import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public noncomputable section

open scoped Classical Function

namespace Conductor

variable {m n : ℕ} (h : m.Coprime n)

def pairCRT :
    (ZMod (m * n) × ZMod (m * n)) ≃ (ZMod m × ZMod m) × (ZMod n × ZMod n) where
  toFun z := (((ZMod.chineseRemainder h z.1).1, (ZMod.chineseRemainder h z.2).1),
    ((ZMod.chineseRemainder h z.1).2, (ZMod.chineseRemainder h z.2).2))
  invFun z := ((ZMod.chineseRemainder h).symm (z.1.1, z.2.1),
    (ZMod.chineseRemainder h).symm (z.1.2, z.2.2))
  left_inv z := by simp
  right_inv z := by simp

/-- Combine congruence conditions on coefficient pairs at coprime moduli. -/
def combineResidues (S : Finset (ZMod m × ZMod m)) (T : Finset (ZMod n × ZMod n)) :
    Finset (ZMod (m * n) × ZMod (m * n)) :=
  (S ×ˢ T).map (pairCRT h).symm.toEmbedding

theorem mem_combineResidues_int (S : Finset (ZMod m × ZMod m)) (T : Finset (ZMod n × ZMod n))
    (a b : ℤ) :
    ((a : ZMod (m * n)), (b : ZMod (m * n))) ∈ combineResidues h S T ↔
      ((a : ZMod m), (b : ZMod m)) ∈ S ∧ ((a : ZMod n), (b : ZMod n)) ∈ T := by
  have he : pairCRT h ((a : ZMod (m * n)), (b : ZMod (m * n))) =
      (((a : ZMod m), (b : ZMod m)), ((a : ZMod n), (b : ZMod n))) := by
    simp [pairCRT]
  unfold combineResidues
  constructor
  · rintro hz
    obtain ⟨z, hz, hz'⟩ := Finset.mem_map.mp hz
    change (pairCRT h).symm z = _ at hz'
    have ez := (pairCRT h).symm_apply_eq.mp hz'
    simpa [ez, he] using Finset.mem_product.mp hz
  · intro hz
    refine Finset.mem_map.mpr
      ⟨(((a : ZMod m), (b : ZMod m)), ((a : ZMod n), (b : ZMod n))),
        Finset.mem_product.mpr hz, ?_⟩
    exact (pairCRT h).symm_apply_eq.mpr he.symm

theorem card_combineResidues (S : Finset (ZMod m × ZMod m)) (T : Finset (ZMod n × ZMod n)) :
    (combineResidues h S T).card = S.card * T.card := by
  simp [combineResidues]

theorem proportion_combineResidues
    (S : Finset (ZMod m × ZMod m)) (T : Finset (ZMod n × ZMod n)) :
    ((combineResidues h S T).card : ℝ) / ((m : ℝ) * n) ^ 2 =
      ((S.card : ℝ) / (m : ℝ) ^ 2) * ((T.card : ℝ) / (n : ℝ) ^ 2) := by
  rw [card_combineResidues, Nat.cast_mul, mul_pow, mul_div_mul_comm]

/-- The single residue set for a finite list of local conditions has the product proportion. -/
theorem exists_combined_residues {ι : Type*} (P : Finset ι) (M : ι → ℕ)
    (S : ∀ i, Finset (ZMod (M i) × ZMod (M i)))
    (hcoprime : Pairwise (Nat.Coprime on M)) :
    ∃ T : Finset (ZMod (∏ i ∈ P, M i) × ZMod (∏ i ∈ P, M i)),
      (∀ a b : ℤ, ((a : ZMod (∏ i ∈ P, M i)), (b : ZMod (∏ i ∈ P, M i))) ∈ T ↔
        ∀ i ∈ P, ((a : ZMod (M i)), (b : ZMod (M i))) ∈ S i) ∧
      (T.card : ℝ) / (↑(∏ i ∈ P, M i) : ℝ) ^ 2 =
        ∏ i ∈ P, ((S i).card : ℝ) / (M i : ℝ) ^ 2 := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    refine ⟨Finset.univ, fun _ _ => ⟨fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ => Finset.mem_univ _⟩, ?_⟩
    simp
  | insert i P hi ih =>
    obtain ⟨T, hT, hcard⟩ := ih
    have hc : (M i).Coprime (∏ j ∈ P, M j) := Nat.Coprime.prod_right fun j hj =>
      hcoprime (fun he => hi (he ▸ hj))
    generalize hM : (∏ j ∈ insert i P, M j) = N
    have hN : N = M i * ∏ j ∈ P, M j := hM.symm.trans (Finset.prod_insert hi)
    rw [hN]
    refine ⟨combineResidues hc (S i) T, ?_, ?_⟩
    · intro a b
      rw [mem_combineResidues_int, hT]
      simp
    · rw [Nat.cast_mul, proportion_combineResidues, hcard, Finset.prod_insert hi]

/-- For fixed q and finitely many primes, the imposed p-adic conditions are
exactly one set of integer residue classes with the product of their Haar densities. -/
theorem finite_strata_residues (h : ArithmeticInputs)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], Local.StabilityInput p)
    (P : Finset Nat.Primes) (q : ℕ) :
    ∃ (M : ℕ) (T : Finset (ZMod M × ZMod M)),
      0 < M ∧
      (∀ E : ShortModel, ((E.A : ZMod M), (E.B : ZMod M)) ∈ T ↔
        ∀ p ∈ P,
          letI : Fact p.val.Prime := ⟨p.property⟩
          Local.ofModel p.val E ∈ Local.stratum p.val (h p.val) (q.factorization p.val)) ∧
      (T.card : ℝ) / (M : ℝ) ^ 2 = ∏ p ∈ P, localDensity h p (q.factorization p.val) := by
  have hex (p : Nat.Primes) :
      ∃ (m : ℕ) (S : Finset (ZMod (p.val ^ m) × ZMod (p.val ^ m))),
        (∀ E : ShortModel, ((E.A : ZMod (p.val ^ m)), (E.B : ZMod (p.val ^ m))) ∈ S ↔
          letI : Fact p.val.Prime := ⟨p.property⟩
          Local.ofModel p.val E ∈ Local.stratum p.val (h p.val) (q.factorization p.val)) ∧
        localDensity h p (q.factorization p.val) = (S.card : ℝ) / (p.val : ℝ) ^ (2 * m) := by
    let : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨m, S, hS, hmass⟩ :=
      Local.density_eq_residue_proportion p.val (h p.val) (hs p.val) (q.factorization p.val)
    refine ⟨m, S, fun E => ?_, hmass⟩
    simpa only [Local.residue, Local.ofModel, map_intCast] using (hS (Local.ofModel p.val E)).symm
  choose m S hS hmass using hex
  let M (p : Nat.Primes) := p.val ^ m p
  have hcop : Pairwise (Nat.Coprime on M) := by
    intro p r hpr
    exact ((Nat.coprime_primes p.property r.property).mpr (fun e => hpr (Subtype.ext e))).pow _ _
  obtain ⟨T, hT, hfrac⟩ := exists_combined_residues P M S hcop
  refine ⟨_, T, Finset.prod_pos (fun p _ => pow_pos p.property.pos _), fun E => ?_, ?_⟩
  · simpa only [hS] using hT E.A E.B
  · rw [hfrac]
    apply Finset.prod_congr rfl
    intro p _
    rw [hmass, show (M p : ℝ) = (p.val : ℝ) ^ m p by simp [M], ← pow_mul, mul_comm (m p) 2]

end Conductor
