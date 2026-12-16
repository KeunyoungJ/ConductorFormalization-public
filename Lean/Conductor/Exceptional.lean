module

public import Conductor.Moment
public import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Conductor.PrimitiveModel

/-- On an axis, the other coefficient determines the model. -/
def axisCoefficient (E : PrimitiveModel) : ℤ := if E.val.A = 0 then E.val.B else E.val.A

theorem axisCoefficient_nonzero (E : PrimitiveModel) (h : E.val.A = 0 ∨ E.val.B = 0) :
    E.axisCoefficient ≠ 0 := by
  intro hz
  apply E.property.2
  by_cases hA : E.val.A = 0
  · rw [axisCoefficient, ite_eq_left hA] at hz
    simp [ShortModel.F, hA, hz]
  · have hB := h.resolve_left hA
    rw [axisCoefficient, ite_eq_right hA] at hz
    simp [ShortModel.F, hz, hB]

/-- Every prime exponent of the nonzero coefficient on either axis is less than six. -/
theorem axis_factorization_lt_six (E : PrimitiveModel) (h : E.val.A = 0 ∨ E.val.B = 0)
    (p : ℕ) : E.axisCoefficient.natAbs.factorization p < 6 := by
  by_cases hp : p.Prime
  · by_contra! hVal
    have hd : (p : ℤ) ^ 6 ∣ E.axisCoefficient := by
      rw [← Int.dvd_natAbs, ← Nat.cast_pow, Int.natCast_dvd_natCast,
        hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (axisCoefficient_nonzero E h))]
      exact hVal
    apply E.property.1 p hp
    by_cases hA : E.val.A = 0
    · rw [axisCoefficient, ite_eq_left hA] at hd
      exact ⟨by simp [hA], hd⟩
    · rw [axisCoefficient, ite_eq_right hA] at hd
      exact ⟨(pow_dvd_pow _ (by decide : 4 ≤ 6)).trans hd, by simp [h.resolve_left hA]⟩
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Product of the primes at least five dividing the nonzero axis coefficient. -/
def axisRadical (E : PrimitiveModel) : ℕ :=
  ∏ p ∈ E.axisCoefficient.natAbs.primeFactors.filter (5 ≤ ·), p

variable (N : PrimitiveModel → ℕ)

/-- The tame additive conductor rule gives r² ∣ N on both exceptional axes. -/
theorem axisRadical_sq_dvd (E : PrimitiveModel)
    (h : E.val.A = 0 ∨ E.val.B = 0) (hN : N E ≠ 0)
    (hAdd : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℤ) ∣ E.val.A → (p : ℤ) ∣ E.val.B → p ^ 2 ∣ N E) :
    E.axisRadical ^ 2 ∣ N E := by
  let primes := E.axisCoefficient.natAbs.primeFactors.filter (5 ≤ ·)
  have hprime {p : ℕ} (hp : p ∈ primes) : p.Prime :=
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hdN {p : ℕ} (hp : p ∈ primes) : p ^ 2 ∣ N E := by
    obtain ⟨hm, hp5⟩ := Finset.mem_filter.mp hp
    have hd := (Nat.mem_primeFactors.mp hm).2.1
    have hd' : (p : ℤ) ∣ E.axisCoefficient :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    by_cases hA : E.val.A = 0
    · rw [axisCoefficient, ite_eq_left hA] at hd'
      exact hAdd p (hprime hp) hp5 (by simp [hA]) hd'
    · rw [axisCoefficient, ite_eq_right hA] at hd'
      exact hAdd p (hprime hp) hp5 hd' (by simp [h.resolve_left hA])
  have hsubset : primes ⊆ (N E).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨hprime hp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hdN hp), hN⟩
  change (∏ p ∈ primes, p) ^ 2 ∣ N E
  rw [← Finset.prod_pow]
  calc
    _ ∣ ∏ p ∈ primes, p ^ (N E).factorization p :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        Nat.pow_dvd_pow p (((hprime hp).pow_dvd_iff_le_factorization hN).mp (hdN hp))
    _ ∣ ∏ p ∈ (N E).primeFactors, p ^ (N E).factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsubset
    _ = N E := (Nat.prod_primeFactors_pow_factorization hN).symm

/-- A positive conductor and the tame additive rule suffice for finiteness on the axes. -/
theorem exceptional_finite_of_tame (X : ℝ) (hN : ∀ E, 0 < N E)
    (hAdd : ∀ (E : PrimitiveModel) (p : ℕ), p.Prime → 5 ≤ p →
      (p : ℤ) ∣ E.val.A → (p : ℤ) ∣ E.val.B → p ^ 2 ∣ N E) :
    (exceptional N X).Finite := by
  let M : ℕ := (6 * ⌊X⌋₊) ^ 5
  have hBound (E : PrimitiveModel) (hE : E ∈ exceptional N X) : E.axisCoefficient.natAbs ≤ M := by
    have hAxis : E.val.A = 0 ∨ E.val.B = 0 := hE.2
    let z := E.axisCoefficient.natAbs
    have hz : z ≠ 0 := Int.natAbs_ne_zero.mpr (axisCoefficient_nonzero E hAxis)
    have hR : 0 < E.axisRadical := by
      unfold axisRadical
      exact Finset.prod_pos fun p hp =>
        (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
    have hNle : N E ≤ ⌊X⌋₊ := Nat.le_floor (show (N E : ℝ) < X from hE.1).le
    have hRle : E.axisRadical ≤ ⌊X⌋₊ := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_of_dvd (hN E) (axisRadical_sq_dvd N E hAxis (hN E).ne' (hAdd E))).trans hNle)
    have hdvd : z ∣ (6 * E.axisRadical) ^ 5 := by
      have hn : 6 * E.axisRadical ≠ 0 := (Nat.mul_pos (by decide) hR).ne'
      apply (Nat.factorization_le_iff_dvd hz (pow_ne_zero _ hn)).mp
      intro p
      by_cases hzero : z.factorization p = 0
      · rw [hzero]
        exact Nat.zero_le _
      obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp
        (show p ∈ z.primeFactors from Finsupp.mem_support_iff.mpr hzero)
      have hbase : p ∣ 6 * E.axisRadical := by
        by_cases hp5 : 5 ≤ p
        · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
            (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdiv, hz⟩, hp5⟩)) _
        · have hp2 := hp.two_le
          have hp4 : p ≠ 4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ hp)
          have h23 : p = 2 ∨ p = 3 := by omega
          have hsix : p ∣ 6 := by rcases h23 with rfl | rfl <;> decide
          exact dvd_mul_of_dvd_left hsix _
      have h₁ := (hp.dvd_iff_one_le_factorization hn).mp hbase
      simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
      have h₆ := axis_factorization_lt_six E hAxis p
      change z.factorization p < 6 at h₆
      omega
    exact (Nat.le_of_dvd (pow_pos (Nat.mul_pos (by decide) hR) _) hdvd).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hRle) 5)
  have hI := Set.finite_Icc (- (M : ℤ)) (M : ℤ)
  refine Set.Finite.of_injOn (f := fun E : PrimitiveModel => (E.val.A, E.val.B))
    ?_ ?_ (hI.prod hI)
  · intro E hE
    have hb := hBound E hE
    have hin (a : ℤ) (ha : a.natAbs ≤ M) : a ∈ Set.Icc (-(M : ℤ)) (M : ℤ) := by
      apply abs_le.mp
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr ha
    by_cases hA : E.val.A = 0
    · rw [axisCoefficient, ite_eq_left hA] at hb
      exact ⟨hin _ (by simp [hA]), hin _ hb⟩
    · have hB := hE.2.resolve_left hA
      rw [axisCoefficient, ite_eq_right hA] at hb
      exact ⟨hin _ hb, hin _ (by simp [hB])⟩
  · rintro ⟨⟨a, b⟩, _⟩ _ ⟨⟨c, d⟩, _⟩ _ h
    exact Subtype.ext (congrArg₂ ShortModel.mk (congrArg Prod.fst h) (congrArg Prod.snd h))

end Conductor.PrimitiveModel
