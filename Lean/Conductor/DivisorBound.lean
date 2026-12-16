module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Conductor

theorem divisors_card_le_prod (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  classical
  let P := {p // p ∈ n.primeFactors}
  let C := (p : P) → Fin (n.factorization p + 1)
  have hd (d : {a // a ∈ n.divisors}) : d.val ≠ 0 :=
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.property).1 (Nat.pos_of_ne_zero hn)).ne'
  let code (a : {d // d ∈ n.divisors}) : C := fun p =>
    ⟨a.val.factorization p, Nat.lt_succ_of_le
      (((Nat.factorization_le_iff_dvd
        (hd a) hn).mpr
          (Nat.mem_divisors.mp a.property).1) p)⟩
  have hi : Function.Injective code := by
    intro a b h
    have hsupport (d : {d // d ∈ n.divisors}) :
        d.val.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono
      (Nat.mem_divisors.mp d.property).1 hn
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq
      (hd a)
      (hd b)
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact congrArg (fun z : C => (z ⟨p,hp⟩).val) h
    · have hz (d : {d // d ∈ n.divisors}) : d.val.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h' => hp (hsupport d h'))
      rw [hz a,hz b]
  have h := Fintype.card_le_of_injective code hi
  rw [Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  simpa using h.trans_eq (Finset.prod_attach n.primeFactors (fun p => n.factorization p + 1))

private theorem prod_nat_rpow {ι : Type*} (S : Finset ι) (a : ι → ℕ) (e : ℝ) :
    ∏ i ∈ S, (a i : ℝ)^e = ((∏ i ∈ S, a i : ℕ):ℝ)^e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]

/-- Elementary subpower bound for the divisor function, uniform in n. -/
theorem divisor_subpower {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C*(n:ℝ)^e := by
  classical
  obtain ⟨L,hL⟩ := exists_nat_ge ((2:ℝ)^e⁻¹)
  let u := (2:ℝ)^e - 1
  have hu : 0 < u := sub_pos.mpr (Real.one_lt_rpow (by norm_num) he)
  let B := 1 + u⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.mpr hu.le)
  refine ⟨B^L, pow_pos (zero_lt_one.trans_le hB) _, fun n hn => ?_⟩
  let S := n.primeFactors
  let k (p : ℕ) := n.factorization p
  let C (p : ℕ) := if p < L then B else 1
  have hlocal (p : ℕ) (hp : p ∈ S) :
      (k p : ℝ) + 1 ≤ C p * ((p:ℝ)^e)^(k p) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hpw : 1 ≤ (p:ℝ)^e := Real.one_le_rpow (by linarith) he.le
    by_cases hl : p < L
    · rw [show C p = B from ite_eq_left hl]
      have hpu : u ≤ (p:ℝ)^e - 1 :=
        sub_le_sub_right (Real.rpow_le_rpow (by norm_num) hp2 he.le) _
      have h := one_add_mul_sub_le_pow (show -1 ≤ (p:ℝ)^e by linarith) (k p)
      have h' := mul_le_mul_of_nonneg_left hpu (by positivity : (0:ℝ) ≤ k p)
      have hh : 1 + (k p : ℝ)*u ≤ ((p:ℝ)^e)^(k p) := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hB))
      have hku : 0 ≤ (k p : ℝ)*u := by positivity
      unfold B
      rw [inv_eq_one_div]
      field_simp
      nlinarith
    · have h₂ : (2:ℝ) ≤ (p:ℝ)^e := by
        have hl' : (L:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
        calc
          _ = ((2:ℝ)^e⁻¹)^e := by rw [Real.rpow_inv_rpow (by norm_num) he.ne']
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (hL.trans hl') he.le
      rw [show C p = 1 from ite_eq_right hl,one_mul]
      have hb := one_add_mul_sub_le_pow (show -1 ≤ (p:ℝ)^e by linarith) (k p)
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ (p:ℝ)^e-1 by linarith)
        (by positivity : (0:ℝ) ≤ k p)
      linarith
  have hprod : ∏ p ∈ S, C p ≤ B^L := by
    have hsize : (S.filter (· < L)).card ≤ L := by
      exact (Finset.card_le_card (t := Finset.range L)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans_eq (Finset.card_range L)
    unfold C
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,one_pow,mul_one]
    exact pow_le_pow_right₀ hB hsize
  have hP : ∏ p ∈ S, ((p:ℝ)^e)^(k p) = (n:ℝ)^e := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm e,
      Real.rpow_natCast_mul (Nat.cast_nonneg _), ← Nat.cast_pow]
    rw [prod_nat_rpow, Nat.prod_primeFactors_pow_factorization hn]
  calc
    _ ≤ (↑(∏ p ∈ S, (k p + 1)) : ℝ) := by exact_mod_cast divisors_card_le_prod n hn
    _ ≤ ∏ p ∈ S, C p * ((p:ℝ)^e)^(k p) := by
      push_cast
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,hP]
      exact mul_le_mul_of_nonneg_right hprod (by positivity)

/-- The number of dyadic intervals at natural height Y has subpower growth. -/
theorem logBins_subpower {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 0 < Y → (Nat.log 2 Y : ℝ) + 1 ≤ C*(Y:ℝ)^e := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 1/(e*Real.log 2),by positivity,?_⟩
  intro Y hY
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have h := Nat.pow_log_le_self 2 hY.ne'
  have h' : (2:ℝ)^(Nat.log 2 Y) ≤ (Y:ℝ) := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hh
  have hupper := (div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div Y he) hlog.le)
  have hpow : 1 ≤ (Y:ℝ)^e := Real.one_le_rpow (by exact_mod_cast hY) he.le
  calc
    _ ≤ Real.log (Y:ℝ) / Real.log 2 + 1 := by
      exact add_le_add ((le_div_iff₀ hlog).mpr hh) le_rfl
    _ ≤ (Y:ℝ)^e/e/Real.log 2 + (Y:ℝ)^e := add_le_add hupper hpow
    _ = _ := by ring

end Conductor
