module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Tactic.Positivity

/-! The rational projective height of a nonzero integral tuple, with its
content retained. This is used for the four direction vectors on the graph. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open Finset

variable {ι : Type} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] [Fintype ι] in
theorem gcd_natAbs_cast (s : Finset ι) (z : ι → ℤ) :
    ((s.gcd (fun i => (z i).natAbs) : ℕ) : ℤ) = s.gcd z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [gcd_insert, gcd_insert, ← ih]
    simpa only [gcd_eq_nat_gcd, Int.gcd, Int.natAbs_natCast] using Int.coe_gcd (z i)
      ((s.gcd (fun i => (z i).natAbs) : ℕ) : ℤ)

omit [Nonempty ι] in
/-- Cancelling the content of a representative gives a primitive tuple. -/
theorem exists_primitive_vector (z : ι → ℤ) {g : ℕ}
    (hg : univ.gcd (fun i => (z i).natAbs) = g) (hpos : 0 < g) :
    ∃ y : ι → ℤ, univ.gcd y = 1 ∧ ∀ i, z i = (g : ℤ) * y i := by
  have he : univ.gcd z = (g : ℤ) := by rw [← gcd_natAbs_cast, hg]
  have hd (i : ι) : (g : ℤ) ∣ z i := he ▸ gcd_dvd (mem_univ i)
  choose y hy using hd
  refine ⟨y, ?_,hy⟩
  rw [show z = fun i => (g : ℤ) * y i from funext hy, Finset.gcd_mul_left,
    Int.normalize_coe_nat] at he
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hpos.ne') (he.trans (mul_one _).symm)

/-- The sup norm before removing the content. -/
theorem mulHeight_integral (z : ι → ℤ) {g : ℕ}
    (hg : univ.gcd (fun i => (z i).natAbs) = g) (hpos : 0 < g) :
    (g : ℝ) * Height.mulHeight (((↑) : ℤ → ℚ) ∘ z) =
      (univ.sup fun i => (z i).natAbs : ℕ) := by
  obtain ⟨y,hy,hz⟩ := exists_primitive_vector z hg hpos
  have hs : ((↑) : ℤ → ℚ) ∘ z = (g : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := by
    ext i
    simp [hz]
  rw [hs, Height.mulHeight_smul_eq_mulHeight _ (Nat.cast_ne_zero.mpr hpos.ne'),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hy]
  have he (i : ι) : (g : ℤ) * |y i| = ((z i).natAbs : ℤ) := by
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, Int.natCast_natAbs]
  have hmax : (g : ℤ) * (⨆ i, |y i|) =
      ((univ.sup fun i => (z i).natAbs : ℕ) : ℤ) := by
    apply le_antisymm
    · obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y i|)
      rw [← hi,he]
      exact_mod_cast Finset.le_sup (f := fun i => (z i).natAbs) (mem_univ i)
    · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup univ (univ_nonempty (α := ι))
        (fun i => (z i).natAbs)
      rw [hi]
      have h := mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun j => |y j|) i)
        (Int.natCast_nonneg g)
      rwa [he] at h
  exact_mod_cast hmax

theorem logHeight_integral (z : ι → ℤ) {g : ℕ}
    (hg : univ.gcd (fun i => (z i).natAbs) = g) (hpos : 0 < g) :
    Height.logHeight (((↑) : ℤ → ℚ) ∘ z) =
      Real.log (univ.sup fun i => (z i).natAbs : ℕ) - Real.log g := by
  rw [Height.logHeight_eq_log_mulHeight, ← mulHeight_integral z hg hpos,
    Real.log_mul (Nat.cast_ne_zero.mpr hpos.ne') (Height.mulHeight_pos _).ne',
    add_sub_cancel_left]

end Conductor.Diagonal
