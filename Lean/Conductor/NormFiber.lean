module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An integral implementation of the norm-fibre step in v2, Lemma 4.2.
After removing a common divisor and fixing signs, the residue and a dyadic
interval for the second coordinate determine the pair. This includes the
split case and either sign of the quadratic coefficient. -/

@[expose] public noncomputable section

namespace Conductor.NormFiber

open scoped Classical

theorem norm_identity {A B p l : ℤ} (h : 4*A^3 + 27*B^2 = l*p^2) :
    (27*B)^2 - 27*l*p^2 = -108*A^3 := by
  linear_combination 27*h

/-- An integral quotient of conjugate products must equal 1 in the same
dyadic interval. This argument only needs positivity of the coordinates. -/
theorem unique_in_bin {d N x y u v : ℤ} (hd : d ≠ 0) (hN : N ≠ 0)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : x^2 - d*y^2 = N) (huv : u^2 - d*v^2 = N)
    (hc : N ∣ x*u - d*y*v) (hyv : y < 2*v) (hvy : v < 2*y) :
    x = u ∧ y = v := by
  obtain ⟨k,hk⟩ := hc
  have he : k * (x*v + u*y) = x*y + u*v := by
    apply mul_left_cancel₀ hN
    rw [← mul_assoc, ← hk]
    linear_combination u*v*hxy + x*y*huv
  have hpos : 0 < k := pos_of_mul_pos_left (he.symm ▸ (by positivity : 0 < x*y + u*v))
    (by positivity : 0 ≤ x*v + u*y)
  have hlt : k < 2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ x*v + u*y)
    rw [he]
    linarith only [mul_lt_mul_of_pos_left hyv hx, mul_lt_mul_of_pos_left hvy hu]
  have hk1 : k = 1 := by omega
  rw [hk1,one_mul] at he
  have hm : (x-u)*(v-y) = 0 := by linarith only [he]
  have hsq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (heq : a^2 = b^2) : a = b := by
    have h : (a-b)*(a+b) = 0 := by linarith only [heq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos ha hb).ne')
  rcases mul_eq_zero.mp hm with h | h
  · have hxu := sub_eq_zero.mp h
    subst u
    exact ⟨rfl,hsq hy hv (mul_left_cancel₀ hd (by linarith only [hxy,huv] : d*y^2 = d*v^2))⟩
  · have hvy' := sub_eq_zero.mp h
    subst v
    exact ⟨hsq hx hu (by linarith only [hxy,huv]),rfl⟩

def positiveSolutions (d N : ℤ) (Y : ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.2 ≤ Y ∧ z.1.Coprime z.2 ∧
     (z.1 : ℤ)^2 - d*(z.2 : ℤ)^2 = N}

def roots (d : ℤ) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter fun r => r^2 = (d : ZMod m)

theorem exists_root {d N : ℤ} {x y : ℕ} (hc : x.Coprime y)
    (he : (x : ℤ)^2 - d*(y : ℤ)^2 = N) :
    ∃ r : ZMod N.natAbs, r^2 = d ∧ r * y = x := by
  have hcop : y.Coprime N.natAbs := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    rw [← Nat.coprime_iff_gcd_eq_one.mp (hc.symm.pow_right 2)]
    have h := Nat.gcd_dvd_left y N.natAbs
    refine Nat.dvd_gcd h ?_
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_pow, sub_eq_iff_eq_add.mp he]
    exact dvd_add (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ..)))
      (dvd_mul_of_dvd_right ((Int.natCast_dvd_natCast.mpr h).trans
        (dvd_pow_self _ (by decide : 2 ≠ 0))) _)
  have hy := (ZMod.isUnit_iff_coprime y N.natAbs).mpr hcop
  have hz : (N : ZMod N.natAbs) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have he' := congrArg (Int.cast : ℤ → ZMod N.natAbs) he
  push_cast at he'
  rw [hz] at he'
  let r : ZMod N.natAbs := x * ↑hy.unit⁻¹
  have hr : r * y = x := by
    change (x : ZMod N.natAbs) * ↑hy.unit⁻¹ * ↑hy.unit = _
    simp [mul_assoc]
  refine ⟨r, (hy.pow 2).mul_right_cancel ?_, hr⟩
  rw [← mul_pow, hr, sub_eq_zero.mp he']

private theorem lt_twice {a b : ℕ} (hb : 0 < b) (h : Nat.log 2 a = Nat.log 2 b) :
    (a : ℤ) < 2 * b := by
  have ha := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  rw [h,pow_succ'] at ha
  exact_mod_cast ha.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hb.ne'))

/-- Uniform over both signs of d and N. The bound has no regulator or
class-number constant depending on a quadratic field. -/
theorem positiveSolutions_bound {d N : ℤ} (hd : d ≠ 0) (hN : N ≠ 0) (Y : ℕ)
    [NeZero N.natAbs] :
    (positiveSolutions d N Y).Finite ∧ (positiveSolutions d N Y).ncard ≤
      (roots d N.natAbs).card * (Nat.log 2 Y + 1) := by
  let S := positiveSolutions d N Y
  have he (z : ℕ × ℕ) (hz : z ∈ S) :
      ∃ r : ZMod N.natAbs, r^2 = d ∧ r * z.2 = z.1 :=
    exists_root hz.2.2.2.1 hz.2.2.2.2
  choose! r hr using he
  let f (z : ℕ × ℕ) := (r z,Nat.log 2 z.2)
  let T := (roots d N.natAbs : Set (ZMod N.natAbs)) ×ˢ
    (Finset.range (Nat.log 2 Y + 1) : Set ℕ)
  have hT : T.Finite := (Finset.finite_toSet _).prod (Finset.finite_toSet _)
  have hm : Set.MapsTo f S T := fun z hz => ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hr z hz).1⟩, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hz.2.2.1))⟩
  have hi : Set.InjOn f S := by
    intro a ha b hb heq
    have hroot : r a = r b := congrArg Prod.fst heq
    have hlog : Nat.log 2 a.2 = Nat.log 2 b.2 := (Prod.mk.inj heq).2
    have hc : N ∣ (a.1 : ℤ)*b.1 - d*a.2*b.2 := by
      rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← (hr a ha).2,← (hr b hb).2,hroot,← (hr b hb).1]
      ring
    obtain ⟨hx,hy⟩ := unique_in_bin hd hN (by exact_mod_cast ha.1) (by exact_mod_cast ha.2.1)
      (by exact_mod_cast hb.1) (by exact_mod_cast hb.2.1) ha.2.2.2.2 hb.2.2.2.2 hc
      (lt_twice hb.2.1 hlog) (lt_twice ha.2.1 hlog.symm)
    exact Prod.ext (Int.ofNat_inj.mp hx) (Int.ofNat_inj.mp hy)
  refine ⟨Set.Finite.of_injOn hm hi hT,?_⟩
  simpa only [T,Set.ncard_prod, Set.ncard_coe_finset,Finset.card_range] using
    Set.ncard_le_ncard_of_injOn f hm hi hT

end Conductor.NormFiber
