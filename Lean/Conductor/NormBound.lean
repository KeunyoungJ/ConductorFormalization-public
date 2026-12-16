module

public import Conductor.NormRoots
public import Conductor.DivisorBound
public import Conductor.LargeRatio
import Conductor.AxisCount
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Conductor.NormFiber

def normSolutions (d N : ℤ) (Y : ℕ) : Set (ℕ × ℕ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.2 ≤ Y ∧ (z.1:ℤ)^2 - d*(z.2:ℤ)^2 = N}

private def normCore (z : ℕ × ℕ) : ℕ × ℕ :=
  (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)

private theorem normCore_spec {d N : ℤ} {Y : ℕ} {z : ℕ × ℕ}
    (hz : z ∈ normSolutions d N Y) :
    let g := z.1.gcd z.2
    (0 < g) ∧ (g:ℤ)^2 ∣ N ∧
      normCore z ∈ positiveSolutions d (N/(g:ℤ)^2) Y := by
  let g := z.1.gcd z.2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z.2 hz.1
  let x := (normCore z).1
  let y := (normCore z).2
  have hx : x*g = z.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hy : y*g = z.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hx0 : 0 < x := by
    by_contra! he
    have he' := Nat.eq_zero_of_le_zero he
    rw [he',zero_mul] at hx
    exact hz.1.ne' hx.symm
  have hy0 : 0 < y := by
    by_contra! he
    have he' := Nat.eq_zero_of_le_zero he
    rw [he',zero_mul] at hy
    exact hz.2.1.ne' hy.symm
  have hx' : (x:ℤ)*(g:ℤ) = z.1 := by exact_mod_cast hx
  have hy' : (y:ℤ)*(g:ℤ) = z.2 := by exact_mod_cast hy
  have he : N = ((x:ℤ)^2 - d*(y:ℤ)^2)*(g:ℤ)^2 := by
    rw [← hz.2.2.2,← hx',← hy']
    ring
  have hv : (g:ℤ)^2 ∣ N := ⟨_, he.trans (mul_comm ..)⟩
  refine ⟨hg,hv,hx0,hy0,(Nat.div_le_self ..).trans hz.2.2.1,
    Nat.coprime_div_gcd_div_gcd hg,?_⟩
  change (x:ℤ)^2 - d*(y:ℤ)^2 = N/(g:ℤ)^2
  rw [he,Int.mul_ediv_cancel _ (pow_ne_zero _ (by exact_mod_cast hg.ne'))]

private theorem normCore_inj {g : ℕ} :
    InjOn normCore {z : ℕ × ℕ | z.1.gcd z.2 = g} := by
  intro x hx y hy he
  have h (z : ℕ × ℕ) (hz : z.1.gcd z.2 = g) :
      ((normCore z).1*g,(normCore z).2*g) = z := by
    rw [← hz]
    exact Prod.ext (Nat.div_mul_cancel (Nat.gcd_dvd_left ..))
      (Nat.div_mul_cancel (Nat.gcd_dvd_right ..))
  exact (h x hx).symm.trans ((congrArg (fun z => (z.1*g,z.2*g)) he).trans (h y hy))

/-- Uniform count for all positive solutions. The loss in Y measures the
number of dyadic intervals, and the two norm losses count gcds and roots. -/
theorem normSolutions_subpower {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d N : ℤ) (Y : ℕ), Squarefree d → N ≠ 0 → 0 < Y →
      (normSolutions d N Y).Finite ∧
        ((normSolutions d N Y).ncard : ℝ) ≤ C*(N.natAbs:ℝ)^(2*e)*(Y:ℝ)^e := by
  obtain ⟨A,hA,hdiv⟩ := divisor_subpower he
  obtain ⟨B,hB,hroot⟩ := PrimitiveModel.exists_six_pow_card_primeFactors_le he
  obtain ⟨L,hL,hlog⟩ := logBins_subpower he
  refine ⟨2*A*B*L,by positivity,fun d N Y hd hN hY => ?_⟩
  have hD : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  let A' (g : ℕ) := {z ∈ normSolutions d N Y | z.1.gcd z.2 = g}
  have hcover (z : ℕ × ℕ) (hz : z ∈ normSolutions d N Y) :
      ∃ g ∈ N.natAbs.divisors, z ∈ A' g := by
    refine ⟨z.1.gcd z.2,Nat.mem_divisors.mpr ⟨?_,hD⟩,hz,rfl⟩
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (normCore_spec hz).2.1
  have hf (g : ℕ) (hg : g ∈ N.natAbs.divisors) :
      (A' g).Finite ∧ ((A' g).ncard : ℝ) ≤
        2 * (B * (N.natAbs:ℝ)^e) * (L * (Y:ℝ)^e) := by
    by_cases hnon : (A' g).Nonempty
    · obtain ⟨z,hz⟩ := hnon
      let M : ℤ := N/(g:ℤ)^2
      have hgN := (normCore_spec hz.1).2.1
      have hg' : z.1.gcd z.2 = g := hz.2
      rw [hg'] at hgN
      have hmul : M*(g:ℤ)^2 = N := Int.ediv_mul_cancel hgN
      have hM : M ≠ 0 := by
        intro h
        rw [h,zero_mul] at hmul
        exact hN hmul.symm
      let : NeZero M.natAbs := ⟨Int.natAbs_ne_zero.mpr hM⟩
      obtain ⟨hfin,hcount⟩ := positiveSolutions_bound hd.ne_zero hM Y
      have hm : MapsTo normCore (A' g) (positiveSolutions d M Y) := by
        intro w hw
        have h := (normCore_spec hw.1).2.2
        rw [hw.2] at h
        exact h
      have hi : InjOn normCore (A' g) := normCore_inj.mono (fun _ hw => hw.2)
      have hc := (Nat.cast_le (α := ℝ)).mpr ((ncard_le_ncard_of_injOn _ hm hi hfin).trans hcount)
      push_cast at hc
      refine ⟨Finite.of_injOn hm hi hfin, hc.trans ?_⟩
      have hMN : M.natAbs ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hD)
        (Int.natAbs_dvd_natAbs.mpr ⟨_,hmul.symm⟩)
      have hroots : ((roots d M.natAbs).card : ℝ) ≤ 2*(B*(N.natAbs:ℝ)^e) := by
        have hh := (roots_bound hd M.natAbs).trans
          (Nat.mul_le_mul_right _ (show (if 2 ∣ M.natAbs then 2 else 1) ≤ 2 by split <;> decide))
        refine ((Nat.cast_le (α := ℝ)).mpr hh).trans ?_
        push_cast
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 6) _).trans
          ((hroot M.natAbs (Int.natAbs_ne_zero.mpr hM)).trans ?_)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMN) he.le) hB.le
      exact mul_le_mul hroots (hlog Y hY) (by positivity) (by positivity)
    · rw [not_nonempty_iff_eq_empty.mp hnon]
      exact ⟨finite_empty,by simp; positivity⟩
  have hfin : (normSolutions d N Y).Finite := by
    exact (finite_iUnion (fun (g : N.natAbs.divisors) => (hf g.val g.property).1)).subset
      (fun z hz => by
        obtain ⟨g,hg,hz'⟩ := hcover z hz
        exact mem_iUnion.mpr ⟨⟨g,hg⟩,hz'⟩)
  refine ⟨hfin,?_⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr
    (ncard_le_sum_of_cover N.natAbs.divisors A' (fun g hg => (hf g hg).1) hcover)
  rw [Nat.cast_sum] at hcard
  calc
    _ ≤ _ := hcard
    _ ≤ ∑ _ ∈ N.natAbs.divisors, (2 * (B * (N.natAbs:ℝ)^e) * (L * (Y:ℝ)^e)) :=
      Finset.sum_le_sum fun g hg => (hf g hg).2
    _ ≤ (A*(N.natAbs:ℝ)^e) * (2*(B*(N.natAbs:ℝ)^e)*(L*(Y:ℝ)^e)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hdiv N.natAbs hD) (by positivity)
    _ = _ := by
      rw [show (2:ℝ)*e = e+e by ring,Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))]
      ring

end Conductor.NormFiber
