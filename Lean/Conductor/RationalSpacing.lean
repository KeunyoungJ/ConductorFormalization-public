module

public import Conductor.ChartPacking
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Passing from the real chart to the whole three-pointed line, v2 §2. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

def tripleHeight (u : ℚ) : ℕ :=
  max (ratHeight u) (u.num - (u.den : ℤ)).natAbs

theorem tripleHeight_le (u : ℚ) : tripleHeight u ≤ 2 * ratHeight u := by
  rw [tripleHeight, two_mul]
  apply max_le (Nat.le_add_right ..)
  rw [sub_eq_add_neg]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact Nat.add_le_add (le_max_left ..) (le_max_right ..)

private theorem abs_swap (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (a-b), neg_sub]

theorem invariants_sub (u : ℚ) :
    tripleHeight (1-u) = tripleHeight u ∧ ratRadical (1-u) = ratRadical u := by
  have hd : (1-u).den = u.den := by simp
  have hn : (1-u).num = (u.den : ℤ) - u.num := by
    have h := Rat.mul_den_eq_num (1-u)
    rw [hd, sub_mul, one_mul, Rat.mul_den_eq_num] at h
    exact_mod_cast h.symm
  have hg : (u.den : ℤ) - u.num - u.den = -u.num := by ring
  simp only [tripleHeight, ratHeight, ratRadical, ratioPrimes, hg, hn, hd,
    Int.natAbs_neg, abs_swap (u.den : ℤ) u.num]
  constructor
  · omega
  · congr 1
    ext
    simp only [Finset.mem_union]
    tauto

theorem invariants_inv {u : ℚ} (hu : 0 < u) :
    tripleHeight u⁻¹ = tripleHeight u ∧ ratRadical u⁻¹ = ratRadical u := by
  have hp := Rat.num_pos.mpr hu
  have hn : u⁻¹.num = (u.den : ℤ) := by
    rw [Rat.num_inv, Int.sign_eq_one_iff_pos.mpr hp, one_mul]
  simp only [tripleHeight, ratHeight, ratRadical, ratioPrimes, hn,
    Rat.den_inv_of_ne_zero hu.ne', Int.natAbs_natCast, Int.natAbs_of_nonneg hp.le,
    abs_swap (u.den : ℤ) u.num, max_comm u.den u.num.natAbs,
    Finset.union_comm u.den.primeFactors u.num.natAbs.primeFactors, and_self]

private def expand (f : ℚ → ℚ) (S : Set ℚ) := S ∪ f '' S

private theorem expand_bound (f : ℚ → ℚ) {S : Set ℚ} (h : S.Finite) :
    (expand f S).Finite ∧ (expand f S).ncard ≤ 2 * S.ncard := by
  refine ⟨h.union (h.image f),?_⟩
  rw [two_mul]
  exact (Set.ncard_union_le ..).trans (Nat.add_le_add_left (Set.ncard_image_le h) _)

private def reflect (u : ℚ) := 1 - u

private theorem chart_representative {u : ℚ} (h0 : u ≠ 0) (h1 : u ≠ 1) :
    ∃ v, InChart v ∧ tripleHeight v = tripleHeight u ∧ ratRadical v = ratRadical u ∧
      ∀ S : Set ℚ, v ∈ S → u ∈ expand reflect (expand Inv.inv (expand reflect S)) := by
  obtain ⟨a,ha,ha1,haH,haR,hua⟩ :
      ∃ a, 0 < a ∧ a ≠ 1 ∧ tripleHeight a = tripleHeight u ∧ ratRadical a = ratRadical u ∧
        ∀ S : Set ℚ, a ∈ S → u ∈ expand reflect S := by
    rcases lt_or_gt_of_ne h0 with hu | hu
    · refine ⟨1-u,by linarith,by linarith,(invariants_sub u).1,(invariants_sub u).2,?_⟩
      exact fun _ hs => Or.inr ⟨_,hs,sub_sub_cancel ..⟩
    · exact ⟨u,hu,h1,rfl,rfl,fun _ hs => Or.inl hs⟩
  obtain ⟨b,hb,hb1,hbH,hbR,hab⟩ :
      ∃ b, 0 < b ∧ b < 1 ∧ tripleHeight b = tripleHeight a ∧ ratRadical b = ratRadical a ∧
        ∀ S : Set ℚ, b ∈ S → a ∈ expand Inv.inv S := by
    rcases lt_or_gt_of_ne ha1 with h | h
    · exact ⟨a,ha,h,rfl,rfl,fun _ hs => Or.inl hs⟩
    · exact ⟨a⁻¹,inv_pos.mpr ha,inv_lt_one_of_one_lt₀ h,(invariants_inv ha).1,
        (invariants_inv ha).2,fun _ hs => Or.inr ⟨_,hs,inv_inv a⟩⟩
  rcases le_or_gt b (1/2) with h | h
  · exact ⟨b,⟨Rat.cast_pos.mpr hb,by simpa using (Rat.cast_le (K := ℝ)).mpr h⟩,
      hbH.trans haH,hbR.trans haR,
      fun _ hs => hua _ (hab _ (Or.inl hs))⟩
  · refine ⟨1-b,⟨Rat.cast_pos.mpr (sub_pos.mpr hb1),?_⟩,
      (invariants_sub b).1.trans (hbH.trans haH),(invariants_sub b).2.trans (hbR.trans haR),
      fun _ hs => hua _ (hab _ (Or.inr ⟨_,hs,sub_sub_cancel ..⟩))⟩
    simpa using (Rat.cast_le (K := ℝ)).mpr (show 1-b ≤ 1/2 by linarith)

private theorem chart_cover {τ Y : ℝ} (hτ : 0 < τ) (ht : τ < 1/2) (hY : 1 ≤ Y) :
    admissible τ Y ⊆ expand reflect (expand Inv.inv (expand reflect (chartSet τ (2*Y)))) := by
  rintro u ⟨h0,h1,hR⟩
  obtain ⟨v,hv,hH,hr,hu⟩ := chart_representative h0 h1
  apply hu
  have hv0 := hv.1
  have hv1 := hv.2
  refine ⟨⟨fun he => by rw [he, Rat.cast_zero] at hv0; exact lt_irrefl _ hv0,
     fun he => by rw [he, Rat.cast_one] at hv1; norm_num at hv1,?_⟩,hv⟩
  have hU : (ratHeight u : ℝ) ≤ 2 * ratHeight v := by
    exact_mod_cast (le_max_left (ratHeight u) _).trans (hH ▸ tripleHeight_le v :
      tripleHeight u ≤ 2 * ratHeight v)
  rw [hr]
  refine hR.trans ?_
  have ht2 : (2 : ℝ) ^ (1-2*τ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : 1-2*τ ≤ 1)).trans_eq (Real.rpow_one _)
  have hy := zero_le_one.trans hY
  calc
    _ ≤ Y * (2 * (ratHeight v : ℝ)) ^ (1-2*τ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hU (by linarith)) hy
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _), ← mul_assoc,
        mul_comm 2 Y]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hy) (by positivity)

/-- Lemma 2.1, conditional on the two separately displayed geometric inputs. -/
theorem spacing_of_truncated {W : Type*} [TopologicalSpace W] {H : HeightData W}
    {n : ℕ} [NeZero n] (G : ChartComparison H n) (hn : 3 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (ht : τ < 1/2) (hA : TruncatedInequality H τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → (admissible τ Y).Finite ∧
      ((admissible τ Y).ncard : ℝ) ≤ C * Y ^ alpha n := by
  obtain ⟨C,hC,h⟩ := chart_spacing_of_truncated G hn hτ (by linarith) hA
  refine ⟨8 * C * 2 ^ alpha n, by positivity, ?_⟩
  intro Y hY
  obtain ⟨h0,b0⟩ := h (2*Y) (by linarith)
  obtain ⟨h1,b1⟩ := expand_bound reflect h0
  obtain ⟨h2,b2⟩ := expand_bound Inv.inv h1
  obtain ⟨h3,b3⟩ := expand_bound reflect h2
  have hc := chart_cover hτ ht hY
  refine ⟨h3.subset hc, ?_⟩
  have hcard : (admissible τ Y).ncard ≤ 8 * (chartSet τ (2*Y)).ncard := by
    have := Set.ncard_le_ncard hc h3
    omega
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hY)] at b0
  have hh : ((admissible τ Y).ncard : ℝ) ≤ 8 * (chartSet τ (2*Y)).ncard := by exact_mod_cast hcard
  refine hh.trans ?_
  convert mul_le_mul_of_nonneg_left b0 (by norm_num : (0:ℝ) ≤ 8) using 1
  ring

end Conductor.Diagonal
