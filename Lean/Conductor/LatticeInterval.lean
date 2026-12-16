module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Set.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace Conductor.Lattice
open Set MeasureTheory

def grid (step shift : ℝ) (k : ℤ) : ℝ := shift + step * k

theorem finite_grid_preimage {s : Set ℝ} {a b step shift : ℝ} (hd : 0 < step)
    (hs : s ⊆ Icc a b) : (grid step shift ⁻¹' s).Finite := by
  refine (finite_Icc ⌈(a-shift)/step⌉ ⌊(b-shift)/step⌋).subset ?_
  intro k hk
  obtain ⟨ha,hb⟩ := hs hk
  exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hd).mpr (by unfold grid at ha; linarith)),
    Int.le_floor.mpr ((le_div_iff₀ hd).mpr (by unfold grid at hb; linarith))⟩

private theorem interval_endpoints {s : Set ℝ} {a b : ℝ} (h : s.OrdConnected)
    (hs : s ⊆ Icc a b) (hne : s.Nonempty) :
    Ioo (sInf s) (sSup s) ⊆ s ∧ s ⊆ Icc (sInf s) (sSup s) := by
  have hl : BddBelow s := ⟨a, fun _ hx => (hs hx).1⟩
  have hu : BddAbove s := ⟨b, fun _ hx => (hs hx).2⟩
  refine ⟨?_, fun _ hx => ⟨csInf_le hl hx,le_csSup hu hx⟩⟩
  intro x hx
  obtain ⟨l,hl',hlx⟩ := exists_lt_of_csInf_lt hne hx.1
  obtain ⟨u,hu',hxu⟩ := exists_lt_of_lt_csSup hne hx.2
  exact h.out hl' hu' ⟨hlx.le,hxu.le⟩

/-- Uniform rounding for an interval with arbitrary endpoint inclusion. -/
theorem interval_discrepancy {s : Set ℝ} {a b step shift : ℝ} (hd : 0 < step)
    (hs : s ⊆ Icc a b) (hi : s.OrdConnected) :
    |((grid step shift ⁻¹' s).ncard : ℝ) - volume.real s / step| ≤ 2 := by
  by_cases hne : s.Nonempty
  · obtain ⟨hlo,hhi⟩ := interval_endpoints hi hs hne
    let l := sInf s
    let u := sSup s
    have hlu : l ≤ u := by
      obtain ⟨x,hx⟩ := hne
      exact (hhi hx).1.trans (hhi hx).2
    have hmass : volume.real s = u-l := by
      have hfin : volume (Icc l u) ≠ ⊤ := by simp [Real.volume_Icc]
      have hpos : 0 ≤ sSup s - sInf s := sub_nonneg.mpr hlu
      apply le_antisymm
      · simpa only [Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal hpos] using
          measureReal_mono (μ := volume) hhi hfin
      · simpa only [Measure.real_def,Real.volume_Ioo,ENNReal.toReal_ofReal hpos] using
          measureReal_mono (μ := volume) hlo ((ne_top_of_le_ne_top hfin (measure_mono hhi)))
    rw [hmass]
    let L := (l-shift)/step
    let U := (u-shift)/step
    have hwidth : (u-l)/step = U-L := by dsimp [U,L]; ring
    rw [hwidth]
    have hb (k : ℤ) : l ≤ grid step shift k ↔ L ≤ k := by
      rw [div_le_iff₀ hd, grid]; constructor <;> intro h <;> linarith
    have ht (k : ℤ) : grid step shift k ≤ u ↔ (k : ℝ) ≤ U := by
      rw [le_div_iff₀ hd, grid]; constructor <;> intro h <;> linarith
    have hb' (k : ℤ) : l < grid step shift k ↔ L < k := by
      rw [div_lt_iff₀ hd, grid]; constructor <;> intro h <;> linarith
    have ht' (k : ℤ) : grid step shift k < u ↔ (k : ℝ) < U := by
      rw [lt_div_iff₀ hd, grid]; constructor <;> intro h <;> linarith
    have hupper : grid step shift ⁻¹' s ⊆ Icc ⌈L⌉ ⌊U⌋ :=
      fun k hk => ⟨Int.ceil_le.mpr ((hb k).mp (hhi hk).1),Int.le_floor.mpr ((ht k).mp (hhi hk).2)⟩
    have hlower : Ioo ⌊L⌋ ⌈U⌉ ⊆ grid step shift ⁻¹' s :=
      fun k hk => hlo ⟨(hb' k).mpr (Int.floor_lt.mp hk.1),(ht' k).mpr (Int.lt_ceil.mp hk.2)⟩
    have hcard := Nat.cast_le (α := ℝ) |>.mpr
      (ncard_le_ncard hupper (finite_Icc ..))
    have hcard' := Nat.cast_le (α := ℝ) |>.mpr
      (ncard_le_ncard hlower ((finite_Icc ..).subset hupper))
    rw [ncard_Icc,Int.card_Icc] at hcard
    rw [ncard_Ioo,Int.card_Ioo] at hcard'
    have hUL : L ≤ U := (div_le_div_iff_of_pos_right hd).mpr (sub_le_sub_right hlu _)
    have hfloor := Int.floor_le U
    have hceil := Int.le_ceil L
    have hfloor' := Int.floor_le L
    have hceil' := Int.le_ceil U
    have bound (z : ℤ) : (z : ℝ) ≤ (z.toNat : ℝ) := by
      have h : z ≤ (z.toNat : ℤ) := by omega
      exact_mod_cast h
    have lower := bound (⌈U⌉ - ⌊L⌋ - 1)
    push_cast at lower
    refine abs_le.mpr ⟨by linarith,?_⟩
    by_cases hz : 0 ≤ ⌊U⌋ + 1 - ⌈L⌉
    · have h : ((⌊U⌋ + 1 - ⌈L⌉).toNat : ℝ) = ((⌊U⌋ + 1 - ⌈L⌉ : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hz
      rw [h] at hcard
      push_cast at hcard
      linarith
    · rw [Int.toNat_eq_zero.mpr (le_of_not_ge hz),Nat.cast_zero] at hcard
      linarith
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

end Conductor.Lattice
