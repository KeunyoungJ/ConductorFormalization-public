module

public import Conductor.LatticeInterval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Conductor.Lattice

def pairGrid (step a b : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  (grid step a k.1, grid step b k.2)

theorem finite_pairGrid {s : Set (ℝ × ℝ)} {R step a b : ℝ} (hd : 0 < step)
    (hb : s ⊆ Icc (-R) R ×ˢ Icc (-R) R) : (pairGrid step a b ⁻¹' s).Finite :=
  ((finite_grid_preimage (shift := a) hd Subset.rfl).prod
    (finite_grid_preimage (shift := b) hd Subset.rfl)).subset fun _ hx => hb hx

private theorem integral_one {α : Type*} [MeasureSpace α] {s : Set α} (hm : MeasurableSet s) :
    (∫ x, s.indicator (fun _ => (1 : ℝ)) x) = volume.real s := by
  rw [integral_indicator_const 1 hm,smul_eq_mul,mul_one]

private theorem integrable_one {α : Type*} [MeasureSpace α] {s : Set α} (hm : MeasurableSet s)
    (hf : volume s ≠ ⊤) : Integrable (s.indicator (fun _ => (1 : ℝ))) :=
  (integrableOn_const hf).integrable_indicator hm

private theorem ncard_eq_sum {s : Set ℝ} {d a : ℝ} {K : Finset ℤ}
    (hs : grid d a ⁻¹' s ⊆ ↑K) :
    ((grid d a ⁻¹' s).ncard : ℝ) =
      ∑ k ∈ K, s.indicator (fun _ => (1 : ℝ)) (grid d a k) := by
  classical
  simp only [indicator_apply]
  rw [Finset.sum_boole]
  congr 1
  rw [← ncard_coe_finset]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, mem_preimage]
  exact ⟨fun h => ⟨hs h,h⟩, And.right⟩

/-- Two successive one-dimensional estimates, using Fubini between them. -/
theorem plane_discrepancy {s : Set (ℝ × ℝ)} (hm : MeasurableSet s)
    {R step a b : ℝ} (hR : 0 ≤ R) (hd : 0 < step)
    (hb : s ⊆ Icc (-R) R ×ˢ Icc (-R) R)
    (hx : ∀ y : ℝ, ((fun x : ℝ => (x,y)) ⁻¹' s).OrdConnected)
    (hy : ∀ x : ℝ, (Prod.mk x ⁻¹' s).OrdConnected) :
    |((pairGrid step a b ⁻¹' s).ncard : ℝ) - volume.real s / step^2| ≤ 12 * (1 + R/step) := by
  classical
  let I := Icc (-R) R
  let ax := grid step a
  let by' := grid step b
  let K := (finite_grid_preimage (shift := a) hd (Subset.rfl : I ⊆ I)).toFinset
  let J := (finite_grid_preimage (shift := b) hd (Subset.rfl : I ⊆ I)).toFinset
  let row (x : ℝ) := Prod.mk x ⁻¹' s
  let col (y : ℝ) := (fun x : ℝ => (x,y)) ⁻¹' s
  let f := s.indicator (fun _ => (1 : ℝ))
  have hI : volume I ≠ ⊤ := by simp [I,Real.volume_Icc]
  have hV : volume.real I = 2*R := by
    rw [Measure.real_def,show volume I = ENNReal.ofReal (R - -R) by exact Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hrow (x : ℝ) : row x ⊆ I := fun _ hh => (hb hh).2
  have hcol (y : ℝ) : col y ⊆ I := fun _ hh => (hb hh).1
  have hr (x : ℝ) : (∫ y, f (x,y)) = volume.real (row x) :=
    integral_one (hm.preimage measurable_prodMk_left)
  have hc (y : ℝ) : (∫ x, f (x,y)) = volume.real (col y) :=
    integral_one (hm.preimage measurable_prodMk_right)
  have hfi : Integrable f := integrable_one hm
    (ne_top_of_le_ne_top (by rw [Measure.volume_eq_prod,Measure.prod_prod]; exact ENNReal.mul_ne_top hI hI)
      (measure_mono hb))
  have hri (x : ℝ) : Integrable (fun y => f (x,y)) :=
    integrable_one (hm.preimage measurable_prodMk_left)
      (ne_top_of_le_ne_top hI (measure_mono (hrow x)))
  have hcount :
      ((pairGrid step a b ⁻¹' s).ncard : ℝ) = ∑ k ∈ K, ∑ j ∈ J, f (ax k, by' j) := by
    rw [← Finset.sum_product K J (fun z => f (ax z.1, by' z.2))]
    simp only [f,indicator_apply]
    rw [Finset.sum_boole]
    congr 1
    rw [← ncard_coe_finset]
    congr 1
    ext z
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_preimage]
    exact ⟨fun hz => ⟨⟨by simpa only [K,Finite.mem_toFinset,mem_preimage,I,pairGrid] using (hb hz).1,by simpa only [J,Finite.mem_toFinset,mem_preimage,I,pairGrid] using (hb hz).2⟩,hz⟩,
      And.right⟩
  have hfirst : |((pairGrid step a b ⁻¹' s).ncard : ℝ) -
      (∑ k ∈ K, ∫ y, f (ax k,y)) / step| ≤ 2*K.card := by
    rw [hcount, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ K, (2:ℝ) := Finset.sum_le_sum fun k _ => by
        rw [hr]
        have he := ncard_eq_sum (s := row (ax k)) (d := step) (a := b) (K := J)
          (fun j hj => by simpa [J,by'] using hrow (ax k) hj)
        exact he ▸ interval_discrepancy hd (hrow (ax k)) (hy (ax k))
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  let diff (y : ℝ) := (∑ k ∈ K, f (ax k,y)) - (∫ x, f (x,y))/step
  have hprod : Integrable f (volume.prod volume) := Measure.volume_eq_prod ℝ ℝ ▸ hfi
  have hdiffi : Integrable diff := (integrable_finsetSum K (fun k _ => hri (ax k))).sub
    ((hprod.integral_prod_right).div_const _)
  have hdiff (y : ℝ) : |diff y| ≤ I.indicator (fun _ => 2) y := by
    by_cases hy' : y ∈ I
    · rw [indicator_of_mem hy']
      unfold diff
      rw [hc]
      have he := ncard_eq_sum (s := col y) (d := step) (a := a) (K := K)
        (fun k hk => by simpa [K,ax] using hcol y hk)
      exact he ▸ interval_discrepancy hd (hcol y) (hx y)
    · rw [indicator_of_notMem hy']
      have hz (x : ℝ) : f (x,y) = 0 := indicator_of_notMem (fun hs => hy' (hb hs).2) _
      simp [diff,hz]
  have hsecond : |(∑ k ∈ K, ∫ y, f (ax k,y)) - volume.real s / step| ≤ 4*R := by
    have hh : Integrable (I.indicator (fun _ => (2:ℝ))) :=
      (integrableOn_const hI).integrable_indicator measurableSet_Icc
    have hj := (abs_integral_le_integral_abs (f := diff)).trans
      (integral_mono hdiffi.abs hh hdiff)
    unfold diff at hj
    rw [integral_sub (integrable_finsetSum K (fun k _ => hri (ax k)))
        (hprod.integral_prod_right.div_const _),
      integral_finsetSum K (fun k _ => hri (ax k)),integral_div,
      ← integral_prod_symm f (Measure.volume_eq_prod ℝ ℝ ▸ hfi),
      ← Measure.volume_eq_prod,integral_one hm,integral_indicator_const 2 measurableSet_Icc,
      hV,smul_eq_mul] at hj
    linarith only [hj]
  have hK : (K.card : ℝ) ≤ 2*R/step + 2 := by
    have hh := interval_discrepancy (shift := a) hd (Subset.rfl : I ⊆ I) ordConnected_Icc
    rw [hV] at hh
    have he : K.card = (ax ⁻¹' I).ncard := (ncard_eq_toFinset_card _ (finite_grid_preimage hd (Subset.rfl : I ⊆ I))).symm
    rw [he]
    linarith [(abs_le.mp hh).2]
  have hsec : |(∑ k ∈ K, ∫ y, f (ax k,y))/step - volume.real s / step^2| ≤ 4*R/step := by
    rw [pow_two, ← div_div, ← sub_div, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right hsecond hd.le
  calc
    _ ≤ 2*(K.card : ℝ) + 4*R/step := by
      rw [show ((pairGrid step a b ⁻¹' s).ncard : ℝ) - volume.real s / step^2 =
        (((pairGrid step a b ⁻¹' s).ncard : ℝ) - (∑ k ∈ K, ∫ y, f (ax k,y))/step) +
        ((∑ k ∈ K, ∫ y, f (ax k,y))/step - volume.real s / step^2) by ring]
      exact (abs_add_le ..).trans (add_le_add hfirst hsec)
    _ ≤ _ := by
      rw [mul_div_assoc]
      rw [mul_div_assoc] at hK
      linarith [div_nonneg hR hd.le]

end Conductor.Lattice
