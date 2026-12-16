module

public import Conductor.BoxArea
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical

namespace Conductor.Lattice

/-- Count the integers in one residue class lying in a real interval. -/
theorem ncard_int_residue_eq_grid {M : ℕ} (hM : 0 < M) (a : ZMod M) (s : Set ℝ) :
    {x : ℤ | (x : ℝ) ∈ s ∧ (x : ZMod M) = a}.ncard =
      (grid M a.val ⁻¹' s).ncard := by
  let : NeZero M := ⟨hM.ne'⟩
  let f : ℤ → ℤ := fun z => (a.val : ℤ) + M*z
  symm
  apply ncard_congr (fun z _ => f z)
  · intro z hz
    exact ⟨by simpa [f, grid] using hz, by simp [f]⟩
  · intro z u _ _ he
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hM.ne') (add_left_cancel he)
  · intro x hx
    have hdiv : (M : ℤ) ∣ x - (a.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hx.2.symm
    obtain ⟨z, hz⟩ := hdiv
    have he : f z = x := by dsimp [f]; linarith
    refine ⟨z, ?_, he⟩
    have hf : (f z : ℝ) = grid M a.val z := by simp [f, grid]
    rw [mem_preimage, ← hf, he]
    exact hx.1

/-- Weighting the integer samples by a nonnegative periodic row proportion costs
at most twice the sum of the weights in a period. -/
theorem periodic_interval_discrepancy {M : ℕ} [NeZero M] {a b : ℝ} {I : Set ℝ}
    (hI : I ⊆ Icc a b) (hconn : I.OrdConnected) (w : ZMod M → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    |(∑ v : ZMod M, w v * ({x : ℤ | (x : ℝ) ∈ I ∧ (x : ZMod M) = v}.ncard : ℝ)) -
      ((∑ v : ZMod M, w v) / M) * volume.real I| ≤ 2 * ∑ v : ZMod M, w v := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have he : ((∑ v : ZMod M, w v) / M) * volume.real I =
      ∑ v : ZMod M, w v * (volume.real I / M) := by rw [← Finset.sum_mul]; ring
  rw [he, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw v), ncard_int_residue_eq_grid hM]
  exact (mul_le_mul_of_nonneg_left
    (interval_discrepancy (shift := v.val) (by exact_mod_cast hM) hI hconn) (hw v)).trans_eq (mul_comm ..)

private theorem sum_weight_eq_fibers {M : ℕ} (w : ZMod M → ℝ) {I : Set ℝ}
    (K : Finset ℤ) (hK : ∀ x : ℤ, (x : ℝ) ∈ I → x ∈ K)
    [NeZero M] :
    (∑ x ∈ K, if (x : ℝ) ∈ I then w (x : ZMod M) else 0) =
      ∑ v : ZMod M, w v * ({x : ℤ | (x : ℝ) ∈ I ∧ (x : ZMod M) = v}.ncard : ℝ) := by
  rw [← Finset.sum_filter]
  let D := K.filter (fun x : ℤ => (x : ℝ) ∈ I)
  have heD := Finset.sum_fiberwise_of_maps_to
    (s := D) (t := (Finset.univ : Finset (ZMod M))) (g := fun x : ℤ => (x : ZMod M))
    (fun _ _ => Finset.mem_univ _) (fun x : ℤ => w (x : ZMod M))
  change (∑ a ∈ D, w (a : ZMod M)) = _
  rw [← heD]
  apply Finset.sum_congr rfl
  intro v _
  have he : ((K.filter (fun x : ℤ => (x : ℝ) ∈ I)).filter
      (fun x : ℤ => (x : ZMod M) = v) : Set ℤ) =
      {x : ℤ | (x : ℝ) ∈ I ∧ (x : ZMod M) = v} := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, mem_ofPred_eq]
    exact ⟨fun he => ⟨he.1.2, he.2⟩, fun he => ⟨⟨hK _ he.1, he.1⟩, he.2⟩⟩
  rw [← he, ncard_coe_finset]
  have heq (x : ℤ) (hx : x ∈ (K.filter (fun x : ℤ => (x : ℝ) ∈ I)).filter
        (fun x : ℤ => (x : ZMod M) = v)) : w (x : ZMod M) = w v :=
    congrArg w (Finset.mem_filter.mp hx).2
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem count_row {L : ℕ} [NeZero L] (T : Finset (ZMod L))
    {J : Set ℝ} {a b : ℝ} (hJ : J ⊆ Icc a b) (hconn : J.OrdConnected) :
    |({x : ℤ | (x : ℝ) ∈ J ∧ (x : ZMod L) ∈ T}.ncard : ℝ) -
        (T.card : ℝ) / L * volume.real J| ≤ 2 * T.card := by
  let S : Set ℤ := {x : ℤ | (x : ℝ) ∈ J ∧ (x : ZMod L) ∈ T}
  have hfin : S.Finite := (finite_Icc (a := ⌈a⌉) (b := ⌊b⌋)).subset
    (fun x hx => ⟨Int.ceil_le.mpr (hJ hx.1).1, Int.le_floor.mpr (hJ hx.1).2⟩)
  have he : S.ncard = ∑ v ∈ T, {x : ℤ | (x : ℝ) ∈ J ∧ (x : ZMod L) = v}.ncard := by
    rw [ncard_eq_toFinset_card S hfin, Finset.card_eq_sum_card_fiberwise
      (show MapsTo (fun x : ℤ => (x : ZMod L)) ↑hfin.toFinset ↑T from
        fun _ hx => (hfin.mem_toFinset.mp hx).2)]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← ncard_coe_finset]
    congr 1
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hv⟩, h.2⟩⟩
  have hm : (T.card : ℝ) / L * volume.real J = ∑ _v ∈ T, volume.real J / L := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  change |(S.ncard : ℝ) - _| ≤ _
  rw [he, hm, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ T, (2 : ℝ) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      rw [ncard_int_residue_eq_grid hL]
      exact interval_discrepancy (shift := v.val) (by exact_mod_cast hL) hJ hconn
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- An anisotropic counting estimate from the row period M and the vertical
modulus L. Only the number of allowed residues in a row has to be periodic. -/
theorem plane_row_discrepancy {M L : ℕ} [NeZero M] [NeZero L] {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {s : Set (ℝ × ℝ)} (hm : MeasurableSet s)
    (hb : s ⊆ Icc (-A) A ×ˢ Icc (-B) B)
    (hx : ∀ y : ℝ, ((fun x : ℝ => (x,y)) ⁻¹' s).OrdConnected)
    (hy : ∀ x : ℝ, (Prod.mk x ⁻¹' s).OrdConnected)
    (T : ℤ → Finset (ZMod L)) (w : ZMod M → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hT : ∀ a : ℤ, ((T a).card : ℝ) / L = w (a : ZMod M)) :
    let ρ := (∑ a : ZMod M, w a) / M
    |({z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ s ∧ (z.2 : ZMod L) ∈ T z.1}.ncard : ℝ) -
      ρ * volume.real s| ≤ 2 * L * ρ * (2 * A + 2 * M) + 4 * B * M * ρ := by
  let ρ := (∑ a : ZMod M, w a) / M
  let I := Icc (-A) A
  let J := Icc (-B) B
  let K := Finset.Icc ⌈-A⌉ ⌊A⌋
  let row (x : ℝ) := Prod.mk x ⁻¹' s
  let col (y : ℝ) := (fun x : ℝ => (x,y)) ⁻¹' s
  let P : Set (ℤ × ℤ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ s ∧ (z.2 : ZMod L) ∈ T z.1}
  let f := s.indicator (fun _ => (1 : ℝ))
  have hIK (a : ℤ) (ha : (a : ℝ) ∈ I) : a ∈ K :=
    Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ha.1, Int.le_floor.mpr ha.2⟩
  have hr (x : ℝ) : row x ⊆ J := fun _ h => (hb h).2
  have hc (y : ℝ) : col y ⊆ I := fun _ h => (hb h).1
  have hvolI : volume I ≠ ⊤ := by simp [I, Real.volume_Icc]
  have hvolJ : volume J ≠ ⊤ := by simp [J, Real.volume_Icc]
  have hvolJ' : volume.real J = 2 * B := by
    change volume.real (Icc (-B) B) = _
    rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hbox : (volume : Measure (ℝ × ℝ)) (I ×ˢ J) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hvolI hvolJ
  have hm₁ : (volume : Measure (ℝ × ℝ)) s ≠ ⊤ := ne_top_of_le_ne_top hbox (measure_mono hb)
  have hfi : Integrable f (volume.prod volume) :=
    Measure.volume_eq_prod ℝ ℝ ▸ (integrableOn_const hm₁).integrable_indicator hm
  have hri (x : ℝ) : Integrable (fun y => f (x,y)) :=
    (integrableOn_const (ne_top_of_le_ne_top hvolJ (measure_mono (hr x)))).integrable_indicator
      (hm.preimage measurable_prodMk_left)
  have hcol (y : ℝ) : (∫ x, f (x,y)) = volume.real (col y) := by
    change (∫ x, (col y).indicator (fun _ => (1 : ℝ)) x) = _
    rw [integral_indicator_const _ (hm.preimage measurable_prodMk_right), smul_eq_mul, mul_one]
  have hrow (x : ℝ) : (∫ y, f (x,y)) = volume.real (row x) := by
    change (∫ y, (row x).indicator (fun _ => (1 : ℝ)) y) = _
    rw [integral_indicator_const _ (hm.preimage measurable_prodMk_left), smul_eq_mul, mul_one]
  let W (a : ℤ) := w (a : ZMod M)
  let D (y : ℝ) := (∑ a ∈ K, W a * f (a,y)) - ρ * (∫ x, f (x,y))
  have hDi : Integrable D :=
    (integrable_finsetSum K (fun a _ => (hri a).const_mul _)).sub
      (hfi.integral_prod_right.const_mul _)
  have hstep : ∀ y, |D y| ≤ J.indicator (fun _ => 2 * ∑ a : ZMod M, w a) y := by
    intro y
    by_cases hy' : y ∈ J
    · rw [indicator_of_mem hy']
      unfold D
      rw [hcol]
      have he (a : ℤ) : W a * f (a,y) = if (a : ℝ) ∈ col y then W a else 0 := by
        change W a * (if (a : ℝ) ∈ col y then 1 else 0) = _
        split <;> simp
      simp_rw [he]
      rw [sum_weight_eq_fibers w K (fun a ha => hIK a (hc y ha))]
      exact periodic_interval_discrepancy (hc y) (hx y) w hw
    · rw [indicator_of_notMem hy']
      have hz (x : ℝ) : f (x,y) = 0 := indicator_of_notMem (fun hs => hy' (hb hs).2) _
      simp [D, hz]
  have hhorizontal : |(∑ a ∈ K, W a * volume.real (row a)) - ρ * volume.real s| ≤ 4 * B * M * ρ := by
    have hJi : Integrable (J.indicator (fun _ => 2 * ∑ a : ZMod M, w a)) :=
      (integrableOn_const hvolJ).integrable_indicator measurableSet_Icc
    have hj := (abs_integral_le_integral_abs (f := D)).trans (integral_mono hDi.abs hJi hstep)
    unfold D at hj
    rw [integral_sub (integrable_finsetSum K (fun a _ => (hri a).const_mul _))
        (hfi.integral_prod_right.const_mul _),
      integral_finsetSum K (fun a _ => (hri a).const_mul _),
      integral_const_mul, ← integral_prod_symm f hfi, ← Measure.volume_eq_prod,
      show (∫ z, f z) = volume.real s by simp [f, integral_indicator_const _ hm],
      integral_indicator_const _ measurableSet_Icc, hvolJ', smul_eq_mul] at hj
    simp_rw [integral_const_mul, hrow] at hj
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    convert hj using 1
    unfold ρ
    field_simp
    ring
  have hsumW : (∑ a ∈ K, W a) ≤ ρ * (2 * A + 2 * M) := by
    have hJc := periodic_interval_discrepancy (I := I) (subset_rfl) ordConnected_Icc w hw
    rw [← sum_weight_eq_fibers w K hIK] at hJc
    have hvol : volume.real I = 2 * A := by
      change volume.real (Icc (-A) A) = _
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [hvol] at hJc
    have hk (a : ℤ) (ha : a ∈ K) : (a : ℝ) ∈ I := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
      exact ⟨(Int.le_ceil _).trans (by exact_mod_cast hl),
        (by exact_mod_cast hu : (a : ℝ) ≤ ⌊A⌋).trans (Int.floor_le _)⟩
    have ha := (abs_le.mp hJc).2
    have hsum : (∑ x ∈ K, @ite ℝ ((x : ℝ) ∈ I) (Classical.propDecidable _) (w (x : ZMod M)) 0) =
        ∑ x ∈ K, W x := Finset.sum_congr rfl (fun a ha => ite_eq_left (hk a ha))
    rw [hsum] at ha
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have he : (2 : ℝ) * ∑ a : ZMod M, w a = ρ * (2 * M) := by unfold ρ; field_simp
    rw [he] at ha
    change (∑ a ∈ K, W a) - ρ * (2 * A) ≤ ρ * (2 * M) at ha
    linarith
  have hpfin : P.Finite :=
    ((finite_Icc (a := ⌈-A⌉) (b := ⌊A⌋)).prod (finite_Icc (a := ⌈-B⌉) (b := ⌊B⌋))).subset
      (fun _ h => ⟨⟨Int.ceil_le.mpr (hb h.1).1.1, Int.le_floor.mpr (hb h.1).1.2⟩,
        ⟨Int.ceil_le.mpr (hb h.1).2.1, Int.le_floor.mpr (hb h.1).2.2⟩⟩)
  let count (a : ℤ) := {b : ℤ | (b : ℝ) ∈ row a ∧ (b : ZMod L) ∈ T a}.ncard
  have hp : P.ncard = ∑ a ∈ K, count a := by
    have hmaps : ∀ z ∈ hpfin.toFinset, z.1 ∈ K := fun _ hz =>
      hIK _ (hb (hpfin.mem_toFinset.mp hz).1).1
    rw [ncard_eq_toFinset_card P hpfin, Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro a _
    rw [← ncard_coe_finset]
    symm
    apply ncard_congr (fun b _ => (a,b))
    · intro b hb'
      exact by simpa [P, row, hpfin.mem_toFinset] using hb'
    · intro b c _ _ h
      exact congrArg Prod.snd h
    · rintro ⟨c,b⟩ hz
      have hh := Finset.mem_filter.mp (show (c,b) ∈ hpfin.toFinset.filter (fun z => z.1 = a) from hz)
      have he : c = a := hh.2
      subst c
      exact ⟨b, hpfin.mem_toFinset.mp hh.1, rfl⟩
  have hvertical : |(P.ncard : ℝ) - ∑ a ∈ K, W a * volume.real (row a)| ≤
      2 * L * ρ * (2 * A + 2 * M) := by
    rw [hp, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
    calc
      _ ≤ ∑ a ∈ K, 2 * L * W a := by
        apply Finset.sum_le_sum
        intro a _
        have he := count_row (T a) (hr a) (hy a)
        rw [hT] at he
        change |(count a : ℝ) - W a * volume.real (row a)| ≤ _ at he ⊢
        have hcard : ((T a).card : ℝ) = W a * L := (div_eq_iff hL).mp (hT a)
        refine he.trans_eq ?_
        rw [hcard]
        ring
      _ = 2 * L * ∑ a ∈ K, W a := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hsumW (by positivity : 0 ≤ 2 * (L : ℝ))
        rwa [← mul_assoc] at h
  change |(P.ncard : ℝ) - ρ * volume.real s| ≤ _
  rw [show (P.ncard : ℝ) - ρ * volume.real s =
    ((P.ncard : ℝ) - ∑ a ∈ K, W a * volume.real (row a)) +
      ((∑ a ∈ K, W a * volume.real (row a)) - ρ * volume.real s) by ring]
  exact (abs_add_le ..).trans (add_le_add hvertical hhorizontal)

end Conductor.Lattice

namespace Conductor

def offAxisBox (Z Y : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ realBox Z Y | z.1 ≠ 0 ∧ z.2 ≠ 0}

private def strictSide (b : Bool) : Set ℝ := if b then Ioi 0 else Iio 0

private theorem strictSide_iff {b : Bool} {x : ℝ} :
    x ∈ strictSide b ↔ x ≠ 0 ∧ decide (0 < x) = b := by
  cases b <;> simp [strictSide]
  · exact ⟨fun h => ⟨ne_of_lt h, h.le⟩, fun h => lt_of_le_of_ne h.2 h.1⟩
  · exact fun h => h.ne'

private def offPiece (Z Y : ℝ) (i : Bool × (Bool × Bool)) : Set (ℝ × ℝ) :=
  {z ∈ piece Z Y i.2 | z.1 ∈ strictSide i.1 ∧ z.2 ≠ 0}

private def offIndex (z : ℝ × ℝ) : Bool × (Bool × Bool) :=
  (decide (0 < z.1), partIndex z)

private theorem offPiece_iff {Z Y : ℝ} {i : Bool × (Bool × Bool)} {z : ℝ × ℝ} :
    z ∈ offPiece Z Y i ↔ z ∈ offAxisBox Z Y ∧ offIndex z = i := by
  rcases i with ⟨_, _⟩
  simp only [offPiece, mem_ofPred_eq, piece_iff, strictSide_iff, offAxisBox, offIndex, Prod.mk.injEq]
  tauto

private theorem offPiece_measurable (Z Y : ℝ) (i : Bool × (Bool × Bool)) :
    MeasurableSet (offPiece Z Y i) := by
  have hside : MeasurableSet (strictSide i.1) := by cases i.1 <;> simp [strictSide]
  exact (piece_measurable Z Y i.2).inter
    ((measurable_fst hside).inter (measurable_snd (measurableSet_singleton 0).compl))

private theorem offPiece_horizontal (Z Y : ℝ) (i : Bool × (Bool × Bool)) (y : ℝ) :
    ((fun x : ℝ => (x,y)) ⁻¹' offPiece Z Y i).OrdConnected := by
  have hside : (strictSide i.1).OrdConnected := by
    cases i.1
    · exact ordConnected_Iio
    · exact ordConnected_Ioi
  refine ⟨fun x hx z hz t ht => ?_⟩
  exact ⟨(piece_horizontal Z Y i.2 y).out hx.1 hz.1 ht, hside.out hx.2.1 hz.2.1 ht, hx.2.2⟩

private theorem offPiece_vertical (Z Y : ℝ) (i : Bool × (Bool × Bool)) (x : ℝ) :
    (Prod.mk x ⁻¹' offPiece Z Y i).OrdConnected := by
  refine ⟨fun y hy z hz t ht => ⟨(piece_vertical Z Y i.2 x).out hy.1 hz.1 ht, hy.2.1, ?_⟩⟩
  have hiy := congrArg Prod.fst (piece_iff.mp hy.1).2
  have hiz := congrArg Prod.fst (piece_iff.mp hz.1).2
  change decide (y ≤ 0) = i.2.1 at hiy
  change decide (z ≤ 0) = i.2.1 at hiz
  cases hi : i.2.1
  · have hypos : 0 < y := by simpa [hi] using hiy
    exact (hypos.trans_le ht.1).ne'
  · have hzle : z ≤ 0 := by simpa [hi] using hiz
    exact (ht.2.trans_lt (lt_of_le_of_ne hzle hz.2.2)).ne

private theorem realBox_rect {Z Y : ℝ} (hZ : 1 ≤ Z) :
    realBox Z Y ⊆ Icc (-Z^(1/3 : ℝ)) (Z^(1/3 : ℝ)) ×ˢ Icc (-√Z) (√Z) := by
  intro z hz
  have hp : 0 ≤ Z := by linarith
  obtain ⟨ha,hb⟩ := max_le_iff.mp hz.2
  refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.rpow_nonneg hp _) (by decide : 3 ≠ 0)).mp
    rw [show (Z^(1/3 : ℝ))^3 = Z by
      simpa [one_div] using Real.rpow_inv_natCast_pow hp (by decide : (3 : ℕ) ≠ 0)]
    nlinarith [abs_nonneg z.1, pow_nonneg (abs_nonneg z.1) 3]
  · apply (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [sq_abs, Real.sq_sqrt hp]
    nlinarith [sq_nonneg z.2]

private theorem offAxisBox_volume (Z Y : ℝ) :
    volume.real (offAxisBox Z Y) = volume.real (realBox Z Y) := by
  let axes : Set (ℝ × ℝ) := (({0} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ))
  have hz : volume axes = 0 := by
    apply nonpos_iff_eq_zero.mp
    refine (measure_union_le _ _).trans_eq ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    simp
  have hs : offAxisBox Z Y = realBox Z Y \ axes := by
    ext z
    simp [offAxisBox, axes]
    tauto
  have hzero : volume.real axes = 0 := by simp [Measure.real_def, hz]
  rw [hs, measureReal_sdiff_null hzero (by simp [hz])]

set_option maxHeartbeats 800000 in
/-- Counting in the short-Weierstrass box when the allowed residues of B have
modulus L and their proportion depends only on A modulo M. -/
theorem realBox_row_discrepancy {M L : ℕ} [NeZero M] [NeZero L]
    {Z Y : ℝ} (hZ : 1 ≤ Z)
    (T : ℤ → Finset (ZMod L)) (w : ZMod M → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hT : ∀ a : ℤ, ((T a).card : ℝ) / L = w (a : ZMod M)) :
    let ρ := (∑ a : ZMod M, w a) / M
    |({z : ℤ × ℤ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ offAxisBox Z Y ∧ (z.2 : ZMod L) ∈ T z.1}.ncard : ℝ) -
      ρ * volume.real (realBox Z Y)| ≤
      8 * (2 * L * ρ * (2 * Z^(1/3 : ℝ) + 2 * M) + 4 * √Z * M * ρ) := by
  classical
  let ρ := (∑ a : ZMod M, w a) / M
  let A := Z^(1/3 : ℝ)
  let B := √Z
  let f (z : ℤ × ℤ) : ℝ × ℝ := (z.1, z.2)
  let P : Set (ℤ × ℤ) := {z | f z ∈ offAxisBox Z Y ∧ (z.2 : ZMod L) ∈ T z.1}
  let pieceCount (i : Bool × (Bool × Bool)) : Set (ℤ × ℤ) :=
    {z | f z ∈ offPiece Z Y i ∧ (z.2 : ZMod L) ∈ T z.1}
  have hpfin : P.Finite :=
    ((finite_Icc (a := ⌈-A⌉) (b := ⌊A⌋)).prod (finite_Icc (a := ⌈-B⌉) (b := ⌊B⌋))).subset
      (fun _ h => by
        have hz := realBox_rect hZ h.1.1
        exact ⟨⟨Int.ceil_le.mpr hz.1.1, Int.le_floor.mpr hz.1.2⟩,
          ⟨Int.ceil_le.mpr hz.2.1, Int.le_floor.mpr hz.2.2⟩⟩)
  have hp : P.ncard = ∑ i : Bool × (Bool × Bool), (pieceCount i).ncard := by
    rw [ncard_sum_fibers hpfin (offIndex ∘ f) Finset.univ (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext z
    change (f z ∈ offAxisBox Z Y ∧ (z.2 : ZMod L) ∈ T z.1) ∧ offIndex (f z) = i ↔
      f z ∈ offPiece Z Y i ∧ (z.2 : ZMod L) ∈ T z.1
    rw [offPiece_iff]
    tauto
  have hu : (⋃ i, offPiece Z Y i) = offAxisBox Z Y := by
    ext z
    simp [offPiece_iff]
  have hd : Pairwise (Function.onFun Disjoint (offPiece Z Y)) := by
    intro i j hij
    exact disjoint_left.mpr (fun z hi hj => hij ((offPiece_iff.mp hi).2.symm.trans (offPiece_iff.mp hj).2))
  have hf (i : Bool × (Bool × Bool)) :
      (volume : Measure (ℝ × ℝ)) (offPiece Z Y i) ≠ ⊤ := by
    apply measure_ne_top_of_subset (fun _ h => realBox_rect hZ (offPiece_iff.mp h).1.1)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hvol : volume.real (realBox Z Y) = ∑ i : Bool × (Bool × Bool), volume.real (offPiece Z Y i) := by
    rw [← offAxisBox_volume Z Y, ← hu, measureReal_iUnion_fintype hd (offPiece_measurable Z Y) hf]
  change |(P.ncard : ℝ) - _| ≤ _
  rw [hp, hvol, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Bool × (Bool × Bool), (2 * L * ρ * (2 * A + 2 * M) + 4 * B * M * ρ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Lattice.plane_row_discrepancy (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg Z)
        (offPiece_measurable Z Y i) (fun _ h => realBox_rect hZ (offPiece_iff.mp h).1.1)
        (offPiece_horizontal Z Y i) (offPiece_vertical Z Y i) T w hw hT
    _ = _ := by simp [nsmul_eq_mul, A, B, ρ]; ring

end Conductor
