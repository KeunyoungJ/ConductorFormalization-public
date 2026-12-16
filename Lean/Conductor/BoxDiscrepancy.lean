module

public import Conductor.BoxLattice
public import Conductor.LatticePlane
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Conductor

def boxPolynomial (z : ℝ × ℝ) : ℝ := 4*z.1^3 + 27*z.2^2

def side (b : Bool) : Set ℝ := if b then Iic 0 else Ioi 0

def band (Y : ℝ) (b : Bool) : Set ℝ := if b then Ioo 0 Y else Ioo (-Y) 0

def piece (Z Y : ℝ) (i : Bool × Bool) : Set (ℝ × ℝ) :=
  {z | max (4 * |z.1|^3) (27 * z.2^2) ≤ Z ∧ z.2 ∈ side i.1 ∧ boxPolynomial z ∈ band Y i.2}

private theorem band_ord (Y : ℝ) (b : Bool) : (band Y b).OrdConnected := by
  cases b <;> exact ordConnected_Ioo

private theorem side_ord (b : Bool) : (side b).OrdConnected := by
  cases b
  · exact ordConnected_Ioi
  · exact ordConnected_Iic

theorem piece_measurable (Z Y : ℝ) (i : Bool × Bool) : MeasurableSet (piece Z Y i) := by
  have hp : Continuous boxPolynomial := by unfold boxPolynomial; fun_prop
  have hh : Continuous (fun z : ℝ × ℝ => max (4 * |z.1|^3) (27 * z.2^2)) := by fun_prop
  exact (isClosed_le hh continuous_const).measurableSet.inter
    (((side_ord _).measurableSet.preimage measurable_snd).inter
      ((band_ord _ _).measurableSet.preimage hp.measurable))

private theorem band_iff {Y x : ℝ} {b : Bool} :
    x ∈ band Y b ↔ 0 < |x| ∧ |x| < Y ∧ decide (0 < x) = b := by
  cases b
  · change x ∈ Ioo (-Y) 0 ↔ _
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [mem_Ioo, hx, and_true, abs_of_neg hx, neg_pos.mpr hx, not_lt.mpr hx.le,
        decide_false, true_and]
      constructor <;> intro h <;> linarith
    · simp
    · simp [not_lt.mpr hx.le, hx]
  · change x ∈ Ioo 0 Y ↔ _
    by_cases hx : 0 < x
    · simp [hx,abs_of_pos hx]
    · simp [hx]

private theorem side_iff {x : ℝ} {b : Bool} : x ∈ side b ↔ decide (x ≤ 0) = b := by
  cases b <;> simp [side,not_le]

def partIndex (z : ℝ × ℝ) : Bool × Bool :=
  (decide (z.2 ≤ 0),decide (0 < boxPolynomial z))

theorem piece_iff {Z Y : ℝ} {z : ℝ × ℝ} {i : Bool × Bool} :
    z ∈ piece Z Y i ↔ z ∈ realBox Z Y ∧ partIndex z = i := by
  rcases i with ⟨i,j⟩
  simp only [piece,mem_ofPred_eq,side_iff,band_iff,partIndex,Prod.mk.injEq,
    realBox,realDiscriminantRegion,boxPolynomial]
  tauto

private theorem realBox_bound {Z Y : ℝ} (hZ : 1 ≤ Z) :
    realBox Z Y ⊆ Icc (-√Z) (√Z) ×ˢ Icc (-√Z) (√Z) := by
  intro z hz
  obtain ⟨ha,hb⟩ := max_le_iff.mp hz.2
  have hp : 0 ≤ Z := by linarith
  have hsq := Real.sq_sqrt hp
  have hroot : 1 ≤ √Z := (Real.le_sqrt (by norm_num) hp).2 (by simpa using hZ)
  have hzA : |z.1| ≤ √Z := by
    by_contra! h
    have h3 := pow_lt_pow_left₀ h (Real.sqrt_nonneg Z) (by decide : 3 ≠ 0)
    have h4 : (√Z)^2 ≤ (√Z)^3 := by
      calc
        _ = (√Z)^2 * 1 := by ring
        _ ≤ (√Z)^2 * √Z := mul_le_mul_of_nonneg_left hroot (sq_nonneg _)
        _ = _ := by ring
    linarith
  have hzB : |z.2| ≤ √Z := by
    apply (pow_le_pow_iff_left₀ (abs_nonneg _) (Real.sqrt_nonneg Z) (by decide : 2 ≠ 0)).mp
    rw [sq_abs,hsq]
    nlinarith [sq_nonneg z.2]
  exact ⟨abs_le.mp hzA,abs_le.mp hzB⟩

private theorem abs_mid {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) : |x| ≤ max |l| |u| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hl),
    hu.trans ((le_abs_self u).trans (le_max_right _ _))⟩

theorem piece_horizontal (Z Y : ℝ) (i : Bool × Bool) (y : ℝ) :
    ((fun x : ℝ => (x,y)) ⁻¹' piece Z Y i).OrdConnected := by
  apply ordConnected_iff.mpr
  intro a ha c hc hac x hx
  obtain ⟨hab,hside,hfa⟩ := ha
  obtain ⟨hcb,_,hfc⟩ := hc
  obtain ⟨ha',hb'⟩ := max_le_iff.mp hab
  have hc' := le_of_max_le_left hcb
  have hm : 4 * (max |a| |c|)^3 ≤ Z := by
    rw [max_def]
    split <;> assumption
  have hm' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_mid hx.1 hx.2) 3)
    (by norm_num : (0:ℝ) ≤ 4)
  have hmono : Monotone (fun x : ℝ => boxPolynomial (x,y)) :=
    fun a c h => add_le_add (mul_le_mul_of_nonneg_left
      ((Odd.strictMono_pow (by decide : Odd 3)).monotone h) (by norm_num : (0:ℝ) ≤ 4)) le_rfl
  exact ⟨max_le (hm'.trans hm) hb', hside,
    (band_ord Y i.2).out hfa hfc ⟨hmono hx.1,hmono hx.2⟩⟩

theorem piece_vertical (Z Y : ℝ) (i : Bool × Bool) (x : ℝ) :
    (Prod.mk x ⁻¹' piece Z Y i).OrdConnected := by
  apply ordConnected_iff.mpr
  intro a ha c hc hac y hy
  obtain ⟨hab,hsa,hfa⟩ := ha
  obtain ⟨hcb,hsc,hfc⟩ := hc
  have hs := (side_ord i.1).out hsa hsc hy
  have hya : 0 ≤ a → a^2 ≤ y^2 := fun hp => pow_le_pow_left₀ hp hy.1 2
  have hyc : 0 ≤ y → y^2 ≤ c^2 := fun hp => pow_le_pow_left₀ hp hy.2 2
  have hneg (h : i.1 = true) : y^2 ≤ a^2 ∧ c^2 ≤ y^2 := by
    rw [h] at hsa hs hsc
    change a ≤ 0 at hsa
    change y ≤ 0 at hs
    change c ≤ 0 at hsc
    constructor
    · simpa only [neg_pow_two] using pow_le_pow_left₀ (neg_nonneg.mpr hs) (neg_le_neg hy.1) 2
    · simpa only [neg_pow_two] using pow_le_pow_left₀ (neg_nonneg.mpr hsc) (neg_le_neg hy.2) 2
  have hpos (h : i.1 = false) : a^2 ≤ y^2 ∧ y^2 ≤ c^2 := by
    rw [h] at hsa hs
    exact ⟨hya (le_of_lt hsa),hyc (le_of_lt hs)⟩
  cases hi : i.1
  · obtain ⟨h₁,h₂⟩ := hpos hi
    refine ⟨max_le (le_of_max_le_left hab) ((mul_le_mul_of_nonneg_left h₂ (by norm_num)).trans
      (le_of_max_le_right hcb)),hs,?_⟩
    exact (band_ord Y i.2).out hfa hfc ⟨by unfold boxPolynomial; dsimp; linarith,
      by unfold boxPolynomial; dsimp; linarith⟩
  · obtain ⟨h₁,h₂⟩ := hneg hi
    refine ⟨max_le (le_of_max_le_left hab) ((mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans
      (le_of_max_le_right hab)),hs,?_⟩
    exact (band_ord Y i.2).out hfc hfa ⟨by unfold boxPolynomial; dsimp; linarith,
      by unfold boxPolynomial; dsimp; linarith⟩

theorem ncard_sum_fibers {α β : Type*} [DecidableEq β] {s : Set α} (hs : s.Finite)
    (f : α → β) (t : Finset β) (ht : ∀ a ∈ s, f a ∈ t) :
    s.ncard = ∑ b ∈ t, {a ∈ s | f a = b}.ncard := by
  classical
  rw [ncard_eq_toFinset_card s hs, Finset.card_eq_sum_card_fiberwise
    (show MapsTo f ↑hs.toFinset ↑t from fun a ha => ht a (hs.mem_toFinset.mp ha))]
  apply Finset.sum_congr rfl
  intro b _
  rw [← ncard_coe_finset]
  congr 1
  ext a
  simp

private theorem realBox_grid_discrepancy {Z Y d a b : ℝ} (hZ : 1 ≤ Z) (hd : 0 < d) :
    |((Lattice.pairGrid d a b ⁻¹' realBox Z Y).ncard : ℝ) - volume.real (realBox Z Y) / d^2| ≤
      48 * (1 + √Z/d) := by
  classical
  let g := Lattice.pairGrid d a b
  have hsub (i : Bool × Bool) : piece Z Y i ⊆ Icc (-√Z) (√Z) ×ˢ Icc (-√Z) (√Z) :=
    fun _ h => realBox_bound hZ (piece_iff.mp h).1
  have hcount := ncard_sum_fibers (Lattice.finite_pairGrid (a := a) (b := b) hd (realBox_bound (Y := Y) hZ))
    (partIndex ∘ g) Finset.univ (fun _ _ => Finset.mem_univ _)
  change (g ⁻¹' realBox Z Y).ncard = _ at hcount
  have he (i : Bool × Bool) : {k ∈ g ⁻¹' realBox Z Y | (partIndex ∘ g) k = i} =
      g ⁻¹' piece Z Y i := by
    ext k
    exact piece_iff.symm
  have hcount' : (g ⁻¹' realBox Z Y).ncard = ∑ i : Bool × Bool, (g ⁻¹' piece Z Y i).ncard := by
    refine hcount.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg ncard (he i)
  have hun : (⋃ i, piece Z Y i) = realBox Z Y := by
    ext z
    simp only [mem_iUnion, piece_iff]
    exact ⟨fun ⟨_,hz,_⟩ => hz, fun hz => ⟨partIndex z,hz,rfl⟩⟩
  have hdj : Pairwise (Function.onFun Disjoint (piece Z Y)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hi hj
    exact hij ((piece_iff.mp hi).2.symm.trans (piece_iff.mp hj).2)
  have hfinite (i : Bool × Bool) : volume (piece Z Y i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (hsub i))
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  have hmass : volume.real (realBox Z Y) = ∑ i, volume.real (piece Z Y i) := by
    rw [← hun, measureReal_iUnion_fintype hdj (piece_measurable Z Y) hfinite]
  change |((g ⁻¹' realBox Z Y).ncard : ℝ) - _| ≤ _
  rw [hcount', Nat.cast_sum, hmass, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Bool × Bool, (12 * (1 + √Z/d)) :=
      Finset.sum_le_sum fun i _ => Lattice.plane_discrepancy (piece_measurable Z Y i)
        (Real.sqrt_nonneg Z) hd (hsub i) (piece_horizontal Z Y i) (piece_vertical Z Y i)
    _ = _ := by simp [nsmul_eq_mul]; ring

private def residue (M : ℕ) (E : ShortModel) : ZMod M × ZMod M := (E.A,E.B)

theorem coeff_mem_realBox {Z Y : ℝ} (E : ShortModel) :
    ((E.A : ℝ),(E.B : ℝ)) ∈ realBox Z Y ↔
      (E.height : ℝ) ≤ Z ∧ 0 < (E.F.natAbs : ℝ) ∧ (E.F.natAbs : ℝ) < Y := by
  have ha (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hb : (E.B.natAbs : ℝ)^2 = (E.B : ℝ)^2 := by rw [ha,sq_abs]
  have hF : (E.F.natAbs : ℝ) = |4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2| := by
    rw [ha]
    push_cast [ShortModel.F]
    rfl
  simp only [realBox,realDiscriminantRegion,mem_ofPred_eq,ShortModel.height,Nat.cast_max,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ha E.A,hb,hF]
  tauto

private theorem ncard_single_residue (Z Y : ℝ) {M : ℕ} (hM : 0 < M)
    (r : ZMod M × ZMod M) :
    (residueBox Z Y {r}).ncard =
      (Lattice.pairGrid M r.1.val r.2.val ⁻¹' realBox Z Y).ncard := by
  let : NeZero M := ⟨hM.ne'⟩
  let point (k : ℤ × ℤ) : ShortModel :=
    ⟨(r.1.val : ℤ) + M*k.1, (r.2.val : ℤ) + M*k.2⟩
  have hr (k : ℤ × ℤ) : residue M (point k) = r := by
    apply Prod.ext <;> simp [residue,point]
  have hreal (k : ℤ × ℤ) :
      (((point k).A : ℝ),((point k).B : ℝ)) = Lattice.pairGrid M r.1.val r.2.val k := by
    simp [point,Lattice.pairGrid,Lattice.grid]
  symm
  apply ncard_congr (fun k _ => point k)
  · intro k hk
    have hm := (coeff_mem_realBox (Z := Z) (Y := Y) (point k)).mp (hreal k ▸ hk)
    exact ⟨hm.1, hm.2.1, hm.2.2, Finset.mem_singleton.mpr (hr k)⟩
  · intro k l _ _ he
    apply Prod.ext
    · have hh := congrArg ShortModel.A he
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hM.ne') (add_left_cancel hh)
    · have hh := congrArg ShortModel.B he
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hM.ne') (add_left_cancel hh)
  · intro E hE
    have h := Finset.mem_singleton.mp hE.2.2.2
    have hx : (M : ℤ) ∣ E.A - (r.1.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (congrArg Prod.fst h).symm
    have hy : (M : ℤ) ∣ E.B - (r.2.val : ℤ) := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using (congrArg Prod.snd h).symm
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    have he : point (k,l) = E := by
      calc
        point (k,l) = ⟨E.A,E.B⟩ := congrArg₂ ShortModel.mk (by linarith [hk]) (by linarith [hl])
        _ = E := by cases E; rfl
    refine ⟨(k,l), ?_, he⟩
    rw [mem_preimage, ← hreal, he, coeff_mem_realBox]
    exact ⟨hE.1,hE.2.1,hE.2.2.1⟩

/-- The uniform estimate of the English v2 manuscript, `eq:lattice`. -/
theorem latticeDiscrepancy_48 : LatticeDiscrepancy 48 := by
  classical
  intro Z Y hZ _ M hM S
  have hd : 0 < (M : ℝ) := by exact_mod_cast hM
  have hf := ncard_sum_fibers (finite_residueBox Z Y S) (residue M) S
    (fun _ hx => hx.2.2.2)
  have he (r : ZMod M × ZMod M) :
      r ∈ S → {E ∈ residueBox Z Y S | residue M E = r} = residueBox Z Y {r} := by
    intro hr
    ext E
    simp only [residueBox, mem_ofPred_eq, Finset.mem_singleton, residue]
    constructor
    · exact fun ⟨h,h'⟩ => ⟨h.1,h.2.1,h.2.2.1,h'⟩
    · intro ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨⟨h₁,h₂,h₃,h₄.symm ▸ hr⟩,h₄⟩
  rw [hf,Nat.cast_sum, show (S.card : ℝ)/(M:ℝ)^2 * volume.real (realBox Z Y) =
      ∑ _ ∈ S, volume.real (realBox Z Y)/(M:ℝ)^2 by simp [nsmul_eq_mul]; ring,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ S, (48 * (1 + √Z/(M:ℝ))) := Finset.sum_le_sum fun r hr => by
      rw [he r hr,ncard_single_residue Z Y hM]
      exact realBox_grid_discrepancy hZ hd
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Real.sqrt_eq_rpow]
      field_simp

end Conductor
