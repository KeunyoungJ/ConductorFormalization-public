module

public import Conductor.LargeRatio
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Conductor

open Filter Asymptotics Set PrimitiveModel
open scoped Topology

private def smallSquare (c X : ℝ) (P : ℕ) : Set ShortModel :=
  {E ∈ integerBox c X | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p:ℝ) ≤ X^(1/8:ℝ) ∧ (p:ℤ)^2 ∣ E.F}

theorem square_at_prime_le {c X : ℝ} (hc : 0 < c) (hX : 1 ≤ X)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpX : (p:ℝ) ≤ X^(1/8:ℝ)) :
    ({E ∈ integerBox c X | (p:ℤ)^2 ∣ E.F}.ncard : ℝ) ≤
      3 * (realVolume * mainScale c) * mainScale X / (p:ℝ)^2 + 288*X^(9/16:ℝ) := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let S := discriminantResidues (p^2)
  let Z := X^(9/8:ℝ)
  have hpos := zero_lt_one.trans_le hX
  have hy := mul_pos hc hpos
  have hz : 1 ≤ Z := Real.one_le_rpow hX (by norm_num)
  have he : {E ∈ integerBox c X | (p:ℤ)^2 ∣ E.F} = residueBox Z (c*X) S := by
    ext E
    have hd : (p:ℤ)^2 ∣ E.F ↔ ((E.A : ZMod (p^2)),(E.B : ZMod (p^2))) ∈ S := by
      rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [S,discriminantResidues,ShortModel.F]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,hd.mp h.2⟩,
      fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,hd.mpr h.2.2.2⟩⟩
  rw [he]
  have h := (abs_le.mp (latticeDiscrepancy_48 Z (c*X) hz hy _ (pow_pos hp.pos 2) S)).2
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hcard : (S.card : ℝ) ≤ 3*(p:ℝ)^2 := by exact_mod_cast card_discriminantResidues_sq hp hp5
  have hcover : (S.card : ℝ)/((p^2:ℕ):ℝ)^2 ≤ 3/(p:ℝ)^2 := by
    rw [Nat.cast_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ha := mul_le_mul_of_nonneg_right hcard (sq_nonneg (p:ℝ))
    simpa only [← mul_assoc,pow_two] using ha
  have hv := realBox_volume_le Z hy
  have hmain : mainScale (c*X) = mainScale c * mainScale X := Real.mul_rpow hc.le hpos.le
  have hp2 := (pow_le_pow_left₀ hpR.le hpX 2).trans
    (show (X^(1/8:ℝ))^2 ≤ X^(9/16:ℝ) by
      rw [← Real.rpow_mul_natCast hpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num))
  have hex : (Z^(1/2:ℝ)) = X^(9/16:ℝ) := by
    unfold Z
    rw [← Real.rpow_mul hpos.le]
    congr 1
    norm_num
  have hmass : MeasureTheory.volume.real (realBox Z (c*X)) +
      48 * (((p^2:ℕ):ℝ)^2 + (p^2:ℕ)*Z^(1/2:ℝ)) ≤
      realVolume * mainScale c * mainScale X + 96*(p:ℝ)^2*X^(9/16:ℝ) := by
    rw [hmain,← mul_assoc] at hv
    rw [Nat.cast_pow,hex]
    have hmul := mul_le_mul_of_nonneg_left hp2 (sq_nonneg (p:ℝ))
    nlinarith only [hv,hmul]
  calc
    _ ≤ (S.card : ℝ)/((p^2:ℕ):ℝ)^2 * (MeasureTheory.volume.real (realBox Z (c*X)) +
      48 * (((p^2:ℕ):ℝ)^2 + (p^2:ℕ)*Z^(1/2:ℝ))) := by
        rw [mul_add]
        exact sub_le_iff_le_add'.mp h
    _ ≤ (3/(p:ℝ)^2) *
        (realVolume * mainScale c * mainScale X + 96*(p:ℝ)^2*X^(9/16:ℝ)) :=
      mul_le_mul hcover hmass
        (add_nonneg MeasureTheory.measureReal_nonneg (by positivity)) (by positivity)
    _ = _ := by field_simp; ring

theorem inverseSquares_sum {P N : ℕ} (hP : 0 < P) :
    ∑ p ∈ Finset.Ico P N, (1:ℝ)/(p:ℝ)^2 ≤ 2/(P:ℝ) := by
  by_cases h : P ≤ N
  · calc
      _ ≤ ∑ p ∈ Finset.Ico P N, (-(2:ℝ)/(p+1:ℕ) - (-(2:ℝ)/p)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hP.trans_le (Finset.mem_Ico.mp hp).1
        have hpR : 0 < (p:ℝ) := zero_lt_one.trans_le hp1
        push_cast
        field_simp
        nlinarith only [hp1, sq_nonneg ((p:ℝ)-1)]
      _ = -(2:ℝ)/N - (-(2:ℝ)/P) := Finset.sum_Ico_sub (fun p => -(2:ℝ)/(p:ℝ)) h
      _ ≤ _ := by
        have hh : 0 ≤ (2:ℝ)/N := by positivity
        simp only [neg_div]
        linarith
  · rw [Finset.Ico_eq_empty (by omega)]
    simp
    positivity

private theorem smallSquare_le {c X : ℝ} (hc : 0 < c) (hX : 1 ≤ X) {P : ℕ} (hP : 4 ≤ P) :
    ((smallSquare c X P).ncard : ℝ) ≤
      (6* (realVolume * mainScale c)/(P:ℝ))*mainScale X + 288*X^(11/16:ℝ) := by
  classical
  have hx := zero_lt_one.trans_le hX
  let T := X^(1/8:ℝ)
  let Q := (Finset.Ico P (⌊T⌋₊+1)).filter Nat.Prime
  let D (p : ℕ) := {E ∈ integerBox c X | (p:ℤ)^2 ∣ E.F}
  have hsub : ∀ E ∈ smallSquare c X P, ∃ p ∈ Q, E ∈ D p := by
    rintro E ⟨hE,p,hp,hPp,hT,hpF⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨hPp.le,Nat.lt_succ_of_le (Nat.le_floor hT)⟩,hp⟩, hE,hpF⟩
  have hsum := ncard_le_sum_of_cover Q D
    (fun _ _ => (finite_integerBox ..).subset fun _ hz => hz.1) hsub
  have hp' (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ T := by
    obtain ⟨hi,hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
    have hB : 4 ≤ p := hP.trans hlo
    have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hpp)
    refine ⟨hpp,?_,?_⟩
    · omega
    · exact (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mp (Nat.lt_succ_iff.mp hhi)
  let v := realVolume * mainScale c
  have hv : 0 ≤ v := mul_nonneg realVolume_pos.le (by unfold mainScale; positivity)
  have hQ : (Q.card : ℝ) ≤ T := by
    have hs : Q ⊆ Finset.Ioc 0 ⌊T⌋₊ := fun p hp => Finset.mem_Ioc.mpr
      ⟨(hp' p hp).1.pos,Nat.le_floor (hp' p hp).2.2⟩
    have hn := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hs)
    rw [Nat.card_Ioc,Nat.sub_zero] at hn
    exact hn.trans (Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hInv : ∑ p ∈ Q, (1:ℝ)/(p:ℝ)^2 ≤ 2/(P:ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)).trans
      (inverseSquares_sum (by omega))
  calc
    _ ≤ ∑ p ∈ Q, ((D p).ncard : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ p ∈ Q, (3*v*mainScale X/(p:ℝ)^2 + 288*X^(9/16:ℝ)) :=
      Finset.sum_le_sum fun p hp => square_at_prime_le hc hX (hp' p hp).1 (hp' p hp).2.1 (hp' p hp).2.2
    _ = (3*v*mainScale X) * (∑ p ∈ Q, (1:ℝ)/(p:ℝ)^2) +
        Q.card*(288*X^(9/16:ℝ)) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (3*v*mainScale X) * (2/(P:ℝ)) + T*(288*X^(9/16:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hInv (by unfold mainScale; positivity))
        (mul_le_mul_of_nonneg_right hQ (by positivity))
    _ = _ := by
      unfold T
      rw [← mul_assoc (X^(1/8:ℝ)), mul_comm (X^(1/8:ℝ)) 288, mul_assoc 288, ← Real.rpow_add hx,
        show (1/8:ℝ) + 9/16 = 11/16 by norm_num]
      ring

/-- All nonsingular integer pairs with a prime square beyond X^(1/8). -/
def largePrimeSquare (X : ℝ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ X^(9/8:ℝ) ∧ E.IsNonsingular ∧
    ∃ p : ℕ, p.Prime ∧ X^(1/8:ℝ) < p ∧ (p:ℤ)^2 ∣ E.F}

def LargePrimeSquareEstimate : Prop :=
  (fun X => ((largePrimeSquare X).ncard : ℝ)) =O[atTop] fun X : ℝ => X^ratioErrorPower

theorem squareTail_of_largePrimeSquare (hl : LargePrimeSquareEstimate) :
    SquareTailEstimate := by
  intro c hc ε hε
  have hpow : ratioErrorPower < 5/6 := by norm_num [ratioErrorPower]
  have hlarge := tendsto_div_mainScale_of_isBigO hpow hl
  have hsmall : Tendsto (fun X : ℝ => 288 * X^(-(7/48):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/48)).const_mul (288:ℝ)
  let v := realVolume * mainScale c
  obtain ⟨P,hP⟩ := exists_nat_ge (max 4 (6*v/(ε/3)))
  have hP4 : 4 ≤ P := by exact_mod_cast (le_max_left (4:ℝ) _).trans hP
  have hPr : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hV : 6*v/(P:ℝ) ≤ ε/3 := by
    have he : 0 < ε/3 := by positivity
    refine (div_le_iff₀ hPr).mpr ?_
    rw [mul_comm (ε/3)]
    exact (div_le_iff₀ he).mp ((le_max_right (4:ℝ) _).trans hP)
  refine ⟨P,?_⟩
  have hthird : 0 < ε/3 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),hlarge.eventually_lt_const hthird,
      hsmall.eventually_lt_const hthird] with X hX hxl hxs
  have hxp := zero_lt_one.trans_le hX
  have hm : 0 < mainScale X := Real.rpow_pos_of_pos hxp _
  have hsub : squareTail c X P ⊆ smallSquare c X P ∪ largePrimeSquare X := by
    rintro E ⟨hE,p,hpp,hPp,hEpd⟩
    by_cases hp : (p:ℝ) ≤ X^(1/8:ℝ)
    · exact Or.inl ⟨hE,p,hpp,hPp,hp,hEpd⟩
    · have hF : E.IsNonsingular := by
        intro hz
        have he := hE.2.1
        rw [hz,Int.natAbs_zero,Nat.cast_zero] at he
        exact (lt_irrefl _) he
      exact Or.inr ⟨hE.1,hF,p,hpp,lt_of_not_ge hp,hEpd⟩
  have hfin : (smallSquare c X P ∪ largePrimeSquare X).Finite :=
    ((finite_integerBox c X).subset (show smallSquare c X P ⊆ _ from fun _ hz => hz.1)).union
      ((finite_shortHeightBox _).subset (show largePrimeSquare X ⊆ _ from fun _ hz => hz.1))
  have hcard := (Nat.cast_le (α := ℝ)).mpr
    ((ncard_le_ncard hsub hfin).trans (ncard_union_le ..))
  rw [Nat.cast_add] at hcard
  have he := div_le_div_of_nonneg_right (smallSquare_le hc hX hP4) hm.le
  have heq : X^(11/16:ℝ)/mainScale X = X^(-(7/48):ℝ) := by
    rw [mainScale,← Real.rpow_sub hxp]
    congr 1
    norm_num
  rw [add_div, mul_div_cancel_right₀ _ hm.ne',mul_div_assoc 288,heq] at he
  have hfinal := div_le_div_of_nonneg_right hcard hm.le
  rw [add_div] at hfinal
  linarith only [hfinal,he,hV,hxl,hxs]

theorem largeRatio_of_largePrimeSquare (h : ArithmeticInputs) (hl : LargePrimeSquareEstimate) :
    (fun X => ((large (conductor h ∘ classOf) X).ncard : ℝ)) =O[atTop]
      fun X : ℝ => X^ratioErrorPower := by
  let N := conductor h ∘ classOf
  have hsum := (windowRatio_isBigO h).add hl
  refine (IsBigO.of_bound' ?_).trans hsum
  filter_upwards [eventually_ge_atTop (4^8:ℝ)] with X hX
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 4^8).trans hX
  have hxp := zero_lt_one.trans_le hx
  let T := X^(1/8:ℝ)
  have hT : 4 ≤ T := by
    calc
      4 = ((4:ℝ)^8)^(1/8:ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hX (by norm_num)
  let R : Set PrimitiveModel := Subtype.val ⁻¹' largePrimeSquare X
  have hsub : large N X ⊆ windowRatio h X ∪ R := by
    intro E hE
    have hR : T < (discriminantRatio N E : ℝ) := lt_of_not_ge hE.2
    by_cases hall : ∀ p : ℕ, p.Prime → p ∣ discriminantRatio N E → (p:ℝ) ≤ T
    · obtain ⟨r,hr,hlo,hhi⟩ := exists_divisor_in_window ((by norm_num : (1:ℝ) ≤ 4).trans hT) hR hall
      have hT2 : T^2 = X^(1/4:ℝ) := by
        unfold T
        rw [← Real.rpow_mul_natCast hxp.le]
        congr 1
        norm_num
      exact Or.inl ⟨r,hlo,hhi.trans_eq hT2,hE.1.2,hr⟩
    · push Not at hall
      obtain ⟨p,hpp,hpd,hpT⟩ := hall
      have hp5 : 5 ≤ p := by
        have he : (4:ℝ) < p := hT.trans_lt hpT
        exact_mod_cast he
      exact Or.inr ⟨hE.1.2,E.property.2,p,hpp,hpT,
        sq_dvd_F_of_dvd_ratio N E hpp hp5 (conductor_dvd h E) hpd (prime_dvd_conductor h E hpp hp5)⟩
  have hfin : (largePrimeSquare X).Finite := (finite_shortHeightBox _).subset fun _ hz => hz.1
  have hRfin : R.Finite := hfin.preimage Subtype.val_injective.injOn
  have hwfin : (windowRatio h X).Finite := (finite_heightBox _).subset
    fun _ ⟨_,_,_,h⟩ => h.1
  have hcard := (ncard_le_ncard hsub (hwfin.union hRfin)).trans (ncard_union_le ..)
  have hRcard : R.ncard ≤ (largePrimeSquare X).ncard :=
    ncard_le_ncard_of_injOn Subtype.val (fun _ he => he) Subtype.val_injective.injOn hfin
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hcard.trans (Nat.add_le_add_left hRcard _)

end Conductor
