module

public import Conductor.SquareBox
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace Conductor

private def intProgression (R : ℝ) (m b : ℤ) : Set ℤ :=
  {z | |(z:ℝ)| ≤ R ∧ m ∣ z-b}

private theorem intProgression_finite (R : ℝ) (m b : ℤ) :
    (intProgression R m b).Finite :=
  (Finset.finite_toSet (integerInterval R)).subset fun _ h => mem_integerInterval_of_abs_le h.1

private theorem intProgression_le {R : ℝ} (hR : 0 ≤ R) {m : ℤ} (hm : 0 < m) (b : ℤ) :
    ((intProgression R m b).ncard : ℝ) ≤ 2*R/(m:ℝ) + 2 := by
  let s := Icc (-R) R
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (Lattice.grid m b ⁻¹' s).ncard = (intProgression R m b).ncard := by
    apply ncard_congr (fun k _ => b+m*k)
    · intro k hk
      change (b:ℝ)+(m:ℝ)*k ∈ s at hk
      refine ⟨abs_le.mpr (by exact_mod_cast hk), ?_⟩
      exact ⟨k,by ring⟩
    · intro k l _ _ h
      exact mul_left_cancel₀ hm.ne' (add_left_cancel h)
    · rintro z ⟨hz,k,hk⟩
      have h : b+m*k = z := by linarith
      refine ⟨k, ?_, h⟩
      change (b:ℝ)+(m:ℝ)*k ∈ s
      rw [← Int.cast_mul,← Int.cast_add,h]
      exact abs_le.mp hz
  have hh := (abs_le.mp (Lattice.interval_discrepancy (shift := (b:ℝ)) hmr
    (Subset.rfl : s ⊆ s) ordConnected_Icc)).2
  have hs : volume.real s = 2*R := by
    change (volume (Icc (-R) R)).toReal = _
    rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [he,hs] at hh
  linarith

private theorem not_dvd_27 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (p:ℤ) ∣ 27 := by
  rw [show (27:ℤ) = ((3^3:ℕ):ℤ) by decide,Int.natCast_dvd_natCast]
  exact fun h => (show ¬ p ≤ 3 by omega) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private theorem not_dvd_4 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ (p:ℤ) ∣ 4 := by
  rw [show (4:ℤ) = ((2^2:ℕ):ℤ) by decide,Int.natCast_dvd_natCast]
  exact fun h => (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private theorem square_row_le {R : ℝ} (hR : 0 ≤ R) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {a : ℤ} (ha : ¬ (p:ℤ) ∣ a) :
    ({b : ℤ | |(b:ℝ)| ≤ R ∧ (p:ℤ)^2 ∣ 4*a^3+27*b^2}.ncard : ℝ) ≤ 2*(2*R/(p:ℝ)^2+2) := by
  let S := {b : ℤ | |(b:ℝ)| ≤ R ∧ (p:ℤ)^2 ∣ 4*a^3+27*b^2}
  by_cases h : S.Nonempty
  · obtain ⟨b,hb⟩ := h
    have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    have hb0 : ¬ (p:ℤ) ∣ b := by
      intro hd
      have hf := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans hb.2
      have hh := dvd_sub hf (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 27)
      rw [add_sub_cancel_right,hpz.dvd_mul] at hh
      exact ha (hpz.dvd_of_dvd_pow (hh.resolve_left (not_dvd_4 hp hp5)))
    have hs : S ⊆ intProgression R ((p:ℤ)^2) b ∪ intProgression R ((p:ℤ)^2) (-b) := by
      intro y hy
      have hh := dvd_sub hy.2 hb.2
      have hh' : (p:ℤ)^2 ∣ 27*(y^2-b^2) := by
        convert hh using 1
        ring
      have hd := unit_square_eq_or_eq_neg hp (by omega : p ≠ 2) b y hb0
        (hpz.pow_dvd_of_dvd_mul_left 2 (not_dvd_27 hp hp5) hh')
      exact hd.elim (fun h => Or.inl ⟨hy.1,h⟩)
        (fun h => Or.inr ⟨hy.1,by simpa only [sub_neg_eq_add] using h⟩)
    have hc := (ncard_le_ncard hs ((intProgression_finite ..).union (intProgression_finite ..))).trans
      (ncard_union_le ..)
    have hpos : (0:ℤ) < (p:ℤ)^2 := by positivity
    have hl := intProgression_le hR hpos b
    have hr := intProgression_le hR hpos (-b)
    rw [Int.cast_pow,Int.cast_natCast] at hl hr
    exact ((Nat.cast_le (α := ℝ)).mpr hc).trans (by push_cast; linarith)
  · rw [show {b : ℤ | |(b:ℝ)| ≤ R ∧ (p:ℤ)^2 ∣ 4*a^3+27*b^2} = ∅ from not_nonempty_iff_eq_empty.mp h,
      ncard_empty,Nat.cast_zero]
    positivity

def midPrimeSquare (T : ℝ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ T^9 ∧
    ∃ p : ℕ, p.Prime ∧ T < (p:ℝ) ∧ (p:ℝ) ≤ T^3 ∧ (p:ℤ)^2 ∣ E.F}

private def atPrime (T : ℝ) (p : ℕ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ T^9 ∧ (p:ℤ)^2 ∣ E.F}

private theorem atPrime_le {T : ℝ} (hT : 1 ≤ T) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((atPrime T p).ncard : ℝ) ≤ 16*T^(15/2:ℝ)/(p:ℝ)^2 +
      4*T^(9/2:ℝ)/(p:ℝ) + 4*T^3/(p:ℝ) + 12*T^3 + 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := T^3
  let U := T^(9/2:ℝ)
  let A := {E ∈ atPrime T p | ¬ (p:ℤ) ∣ E.A}
  let B := {E ∈ atPrime T p | (p:ℤ) ∣ E.A}
  have hR : 0 ≤ R := by unfold R; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ hT
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hUcount (a : ℤ) :
      ({E ∈ A | E.A = a}.ncard : ℝ) ≤ 2*(2*U/(p:ℝ)^2 + 2) := by
    by_cases ha : (p:ℤ) ∣ a
    · have he : {E ∈ A | E.A = a} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro E hE
        exact hE.1.2 (hE.2 ▸ ha)
      rw [he,ncard_empty,Nat.cast_zero]
      positivity
    · have hm : MapsTo ShortModel.B {E ∈ A | E.A = a}
          {b : ℤ | |(b:ℝ)| ≤ U ∧ (p:ℤ)^2 ∣ 4*a^3+27*b^2} := by
        intro E hE
        refine ⟨(shortHeight_bounds E hT hE.1.1.1).2,?_⟩
        rw [← hE.2]
        exact hE.1.1.2
      have hi : InjOn ShortModel.B {E ∈ A | E.A = a} := by
        intro E hE D hD hb
        have ha := hE.2.trans hD.2.symm
        cases E
        cases D
        exact congrArg₂ ShortModel.mk ha hb
      have hf : ({b : ℤ | |(b:ℝ)| ≤ U ∧ (p:ℤ)^2 ∣ 4*a^3+27*b^2}).Finite :=
        (Finset.finite_toSet (integerInterval U)).subset fun _ hb => mem_integerInterval_of_abs_le hb.1
      exact ((Nat.cast_le (α := ℝ)).mpr (ncard_le_ncard_of_injOn _ hm hi hf)).trans
        (square_row_le hU hp hp5 ha)
  have hAcount := (Nat.cast_le (α := ℝ)).mpr
    (ncard_le_sum_of_cover (s := A) (integerInterval R) (fun a => {E ∈ A | E.A = a})
      (fun _ _ => (finite_shortHeightBox _).subset fun _ hE => hE.1.1.1)
      (fun E hE => ⟨E.A,mem_integerInterval_of_abs_le (shortHeight_bounds E hT hE.1.1).1,hE,rfl⟩))
  rw [Nat.cast_sum] at hAcount
  have hA' : (A.ncard : ℝ) ≤ 3*R*(2*(2*U/(p:ℝ)^2+2)) := by
    refine hAcount.trans ((Finset.sum_le_sum (fun a _ => hUcount a)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((card_integerInterval_le hR).trans (by linarith)) (by positivity)
  have hBc : (B.ncard : ℝ) ≤ (2*R/(p:ℝ)+2)*(2*U/(p:ℝ)+2) := by
    let V := intProgression R (p:ℤ) 0 ×ˢ intProgression U (p:ℤ) 0
    have hf : V.Finite := (intProgression_finite ..).prod (intProgression_finite ..)
    have hm : MapsTo (fun E : ShortModel => (E.A,E.B)) B V := by
      intro E hE
      obtain ⟨ha,hb⟩ := shortHeight_bounds E hT hE.1.1
      have hd := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans hE.1.2
      have hbp := E.dvd_B_of_dvd_F_of_dvd_A p hp5 hd hE.2
      exact ⟨⟨ha,by simpa using hE.2⟩,⟨hb,by simpa using hbp⟩⟩
    have hi : InjOn (fun E : ShortModel => (E.A,E.B)) B := by
      intro E hE D hD hh
      cases E
      cases D
      exact congrArg₂ ShortModel.mk (congrArg Prod.fst hh) (congrArg Prod.snd hh)
    have hh := (Nat.cast_le (α := ℝ)).mpr (ncard_le_ncard_of_injOn _ hm hi hf)
    refine hh.trans ?_
    rw [Set.ncard_prod,Nat.cast_mul]
    have ha' := intProgression_le hR hpz 0
    have hb' := intProgression_le hU hpz 0
    rw [Int.cast_natCast] at ha' hb'
    exact mul_le_mul ha' hb' (by positivity) (by positivity)
  have he : atPrime T p = A ∪ B := by
    ext E
    simp only [mem_union,A,B,mem_ofPred_eq]
    tauto
  rw [he]
  refine ((Nat.cast_le (α := ℝ)).mpr (ncard_union_le ..)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add hA' hBc).trans_eq ?_
  have hRU : R*U = T^(15/2:ℝ) := by
    unfold R U
    rw [← Real.rpow_natCast (n := 3),← Real.rpow_add (zero_lt_one.trans_le hT)]
    congr 1
    norm_num
  rw [← hRU]
  unfold R U
  field_simp
  ring

theorem midPrimeSquare_bound {T : ℝ} (hT : 4 ≤ T) :
    ((midPrimeSquare T).ncard : ℝ) ≤ 88*T^(13/2:ℝ) := by
  have hT1 : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 4).trans hT
  have hpT := zero_lt_one.trans_le hT1
  let P := ⌊T⌋₊
  let Q := (Finset.Ioc P ⌊T^3⌋₊).filter Nat.Prime
  have hcover (E : ShortModel) (hE : E ∈ midPrimeSquare T) :
      ∃ p ∈ Q, E ∈ atPrime T p := by
    obtain ⟨hE,p,hp,hlo,hhi,hF⟩ := hE
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,Nat.le_floor hhi⟩,hp⟩,hE,hF⟩
    have h := (Nat.floor_le hpT.le).trans_lt hlo
    exact_mod_cast h
  have hP : T/2 ≤ (P:ℝ) := by
    have h := Nat.lt_floor_add_one T
    change T < (P:ℝ) + 1 at h
    linarith
  have hP0 : 0 < P := by exact_mod_cast (show (0:ℝ) < P by linarith)
  have hQcard : (Q.card : ℝ) ≤ T^3 := by
    have hn : Q.card ≤ ⌊T^3⌋₊ := by
      refine (Finset.card_le_card (Finset.filter_subset ..)).trans ?_
      rw [Nat.card_Ioc]
      exact Nat.sub_le ..
    exact ((Nat.cast_le (α := ℝ)).mpr hn).trans (Nat.floor_le (by positivity))
  have hsum : ∑ p ∈ Q, (1:ℝ)/(p:ℝ)^2 ≤ 4/T := by
    have hsub : Q ⊆ Finset.Ico P (⌊T^3⌋₊+1) := by
      intro p hp
      obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Ico.mpr ⟨ha.le,Nat.lt_succ_of_le hb⟩
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (inverseSquares_sum hP0)).trans ?_
    rw [show (4:ℝ)/T = 2/(T/2) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hP
  have hcount := (Nat.cast_le (α := ℝ)).mpr (ncard_le_sum_of_cover Q (atPrime T)
    (fun _ _ => (finite_shortHeightBox _).subset fun _ hE => hE.1) hcover)
  rw [Nat.cast_sum] at hcount
  have hU : T^3 ≤ T^(9/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  have hR : 1 ≤ T^3 := one_le_pow₀ hT1
  have hsingle (p : ℕ) (hp : p ∈ Q) :
      ((atPrime T p).ncard : ℝ) ≤
        16*T^(15/2:ℝ)*(1/(p:ℝ)^2) + (8*T^(9/2:ℝ)/T + 16*T^3) := by
    obtain ⟨hm,hprime⟩ := Finset.mem_filter.mp hp
    have hpp : P+1 ≤ p := Nat.succ_le_of_lt (Finset.mem_Ioc.mp hm).1
    have hpR : T < (p:ℝ) := (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast hpp)
    have hp5 : 5 ≤ p := by exact_mod_cast hT.trans_lt hpR
    have hpos : (0:ℝ) < p := hpT.trans hpR
    have he := atPrime_le hT1 hprime hp5
    refine he.trans ?_
    have hb := div_le_div_of_nonneg_left (show 0 ≤ 4*T^(9/2:ℝ) by positivity) hpT hpR.le
    have ha := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 4)) hpos.le
    rw [← div_eq_mul_one_div, show (8*T^(9/2:ℝ)/T) = 2*(4*T^(9/2:ℝ)/T) by ring]
    linarith only [ha,hb,hR]
  have hcalc₁ : T^(15/2:ℝ)/T = T^(13/2:ℝ) := by
    calc
      _ = T^(15/2:ℝ)/T^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hpT,show (15/2:ℝ)-1 = 13/2 by norm_num]
  have hcalc₂ : T^(9/2:ℝ)/T*T^3 = T^(13/2:ℝ) := by
    calc
      _ = T^(9/2:ℝ)/T^(1:ℝ)*T^((3:ℕ):ℝ) := by rw [Real.rpow_one,Real.rpow_natCast]
      _ = _ := by rw [← Real.rpow_sub hpT,← Real.rpow_add hpT,show (9/2:ℝ)-1+(↑(3:ℕ):ℝ) = 13/2 by norm_num]
  have hcalc₃ : T^3*T^3 ≤ T^(13/2:ℝ) := by
    rw [← pow_add,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
  calc
    _ ≤ _ := hcount
    _ ≤ ∑ p ∈ Q, (16*T^(15/2:ℝ)*(1/(p:ℝ)^2) + (8*T^(9/2:ℝ)/T + 16*T^3)) :=
      Finset.sum_le_sum fun p hp => hsingle p hp
    _ ≤ 16*T^(15/2:ℝ)*(4/T) + T^3*(8*T^(9/2:ℝ)/T + 16*T^3) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_right hQcard (by positivity))
    _ ≤ _ := by
      rw [show 16*T^(15/2:ℝ)*(4/T) + T^3*(8*T^(9/2:ℝ)/T + 16*T^3) =
        64*(T^(15/2:ℝ)/T) + 8*(T^(9/2:ℝ)/T*T^3) + 16*(T^3*T^3) by ring,
        hcalc₁,hcalc₂]
      linarith only [hcalc₃]

end Conductor
