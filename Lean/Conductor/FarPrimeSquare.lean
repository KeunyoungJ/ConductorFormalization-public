module

public import Conductor.SquareBox
public import Conductor.NormBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

open Set
open scoped Classical

namespace Conductor

private theorem signed_squarefree {l : ℤ} (hl : l ≠ 0) :
    ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧ l = d*(t:ℤ)^2 := by
  obtain ⟨a,t,_,ht,he,ha⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hl)
  have he' : (t:ℤ)^2 * (a:ℤ) = |l| := by
    rw [← Int.natCast_natAbs l]
    exact_mod_cast he
  have hs : Squarefree (a:ℤ) := Int.squarefree_natAbs.mp (by simpa using ha)
  by_cases hh : 0 ≤ l
  · refine ⟨a,t,hs,ht,?_⟩
    rw [abs_of_nonneg hh] at he'
    exact he'.symm.trans (mul_comm ..)
  · refine ⟨-(a:ℤ),t,Int.squarefree_natAbs.mp (by simpa using ha),ht,?_⟩
    rw [abs_of_neg (lt_of_not_ge hh)] at he'
    linarith

def farPrimeSquare (T : ℝ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ T^9 ∧ E.IsNonsingular ∧ E.A ≠ 0 ∧ E.B ≠ 0 ∧
    ∃ p : ℕ, p.Prime ∧ T^3 < (p:ℝ) ∧ (p:ℤ)^2 ∣ E.F}

private def farFiber (T : ℝ) (A l : ℤ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ T^9 ∧ E.A = A ∧ E.B ≠ 0 ∧
    ∃ p : ℕ, p.Prime ∧ T^3 < (p:ℝ) ∧ E.F = l*(p:ℤ)^2}

theorem farPrimeSquare_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ((farPrimeSquare T).ncard : ℝ) ≤ C*T^(13/2:ℝ) := by
  let e : ℝ := 1/100
  have he : 0 < e := by norm_num [e]
  obtain ⟨C,hC,h⟩ := NormFiber.normSolutions_subpower he
  let K : ℝ := 2*C * (108:ℝ)^(2*e) * (54:ℝ)^e
  have hK : 0 < K := by unfold K; positivity
  refine ⟨15*K,by positivity,?_⟩
  intro T hT
  have hTp := zero_lt_one.trans_le hT
  let Y : ℕ := ⌊54*T^9⌋₊
  have hY : 0 < Y := by
    have h : (1:ℝ) ≤ 54*T^9 := by nlinarith [one_le_pow₀ hT (n := 9)]
    exact Nat.le_floor (by simpa using h)
  have hYle : (Y:ℝ) ≤ 54*T^9 := Nat.floor_le (by positivity)
  have hfib (A l : ℤ) (hA : A ≠ 0) (hl : l ≠ 0) :
      ((farFiber T A l).ncard : ℝ) ≤ K*T^(27*e) := by
    let N : ℤ := -108*A^3
    have hN : N ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hA)
    obtain ⟨d,t,hd,ht,hdt⟩ := signed_squarefree (show (27:ℤ)*l ≠ 0 from mul_ne_zero (by decide) hl)
    let S := farFiber T A l
    by_cases hS : S.Nonempty
    swap
    · rw [show farFiber T A l = ∅ from not_nonempty_iff_eq_empty.mp hS, ncard_empty, Nat.cast_zero]
      positivity
    have hex (E : ShortModel) (hE : E ∈ S) :
        ∃ p : ℕ, p.Prime ∧ T^3 < (p:ℝ) ∧ E.F = l*(p:ℤ)^2 := hE.2.2.2
    choose! p hp using hex
    let f (E : ShortModel) : Bool × (ℕ × ℕ) :=
      (decide (E.B < 0),(27*E.B.natAbs, t*p E))
    let W := (Set.univ : Set Bool) ×ˢ NormFiber.normSolutions d N Y
    have ⟨hf,hcard⟩ := h d N Y hd hN hY
    have hW : W.Finite := (Set.toFinite _).prod hf
    have hmaps : MapsTo f S W := by
      intro E hE
      have hpE := (hp E hE).1.pos
      have hB := Int.natAbs_pos.mpr hE.2.2.1
      have hy (p' : ℕ) (hp' : 0 < p') (hh : E.F = l*(p':ℤ)^2) : t*p' ≤ Y := by
        have h1 : (↑(t*p') : ℝ) ≤ (↑(t*p') : ℝ)^2 := by
          have hh : (1:ℝ) ≤ (t*p' : ℕ) := by exact_mod_cast Nat.mul_pos ht hp'
          nlinarith
        have h2 : (↑(t*p') : ℝ)^2 ≤ 27 * (E.F.natAbs : ℝ) := by
          have hc : t^2 ≤ (27*l).natAbs := by
            rw [hdt,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
            exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd.ne_zero)
          have heq : E.F.natAbs = l.natAbs * p'^2 := by
            rw [hh,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
          rw [heq,show (27*l).natAbs = 27*l.natAbs by simp [Int.natAbs_mul]] at *
          exact_mod_cast (show (t*p')^2 ≤ 27*(l.natAbs*p'^2) by
            rw [mul_pow,← mul_assoc]
            exact Nat.mul_le_mul_right _ hc)
        exact Nat.le_floor (h1.trans (h2.trans (by linarith [shortHeight_F E hE.1])))
      have hn := NormFiber.norm_identity (show 4*E.A^3+27*E.B^2 = l*(p E:ℤ)^2 from (hp E hE).2.2)
      have heq : ((27*E.B.natAbs : ℕ):ℤ)^2 - d*((t*p E:ℕ):ℤ)^2 = N := by
        push_cast
        rw [mul_pow,mul_pow,sq_abs]
        rw [hE.2.1,hdt] at hn
        unfold N
        linear_combination hn
      exact ⟨mem_univ _,Nat.mul_pos (by decide) hB,Nat.mul_pos ht hpE,
        hy _ hpE (hp E hE).2.2,heq⟩
    have hi : InjOn f S := by
      intro E hE D hD hEq
      have hA : E.A = D.A := hE.2.1.trans hD.2.1.symm
      have hB : E.B.natAbs = D.B.natAbs := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27)
        (congrArg (fun z : Bool × (ℕ × ℕ) => z.2.1) hEq)
      have hs : E.B < 0 ↔ D.B < 0 := decide_eq_decide.mp (congrArg Prod.fst hEq)
      have hb : E.B = D.B := by
        by_cases h : E.B < 0
        · exact (Int.natAbs_inj_of_nonpos_of_nonpos h.le (hs.mp h).le).mp hB
        · exact (Int.natAbs_inj_of_nonneg_of_nonneg (le_of_not_gt h)
            (le_of_not_gt (mt hs.mpr h))).mp hB
      cases E
      cases D
      exact congrArg₂ ShortModel.mk hA hb
    have hNbd : (N.natAbs:ℝ) ≤ 108*T^9 := by
      obtain ⟨E,hE⟩ := hS
      have ht := (shortHeight_terms E hE.1).1
      rw [hE.2.1] at ht
      unfold N
      rw [Int.natAbs_mul,Int.natAbs_pow,Nat.cast_mul,Nat.cast_pow,
        show (-108:ℤ).natAbs = 108 by decide,Nat.cast_ofNat,← Int.cast_natCast,
        Int.natCast_natAbs,Int.cast_abs]
      linarith [pow_nonneg (abs_nonneg (A:ℝ)) 3]
    have hnc := (Nat.cast_le (α := ℝ)).mpr (ncard_le_ncard_of_injOn f hmaps hi hW)
    rw [Set.ncard_prod, Set.ncard_univ, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card], Nat.cast_mul,
      Nat.cast_ofNat] at hnc
    refine hnc.trans ((mul_le_mul_of_nonneg_left hcard (by norm_num)).trans ?_)
    calc
      _ ≤ 2*(C * (108*T^9)^(2*e)*(54*T^9)^e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNbd (by positivity)) hC.le)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hYle he.le) (by positivity) (by positivity)) (by norm_num)
      _ = _ := by
        unfold K
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 108) (by positivity),
          Real.mul_rpow (by norm_num : (0:ℝ) ≤ 54) (by positivity),
          ← Real.rpow_natCast_mul hTp.le,← Real.rpow_natCast_mul hTp.le,
          show (27*e) = ((9:ℕ):ℝ)*(2*e) + ((9:ℕ):ℝ)*e by norm_num,
          Real.rpow_add hTp]
        ring
  let P := (integerInterval (T^3) ×ˢ integerInterval (2*T^3)).filter fun i => i.1 ≠ 0 ∧ i.2 ≠ 0
  have hcov (E : ShortModel) (hE : E ∈ farPrimeSquare T) :
      ∃ i ∈ P, E ∈ farFiber T i.1 i.2 := by
    obtain ⟨p,hp,hpT,hpd⟩ := hE.2.2.2.2
    obtain ⟨l,hl⟩ := hpd
    rw [mul_comm] at hl
    have hl0 : l ≠ 0 := fun he => hE.2.1 (by simp [hl,he])
    have hlbd : |(l:ℝ)| ≤ 2*T^3 := by
      have h := shortHeight_F E hE.1
      rw [hl,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Nat.cast_mul,Nat.cast_pow,
        ← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] at h
      have hlp : 0 ≤ |(l:ℝ)| := abs_nonneg _
      have hpT2 := pow_le_pow_left₀ (show 0 ≤ T^3 by positivity) hpT.le 2
      have hh := (mul_le_mul_of_nonneg_left hpT2 hlp).trans h
      have ht6 : 0 < (T^3)^2 := by positivity
      apply le_of_mul_le_mul_right _ ht6
      convert hh using 1
      ring
    refine ⟨(E.A,l),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_integerInterval_of_abs_le (shortHeight_bounds E hT hE.1).1,
      mem_integerInterval_of_abs_le hlbd⟩,hE.2.2.1,hl0⟩,hE.1,rfl,hE.2.2.2.1,p,hp,hpT,hl⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr
    (ncard_le_sum_of_cover P (fun i => farFiber T i.1 i.2)
      (fun i _ => (finite_shortHeightBox _).subset fun _ hx => hx.1) hcov)
  rw [Nat.cast_sum] at hcard
  have hP : (P.card : ℝ) ≤ 15*(T^3*T^3) := by
    refine ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card (Finset.filter_subset ..))).trans ?_
    rw [Finset.card_product,Nat.cast_mul]
    have h3 : 1 ≤ T^3 := one_le_pow₀ hT
    refine (mul_le_mul (card_integerInterval_le (by positivity))
      (card_integerInterval_le (by positivity)) (Nat.cast_nonneg _) (by positivity)).trans ?_
    have hh := mul_le_mul (show 2*T^3+1 ≤ 3*T^3 by linarith) (show 2*(2*T^3)+1 ≤ 5*T^3 by linarith)
      (by positivity) (by positivity)
    nlinarith only [hh]
  calc
    _ ≤ _ := hcard
    _ ≤ ∑ _ ∈ P, K*T^(27*e) := Finset.sum_le_sum fun i hi =>
      hfib i.1 i.2 (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
    _ ≤ (15*(T^3*T^3))*(K*T^(27*e)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hP (by positivity)
    _ ≤ _ := by
      rw [show 15*(T^3*T^3)*(K*T^(27*e)) = 15*K*(T^6*T^(27*e)) by ring,
        ← Real.rpow_natCast,← Real.rpow_add hTp]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [e])) (by positivity)

end Conductor
