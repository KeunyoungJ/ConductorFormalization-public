module

public import Conductor.MidPrimeSquare
public import Conductor.FarPrimeSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section

open Set Filter Asymptotics

namespace Conductor

private def boxAxes (T : ℝ) : Set ShortModel :=
  {E | (E.height : ℝ) ≤ T^9 ∧ (E.A = 0 ∨ E.B = 0)}

private theorem boxAxes_le {T : ℝ} (hT : 1 ≤ T) :
    ((boxAxes T).ncard : ℝ) ≤ 6*T^(13/2:ℝ) := by
  let A := {E : ShortModel | (E.height : ℝ) ≤ T^9 ∧ E.A = 0}
  let B := {E : ShortModel | (E.height : ℝ) ≤ T^9 ∧ E.B = 0}
  have he : boxAxes T = A ∪ B := by
    ext E
    simp only [boxAxes,A,B,mem_union,mem_ofPred_eq]
    tauto
  have hA := ncard_le_ncard_of_injOn ShortModel.B
    (s := A) (t := ((integerInterval (T^(9/2:ℝ))) : Set ℤ))
    (fun E hE => mem_integerInterval_of_abs_le (shortHeight_bounds E hT hE.1).2)
    (by
      intro E hE D hD he
      have ha := hE.2.trans hD.2.symm
      cases E
      cases D
      exact congrArg₂ ShortModel.mk ha he)
    (Finset.finite_toSet _)
  have hB := ncard_le_ncard_of_injOn ShortModel.A
    (s := B) (t := ((integerInterval (T^3)) : Set ℤ))
    (fun E hE => mem_integerInterval_of_abs_le (shortHeight_bounds E hT hE.1).1)
    (by
      intro E hE D hD he
      have hb := hE.2.trans hD.2.symm
      cases E
      cases D
      exact congrArg₂ ShortModel.mk he hb)
    (Finset.finite_toSet _)
  have hpos : 0 ≤ T := zero_le_one.trans hT
  have hp : 1 ≤ T^(13/2:ℝ) := Real.one_le_rpow hT (by norm_num)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (9/2:ℝ) ≤ 13/2)
  have h₂ : T^3 ≤ T^(13/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hh := (Nat.cast_le (α := ℝ)).mpr
    ((ncard_union_le A B).trans (Nat.add_le_add hA hB))
  rw [ncard_coe_finset,ncard_coe_finset,Nat.cast_add] at hh
  rw [he]
  exact hh.trans ((add_le_add (card_integerInterval_le (Real.rpow_nonneg hpos _))
    (card_integerInterval_le (pow_nonneg hpos _))).trans (by linarith))

/-- v2 Lemma 4.2 for all integer coefficient pairs, with no primitivity
condition. The proof has exponent 13/2 in T = X^(1/8). -/
theorem largePrimeSquare_isBigO :
    (fun X => ((largePrimeSquare X).ncard : ℝ)) =O[atTop] fun X : ℝ => X^(13/16:ℝ) := by
  obtain ⟨C,hC,hfar⟩ := farPrimeSquare_bound
  refine isBigO_iff.mpr ⟨94+C,?_⟩
  filter_upwards [eventually_ge_atTop (4^8:ℝ)] with X hX
  have hx := (by norm_num : (0:ℝ) ≤ 4^8).trans hX
  let T := X^(1/8:ℝ)
  have hT : 4 ≤ T := by
    calc
      4 = ((4:ℝ)^8)^(1/8:ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hX (by norm_num)
  have hT1 : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 4).trans hT
  have hTZ : T^9 = X^(9/8:ℝ) := squareParam_power hx
  have hsub : largePrimeSquare X ⊆ (boxAxes T ∪ midPrimeSquare T) ∪ farPrimeSquare T := by
    rintro E ⟨hE,hF,p,hp,hpT,hd⟩
    rw [← hTZ] at hE
    by_cases haxes : E.A = 0 ∨ E.B = 0
    · exact Or.inl (Or.inl ⟨hE,haxes⟩)
    · by_cases hT3 : (p:ℝ) ≤ T^3
      · exact Or.inl (Or.inr ⟨hE,p,hp,hpT,hT3,hd⟩)
      · exact Or.inr ⟨hE,hF,fun he => haxes (Or.inl he), fun he => haxes (Or.inr he),
          p,hp,lt_of_not_ge hT3,hd⟩
  have ha : (boxAxes T).Finite := (finite_shortHeightBox _).subset fun _ hz => hz.1
  have hm : (midPrimeSquare T).Finite := (finite_shortHeightBox _).subset fun _ hz => hz.1
  have hf : (farPrimeSquare T).Finite := (finite_shortHeightBox _).subset fun _ hz => hz.1
  have hcard := (Nat.cast_le (α := ℝ)).mpr ((ncard_le_ncard hsub ((ha.union hm).union hf)).trans
    ((ncard_union_le ..).trans (Nat.add_le_add_right (ncard_union_le ..) _)))
  rw [Nat.cast_add,Nat.cast_add] at hcard
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  have he : T^(13/2:ℝ) = X^(13/16:ℝ) := by
    unfold T
    rw [← Real.rpow_mul hx]
    congr 1
    norm_num
  rw [← he]
  exact hcard.trans (by linarith only [boxAxes_le hT1,midPrimeSquare_bound hT,hfar T hT1])

theorem largePrimeSquare_estimate : LargePrimeSquareEstimate := by
  refine largePrimeSquare_isBigO.trans (IsBigO.of_bound' ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num [ratioErrorPower])

end Conductor
