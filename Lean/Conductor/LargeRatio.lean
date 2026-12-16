module

public import Conductor.FixedFiber
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace Conductor

open Filter Asymptotics Set PrimitiveModel

/-- Cardinality of a finite union, used with an overlapping family of
congruence covers. -/
theorem ncard_le_sum_of_cover {α ι : Type*} {s : Set α} (P : Finset ι)
    (A : ι → Set α) (hA : ∀ p ∈ P, (A p).Finite)
    (hs : ∀ x ∈ s, ∃ p ∈ P, x ∈ A p) :
    s.ncard ≤ ∑ p ∈ P, (A p).ncard := by
  classical
  let W (P : Finset ι) : Set α := {x | ∃ p ∈ P, x ∈ A p}
  have hw (P : Finset ι) (hA : ∀ p ∈ P, (A p).Finite) :
      (W P).Finite ∧ (W P).ncard ≤ ∑ p ∈ P, (A p).ncard := by
    induction P using Finset.induction_on with
    | empty => simp [W]
    | insert p P hp ih =>
      obtain ⟨hfin,hcard⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      have he : W (insert p P) = A p ∪ W P := by
        ext x
        simp [W,Finset.mem_insert,or_and_right,exists_or]
      rw [he,Finset.sum_insert hp]
      exact ⟨(hA p (Finset.mem_insert_self ..)).union hfin,
        (ncard_union_le ..).trans (Nat.add_le_add_left hcard _)⟩
  exact (ncard_le_ncard (show s ⊆ W P from hs) (hw P hA).1).trans (hw P hA).2

theorem exists_divisor_in_window {T : ℝ} (hT : 1 ≤ T) {q : ℕ} (h : T < q)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ T) :
    ∃ r : ℕ, r ∣ q ∧ T < r ∧ (r : ℝ) ≤ T^2 := by
  revert h hq
  refine induction_on_primes (motive := fun n => T < (n:ℝ) →
      (∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ T) →
      ∃ r : ℕ, r ∣ n ∧ T < r ∧ (r:ℝ) ≤ T^2) ?_ ?_ ?_ q
  · intro h _
    norm_num at h
    linarith
  · intro h _
    norm_num at h
    linarith
  · intro p a hp ih h hq
    by_cases ha : T < a
    · obtain ⟨r,hr,hTr,hRT⟩ := ih ha
        (fun r hr hd => hq r hr (hd.trans (dvd_mul_left _ _)))
      exact ⟨r,hr.trans (dvd_mul_left _ _),hTr,hRT⟩
    · refine ⟨p*a,dvd_rfl,h,?_⟩
      rw [Nat.cast_mul,pow_two]
      exact mul_le_mul (hq p hp (dvd_mul_right _ _)) (le_of_not_gt ha)
        (Nat.cast_nonneg _) (zero_le_one.trans hT)

def boundedDivisor (h : ArithmeticInputs) (X : ℝ) (r : ℕ) : Set PrimitiveModel :=
  {E ∈ heightBox (X^(9/8:ℝ)) | r ∣ discriminantRatio (conductor h ∘ classOf) E}

theorem boundedDivisor_le (h : ArithmeticInputs) {X : ℝ} (hX : 1 ≤ X) {r : ℕ} (hr : 0 < r) :
    ((boundedDivisor h X r).ncard : ℝ) ≤ coverMass h r *
      (realVolume * (3:ℝ)^(5/6:ℝ) * X^(15/16:ℝ) +
        48 * ((r:ℝ)^4 + (r:ℝ)^2 * X^(9/16:ℝ))) := by
  let Z := X^(9/8:ℝ)
  have hZ : 1 ≤ Z := Real.one_le_rpow hX (by norm_num)
  have hp := zero_lt_one.trans_le hX
  have hY : 0 < 3 * Z := by positivity
  obtain ⟨S,hS,hcov⟩ := exists_uniform_cover h hr
  have hm : MapsTo Subtype.val (boundedDivisor h X r) (residueBox Z (3*Z) S) := by
    intro E hE
    have hF : (E.val.F.natAbs : ℝ) ≤ 2*Z := by
      have hh : (E.val.height : ℝ) ≤ Z := hE.1
      have ha' (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      simp only [ShortModel.height,Nat.cast_max,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ha',sq_abs] at hh
      obtain ⟨ha,hb⟩ := max_le_iff.mp hh
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,ShortModel.F]
      push_cast
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_pow,abs_pow,sq_abs,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_of_nonneg (by norm_num : (0:ℝ) ≤ 27), two_mul]
      exact add_le_add ha hb
    exact ⟨hE.1,by exact_mod_cast Int.natAbs_pos.mpr E.property.2,by linarith,hcov E hE.2⟩
  have hcard := (Nat.cast_le (α := ℝ)).mpr
    (ncard_le_ncard_of_injOn Subtype.val hm Subtype.val_injective.injOn (finite_residueBox ..))
  have hL := (abs_le.mp (latticeDiscrepancy_48 Z _ hZ hY _ (pow_pos hr 2) S)).2
  rw [Nat.cast_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide,hS] at hL
  have hv := realBox_volume_le Z hY
  unfold mainScale at hv
  unfold Z at hv hL
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),← Real.rpow_mul hp.le,
    show (9/8:ℝ)*(5/6) = 15/16 by norm_num,← mul_assoc] at hv
  rw [← Real.rpow_mul hp.le,show (9/8:ℝ)*(1/2) = 9/16 by norm_num] at hL
  rw [mul_add]
  exact hcard.trans ((sub_le_iff_le_add'.mp hL).trans
    (add_le_add (mul_le_mul_of_nonneg_left hv (coverMass_nonneg h r)) le_rfl))

/-- Fixed power saving for all curves in the box admitting a divisor
between X^(1/8) and X^(1/4). -/
def windowRatio (h : ArithmeticInputs) (X : ℝ) : Set PrimitiveModel :=
  {E | ∃ r : ℕ, X^(1/8:ℝ) < (r:ℝ) ∧ (r:ℝ) ≤ X^(1/4:ℝ) ∧ E ∈ boundedDivisor h X r}

def ratioErrorPower : ℝ := (13/2 + 2/97)/8

theorem windowRatio_isBigO (h : ArithmeticInputs) :
    (fun X => ((windowRatio h X).ncard : ℝ)) =O[atTop] fun X : ℝ => X^ratioErrorPower := by
  classical
  let σ : ℝ := 1 - 1/97
  let K : ℝ := realVolume * (3:ℝ)^(5/6:ℝ)
  have hK : 0 ≤ K := mul_nonneg realVolume_pos.le (by positivity)
  have hsum := summable_weighted_coverMass h (show 0 < σ by norm_num [σ])
    (show σ < 1 by norm_num [σ])
  refine isBigO_iff.mpr ⟨(K+96) * (∑' r, weightedCover h σ r),?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
  have hxp := zero_lt_one.trans_le hX
  let P := (Finset.range (⌊X^(1/4:ℝ)⌋₊+1)).filter fun r : ℕ => X^(1/8:ℝ) < (r:ℝ)
  have hmem {r : ℕ} : r ∈ P ↔ X^(1/8:ℝ) < (r:ℝ) ∧ (r:ℝ) ≤ X^(1/4:ℝ) := by
    simp only [P,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,
      Nat.le_floor_iff (Real.rpow_nonneg hxp.le _),and_comm]
  have hfinite (r : ℕ) : (boundedDivisor h X r).Finite :=
    (finite_heightBox _).subset fun _ hr => hr.1
  have hcard := ncard_le_sum_of_cover (s := windowRatio h X) P (boundedDivisor h X)
    (fun r _ => hfinite r) (fun E ⟨r,hlo,hhi,hE⟩ => ⟨r,hmem.mpr ⟨hlo,hhi⟩,hE⟩)
  have hb (r : ℕ) (hr : r ∈ P) :
      ((boundedDivisor h X r).ncard : ℝ) ≤
        weightedCover h σ r * ((K+96)*X^ratioErrorPower) := by
    obtain ⟨hr₁,hr₂⟩ := hmem.mp hr
    have hrR : 0 < (r:ℝ) := (Real.rpow_pos_of_pos hxp _).trans hr₁
    have hr0 : 0 < r := by exact_mod_cast hrR
    have hσ : 0 ≤ σ := by norm_num [σ]
    have h1 : X^(15/16:ℝ)/(r:ℝ)^σ ≤ X^ratioErrorPower := by
      refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hxp ((1/8:ℝ)*σ)) ?_).trans ?_
      · rw [Real.rpow_mul hxp.le]
        exact Real.rpow_le_rpow (by positivity) hr₁.le hσ
      · rw [← Real.rpow_sub hxp]
        exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num [σ,ratioErrorPower])
    have h2 : (r:ℝ)^4/(r:ℝ)^σ ≤ X^ratioErrorPower := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hrR]
      refine (Real.rpow_le_rpow hrR.le hr₂ (by norm_num [σ])).trans ?_
      rw [← Real.rpow_mul hxp.le]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num [σ,ratioErrorPower])
    have h3 : (r:ℝ)^2*X^(9/16:ℝ)/(r:ℝ)^σ ≤ X^ratioErrorPower := by
      rw [mul_comm, mul_div_assoc,← Real.rpow_natCast, ← Real.rpow_sub hrR]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hrR.le hr₂ (by norm_num [σ]))
        (by positivity)).trans ?_
      rw [← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]
      exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num [σ,ratioErrorPower])
    refine (boundedDivisor_le h hX hr0).trans ?_
    have he : (K * X^(15/16:ℝ) + 48*((r:ℝ)^4+(r:ℝ)^2*X^(9/16:ℝ)))/(r:ℝ)^σ ≤
        (K+96)*X^ratioErrorPower := by
      rw [add_div,mul_div_assoc,mul_div_assoc,add_div,add_mul]
      linarith only [mul_le_mul_of_nonneg_left h1 hK,h2,h3]
    rw [weightedCover,mul_comm ((r:ℝ)^σ) (coverMass h r),mul_assoc (coverMass h r)]
    refine mul_le_mul_of_nonneg_left ?_ (coverMass_nonneg h r)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hrR _)).mp he |>.trans_eq (mul_comm ..)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ r ∈ P, ((boundedDivisor h X r).ncard : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ r ∈ P, weightedCover h σ r * ((K+96)*X^ratioErrorPower) := Finset.sum_le_sum fun r hr => hb r hr
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      convert mul_le_mul_of_nonneg_right (hsum.sum_le_tsum P (fun r _ => weightedCover_nonneg h σ r))
        (by positivity : 0 ≤ (K+96)*X^ratioErrorPower) using 1
      ring

end Conductor
