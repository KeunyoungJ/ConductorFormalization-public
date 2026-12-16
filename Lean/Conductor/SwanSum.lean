module

public import Conductor.TorsionRoots
public import Conductor.LowerGroups
public import Mathlib.Algebra.BigOperators.Finprod

/-! The only remaining existence question for the Swan term is divisibility
of a finite sum by the order of inertia. -/

@[expose] public noncomputable section

namespace Conductor.Local

open WeierstrassCurve Affine Filter
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])

/-- Both coordinates, including y, descend to the division field. -/
theorem torsion_descends (x y : AlgebraicClosure ℚ_[p])
    (h : (W.toAffine.baseChange (AlgebraicClosure ℚ_[p])).Nonsingular x y)
    (he : auxPrime p • Point.some x y h = 0) :
    ∃ P : (W.toAffine.baseChange (divisionField p W)).Point, auxPrime p • P = 0 ∧
      Point.map (W' := W.toAffine) (divisionField p W).val P = Point.some x y h := by
  let L := divisionField p W
  let a : L := ⟨x,IntermediateField.subset_adjoin _ _ ⟨x,y,h,he,Or.inl rfl⟩⟩
  let b : L := ⟨y,IntermediateField.subset_adjoin _ _ ⟨x,y,h,he,Or.inr rfl⟩⟩
  have hab := (W.toAffine.baseChange_nonsingular L.val.injective a b).mp h
  have hp : Point.map (W' := W.toAffine) L.val (Point.some a b hab) = Point.some x y h :=
    Point.map_some _ _
  refine ⟨_,?_,hp⟩
  apply Point.map_injective (W' := W.toAffine) L.val
  rw [map_nsmul,hp,he,map_zero]

theorem fixedTorsion_full (hn : W.Δ ≠ 0) (i : ℕ)
    (hi : lowerGroup p (divisionField p W) i = {AlgEquiv.refl}) :
    Nat.card (fixedTorsion p W i) = auxPrime p ^ 2 := by
  let K := AlgebraicClosure ℚ_[p]
  let L := divisionField p W
  have hΔ : (W.toAffine.baseChange K).Δ ≠ 0 := by
    change (W.baseChange K).Δ ≠ 0
    rw [WeierstrassCurve.baseChange,map_Δ]
    exact fun h => hn ((algebraMap ℚ_[p] K).injective (h.trans (map_zero _).symm))
  obtain ⟨s,hs,hmem⟩ := many_abscissas p hΔ
  let m := Point.map (W' := W.toAffine) L.val
  have hpre (x : s) : ∃ P : fixedTorsion p W i, (m P.val).xRep 0 = x.val := by
    obtain ⟨y,h,he⟩ := hmem x.val x.property
    obtain ⟨Q,hQ,hx⟩ := torsion_descends p W x.val y h he
    have hfix : Q ∈ fixedTorsion p W i := by
      refine ⟨hQ,?_⟩
      rw [hi]
      rintro σ (rfl : σ = AlgEquiv.refl)
      cases Q with
      | zero => exact map_zero _
      | some a b h => exact Point.map_some _ _
    exact ⟨⟨Q,hfix⟩,by change (m Q).xRep 0 = _; unfold m; rw [hx,Point.xRep_some]; rfl⟩
  choose f hf using hpre
  obtain ⟨d,hd,hcard⟩ := fixedTorsion_size p W i
  have : Finite (fixedTorsion p W i) := Nat.finite_of_card_ne_zero
    (by rw [hcard]; exact pow_ne_zero _ (auxPrime_spec p).1.ne_zero)
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [← hf x,← hf y,h]
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe, hcard] at hle
  have he : d = 2 := by
    by_contra! he
    have hpow := pow_le_pow_right₀ (auxPrime_spec p).1.one_lt.le (show d ≤ 1 by omega)
    rw [pow_one] at hpow
    exact hs.not_ge (hle.trans hpow)
  rwa [he] at hcard

theorem swanTerm_eventually_zero (hn : W.Δ ≠ 0) :
    ∀ᶠ i in atTop, swanTerm p W i = 0 := by
  have := divisionField_finite p W
  filter_upwards [lowerGroup_eventually p (divisionField p W)] with i hi
  rw [swanTerm,fixedTorsion_full p W hn i hi,Nat.log_pow (auxPrime_spec p).1.one_lt,
    Nat.sub_self,mul_zero]

def swanNumerator : ℕ := ∑ᶠ j : ℕ, swanTerm p W (j + 1)

theorem swanNumerator_stable (hn : W.Δ ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ j ∈ Finset.range n, swanTerm p W (j+1) = swanNumerator p W := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (swanTerm_eventually_zero p W hn)
  filter_upwards [eventually_ge_atTop N] with n hn'
  symm
  apply finsum_eq_sum_of_support_subset
  intro j hj
  exact Finset.mem_range.mpr (by
    by_contra! h
    exact (Function.mem_support.mp hj) (hN (j+1) (by omega)))

theorem isSwan_iff (hn : W.Δ ≠ 0) (s : ℕ) :
    IsSwan p W s ↔ swanNumerator p W = Nat.card (lowerGroup p (divisionField p W) 0) * s := by
  constructor
  · rintro ⟨_,_,_,hs⟩
    obtain ⟨_,h,h'⟩ := ((swanNumerator_stable p W hn).and hs).exists
    exact h.symm.trans h'
  · intro he
    exact ⟨divisionField_finite p W, lowerGroup_pos p W 0, fixedTorsion_size p W,
      (swanNumerator_stable p W hn).mono (fun _ h => h.trans he)⟩

theorem swanExists_iff_dvd (hn : W.Δ ≠ 0) :
    (∃ s, IsSwan p W s) ↔ Nat.card (lowerGroup p (divisionField p W) 0) ∣ swanNumerator p W :=
  exists_congr (isSwan_iff p W hn)

end Conductor.Local
