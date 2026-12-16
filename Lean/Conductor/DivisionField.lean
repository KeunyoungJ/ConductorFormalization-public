module

public import Conductor.SmallTorsion
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.GroupTheory.PGroup

/-! Finiteness and normality of the full division field and sizes of
the fixed subgroups in the Swan sum. -/

@[expose] public noncomputable section

namespace Conductor.Local

open WeierstrassCurve Affine
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ_[p])

private def coords {F : Type} [Field F] {V : Affine F} : V.Point → Finset F
  | .zero => ∅
  | .some x y _ => {x,y}

theorem torsionCoordinates_finite : (torsionCoordinates p W).Finite := by
  obtain ⟨s,_,hs⟩ := torsion_cover p (W.toAffine.baseChange (AlgebraicClosure ℚ_[p]))
  apply (s.biUnion coords).finite_toSet.subset
  rintro z ⟨x,y,h,he,hz⟩
  apply Finset.mem_biUnion.mpr
  exact ⟨_,hs _ he,by simpa only [coords,Finset.mem_insert,Finset.mem_singleton] using hz⟩

theorem divisionField_finite : FiniteDimensional ℚ_[p] (divisionField p W) := by
  let : Finite (torsionCoordinates p W) := (torsionCoordinates_finite p W).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

theorem divisionField_galois : IsGalois ℚ_[p] (divisionField p W) := by
  have hfin := divisionField_finite p W
  have : Normal ℚ_[p] (divisionField p W) := by
    apply IntermediateField.normal_iff_forall_map_le.mpr
    intro σ
    apply IntermediateField.map_le_iff_le_comap.mpr
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨x,y,h,he,hz⟩
    change σ z ∈ divisionField p W
    apply IntermediateField.subset_adjoin
    have hm := congrArg (Point.map (W' := W.toAffine) σ) he
    rw [map_nsmul, Point.map_some, map_zero] at hm
    exact ⟨σ x, σ y, _, hm, hz.imp (congrArg σ) (congrArg σ)⟩
  exact IsGalois.mk

theorem lowerGroup_pos (i : ℕ) :
    0 < Nat.card (lowerGroup p (divisionField p W) i) := by
  have := divisionField_finite p W
  let : Nonempty (lowerGroup p (divisionField p W) i) :=
    ⟨⟨AlgEquiv.refl,fun _ => ⟨0,Ideal.zero_mem _,by simp⟩⟩⟩
  exact Nat.card_pos

def fixedSubgroup (i : ℕ) : AddSubgroup (W.toAffine.baseChange (divisionField p W)).Point where
  carrier := fixedTorsion p W i
  zero_mem' := ⟨smul_zero _,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro P Q ⟨hP,hP'⟩ ⟨hQ,hQ'⟩
    exact ⟨by rw [smul_add,hP,hQ,add_zero],
      fun σ h => by rw [map_add,hP' σ h,hQ' σ h]⟩
  neg_mem' := by
    rintro P ⟨hP,hP'⟩
    exact ⟨by rw [smul_neg,hP,neg_zero], fun σ h => by rw [map_neg,hP' σ h]⟩

theorem fixedTorsion_size (i : ℕ) :
    ∃ d : ℕ, d ≤ 2 ∧ Nat.card (fixedTorsion p W i) = auxPrime p ^ d := by
  let S := fixedSubgroup p W i
  obtain ⟨s,hs,hmem⟩ := torsion_cover p (W.toAffine.baseChange (divisionField p W))
  have hsub : fixedTorsion p W i ⊆ (s : Set _) := fun P hP => hmem P hP.1
  have : Finite S := (s.finite_toSet.subset hsub).to_subtype
  have : Fact (auxPrime p).Prime := ⟨(auxPrime_spec p).1⟩
  have hgroup : IsPGroup (auxPrime p) (Multiplicative S) := by
    intro g
    refine ⟨1,?_⟩
    rw [pow_one]
    change auxPrime p • g.toAdd = (0 : S)
    exact Subtype.ext g.toAdd.property.1
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp hgroup
  have hc := (Nat.card_congr (Multiplicative.ofAdd (α := S))).trans hd
  refine ⟨d,?_,hc⟩
  have hsmall : Nat.card S ≤ s.card := by
    rw [show Nat.card S = (fixedTorsion p W i).ncard from Nat.card_coe_set_eq (fixedTorsion p W i)]
    exact (Set.ncard_le_ncard hsub s.finite_toSet).trans (by simp)
  rw [hc] at hsmall
  by_contra! h
  exact (hsmall.trans_lt hs).not_ge (pow_le_pow_right₀
    (auxPrime_spec p).1.one_lt.le (show 3 ≤ d by omega))

theorem fixedTorsion_log (i : ℕ) :
    let d := Nat.log (auxPrime p) (Nat.card (fixedTorsion p W i))
    d ≤ 2 ∧ Nat.card (fixedTorsion p W i) = auxPrime p ^ d := by
  obtain ⟨d,hd,he⟩ := fixedTorsion_size p W i
  simpa only [he, Nat.log_pow (auxPrime_spec p).1.one_lt] using
    (show d ≤ 2 ∧ auxPrime p ^ d = auxPrime p ^ d from ⟨hd,rfl⟩)

end Conductor.Local
