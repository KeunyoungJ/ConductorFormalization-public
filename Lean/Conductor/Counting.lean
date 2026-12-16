module

public import Conductor.ShortModel
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Interval
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Primitive short equations and the partition in §4.3 of the English manuscript
v2. The conductor is a parameter here. Its arithmetic construction and the
comparison with rational isomorphism classes are separate obligations.
-/

@[expose] public section

namespace Conductor

abbrev PrimitiveModel := {E : ShortModel // E.IsPrimitive ∧ E.IsNonsingular}

namespace PrimitiveModel

variable (N : PrimitiveModel → ℕ)

/-- The ratio in §4 uses the discriminant of the equation, including the factor 16. -/
def discriminantRatio (E : PrimitiveModel) : ℕ :=
  E.val.equationDiscriminant.natAbs / N E

theorem discriminantRatio_mul (E : PrimitiveModel)
    (hd : N E ∣ E.val.equationDiscriminant.natAbs) :
    discriminantRatio N E * N E = 16 * E.val.F.natAbs := by
  rw [discriminantRatio, Nat.div_mul_cancel hd, ShortModel.equationDiscriminant,
    Int.natAbs_mul]
  rfl

theorem conductor_pos (E : PrimitiveModel)
    (hd : N E ∣ E.val.equationDiscriminant.natAbs) : 0 < N E := by
  apply Nat.pos_of_dvd_of_pos hd
  rw [ShortModel.equationDiscriminant, Int.natAbs_mul]
  exact Nat.mul_pos (by decide) (Int.natAbs_pos.mpr E.property.2)

theorem discriminantRatio_pos (E : PrimitiveModel)
    (hd : N E ∣ E.val.equationDiscriminant.natAbs) : 0 < discriminantRatio N E := by
  have h : 0 < discriminantRatio N E * N E := by
    rw [discriminantRatio_mul N E hd]
    exact Nat.mul_pos (by decide) (Int.natAbs_pos.mpr E.property.2)
  exact Nat.pos_of_mul_pos_right h

/-- At fixed q, the strict conductor cutoff is exactly the open discriminant region. -/
theorem conductor_lt_iff (E : PrimitiveModel) (X : ℝ)
    (hd : N E ∣ E.val.equationDiscriminant.natAbs) :
    (N E : ℝ) < X ↔ 0 < (E.val.F.natAbs : ℝ) ∧
      (E.val.F.natAbs : ℝ) < (discriminantRatio N E : ℝ) * X / 16 := by
  have hF : 0 < (E.val.F.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr E.property.2
  have hq : 0 < (discriminantRatio N E : ℝ) := by
    exact_mod_cast discriminantRatio_pos N E hd
  have heq : (discriminantRatio N E : ℝ) * N E = 16 * E.val.F.natAbs := by
    exact_mod_cast discriminantRatio_mul N E hd
  rw [and_iff_right hF, lt_div_iff₀ (by norm_num : (0 : ℝ) < 16), mul_comm _ (16 : ℝ),
    ← heq, mul_lt_mul_iff_right₀ hq]

private theorem prime_coprime_sixteen {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p.Coprime 16 := by
  rw [hp.coprime_iff_not_dvd, show (16 : ℕ) = 2 ^ 4 by decide]
  exact fun hd => (show ¬p ≤ 2 by omega) (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd))

/-- For p at least five the factor 16 in the equation discriminant does not affect
the powers of p forced by the conductor and by q. -/
theorem pow_dvd_F_of_dvd_ratio_and_conductor (E : PrimitiveModel) {p k f : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : N E ∣ E.val.equationDiscriminant.natAbs)
    (hq : p ^ k ∣ discriminantRatio N E) (hN : p ^ f ∣ N E) : (p : ℤ) ^ (k + f) ∣ E.val.F := by
  apply Int.dvd_natAbs.mp
  rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
  apply ((prime_coprime_sixteen hp hp5).pow_left _).dvd_of_dvd_mul_left
  rw [← discriminantRatio_mul N E hd, pow_add]
  exact mul_dvd_mul hq hN

/-- A large tame prime dividing q forces its square to divide F, as in Lemma 4.2. -/
theorem sq_dvd_F_of_dvd_ratio (E : PrimitiveModel) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hd : N E ∣ E.val.equationDiscriminant.natAbs)
    (hq : p ∣ discriminantRatio N E) (hBad : (p : ℤ) ∣ E.val.F → p ∣ N E) :
    (p : ℤ) ^ 2 ∣ E.val.F := by
  have h₁ : (p : ℤ) ∣ E.val.F := by
    simpa only [add_zero, pow_one] using pow_dvd_F_of_dvd_ratio_and_conductor N E hp hp5 hd
      (k := 1) (f := 0) (by simpa only [pow_one] using hq) (by simp)
  exact pow_dvd_F_of_dvd_ratio_and_conductor N E hp hp5 hd (k := 1) (f := 1)
    (by simpa only [pow_one] using hq) (by simpa only [pow_one] using hBad h₁)

noncomputable section

def below (X : ℝ) : Set PrimitiveModel := {E | (N E : ℝ) < X}

def heightBox (Y : ℝ) : Set PrimitiveModel := {E | (E.val.height : ℝ) ≤ Y}

theorem finite_heightBox (Y : ℝ) : (heightBox Y).Finite := by
  let M : ℤ := ⌊Y⌋₊
  have hI := Set.finite_Icc (-M) M
  refine Set.Finite.of_injOn (f := fun E : PrimitiveModel => (E.val.A, E.val.B))
    ?_ ?_ (hI.prod hI)
  · intro E hE
    have hh : max (4 * E.val.A.natAbs ^ 3) (27 * E.val.B.natAbs ^ 2) ≤ ⌊Y⌋₊ :=
      Nat.le_floor (show (E.val.height : ℝ) ≤ Y from hE)
    have inInterval (z : ℤ) (hz : z.natAbs ≤ ⌊Y⌋₊) : z ∈ Set.Icc (-M) M := by
      have habs : |z| ≤ M := by
        rw [← Int.natCast_natAbs]
        exact Int.ofNat_le.mpr hz
      exact abs_le.mp habs
    obtain ⟨hA, hB⟩ := max_le_iff.mp hh
    exact ⟨inInterval _ ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hA)),
      inInterval _ ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 27)).trans hB))⟩
  · rintro ⟨⟨a, b⟩, _⟩ _ ⟨⟨c, d⟩, _⟩ _ h
    exact Subtype.ext (congrArg₂ ShortModel.mk (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The manuscript takes X = T^8, hence the height cutoff is X^(9/8). -/
def inBox (X : ℝ) := below N X ∩ heightBox (X ^ (9 / 8 : ℝ))

def high (X : ℝ) := below N X \ heightBox (X ^ (9 / 8 : ℝ))

def large (X : ℝ) := inBox N X \ {E | (discriminantRatio N E : ℝ) ≤ X ^ (1 / 8 : ℝ)}

def fiber (X : ℝ) (q : ℕ) := {E ∈ inBox N X | discriminantRatio N E = q}

theorem finite_inBox (X : ℝ) : (inBox N X).Finite :=
  (finite_heightBox _).subset Set.inter_subset_right

theorem finite_below_of_finite_high (X : ℝ) (hf : (high N X).Finite) :
    (below N X).Finite := by
  rw [← Set.sdiff_union_inter (below N X) (heightBox (X ^ (9 / 8 : ℝ)))]
  exact hf.union (finite_inBox N X)

theorem fiber_zero (hd : ∀ E, N E ∣ E.val.equationDiscriminant.natAbs) (X : ℝ) :
    fiber N X 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  exact fun E h => (discriminantRatio_pos N E (hd E)).ne' h.2

private theorem sum_fibers {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℕ) :
    (s.ncard : ℝ) = ∑' q : ℕ, ({E ∈ s | f E = q}.ncard : ℝ) := by
  classical
  rw [Set.ncard_eq_toFinset_card s hs, Finset.card_eq_sum_card_image f hs.toFinset,
    Nat.cast_sum, tsum_eq_sum (s := hs.toFinset.image f)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    have heq : {E ∈ s | f E = q} = (↑(hs.toFinset.filter fun E => f E = q) : Set α) := by
      ext E
      simp
    rw [heq, Set.ncard_coe_finset]
  · intro q hq
    have heq : {E ∈ s | f E = q} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun E h => hq (Finset.mem_image.mpr ⟨E, hs.mem_toFinset.mpr h.1, h.2⟩)
    simp [heq]

/-- A disjoint partition into small q fibers, the rest of the box and the height tail. -/
theorem count_partition (X : ℝ) (hf : (high N X).Finite) :
    ((below N X).ncard : ℝ) =
      (∑' q : ℕ, if (q : ℝ) ≤ X ^ (1 / 8 : ℝ) then ((fiber N X q).ncard : ℝ) else 0) +
        (large N X).ncard + (high N X).ncard := by
  let small := {E | (discriminantRatio N E : ℝ) ≤ X ^ (1 / 8 : ℝ)}
  have hBox := finite_inBox N X
  have hAll := Set.ncard_inter_add_ncard_sdiff_eq_ncard (below N X)
    (heightBox (X ^ (9 / 8 : ℝ))) (finite_below_of_finite_high N X hf)
  have hSplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (inBox N X) small hBox
  change (inBox N X).ncard + (high N X).ncard = (below N X).ncard at hAll
  rw [← hAll, ← hSplit, Nat.cast_add, Nat.cast_add,
    sum_fibers (hBox.inter_of_left small) (discriminantRatio N)]
  congr 2
  apply tsum_congr
  intro q
  by_cases hq : (q : ℝ) ≤ X ^ (1 / 8 : ℝ)
  · rw [ite_eq_left hq]
    have heq : {E ∈ inBox N X ∩ small | discriminantRatio N E = q} = fiber N X q := by
      ext E
      simp only [fiber, small, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hq⟩, h.2⟩⟩
    rw [heq]
  · rw [ite_eq_right hq]
    have heq : {E ∈ inBox N X ∩ small | discriminantRatio N E = q} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro E h
      exact hq (h.2 ▸ (show (discriminantRatio N E : ℝ) ≤ X ^ (1 / 8 : ℝ) from h.1.2))
    rw [heq, Set.ncard_empty, Nat.cast_zero]

end
end PrimitiveModel
end Conductor
