module

public import Conductor.MobiusTruncation
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public noncomputable section

open scoped Classical Function

namespace Conductor

/-- Data for counting a periodic restriction on integral rows. -/
def PeriodicRows (M L : ℕ) (P : ScaledModel → Prop) (mass : ℝ) : Prop :=
  ∃ (_ : NeZero M) (_ : NeZero L) (T : ℤ → Finset (ZMod L)) (w : ZMod M → ℝ),
    (∀ a, 0 ≤ w a) ∧
    (∀ a : ℤ, ((T a).card : ℝ) / L = w (a : ZMod M)) ∧
    (∀ E : ScaledModel, (E.equation.B : ZMod L) ∈ T E.equation.A ↔ P E) ∧
    (∑ a : ZMod M, w a) / M = mass

private theorem PeriodicRows.one : PeriodicRows 1 1 (fun _ => True) 1 := by
  refine ⟨inferInstance, inferInstance, fun _ => Finset.univ, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact fun _ => iff_true_intro (Finset.mem_univ _)
  · simp

private theorem PeriodicRows.combine {M M' L L' : ℕ} {P P' : ScaledModel → Prop} {ρ ρ' : ℝ}
    (hcM : M.Coprime M') (hcL : L.Coprime L')
    (h : PeriodicRows M L P ρ) (h' : PeriodicRows M' L' P' ρ') :
    PeriodicRows (M*M') (L*L') (fun E => P E ∧ P' E) (ρ*ρ') := by
  obtain ⟨hM, hL, T, w, hpos, hw, hT, hm⟩ := h
  obtain ⟨hM', hL', T', w', hpos', hw', hT', hm'⟩ := h'
  let : NeZero M := hM
  let : NeZero L := hL
  let : NeZero M' := hM'
  let : NeZero L' := hL'
  let eM := ZMod.chineseRemainder hcM
  let eL := ZMod.chineseRemainder hcL
  let U (a : ℤ) := (T a ×ˢ T' a).map eL.symm.toEquiv.toEmbedding
  let v (a : ZMod (M*M')) := w (eM a).1 * w' (eM a).2
  refine ⟨inferInstance, inferInstance, U, v, fun a => mul_nonneg (hpos _) (hpos' _), ?_, ?_, ?_⟩
  · intro a
    simp only [U, v, Finset.card_map, Finset.card_product, Nat.cast_mul]
    rw [mul_div_mul_comm]
    simp [eM, hw, hw']
  · intro E
    change _ ↔ P E ∧ P' E
    rw [← hT E, ← hT' E]
    have he : eL (E.equation.B : ZMod (L*L')) =
        ((E.equation.B : ZMod L), (E.equation.B : ZMod L')) := by
      rw [map_intCast]
      rfl
    change (E.equation.B : ZMod (L*L')) ∈ (T _ ×ˢ T' _).map eL.symm.toEquiv.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    change eL (E.equation.B : ZMod (L*L')) ∈ T _ ×ˢ T' _ ↔ _
    rw [he, Finset.mem_product]
  · simp only [v]
    rw [show (∑ a : ZMod (M*M'), w (eM a).1 * w' (eM a).2) =
        ∑ z : ZMod M × ZMod M', w z.1 * w' z.2 from
          eM.toEquiv.sum_comp (fun z : ZMod M × ZMod M' => w z.1 * w' z.2),
      Fintype.sum_prod_type, ← Finset.sum_mul_sum, Nat.cast_mul, mul_div_mul_comm, hm, hm']

/-- CRT combines the row restrictions and multiplies their normalized averages. -/
theorem periodicRows_finset {ι : Type*} (s : Finset ι) (M L : ι → ℕ)
    (P : ι → ScaledModel → Prop) (ρ : ι → ℝ)
    (hcM : Pairwise (Nat.Coprime on M)) (hcL : Pairwise (Nat.Coprime on L))
    (h : ∀ i ∈ s, PeriodicRows (M i) (L i) (P i) (ρ i)) :
    PeriodicRows (∏ i ∈ s, M i) (∏ i ∈ s, L i) (fun E => ∀ i ∈ s, P i E) (∏ i ∈ s, ρ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using PeriodicRows.one
  | insert i s hi ih =>
    have hm : (M i).Coprime (∏ j ∈ s, M j) :=
      Nat.Coprime.prod_right fun j hj => hcM (fun he => hi (he ▸ hj))
    have hl : (L i).Coprime (∏ j ∈ s, L j) :=
      Nat.Coprime.prod_right fun j hj => hcL (fun he => hi (he ▸ hj))
    simpa [Finset.prod_insert hi] using PeriodicRows.combine hm hl
      (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Conductor
