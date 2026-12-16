module

public import Conductor.ProjectivePadding
public import Conductor.IntegralHeight
public import Conductor.DiagonalReduction
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multilinear sections completed to multidegree (1,...,1). The height
is the logarithmic height in the target projective space over Q. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open Finset

variable {n : ℕ} {κ : Type} [Fintype κ] [Nonempty κ]

/-- Completed sections on the affine chart [xᵢ : 1]. -/
def sections {R : Type} [CommRing R] (s : κ → Finset (Fin n)) (u : κ → R)
    (x : Fin n → R) (jc : κ × (Fin n → Bool)) : R :=
  u jc.1 * ∏ i ∈ univ \ s jc.1, if jc.2 i then x i else 1

def sectionNorm (s : κ → Finset (Fin n)) (u : κ → ℚ) (x : Fin n → ℚ) : ℝ :=
  maxNorm fun j => |(u j : ℝ)| / ∏ i ∈ s j, normFactor (x i)

theorem ratHeight_eq_den_normFactor (q : ℚ) :
    (ratHeight q : ℝ) = q.den * normFactor q := by
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have he : (q.den : ℝ) * |(q : ℝ)| = q.num.natAbs := by
    rw [← abs_of_pos hp, ← abs_mul, Rat.cast_def, mul_div_cancel₀ _ hp.ne']
    simp
  rw [ratHeight, Nat.cast_max, normFactor, mul_max_of_nonneg _ _ hp.le, mul_one, he, max_comm]

omit [Fintype κ] [Nonempty κ] in
theorem clear_sections (s : κ → Finset (Fin n)) (u : κ → ℚ) (x : Fin n → ℚ)
    (z : κ → ℤ) (hz : ∀ j, (z j : ℚ) = u j * ∏ i ∈ s j, (x i).den) :
    ∃ t : κ × (Fin n → Bool) → ℤ,
      ((↑) : ℤ → ℚ) ∘ t = (∏ i, ((x i).den : ℚ)) • sections s u x ∧
      ∀ jc, (t jc).natAbs = padded (fun i => (x i).num.natAbs)
        (fun i => (x i).den) s (fun j => (z j).natAbs) jc.1 jc.2 := by
  let t (jc : κ × (Fin n → Bool)) : ℤ := z jc.1 *
    ∏ i ∈ univ \ s jc.1, if jc.2 i then (x i).num else ((x i).den : ℤ)
  refine ⟨t, ?_, ?_⟩
  · funext jc
    change ((t jc : ℤ) : ℚ) = _ * sections s u x jc
    have he (i : Fin n) :
        ((if jc.2 i then (x i).num else ((x i).den : ℤ) : ℤ) : ℚ) =
        ((x i).den : ℚ) * (if jc.2 i then x i else 1) := by
      split <;> simp
    simp only [t, Int.cast_mul, Int.cast_prod, hz, Nat.cast_prod, he, prod_mul_distrib, sections]
    rw [← Finset.prod_sdiff (f := fun i => ((x i).den : ℚ)) (subset_univ (s jc.1))]
    ring
  · intro jc
    simp only [t, Int.natAbs_mul, padded]
    rw [show ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), (∏ i ∈ s, f i).natAbs =
      ∏ i ∈ s, (f i).natAbs from fun s f => map_prod Int.natAbsHom f s]
    congr 1
    apply prod_congr rfl
    intro i _
    split <;> simp

theorem section_sup (s : κ → Finset (Fin n)) (u : κ → ℚ) (x : Fin n → ℚ)
    (z : κ → ℤ) (hz : ∀ j, (z j : ℚ) = u j * ∏ i ∈ s j, (x i).den) :
    ((univ.sup fun j => (z j).natAbs * ∏ i ∈ univ \ s j, ratHeight (x i) : ℕ) : ℝ) =
      (∏ i, (ratHeight (x i) : ℝ)) * sectionNorm s u x := by
  let v (j : κ) := (z j).natAbs * ∏ i ∈ univ \ s j, ratHeight (x i)
  let r (j : κ) := |(u j : ℝ)| / ∏ i ∈ s j, normFactor (x i)
  let H := ∏ i, (ratHeight (x i) : ℝ)
  have hp : 0 < H := prod_pos fun i _ => by exact_mod_cast ratHeight_pos (x i)
  have he (j : κ) : (v j : ℝ) = H * r j := by
    have hn : (∏ i ∈ s j, normFactor (x i)) ≠ 0 :=
      (prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have ha : ((z j).natAbs : ℝ) = |(u j : ℝ)| * ∏ i ∈ s j, ((x i).den : ℝ) := by
      have hh := congrArg (fun q : ℚ => |(q : ℝ)|) (hz j)
      simpa [Rat.cast_prod, abs_mul, abs_of_nonneg (show 0 ≤ ∏ i ∈ s j, ((x i).den : ℝ)
        from prod_nonneg fun _ _ => Nat.cast_nonneg _)] using hh
    have hprod := Finset.prod_sdiff (f := fun i => (ratHeight (x i) : ℝ)) (subset_univ (s j))
    unfold v H r
    rw [Nat.cast_mul, Nat.cast_prod, ha, ← hprod]
    simp only [ratHeight_eq_den_normFactor, prod_mul_distrib]
    field_simp
  change ((univ.sup v : ℕ) : ℝ) = H * univ.sup' univ_nonempty r
  obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup univ univ_nonempty v
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup' univ_nonempty r
  apply le_antisymm
  · rw [hi',he]
    exact mul_le_mul_of_nonneg_left (le_sup' r hi) hp.le
  · rw [hj',← he]
    exact_mod_cast Finset.le_sup (f := v) hj

theorem section_logHeight (s : κ → Finset (Fin n)) (u : κ → ℚ) (x : Fin n → ℚ)
    (z : κ → ℤ) (hz : ∀ j, (z j : ℚ) = u j * ∏ i ∈ s j, (x i).den)
    {g : ℕ} (hg : univ.gcd (fun j => (z j).natAbs) = g) (hg0 : 0 < g) :
    Height.logHeight (sections s u x) =
      productHeight x + Real.log (sectionNorm s u x) - Real.log g := by
  obtain ⟨t,ht,ha⟩ := clear_sections s u x z hz
  have hg' : univ.gcd (fun jc => (t jc).natAbs) = g := by
    simp only [ha]
    exact (gcd_padded _ _ _ _ (fun i => (x i).reduced)).trans hg
  have hsup : ((univ.sup fun jc => (t jc).natAbs : ℕ) : ℝ) =
      (∏ i, (ratHeight (x i) : ℝ)) * sectionNorm s u x := by
    simp only [ha]
    rw [sup_padded]
    exact section_sup s u x z hz
  have hp (i : Fin n) (_ : i ∈ univ) : (ratHeight (x i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ratHeight_pos (x i)).ne'
  have hd : (∏ i, ((x i).den : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (x i).den_nz
  have hr : sectionNorm s u x ≠ 0 := by
    have h := mulHeight_integral t hg' hg0
    rw [hsup] at h
    exact right_ne_zero_of_mul (h ▸ mul_ne_zero (Nat.cast_ne_zero.mpr hg0.ne')
      (Height.mulHeight_pos _).ne')
  have he := logHeight_integral t hg' hg0
  rw [ht, Height.logHeight_eq_log_mulHeight, Height.mulHeight_smul_eq_mulHeight _ hd,
    hsup, Real.log_mul (prod_ne_zero_iff.mpr hp) hr, Real.log_prod hp] at he
  exact he

end Conductor.Diagonal
