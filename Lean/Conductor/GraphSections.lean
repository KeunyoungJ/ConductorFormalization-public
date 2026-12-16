module

public import Conductor.SectionHeight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three marked directions and the diagonal direction in v2 §2.
The indices on the diagonal include the identically zero entries i = j. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset

variable {n : ℕ} [NeZero n] {R : Type} [CommRing R]

abbrev Choice (n : ℕ) := Fin n → Bool
abbrev LineIndex (n : ℕ) := Fin n × Choice n
abbrev MinorIndex (n : ℕ) := (Fin n × Fin n) × Choice n

def lines (x u : Fin n → R) : LineIndex n → R := sections (fun i => {i}) u x

def minors (x : Fin n → R) : MinorIndex n → R :=
  sections (fun ij => {ij.1,ij.2}) (fun ij => x ij.1 - x ij.2) x

def firstHeight (x : Fin n → ℚ) : ℝ :=
  Height.logHeight (lines x x) + Height.logHeight (lines x (fun _ => 1)) +
    Height.logHeight (lines x (fun i => x i - 1))

private theorem lineHeight (x u : Fin n → ℚ) (z : Fin n → ℤ)
    (hz : ∀ i, (z i : ℚ) = u i * (x i).den)
    {g : ℕ} (hg : univ.gcd (fun i => (z i).natAbs) = g) (hg0 : 0 < g) :
    Height.logHeight (lines x u) =
      productHeight x + Real.log (maxNorm fun i => |(u i : ℝ)| / normFactor (x i)) -
        Real.log g := by
  simpa only [lines, sectionNorm, prod_singleton] using
    section_logHeight (fun i => {i}) u x z (by simpa using hz) hg hg0

private theorem lineNorm_pos (x u : Fin n → ℚ) (h : u 0 ≠ 0) :
    0 < maxNorm (fun i => |(u i : ℝ)| / normFactor (x i)) := by
  refine lt_of_lt_of_le ?_ (le_sup' (fun i => |(u i : ℝ)| / normFactor (x i)) (mem_univ 0))
  exact div_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr h)) (zero_lt_one.trans_le (le_max_left _ _))

/-- The sum of the three O(1) heights of the point directions. -/
theorem firstHeight_eq {x : Fin n → ℚ} (hx : OpenTuple x) :
    firstHeight x = 3 * productHeight x - markedHeight x := by
  have hp := Nat.pos_of_dvd_of_pos (markedContent_dvd_total x) (totalContent_pos hx.2)
  have hz : 0 < zeroContent x := Nat.pos_of_dvd_of_pos
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hp
  have hi : 0 < infinityContent x := Nat.pos_of_dvd_of_pos
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hp
  have ho : 0 < oneContent x := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) hp
  have h₀ := lineHeight x x (fun i => (x i).num) (by intro i; simp) rfl hz
  have hinf := lineHeight x (fun _ => 1) (fun i => (x i).den) (by intro i; simp)
    (g := infinityContent x) (by simp [infinityContent]) hi
  have h₁ := lineHeight x (fun i => x i - 1) (fun i => (x i).num - ((x i).den : ℤ))
    (by intro i; simp [sub_mul]) rfl ho
  have ha := lineNorm_pos x x (hx.1 0).1
  have hb := lineNorm_pos x (fun _ => 1) one_ne_zero
  have hc := lineNorm_pos x (fun i => x i - 1) (sub_ne_zero.mpr (hx.1 0).2)
  simp only [Rat.cast_one, abs_one] at hinf hb
  simp only [Rat.cast_sub, Rat.cast_one] at h₁ hc
  rw [firstHeight,h₀,hinf,h₁,markedHeight,markedContent,markedNorm,Nat.cast_mul,Nat.cast_mul,
    Real.log_mul (mul_ne_zero (Nat.cast_ne_zero.mpr hz.ne') (Nat.cast_ne_zero.mpr hi.ne'))
      (Nat.cast_ne_zero.mpr ho.ne'),
    Real.log_mul (Nat.cast_ne_zero.mpr hz.ne') (Nat.cast_ne_zero.mpr hi.ne'),
    Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne']
  unfold zeroContent oneContent
  ring

/-- The O(1) height of the minor direction. Coincidences of some, but
not all, coordinates are permitted. -/
theorem minorHeight_eq {x : Fin n → ℚ} (hx : OpenTuple x) :
    Height.logHeight (minors x) = productHeight x - totalHeight x := by
  let s (ij : Fin n × Fin n) : Finset (Fin n) := {ij.1,ij.2}
  let u (ij : Fin n × Fin n) := x ij.1 - x ij.2
  let z (ij : Fin n × Fin n) := minor (x ij.1) (x ij.2)
  have hz (ij : Fin n × Fin n) : (z ij : ℚ) = u ij * ∏ i ∈ s ij, (x i).den := by
    obtain ⟨i,j⟩ := ij
    by_cases he : i = j
    · subst i
      simp [z,minor,u]
    · simp only [z,minor,u,s, prod_pair he, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
        Nat.cast_mul]
      rw [sub_mul, ← mul_assoc, mul_comm ((x i).den : ℚ), ← mul_assoc]
      simp
  have he : sectionNorm s u x = totalNorm x := by
    unfold sectionNorm totalNorm
    congr 1
    funext ij
    obtain ⟨i,j⟩ := ij
    by_cases h : i = j
    · subst i
      simp [u]
    · simp [u,s,h]
  rw [minors, section_logHeight s u x z hz (g := totalContent x) rfl (totalContent_pos hx.2),
    he, totalHeight]
  ring

end Conductor.Diagonal.Graph
