module

public import Conductor.Twist
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate expressions for the exceptional height in v2 §2 (RP-300).
The ideal of the total diagonal and the three point ideals use primitive
homogeneous coordinates at finite places and sup norms at infinity.
The interpretation on the projective graph is a separate geometric step. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

variable {n : ℕ} [NeZero n]

def minor (u v : ℚ) : ℤ := u.num * v.den - v.num * u.den

def totalContent (x : Fin n → ℚ) : ℕ :=
  Finset.univ.gcd fun ij : Fin n × Fin n => (minor (x ij.1) (x ij.2)).natAbs

def zeroContent (x : Fin n → ℚ) : ℕ :=
  Finset.univ.gcd fun i => (x i).num.natAbs

def infinityContent (x : Fin n → ℚ) : ℕ :=
  Finset.univ.gcd fun i => (x i).den

def oneContent (x : Fin n → ℚ) : ℕ :=
  Finset.univ.gcd fun i => ((x i).num - ((x i).den : ℤ)).natAbs

def markedContent (x : Fin n → ℚ) : ℕ :=
  zeroContent x * infinityContent x * oneContent x

theorem minor_ne_zero {u v : ℚ} (h : u ≠ v) : minor u v ≠ 0 := by
  intro he
  apply h
  rw [← Rat.num_div_den u, ← Rat.num_div_den v,
    div_eq_div_iff (Nat.cast_ne_zero.mpr u.den_nz) (Nat.cast_ne_zero.mpr v.den_nz)]
  have hh := sub_eq_zero.mp he
  exact_mod_cast hh

omit [NeZero n] in
theorem totalContent_pos {x : Fin n → ℚ} (h : ∃ i j, x i ≠ x j) :
    0 < totalContent x := by
  obtain ⟨i,j,hij⟩ := h
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨(i,j), Finset.mem_univ _, Int.natAbs_ne_zero.mpr (minor_ne_zero hij)⟩)

private theorem coprime_of_sub {a b : ℤ} (h : a.natAbs.Coprime b.natAbs) :
    (a.natAbs * b.natAbs).Coprime (a-b).natAbs := by
  have haux (c d : ℤ) (hc : c.natAbs.Coprime d.natAbs) :
      c.natAbs.Coprime (c-d).natAbs := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    rw [← Nat.coprime_iff_gcd_eq_one.mp hc]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    let g := c.natAbs.gcd (c-d).natAbs
    have hd (a : ℤ) (ha : g ∣ a.natAbs) : (g : ℤ) ∣ a :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ha)
    have hh := dvd_sub (hd c (Nat.gcd_dvd_left ..)) (hd (c-d) (Nat.gcd_dvd_right ..))
    rw [sub_sub_cancel] at hh
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hh)
  apply (haux a b h).mul_left
  simpa only [show b - a = -(a - b) by ring, Int.natAbs_neg] using haux b a h.symm

/-- Removing each of the three first exceptional factors leaves integral
finite-place multiplicities, including at 2 and 3. -/
theorem markedContent_dvd_total (x : Fin n → ℚ) :
    markedContent x ∣ totalContent x := by
  have hz (i : Fin n) : zeroContent x ∣ (x i).num.natAbs :=
    Finset.gcd_dvd (Finset.mem_univ i)
  have hf (i : Fin n) : infinityContent x ∣ (x i).den :=
    Finset.gcd_dvd (Finset.mem_univ i)
  have ho (i : Fin n) : oneContent x ∣ ((x i).num - ((x i).den : ℤ)).natAbs :=
    Finset.gcd_dvd (Finset.mem_univ i)
  have hc : (zeroContent x * infinityContent x).Coprime (oneContent x) := by
    apply Nat.Coprime.of_dvd (mul_dvd_mul (hz 0) (hf 0)) (ho 0)
    simpa only [Int.natAbs_natCast] using
      coprime_of_sub (a := (x 0).num) (b := ((x 0).den : ℤ))
        (by simpa only [Int.natAbs_natCast] using (x 0).reduced)
  apply Finset.dvd_gcd
  rintro ⟨i,j⟩ _
  apply hc.mul_dvd_of_dvd_of_dvd
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    rw [Nat.cast_mul]
    exact dvd_sub
      (mul_dvd_mul (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hz i)))
        (Int.natCast_dvd_natCast.mpr (hf j)))
      (mul_dvd_mul (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hz j)))
        (Int.natCast_dvd_natCast.mpr (hf i)))
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    have h (k : Fin n) : (oneContent x : ℤ) ∣ (x k).num - ((x k).den : ℤ) :=
      Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (ho k))
    change _ ∣ minor (x i) (x j)
    convert dvd_sub (dvd_mul_of_dvd_left (h i) ((x j).den : ℤ))
      (dvd_mul_of_dvd_left (h j) ((x i).den : ℤ)) using 1
    unfold minor
    ring

def normFactor (u : ℚ) : ℝ := max 1 |(u : ℝ)|

def maxNorm {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

def totalNorm (x : Fin n → ℚ) : ℝ :=
  maxNorm fun ij : Fin n × Fin n =>
    |(x ij.1 : ℝ) - (x ij.2 : ℝ)| / (normFactor (x ij.1) * normFactor (x ij.2))

def markedNorm (x : Fin n → ℚ) : ℝ :=
  (maxNorm fun i => |(x i : ℝ)| / normFactor (x i)) *
  (maxNorm fun i => 1 / normFactor (x i)) *
  (maxNorm fun i => |(x i : ℝ) - 1| / normFactor (x i))

def markedHeight (x : Fin n → ℚ) : ℝ :=
  Real.log (markedContent x) - Real.log (markedNorm x)

def totalHeight (x : Fin n → ℚ) : ℝ :=
  Real.log (totalContent x) - Real.log (totalNorm x)

def exceptionalHeight (x : Fin n → ℚ) : ℝ := totalHeight x - markedHeight x

def InChart (u : ℚ) : Prop := 0 < (u : ℝ) ∧ (u : ℝ) ≤ 1/2

theorem normFactor_eq {u : ℚ} (h : InChart u) : normFactor u = 1 := by
  rw [normFactor, abs_of_pos h.1, max_eq_left (h.2.trans (by norm_num))]

theorem totalNorm_eq {x : Fin n → ℚ} (hx : ∀ i, InChart (x i)) (a b : Fin n)
    (ha : ∀ i, (x a : ℝ) ≤ x i) (hb : ∀ i, (x i : ℝ) ≤ x b) :
    totalNorm x = (x b : ℝ) - x a := by
  unfold totalNorm maxNorm
  simp only [normFactor_eq (hx _), one_mul, div_one]
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨i,j⟩ _
    dsimp
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (hb i) (ha j), sub_le_sub (hb j) (ha i)⟩
  · exact (le_abs_self _).trans (Finset.le_sup'
      (fun ij : Fin n × Fin n => |(x ij.1 : ℝ) - (x ij.2 : ℝ)|) (Finset.mem_univ (b,a)))

theorem markedNorm_lower {x : Fin n → ℚ} (hx : ∀ i, InChart (x i)) (b : Fin n) :
    (x b : ℝ) / 2 ≤ markedNorm x := by
  unfold markedNorm maxNorm
  simp only [normFactor_eq (hx _), div_one]
  have h := (hx b).2
  have hp := (hx b).1
  rw [show (x b : ℝ) / 2 = (x b : ℝ) * 1 * (1/2) by ring]
  have h0 := (le_abs_self _).trans (Finset.le_sup' (fun i => |(x i : ℝ)|) (Finset.mem_univ b))
  have hi := Finset.le_sup' (fun _ : Fin n => (1 : ℝ)) (Finset.mem_univ b)
  have h1 := le_trans (show (1:ℝ)/2 ≤ |(x b : ℝ) - 1| by linarith [neg_le_abs ((x b : ℝ) - 1)])
    (Finset.le_sup' (fun i => |(x i : ℝ) - 1|) (Finset.mem_univ b))
  exact mul_le_mul (mul_le_mul h0 hi zero_le_one (hp.le.trans h0)) h1 (by norm_num)
    (mul_nonneg (hp.le.trans h0) (zero_le_one.trans hi))

/-- The compact-chart comparison of v2 §2, with an explicit log 2 loss. -/
theorem exceptionalHeight_lower {x : Fin n → ℚ} (hx : ∀ i, InChart (x i)) (a b : Fin n)
    (ha : ∀ i, (x a : ℝ) ≤ x i) (hb : ∀ i, (x i : ℝ) ≤ x b)
    (hab : (x a : ℝ) < x b) :
    -Real.log (1 - (x a : ℝ) / x b) - Real.log 2 ≤ exceptionalHeight x := by
  have hM := (hx b).1
  have ht := totalContent_pos (x := x) ⟨a,b,fun he => hab.ne (congrArg Rat.cast he)⟩
  have hd := markedContent_dvd_total x
  have hfin := Real.log_le_log (show (0:ℝ) < markedContent x by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd ht)
    (show (markedContent x : ℝ) ≤ totalContent x by exact_mod_cast Nat.le_of_dvd ht hd)
  have hreal := Real.log_le_log (by positivity) (markedNorm_lower hx b)
  rw [Real.log_div hM.ne' (by norm_num)] at hreal
  have hgap : 1 - (x a : ℝ) / x b = ((x b : ℝ) - x a) / x b := by
    rw [sub_div, div_self hM.ne']
  rw [hgap, Real.log_div (sub_pos.mpr hab).ne' hM.ne',
    exceptionalHeight, totalHeight, markedHeight, totalNorm_eq hx a b ha hb]
  linarith

end Conductor.Diagonal
