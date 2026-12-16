module

public import Conductor.DiagonalHeight
import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public noncomputable section

open scoped Classical
open Finset

namespace Conductor.Diagonal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Each multilinear section can be completed in the missing coordinates
by choosing one homogeneous coordinate in each omitted factor. -/
def padded (a b : ι → ℕ) (support : κ → Finset ι) (u : κ → ℕ)
    (j : κ) (choice : ι → Bool) : ℕ :=
  u j * ∏ i ∈ univ \ support j, if choice i then a i else b i

private theorem padding_gcd_one (a b : ι → ℕ) (s : Finset ι)
    (hab : ∀ i, (a i).Coprime (b i)) :
    univ.gcd (fun c : ι → Bool => ∏ i ∈ s, if c i then a i else b i) = 1 := by
  classical
  by_contra he
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd he
  let c (i : ι) : Bool := decide (¬p ∣ a i)
  have hcop (i : ι) : p.Coprime (if c i then a i else b i) := by
    by_cases ha : p ∣ a i
    · have hn : ¬p ∣ b i := by
        intro hb
        have hh := Nat.dvd_gcd ha hb
        rw [Nat.coprime_iff_gcd_eq_one.mp (hab i)] at hh
        exact hp.not_dvd_one hh
      simpa [c,ha] using hp.coprime_iff_not_dvd.mpr hn
    · simpa [c,ha] using hp.coprime_iff_not_dvd.mpr ha
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ => hcop i))
    (hpD.trans (Finset.gcd_dvd (mem_univ c)))

/-- The homogeneous coordinates inserted for padding do not change
the common divisor of the values on primitive pairs. -/
theorem gcd_padded (a b : ι → ℕ) (support : κ → Finset ι) (u : κ → ℕ)
    (hab : ∀ i, (a i).Coprime (b i)) :
    univ.gcd (fun jc : κ × (ι → Bool) => padded a b support u jc.1 jc.2) = univ.gcd u := by
  apply Nat.dvd_antisymm
  · apply Finset.dvd_gcd
    intro j _
    have h := Finset.dvd_gcd (s := (univ : Finset (ι → Bool)))
      (f := padded a b support u j)
      (fun c _ => Finset.gcd_dvd (f := fun jc : κ × (ι → Bool) =>
        padded a b support u jc.1 jc.2) (mem_univ (j,c)))
    rw [show univ.gcd (padded a b support u j) = u j by
      unfold padded
      rw [Finset.gcd_mul_left,padding_gcd_one a b _ hab,mul_one]
      simp] at h
    exact h
  · apply Finset.dvd_gcd
    intro jc _
    exact dvd_mul_of_dvd_left (Finset.gcd_dvd (mem_univ jc.1)) _

/-- Maximal padding uses a coordinate of greatest absolute value in
each omitted factor. The result does not depend on a projective chart. -/
theorem sup_padded (a b : ι → ℕ) (support : κ → Finset ι) (u : κ → ℕ) :
    univ.sup (fun jc : κ × (ι → Bool) => padded a b support u jc.1 jc.2) =
      univ.sup (fun j => u j * ∏ i ∈ univ \ support j, max (a i) (b i)) := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨j,c⟩ _
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Finset.le_sup (f := fun j =>
      u j * ∏ i ∈ univ \ support j, max (a i) (b i)) (mem_univ j))
    exact Finset.prod_le_prod fun i _ => by split <;> simp
  · apply Finset.sup_le
    intro j _
    let c (i : ι) : Bool := decide (b i ≤ a i)
    have h (i : ι) : (if c i then a i else b i) = max (a i) (b i) := by
      by_cases hi : b i ≤ a i
      · simp [c,hi]
      · simp [c,hi,max_eq_right (le_of_not_ge hi)]
    have he : padded a b support u j c = u j * ∏ i ∈ univ \ support j, max (a i) (b i) := by
      simp only [padded,h]
    rw [← he]
    exact Finset.le_sup (f := fun jc : κ × (ι → Bool) => padded a b support u jc.1 jc.2) (mem_univ (j,c))

end Conductor.Diagonal
