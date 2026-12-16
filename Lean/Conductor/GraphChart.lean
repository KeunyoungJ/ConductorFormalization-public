module

public import Conductor.GraphModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A polynomial chart simultaneously over the two finite marked points.
The direction pivots use the same base index i, with diagonal pivot (j,i).
The coordinate r is (xⱼ - xᵢ)/(xᵢ(xᵢ-1)) on the original open set. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

structure Pivot (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j

namespace Pivot

variable {n : ℕ} (p : Pivot n) {R : Type} [CommRing R]

def e (t : Fin n → R) (a : Fin n) : R :=
  if a = p.i then 0 else if a = p.j then 1 else t a

@[simp] theorem e_i (t : Fin n → R) : p.e t p.i = 0 := by simp [e]
@[simp] theorem e_j (t : Fin n → R) : p.e t p.j = 1 := by simp [e,p.ne.symm]

def w (t : Fin n → R) (a : Fin n) : R := 1 + (t p.i - 1) * t p.j * p.e t a

def u (t : Fin n → R) (a : Fin n) : R := 1 + t p.i * t p.j * p.e t a

def down (t : Fin n → R) (a : Fin n) : R := t p.i * p.w t a

theorem down_sub_one (t : Fin n → R) (a : Fin n) :
    p.down t a - 1 = (t p.i - 1) * p.u t a := by
  unfold down w u
  ring

theorem down_sub (t : Fin n → R) (a b : Fin n) :
    p.down t a - p.down t b = t p.i * (t p.i - 1) * t p.j * (p.e t a - p.e t b) := by
  unfold down w
  ring

def chart (t : Fin n → R) : Index n → R :=
  let x := p.down t
  segre x (fun _ => 1)
    ⟨lines x (p.w t), lines x (fun _ => 1), lines x (p.u t),
      sections (fun ij => {ij.1,ij.2}) (fun ij => p.e t ij.1 - p.e t ij.2) x⟩

def scale (t : Fin n → R) : R := (t p.i)^2 * (t p.i - 1)^2 * t p.j

theorem affine_down (t : Fin n → R) :
    affine (p.down t) = p.scale t • p.chart t := by
  funext k
  simp only [affine,chart,segre,directions,Directions.tensor,lines,minors,sections,
    Pi.smul_apply,smul_eq_mul,down_sub_one,down_sub,scale]
  unfold down
  ring

def blank (n : ℕ) : Choice n := fun _ => false
def base (a : Fin n) : Choice n := fun b => decide (b = a)
def key (c : Choice n) (a b d : Fin n) : Index n :=
  (c,(a,blank n),(p.i,blank n),(b,blank n),((d,p.i),blank n))
def pivot : Index n := p.key (blank n) p.i p.i p.j

theorem chart_key (t : Fin n → R) (c : Choice n) (a b d : Fin n) :
    p.chart t (p.key c a b d) =
      (∏ i, if c i then p.down t i else 1) * (p.w t a * p.u t b * p.e t d) := by
  simp [chart,key,segre,Directions.tensor,lines,sections,blank]

@[simp] theorem chart_pivot (t : Fin n → R) : p.chart t p.pivot = 1 := by
  simp [pivot,chart_key,blank,w,u]

theorem chart_z (t : Fin n → R) :
    p.chart t (p.key (base p.i) p.i p.i p.j) = t p.i := by
  rw [chart_key, Finset.prod_eq_single p.i]
  · simp [base,down,w,u]
  · intro a _ ha
    simp [base,ha]
  · simp

theorem chart_r (t : Fin n → R) :
    p.chart t (p.key (blank n) p.i p.j p.j) -
      p.chart t (p.key (blank n) p.j p.i p.j) = t p.j := by
  simp [chart_key,blank,w,u]
  ring

theorem chart_e (t : Fin n → R) (a : Fin n) :
    p.chart t (p.key (blank n) p.i p.i a) = p.e t a := by
  simp [chart_key,blank,w,u]

open MvPolynomial

/-- All chart parameters are linear combinations of normalized Segre
coordinates, even on the exceptional fibers. -/
def recover (a : Fin n) : MvPolynomial (Index n) ℚ :=
  if a = p.i then X (p.key (base p.i) p.i p.i p.j)
  else if a = p.j then X (p.key (blank n) p.i p.j p.j) - X (p.key (blank n) p.j p.i p.j)
  else X (p.key (blank n) p.i p.i a)

theorem recover_chart (t : Fin n → ℚ) (a : Fin n) :
    eval (p.chart t) (p.recover a) = t a := by
  by_cases hi : a = p.i
  · subst a
    simp [recover,chart_z]
  by_cases hj : a = p.j
  · subst a
    simp only [recover,hi,↓reduceIte,map_sub,eval_X,chart_r]
  · simp [recover,hi,hj,chart_e,e]

section Field

variable {K : Type} [Field K]

def inverse (x : Fin n → K) (a : Fin n) : K :=
  if a = p.i then x p.i
  else if a = p.j then (x p.j - x p.i) / (x p.i * (x p.i - 1))
  else (x a - x p.i) / (x p.j - x p.i)

theorem down_inverse (x : Fin n → K) (hz : x p.i ≠ 0) (ho : x p.i ≠ 1)
    (hd : x p.j ≠ x p.i) : p.down (p.inverse x) = x := by
  have h₁ := sub_ne_zero.mpr ho
  have h₂ := sub_ne_zero.mpr hd
  funext a
  by_cases hi : a = p.i
  · subst a
    simp [down,w,inverse]
  by_cases hj : a = p.j
  · subst a
    simp only [down,w,e_j,inverse,p.ne.symm,↓reduceIte]
    field_simp
    ring
  · simp only [down,w,e,inverse,p.ne.symm,hi,hj,↓reduceIte]
    field_simp
    ring

end Field
end Pivot
end Conductor.Diagonal.Graph
