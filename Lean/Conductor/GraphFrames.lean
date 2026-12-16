module

public import Conductor.GraphTensor
import Mathlib.Tactic.Ring

/-! The four direction vectors at arbitrary points of the projective graph.
A nonzero raw direction determines the associated projective factor. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.Graph

open Finset MvPolynomial Parametrization

variable {n : ℕ} {R : Type} [CommRing R]

def padding (a b : Fin n → R) (support : Finset (Fin n)) (c : Choice n) : R :=
  ∏ i ∈ univ \ support, if c i then a i else b i

def rawDirections (a b : Fin n → R) : Directions n R where
  zero d := a d.1 * padding a b {d.1} d.2
  pole d := b d.1 * padding a b {d.1} d.2
  one d := (a d.1 - b d.1) * padding a b {d.1} d.2
  diagonal d := (a d.1.1 * b d.1.2 - a d.1.2 * b d.1.1) *
    padding a b {d.1.1,d.1.2} d.2

theorem rawDirections_affine (x : Fin n → R) : rawDirections x (fun _ => 1) = directions x := by
  unfold rawDirections directions
  congr
  funext d
  simp [minors,sections,padding]

def selectDirection (v : Directions n R) (d : DirectionFactor) : Coord n (.inr d) → R :=
  factorValue (fun _ => 0) (fun _ => 0) v (.inr d)

theorem padding_scale (a b u : Fin n → R) (s : Finset (Fin n)) (c : Choice n) :
    padding (u * a) (u * b) s c = (∏ i ∈ univ \ s, u i) * padding a b s c := by
  rw [padding, padding, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by cases c i <;> rfl

theorem rawDirections_scale (a b u : Fin n → R) (d : DirectionFactor)
    (c : Coord n (.inr d)) :
    selectDirection (rawDirections (u * a) (u * b)) d c =
      (∏ i, u i) * selectDirection (rawDirections a b) d c := by
  have h (s : Finset (Fin n)) :
      (∏ i ∈ univ \ s, u i) * ∏ i ∈ s, u i = ∏ i, u i :=
    prod_sdiff (subset_univ s)
  cases d with
  | zero =>
    simp only [selectDirection,factorValue,rawDirections,Pi.mul_apply,padding_scale]
    rw [← h {c.1},prod_singleton]
    ring
  | pole =>
    simp only [selectDirection,factorValue,rawDirections,Pi.mul_apply,padding_scale]
    rw [← h {c.1},prod_singleton]
    ring
  | one =>
    simp only [selectDirection,factorValue,rawDirections,Pi.mul_apply,padding_scale]
    rw [← h {c.1},prod_singleton]
    ring
  | diagonal =>
    rcases c with ⟨⟨i,j⟩,c⟩
    by_cases hij : i = j
    · subst j
      simp [selectDirection,factorValue,rawDirections]
    · simp only [selectDirection,factorValue,rawDirections,Pi.mul_apply,padding_scale]
      rw [← h {i,j},prod_pair hij]
      ring

def numeratorSlice (i : Fin n) : Slice n := ⟨.inl i,true⟩

def denominatorSlice (i : Fin n) : Slice n := ⟨.inl i,false⟩

def rawAt (z : Slice n → R) : Directions n R :=
  rawDirections (z ∘ numeratorSlice) (z ∘ denominatorSlice)

theorem map_selectDirection {S : Type} [CommRing S] (φ : R →+* S) (z : Slice n → R)
    (d : DirectionFactor) (c : Coord n (.inr d)) :
    φ (selectDirection (rawAt z) d c) =
      selectDirection (rawAt (φ ∘ z)) d c := by
  cases d <;> simp only [selectDirection,rawAt,factorValue,rawDirections,padding,Function.comp_apply,
    map_mul,map_sub,map_prod,apply_ite φ]

theorem generic_rawAt (x : Fin n → ℚ) (k : Index n) (d : DirectionFactor) (c : Coord n (.inr d)) :
    selectDirection (rawAt (genericFactor x k)) d c =
      (∏ i, (factorValue x (fun _ => 1) (directions x) (.inl i) (k.1 i))⁻¹) *
        selectDirection (directions x) d c := by
  let u (i : Fin n) := (factorValue x (fun _ => 1) (directions x) (.inl i) (k.1 i))⁻¹
  change selectDirection (rawDirections _ _) d c = (∏ i, u i) * _
  have ha : genericFactor x k ∘ numeratorSlice = u * x := rfl
  have hb : genericFactor x k ∘ denominatorSlice = u * (fun _ => 1) := rfl
  rw [ha,hb,rawDirections_scale,rawDirections_affine]

attribute [local instance] MvPolynomial.gradedAlgebra

def slicesAt (q : Model n) (k : Index n) (s : Slice n) : pointField q.val :=
  factorAt q k s.1 s.2

theorem directionsAt_proportional (q : Model n) {k : Index n} (hk : X k ∉ q.val.asHomogeneousIdeal)
    (d : DirectionFactor) (c : Coord n (.inr d)) :
    factorAt q k (.inr d) c *
        selectDirection (rawAt (slicesAt q k)) d (pack k (.inr d)) =
      selectDirection (rawAt (slicesAt q k)) d c := by
  let p := pack k (.inr d)
  let f : MvPolynomial (Slice n) ℚ :=
    X ⟨.inr d,c⟩ * selectDirection (rawAt X) d p - selectDirection (rawAt X) d c
  have h := factorAt_identity q hk f (fun x hx => by
    have hseg := segre_factor x (fun _ => 1) (directions x) (pack k)
    rw [unpack_pack] at hseg
    have hp : factorValue x (fun _ => 1) (directions x) (.inr d) p ≠ 0 := by
      have hn : (∏ i, factorValue x (fun _ => 1) (directions x) i (pack k i)) ≠ 0 :=
        hseg ▸ hx
      exact (prod_ne_zero_iff.mp hn) _ (mem_univ _)
    simp only [f,map_sub,map_mul,eval_X,map_selectDirection,Function.comp_def,
      generic_rawAt,sub_eq_zero]
    have he (c' : Coord n (.inr d)) : selectDirection (directions x) d c' =
        factorValue x (fun _ => 1) (directions x) (.inr d) c' := by cases d <;> rfl
    simp only [genericFactor, he]
    change (_⁻¹ * _) * (_ * factorValue x (fun _ => 1) (directions x) (.inr d) p) = _
    rw [mul_comm _ (factorValue x (fun _ => 1) (directions x) (.inr d) p),
      mul_mul_mul_comm, inv_mul_cancel₀ hp, one_mul, mul_comm])
  let φ : MvPolynomial (Slice n) ℚ →+* pointField q.val := (aeval (slicesAt q k)).toRingHom
  change φ f = 0 at h
  have hφ : φ ∘ X = slicesAt q k := by
    funext s
    exact aeval_X _ s
  rw [show f = X ⟨.inr d,c⟩ * selectDirection (rawAt X) d p -
    selectDirection (rawAt X) d c from rfl,
    map_sub,map_mul,map_selectDirection,map_selectDirection,hφ,sub_eq_zero] at h
  rw [show φ (X ⟨.inr d,c⟩) = factorAt q k (.inr d) c from aeval_X _ _] at h
  exact h

/-- Nonzero base and raw direction entries give a nonzero Segre coordinate. -/
theorem coordinate_ne_zero_of_raw (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal) (l : Index n)
    (hb : ∀ i : Fin n, factorAt q k (.inl i) (l.1 i) ≠ 0)
    (hd : ∀ d : DirectionFactor,
      selectDirection (rawAt (slicesAt q k)) d (pack l (.inr d)) ≠ 0) :
    X l ∉ q.val.asHomogeneousIdeal := by
  rw [← coordinatesAt_ne_zero q.val hk, coordinatesAt_factor q hk, prod_ne_zero_iff]
  rintro (i | d) _
  · exact hb i
  · exact left_ne_zero_of_mul
      ((directionsAt_proportional q hk d (pack l (.inr d))).symm ▸ hd d)

/-- If two base coordinates differ projectively, a basic open may be chosen
whose pivot comes from nonzero raw sections of all four direction families. -/
theorem exists_raw_pivot (q : Model n) {k : Index n}
    (hk : X k ∉ q.val.asHomogeneousIdeal)
    (h : ∃ i j : Fin n, slicesAt q k (numeratorSlice i) * slicesAt q k (denominatorSlice j) ≠
      slicesAt q k (numeratorSlice j) * slicesAt q k (denominatorSlice i)) :
    ∃ l : Index n, l.1 = k.1 ∧ X l ∉ q.val.asHomogeneousIdeal ∧
      ∀ d : DirectionFactor, selectDirection (rawAt (slicesAt q k)) d (pack l (.inr d)) ≠ 0 := by
  let a := slicesAt q k ∘ numeratorSlice
  let b := slicesAt q k ∘ denominatorSlice
  obtain ⟨i,j,hij⟩ := h
  change a i * b j ≠ a j * b i at hij
  have ha : ∃ i, a i ≠ 0 := by
    by_contra! he
    simp [he] at hij
  have hb : ∃ i, b i ≠ 0 := by
    by_contra! he
    simp [he] at hij
  have hc : ∃ i, a i - b i ≠ 0 := by
    by_contra! he
    simp only [sub_eq_zero] at he
    exact hij (by rw [he i, he j, mul_comm])
  have hp (s : Finset (Fin n)) : padding a b s k.1 = 1 := by
    apply prod_eq_one
    intro i _
    have he := factorAt_pivot q hk (.inl i)
    cases hh : k.1 i <;>
      simpa only [pack, hh, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, a, b, Function.comp_apply,
        numeratorSlice, denominatorSlice, slicesAt] using he
  obtain ⟨i₀,hi₀⟩ := ha
  obtain ⟨ipole,hipole⟩ := hb
  obtain ⟨i₁,hi₁⟩ := hc
  let l : Index n := (k.1, (i₀,k.1), (ipole,k.1), (i₁,k.1), ((i,j),k.1))
  have hd (d : DirectionFactor) :
      selectDirection (rawAt (slicesAt q k)) d (pack l (.inr d)) ≠ 0 := by
    cases d
    · change a i₀ * padding a b {i₀} k.1 ≠ 0
      simpa only [hp,mul_one] using hi₀
    · change b ipole * padding a b {ipole} k.1 ≠ 0
      simpa only [hp,mul_one] using hipole
    · change (a i₁ - b i₁) * padding a b {i₁} k.1 ≠ 0
      simpa only [hp,mul_one] using hi₁
    · change (a i * b j - a j * b i) * padding a b {i,j} k.1 ≠ 0
      simpa only [hp,mul_one,sub_ne_zero] using hij
  refine ⟨l,rfl,coordinate_ne_zero_of_raw q hk l (fun i => ?_) hd,hd⟩
  rw [show l.1 = k.1 from rfl, show k.1 i = pack k (.inl i) from rfl, factorAt_pivot q hk]
  exact one_ne_zero

end Conductor.Diagonal.Graph
