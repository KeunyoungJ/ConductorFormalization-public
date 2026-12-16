module

public import Conductor.CartierSystem

/-! Products, duals and global sections in Cartier coordinates. A height
representative for a tensor product of integral powers of generated
line bundles is the weighted sum of their projective heights. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal.CartierAtlas

open AlgebraicGeometry CategoryTheory Limits Graph Finset

variable {W : Scheme.{0}} {K : Type} [Field K] {I : Type} {n : ℕ}
  (A : CartierAtlas W K I n) {T : Scheme.{0}}

def atGeneric (t : Spec (CommRingCat.of K) ⟶ T) : Γ(T, ⊤) →+* K :=
  (t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom

theorem read_generic {i : I} (u : T ⟶ A.Patch i)
    (t : Spec (CommRingCat.of K) ⟶ T) (ht : t ≫ u = A.generic i) (a : A.RingAt i) :
    atGeneric t (A.read u a) = A.ρ i a := by
  change (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom (t.appTop.hom _) = _
  rw [A.read_comp,ht,generic,A.read_Spec]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv_hom_id _

/-- A finite tensor product of powers of bundles presented by sections.
Negative exponents take duals. -/
structure Presentation (D : Type) (C : D → Type) where
  family : ∀ d, A.System (C d)
  weight : D → ℤ

namespace Presentation

variable {A} {D : Type} [Fintype D] {C : D → Type} (L : A.Presentation D C)
  {i j k : I}

def frame (i : I) : K :=
  ∏ d, (L.family d).sectionValue ((L.family d).pivot i) ^ L.weight d

theorem frame_ne (i : I) : L.frame i ≠ 0 :=
  prod_ne_zero_iff.mpr fun d _ => zpow_ne_zero _ ((L.family d).ne i)

def transition (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (h : u ≫ A.incl i = v ≫ A.incl j) : Γ(T, ⊤)ˣ :=
  ∏ d, (L.family d).changeFrame u v h ^ L.weight d

theorem transition_cocycle (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (w : T ⟶ A.Patch k) (h : u ≫ A.incl i = v ≫ A.incl j)
    (h' : v ≫ A.incl j = w ≫ A.incl k) :
    L.transition u v h * L.transition v w h' = L.transition u w (h.trans h') := by
  simp only [transition,← prod_mul_distrib,← mul_zpow,System.changeFrame_cocycle]

theorem transition_pull {S : Scheme.{0}} (f : S ⟶ T)
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    Units.map f.appTop.hom.toMonoidHom (L.transition u v h) =
      L.transition (f ≫ u) (f ≫ v) (by rw [Category.assoc,Category.assoc,h]) := by
  simp only [transition,map_prod,map_zpow,System.changeFrame_pull]

theorem transition_generic (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (h : u ≫ A.incl i = v ≫ A.incl j) (t : Spec (CommRingCat.of K) ⟶ T)
    (ht : t ≫ u = A.generic i) :
    atGeneric t (L.transition u v h) = L.frame j / L.frame i := by
  change (↑(Units.map (atGeneric t).toMonoidHom (L.transition u v h)) : K) = _
  rw [transition,map_prod,← Units.coeHom_apply,map_prod,frame,frame,← prod_div_distrib]
  apply prod_congr rfl
  intro d _
  rw [map_zpow,Units.coeHom_apply,Units.val_zpow_eq_zpow_val]
  change (atGeneric t (A.read u ((L.family d).entry i ((L.family d).pivot j)))) ^ _ = _
  rw [A.read_generic u t ht,System.ratio,div_zpow]

/-- The coefficients of a global section glue by the actual transition units. -/
theorem section_glues {s : K} (a : A.RingAt i) (b : A.RingAt j)
    (ha : A.ρ i a = s / L.frame i) (hb : A.ρ j b = s / L.frame j)
    (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j) (h : u ≫ A.incl i = v ≫ A.incl j) :
    (L.transition u v h : Γ(T, ⊤)) * A.read v b = A.read u a := by
  let p := pullback.fst (A.incl i) (A.incl j)
  let q := pullback.snd (A.incl i) (A.incl j)
  have e : p ≫ A.incl i = q ≫ A.incl j := pullback.condition
  have he : (L.transition p q e : Γ(A.Overlap i j, ⊤)) * A.read q b = A.read p a := by
    let t := A.genericOverlap i j
    have hp : t ≫ p = A.generic i := pullback.lift_fst _ _ _
    have hq : t ≫ q = A.generic j := pullback.lift_snd _ _ _
    have hin : Function.Injective (atGeneric t) :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom).1.comp
        (A.genericOverlap_injective i j)
    apply hin
    rw [map_mul,transition_generic _ _ _ _ t hp,A.read_generic _ t hq,A.read_generic _ t hp,
      ha,hb,mul_comm,div_mul_div_cancel₀ (L.frame_ne j)]
  let f := pullback.lift u v h
  have htr := congrArg Units.val (L.transition_pull f p q e)
  change f.appTop.hom (L.transition p q e) = _ at htr
  have hg := congrArg f.appTop.hom he
  rw [map_mul,htr,A.read_comp,A.read_comp] at hg
  simpa only [f,p,q,pullback.lift_fst,pullback.lift_snd] using hg

/-- Absolute logarithmic Weil height representative, specified by
the generating systems and the signed tensor exponents. -/
def height [∀ d, Finite (C d)] (P : rationalBase ⟶ W) : ℝ :=
  ∑ d, (L.weight d : ℝ) * ((L.family d).point P).logHeight

theorem height_on_chart [∀ d, Finite (C d)] {P : rationalBase ⟶ W} (p : A.Lift P) :
    L.height P = ∑ d, (L.weight d : ℝ) * Height.logHeight ((L.family d).vector p) := by
  simp only [height,System.height_eq _ p]

end Presentation

/-- A rational section is global if all its chart coefficients are regular. -/
def Regular (frame : I → K) (s : K) : Prop :=
  ∀ i, ∃ a : A.RingAt i, A.ρ i a = s / frame i

/-- Maximal-dimensional section map, already in degree one. -/
def BigBySections [Algebra ℚ K] (frame : I → K) : Prop :=
  ∃ (s : K) (t : Fin n → K), s ≠ 0 ∧ A.Regular frame s ∧ (∀ a, A.Regular frame (t a)) ∧
    AlgebraicIndependent ℚ (fun a => t a / s) ∧
    ∀ z : K, ∃ p q : PolynomialRing n, q ≠ 0 ∧
      z = MvPolynomial.aeval (fun a => t a / s) p / MvPolynomial.aeval (fun a => t a / s) q

end Conductor.Diagonal.CartierAtlas
