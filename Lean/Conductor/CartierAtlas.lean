module

public import Conductor.GraphSNC
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Cartier presentations on an integral variety admitting a cover by
principal opens in affine n-space. The function field maps must agree as
scheme morphisms. This permits checking identities of regular functions
on overlaps at the common generic point. -/

@[expose] public noncomputable section

namespace Conductor.Diagonal

open AlgebraicGeometry CategoryTheory Limits

/-- A rational coordinate atlas with a specified common function field. -/
structure CartierAtlas (W : Scheme.{0}) (K : Type) [Field K] (I : Type) (n : ℕ) where
  denom : I → PolynomialRing n
  incl : ∀ i, principalPatch (denom i) ⟶ W
  immersion : ∀ i, IsOpenImmersion (incl i)
  cover : ∀ x : W, ∃ i, x ∈ Set.range (incl i)
  ρ : ∀ i, Localization.Away (denom i) →+* K
  injective : ∀ i, Function.Injective (ρ i)
  fractions : ∀ i (z : K), ∃ a b, ρ i b ≠ 0 ∧ ρ i a / ρ i b = z
  glue : ∀ i j, Spec.map (CommRingCat.ofHom (ρ i)) ≫ incl i =
    Spec.map (CommRingCat.ofHom (ρ j)) ≫ incl j

namespace CartierAtlas

variable {W : Scheme.{0}} {K : Type} [Field K] {I : Type} {n : ℕ}
  (A : CartierAtlas W K I n) {T : Scheme.{0}}

abbrev RingAt (i : I) := Localization.Away (A.denom i)
abbrev Patch (i : I) := principalPatch (A.denom i)
abbrev Overlap (i j : I) := pullback (A.incl i) (A.incl j)

def generic (i : I) : Spec (CommRingCat.of K) ⟶ A.Patch i :=
  Spec.map (CommRingCat.ofHom (A.ρ i))

def genericOverlap (i j : I) : Spec (CommRingCat.of K) ⟶ A.Overlap i j :=
  pullback.lift (A.generic i) (A.generic j) (A.glue i j)

theorem generic_dominant (i : I) : IsDominant (A.generic i) := by
  apply (isDominant_iff _).mpr
  change DenseRange (PrimeSpectrum.comap (A.ρ i))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp (A.injective i)]
  exact bot_le

theorem genericOverlap_injective (i j : I) :
    Function.Injective (A.genericOverlap i j).appTop.hom := by
  have : IsOpenImmersion (A.incl j) := A.immersion j
  let f := pullback.fst (A.incl i) (A.incl j)
  have : IsOpenImmersion f := by unfold f; infer_instance
  have : IsDomain (A.RingAt i) := Function.Injective.isDomain _ (A.injective i)
  have : IsReduced (A.Overlap i j) := isReduced_of_isOpenImmersion f
  have : IsDominant (A.genericOverlap i j ≫ f) := by
    unfold f genericOverlap generic
    rw [pullback.lift_fst]
    exact A.generic_dominant i
  have : IsDominant (A.genericOverlap i j) := IsDominant.of_comp_of_isOpenImmersion _ f
  have : IsSchemeTheoreticallyDominant (A.genericOverlap i j) := .of_isDominant _
  have : QuasiCompact (A.genericOverlap i j) := ⟨fun U _ _ => (Set.toFinite _).isCompact⟩
  exact (A.genericOverlap i j).app_injective ⊤

/-- Pull a chart function back to the test scheme. -/
def read {i : I} (u : T ⟶ A.Patch i) : A.RingAt i →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (A.RingAt i))).inv ≫ u.appTop).hom

theorem read_comp {S : Scheme.{0}} {i : I} (f : S ⟶ T) (u : T ⟶ A.Patch i)
    (a : A.RingAt i) :
    f.appTop.hom (A.read u a) = A.read (f ≫ u) a := by
  rw [read,read,Scheme.Hom.comp_appTop,← Category.assoc]
  rfl

theorem read_Spec {R : Type} [CommRing R] {i : I} (f : A.RingAt i →+* R)
    (a : A.RingAt i) :
    A.read (Spec.map (CommRingCat.ofHom f)) a =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (f a) := by
  rw [read,← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- A product identity at the generic point holds on the scheme
intersection and after arbitrary base change, including to rational points. -/
theorem overlap_identity {i j : I} (u : T ⟶ A.Patch i) (v : T ⟶ A.Patch j)
    (h : u ≫ A.incl i = v ≫ A.incl j) (a c : A.RingAt i) (b : A.RingAt j)
    (e : A.ρ i a * A.ρ j b = A.ρ i c) :
    A.read u a * A.read v b = A.read u c := by
  let p := pullback.fst (A.incl i) (A.incl j)
  let q := pullback.snd (A.incl i) (A.incl j)
  have hs : A.read p a * A.read q b = A.read p c := by
    apply A.genericOverlap_injective i j
    simp only [map_mul,read_comp,genericOverlap,p,q,pullback.lift_fst,pullback.lift_snd,
      generic,read_Spec]
    rw [← map_mul,e]
  have he := congrArg (pullback.lift u v h).appTop.hom hs
  simpa only [map_mul,read_comp,p,q,pullback.lift_fst,pullback.lift_snd] using he

end CartierAtlas

end Conductor.Diagonal
