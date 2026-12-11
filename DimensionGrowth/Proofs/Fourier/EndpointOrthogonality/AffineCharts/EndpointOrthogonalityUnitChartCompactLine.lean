/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactParameterCover

/-! Integration in the chosen free coordinate of an actual endpoint phase. An affine
change of coordinate on a pivot chart extends the original character by zero into
the same ambient compactification as the standard-line character over all remaining
variables. Consequently both their derived compact images agree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y B : Scheme.{0}} {f : X ⟶ B} (T : TauCeti.Compactification f)
  (s : Y ⟶ X) [IsIso s] {p : Y ⟶ B} (w : s ≫ f = p) (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ

private def identityPullbackIso (Z : Scheme.{0}) : arithmeticPullback (𝟙 Z) M ≅ 𝟭 _ := by
  let e : openSite (𝟙 Z) ≅ 𝟭 Z.Etale := NatIso.ofComponents (fun V ↦
    MorphismProperty.Over.isoMk (Iso.refl V.left) (by
      change 𝟙 V.left ≫ V.hom = V.hom ≫ 𝟙 Z
      exact (Category.id_comp V.hom).trans (Category.comp_id V.hom).symm)) (fun a ↦ by
      apply (Scheme.Etale.forget Z ⋙ Over.forget Z).map_injective
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  exact arithmeticPullbackOpenRestriction M (𝟙 Z) ≪≫ Functor.sheafPushforwardContinuousId' e _ _

/-- A change of coordinates in the interior commutes with extension by zero into
the compactification transported by that same coordinate change. -/
@[no_expose] def compactInteriorIso (F : Sheaf X.smallEtaleTopology M) :
    (extensionByZero T.j Λ).obj F ≅
      (extensionByZero (T.precomp s w).j Λ).obj ((arithmeticPullback s M).obj F) := by
  have square : IsPullback s (s ≫ T.j) T.j (𝟙 T.Xbar) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  exact ((identityPullbackIso Λ T.Xbar).app _).symm ≪≫ (extensionByZeroArithmeticIso square Λ).app F

abbrev chartCompactImage (C : TauCeti.Compactification f) (Λ : Type) [CommRing Λ] :=
  relativeCompactImage C.p Λ C.j

abbrev chartCompactHigherImage (C : TauCeti.Compactification f) (Λ : Type) [CommRing Λ] (d : ℕ) :=
  extensionByZero C.j Λ ⋙ (EtaleBaseChange.push C.p Λ).rightDerived d

/-- Two sheaves have the same derived compact image and all the same compact
higher direct images on their common parameter base. -/
def compactLineAgreement {X Y B : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
    (V : TauCeti.Compactification p) (T : TauCeti.Compactification q)
    {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)) : Prop :=
  Nonempty ((chartCompactImage V Λ).obj F ≅ (chartCompactImage T Λ).obj G) ∧
    ∀ d, Nonempty ((chartCompactHigherImage V Λ d).obj F ≅ (chartCompactHigherImage T Λ d).obj G)

abbrev standardCompactLineProjection (C : Type) [CommRing C] : Spec (.of (Polynomial C)) ⟶ Spec (.of C) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : C →+* Polynomial C))

/-- Forget one free variable and retain all the remaining coordinates. -/
abbrev freePivotProjection (C : Type) [CommRing C] {f : ℕ} (i : Fin f) :
    Spec (.of (Poly C f)) ⟶ Spec (.of (MvPolynomial {j : Fin f // j≠i} C)) :=
  Spec.map (CommRingCat.ofHom ((freePivotEquiv (A:=C) i).symm.toRingHom.comp Polynomial.C))

end DimensionGrowth.EndpointOrthogonality
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist EtaleCompactSections MvPolynomial
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2)) {Λ : Type} [CommRing Λ] (ψ : AddChar k Λ) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "PivotRing" => MvPolynomial {j : Fin f // j≠i} (R)
local notation "π" => standardCompactLineProjection (PivotRing)
local notation "pivotMap" => freePivotProjection (R) i
local notation "L" => characterSheaf Polynomial.X (finiteEtale_fibre k (Polynomial (PivotRing)) Polynomial.X).1 ψ
local notation "F" => E.freeChartCharacter h l (U) Λ ψ


set_option maxHeartbeats 800000 in
/-- Integrating the pivot of the original endpoint phase over the remaining variables
is the full relative compact image of the normalized standard line over that same base.
This holds for the bounded-below derived image and in each individual degree. -/
theorem unitChart_compactLine [Nontrivial (R)] (T : TauCeti.Compactification (π)) :
    ∃ V : TauCeti.Compactification (pivotMap), compactLineAgreement (B := Spec (.of (PivotRing))) (p := (pivotMap)) (q := (π)) V T (F) (L) := by
  obtain ⟨e, coeff, _, ⟨sheafIso⟩⟩ := E.unitChart_characterPullback h l D ψ i
  let a : CommRingCat.of (Polynomial (PivotRing)) ⟶ CommRingCat.of (Poly (R) f) := CommRingCat.ofHom e.toRingHom
  let s := Spec.map a
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso s := inferInstanceAs (IsIso (Spec.map a))
  have w : s ≫ (π) = (pivotMap) := by
    dsimp only [s, standardCompactLineProjection, freePivotProjection]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext coeff))
  let V := T.precomp s w
  let c := compactInteriorIso T s w Λ (L) ≪≫ (extensionByZero V.j Λ).mapIso sheafIso
  exact ⟨V, ⟨(relativeImage T.p Λ).mapIso c.symm⟩,
    fun d ↦ ⟨((EtaleBaseChange.push T.p Λ).rightDerived d).mapIso c.symm⟩⟩

end DimensionGrowth.Endpoint
