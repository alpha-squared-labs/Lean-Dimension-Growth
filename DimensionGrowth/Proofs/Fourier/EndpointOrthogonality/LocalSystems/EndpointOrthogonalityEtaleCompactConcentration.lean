/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceDerivedTower

/-! A relative compact sheaf computation on an affine parameter scheme
restricts to any étale parameter scheme, including nonaffine opens. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X B S : Scheme.{0}} {f : X ⟶ B} (C : TauCeti.Compactification f) (j : S ⟶ B) [Etale j]
    (R : Type) [CommRing R]
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} R)
local notation "u" => pullback.fst f j
local notation "C₁" => C.baseChange j

/-- The entire compact higher-image functor commutes with étale restriction
of the parameter scheme in every degree, naturally in the coefficient sheaf. -/
@[no_expose] def etaleCompactHigherIso (d : ℕ) :
    chartCompactHigherImage C R d ⋙ pb j ≅ pb (u) ⋙ chartCompactHigherImage (C₁) R d :=
  Functor.isoWhiskerLeft (extensionByZero C.j R) (etaleParameterHigherIso (IsPullback.of_hasPullback C.p j).flip R d) ≪≫
    Functor.isoWhiskerRight (extensionByZeroArithmeticIso (C.isPullback_baseChange j) R) ((push (pullback.snd C.p j) R).rightDerived d)

variable {J : Type} [SmallCategory J] (T : J ⥤ ModSheaf X R) (G : J ⥤ ModSheaf B R) (n : ℕ)
    (top : T ⋙ chartCompactHigherImage C R n ≅ G)
    (off : ∀ d, d ≠ n → IsZero (T ⋙ chartCompactHigherImage C R d))

/-- A concentrated integral coefficient diagram, with its original precision
maps, stays concentrated and has the restricted top sheaf on any étale base. -/
@[no_expose] def etaleCompactConcentration :
    (T ⋙ pb (u)) ⋙ chartCompactImage (C₁) R ≅ (G ⋙ pb j) ⋙
      DerivedCategory.Plus.singleFunctor (ModSheaf S R) (n : ℤ) := by
  let F := T ⋙ pb (u)
  let target := G ⋙ pb j
  let cmp (d : ℕ) : F ⋙ chartCompactHigherImage (C₁) R d ≅ (T ⋙ chartCompactHigherImage C R d) ⋙ pb j :=
    Functor.isoWhiskerLeft T (etaleCompactHigherIso C j R d).symm
  let on : F ⋙ chartCompactHigherImage (C₁) R n ≅ target := cmp n ≪≫ Functor.isoWhiskerRight top (pb j)
  have other (d : ℕ) (hd : d ≠ n) : IsZero (F ⋙ chartCompactHigherImage (C₁) R d) := by
    apply (Functor.isZero_iff _).mpr
    intro a
    have := EtaleNearbyCycles.pullback_finiteLimits (R := R) j
    have : (pb j).Additive := (pb j).additive_of_preserves_binary_products
    exact ((pb j).map_isZero (((Functor.isZero_iff _).mp (off d hd)) a)).of_iso ((cmp d).app a)
  exact compactDiagram_single (C₁) R F n target on other

end DimensionGrowth.EndpointOrthogonality
