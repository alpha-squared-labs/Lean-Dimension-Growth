/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotStratum
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactLineOpenParameters

/-! Transport compact cohomology of the restricted original coefficients to
a presentation of the same open subscheme by affine coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W U V X : Scheme.{0}} (e : W ≅ U) (a : U ⟶ V) (b : W ⟶ V)
    (fac : e.hom ≫ a = b) (j : U ⟶ X) [IsOpenImmersion j] (R : Type) [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pb" v:arg => arithmeticPullback v (M)
local notation "ext" v:arg => extensionByZero v R

/-- The compact diagram in any coordinates for the open. The isomorphism
is linear and natural in the original coefficient sheaf. -/
@[no_expose] def compactOpenCoordinates (d : ℕ) :
    pb a ⋙ fourierCompactModuleFunctor j R d ≅ pb b ⋙ fourierCompactModuleFunctor (e.hom ≫ j) R d := by
  let η := (extensionByZeroAdjunction (R := R) e.hom).counit
  have (F : ModSheaf U R) : IsIso (η.app F) := extensionByZeroCounit_isIso_of_boundary e.hom F
    (fun x hx ↦ (hx (e.hom.surjective x)).elim)
  have := NatIso.isIso_of_isIso_app η
  let back : (pb e.hom) ⋙ (ext e.hom) ≅ 𝟭 _ :=
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (M) e.hom) _ ≪≫ asIso η
  let comp : (pb a) ⋙ (pb e.hom) ≅ pb b :=
    (arithmeticPullbackComp (M) e.hom a).symm ≪≫ eqToIso (congrArg (fun v : W ⟶ V ↦ pb v) fac)
  let step : (pb a) ≅ ((pb a) ⋙ (pb e.hom)) ⋙ (ext e.hom) := Functor.isoWhiskerLeft (pb a) back.symm
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight step (ext j) ≪≫
    Functor.isoWhiskerLeft ((pb a) ⋙ (pb e.hom)) (compactOpenExtensionComp e.hom j R) ≪≫
    Functor.isoWhiskerRight comp (ext (e.hom ≫ j))) (fourierModuleCohomologyFunctor X R d)

end DimensionGrowth.EndpointOrthogonality
