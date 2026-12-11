/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteParameterClosedShift
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! Composition on the coefficient universe of the incidence chart. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y Z : Scheme.{0}} (p : X ⟶ Y) (q : Y ⟶ Z) (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "Sh" W:arg => CategoryTheory.Sheaf (Scheme.smallEtaleTopology W) (ModuleCat.{0} Λ)
local notation "pf" u:arg => EtaleBaseChange.push u Λ
local notation "E" u:arg => extensionByZero u Λ

/-- Extending through two successive open immersions gives extension by zero through their composite. -/
@[no_expose] def compactOpenExtensionComp [IsOpenImmersion p] [IsOpenImmersion q] :
    (E p) ⋙ (E q) ≅ (E (p ≫ q)) := by
  let r := Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction M q).symm _ ≪≫
    Functor.isoWhiskerLeft _ (arithmeticPullbackOpenRestriction M p).symm ≪≫
    (arithmeticPullbackComp M p q).symm ≪≫ arithmeticPullbackOpenRestriction M (p ≫ q)
  exact (((extensionByZeroAdjunction p).comp (extensionByZeroAdjunction q)).ofNatIsoRight r).leftAdjointUniq
    (extensionByZeroAdjunction (p ≫ q))

/-- Leray for the small coefficient modules of the actual input sheaves. -/
@[no_expose] def compactParameterDerivedComp :
    (pf (p ≫ q)).rightDerivedFunctorPlus ≅
      (pf p).rightDerivedFunctorPlus ⋙ (pf q).rightDerivedFunctorPlus := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R := Λ) p
  have : (pf p).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((etaleBaseChange p).sheafAdjunctionContinuous M Y.smallEtaleTopology X.smallEtaleTopology)
  exact Stacks.EtaleCohomology.rightDerivedFunctorPlusCompIsoOfIso (pf p) (pf q) (pf (p ≫ q))
    (thickeningPushComp Λ p q (p ≫ q) rfl)

/-- Concentration degrees add on the composite morphism. -/
@[no_expose] def compactParameterCompositeShift (F : Sh X) (G : Sh Y) (L : Sh Z) (n b : ℕ)
    (first : (relativeImage p Λ).obj F ≅ (DerivedCategory.Plus.singleFunctor (Sh Y) n).obj G)
    (next : (relativeImage q Λ).obj G ≅ (DerivedCategory.Plus.singleFunctor (Sh Z) b).obj L) :
    (relativeImage (p ≫ q) Λ).obj F ≅ (DerivedCategory.Plus.singleFunctor (Sh Z) (b+n : ℕ)).obj L := by
  let T := (pf q).rightDerivedFunctorPlus
  let e := ((DerivedCategory.Plus.singleFunctors (Sh Y)).shiftIso (-(n : ℤ)) n 0 (by omega)).app G
  let f := ((DerivedCategory.Plus.singleFunctors (Sh Z)).shiftIso (-(n : ℤ)) (b+n : ℕ) b (by omega)).app L
  exact (compactParameterDerivedComp p q Λ).app _ ≪≫ T.mapIso (first ≪≫ e.symm) ≪≫
    (T.commShiftIso (-(n : ℤ))).app _ ≪≫ (shiftFunctor _ (-(n : ℤ))).mapIso next ≪≫ f

end DimensionGrowth.EndpointOrthogonality
