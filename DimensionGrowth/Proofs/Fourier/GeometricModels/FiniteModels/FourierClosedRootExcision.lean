/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedBoundaryCoefficients

/-! In the final localization triangle on the phase line, the closed
term is the pullback of the actual signed compact complex. Compact base
change compares it to the binary boundary cells on the same roots. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A Λ : Type} [CommRing A] [CommRing Λ] [Finite Λ]
  (ρ : ZMod 2 →+* Λ) (u : A) (et : Algebra.Etale A (KummerSign.Cover u))
  {W T X Z : Scheme.{0}} (t : W ⟶ Spec (.of A)) (g : W ⟶ X)
  [LocallyOfFiniteType g] [IsSeparated g] [QuasiCompact g] (j : CompactificationOf (Over.mk g))
  (v : Z ⟶ X) (w : T ⟶ W) (f : T ⟶ Z) (sq : IsPullback w f g v)
  (L : EtaleModules.{0,0} Λ X) (free : IsLocallyFreeEtaleModule Λ L)

local notation "I" R:arg a:arg => etaleModuleInverseImage.{0,0} R a
local notation "sgn" R:arg a:arg => (I R a).obj (finiteKummerCoefficient u et R)
local notation "M" => (sgn Λ t) ⊗ (I Λ g).obj L
local notation "K" => (derivedLowerShriek.{0,0} g j Λ).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj (M))
local notation "binary" i:arg => IsFiniteTypeLocallyConstant (ZMod 2) Z.smallEtaleTopology
  (PhasePair.relativeCompactCohomology (ZMod 2) f (j.baseChange sq) (sgn (ZMod 2) (w ≫ t)) i)

include ρ free in
/-- On the boundary, the cohomology of the inverse image of the
ambient signed compact push is lisse in the very same degree as the
actual binary compact cohomology of the boundary pullback cell. -/
theorem restrictedSignedProjection_lisse_of_rootBinary (i : ℤ) (input : binary i) :
    IsFiniteTypeLocallyConstant Λ Z.smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj ((I Λ v).mapDerivedCategoryPlus.obj (K))) := by
  let F := finiteKummerCoefficient u et Λ
  let D := (sgn Λ t) ⊗ (I Λ g).obj L
  let N := (I Λ v).obj L
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} f (j.baseChange sq) Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ i
  let e : (I Λ w).obj D ≅ (sgn Λ (w ≫ t)) ⊗ (I Λ f).obj N :=
    (Functor.Monoidal.μIso (I Λ w) _ _).symm ≪≫
      ((etaleModuleInverseImageCompObjIso Λ w t F).symm ⊗ᵢ
        ((etaleModuleInverseImageCompObjIso Λ w g L).symm ≪≫
          eqToIso (congrArg (fun k ↦ (I Λ k).obj L) sq.w) ≪≫ etaleModuleInverseImageCompObjIso Λ f v L))
  apply isFiniteTypeLocallyConstant_congr _ Λ (etaleModuleInverseImageHomologyIso Λ v (K) i)
  apply isFiniteTypeLocallyConstant_congr _ Λ (PhasePair.relativeCompactBaseChangeIso Λ j sq D i)
  apply isFiniteTypeLocallyConstant_congr _ Λ (H.mapIso e.symm)
  exact relativeCompactLisse_tensorOfBase Λ f _ _ N (isLocallyFreeEtaleModule_inverseImage Λ v free) i
    (finiteKummerCompact_lisse_of_binary ρ u et (w ≫ t) f _ i input)

variable {U S : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z] [CompactSpace S] [QuasiSeparatedSpace S]
  (p : X ⟶ S) [QuasiCompact p] (C : CompactificationOf (Over.mk p)) (o : U ⟶ X) [IsOpenImmersion o]
  [IsClosedImmersion v] [IsFinite (v ≫ p)] [Etale (v ≫ p)] (outside : Set.range o.base = (Set.range v.base)ᶜ)
local notation "op" i:arg => IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
  ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} (o ≫ p) (C.restrictOpen o) Λ).obj
    ((etaleModuleRestriction.{0,0} Λ o).mapDerivedCategoryPlus.obj (K))))

include ρ free outside in
/-- The integral of the projected signed cell is lisse from the two
indicated open-curve cohomology sheaves and the two untwisted binary
root sheaves. The finite étale boundary and its connecting maps are
those of the original phase-line localization triangle. -/
theorem signedResidualIntegral_of_openAndBinaryRoots [IsNoetherianRing Λ] (i : ℤ)
    (left : binary (i-1)) (right : binary i) (openI : op i) (openN : op (i+1)) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} p C Λ).obj (K))) := by
  have closed (a : ℤ) (on : binary a) :=
    residualBoundary_finiteEtale Λ (v ≫ p) (C.restrictClosed v) _ a
      (restrictedSignedProjection_lisse_of_rootBinary ρ u et t g j v w f sq L free a on)
  exact residualIntegral_of_openClosed Λ p C o v outside (K) i (closed _ left) openI (closed _ right) openN

end DimensionGrowth.Fourier
