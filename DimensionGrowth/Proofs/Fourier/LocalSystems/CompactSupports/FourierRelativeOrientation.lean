/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionTwist
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.Algebra.Homology.DerivedCategory.PlusTwoDegreeTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne

/-! Compact integration of a locally free coefficient sheaf over a Cartesian
affine line, keeping its arithmetic orientation line and cohomological degree. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
local notation "line" => affineLineStructureMap k
local notation "Sh" X => EtaleModules.{0,0} Λ X

/-- The actual top arithmetic compact cohomology sheaf of the constant affine
line, before any choice of generator. -/
@[expose] def affineOrientation (jl : CompactificationOf (Over.mk (affineLineStructureMap k))) :
    Sh (Spec (.of k)) :=
  (DerivedCategory.Plus.homologyFunctor _ 2).obj ((derivedLowerShriek.{0,0} (line) jl Λ).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (𝟙_ (Sh (Spec (.of (Polynomial k)))))))

/-- Compact integration on the relative affine line yields a single sheaf
in degree two, tensored with the arithmetic orientation pulled back to the base. -/
theorem relativeLine_orientation (unit : IsUnit (Fintype.card k : Λ))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k))) {W V : Scheme.{0}}
    (base : W ⟶ Spec (.of k)) (t : V ⟶ Spec (.of (Polynomial k))) (p : V ⟶ W)
    (sq : IsPullback t p (line) base) (M : Sh W) (lisse : IsLocallyFreeEtaleModule Λ M) :
    Nonempty ((derivedLowerShriek.{0,0} p (jl.baseChange sq) Λ).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0,0} Λ p).obj M)) ≅
      (DerivedCategory.Plus.singleFunctor _ 2).obj
        ((etaleModuleInverseImage.{0,0} Λ base).obj (affineOrientation k Λ jl) ⊗ M)) := by
  let K := (derivedLowerShriek.{0,0} p (jl.baseChange sq) Λ).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleModuleInverseImage.{0,0} Λ p).obj M))
  have fibres := finite_globalSections_inverseImage_of_isConstructible Λ
    (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule Λ lisse)
  have van := isZero_homology_derivedLowerShriek_inverseImage_affineLine k Λ unit jl base sq M fibres
  have : K.IsGE 2 := (DerivedCategory.Plus.isGE_iff ..).mpr fun q h ↦ van q (by omega)
  have : K.IsLE 2 := (DerivedCategory.Plus.isLE_iff ..).mpr fun q h ↦ van q (by omega)
  obtain ⟨N,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE K 2
  obtain ⟨u⟩ := nonempty_homology_derivedLowerShriek_inverseImage_affineLine_iso Λ k jl base sq M lisse 2
  exact ⟨e ≪≫ (DerivedCategory.Plus.singleFunctor _ 2).mapIso
    ((Stacks.DerivedCategoryPlus.homologySingleFunctorIso 2 N).symm ≪≫
      (DerivedCategory.Plus.homologyFunctor _ 2).mapIso e.symm ≪≫ u)⟩

end DimensionGrowth.Fourier
