/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSpecialization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-! Base change of the direct image of the multiplier phase. The same
compactification over the original parameter scheme can be kept throughout. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R]
local notation "Mod" S:arg => EtaleModules.{0,0} R (Spec (.of S))
local notation "pr" S:arg => Spec.algebraMap S (Polynomial S)
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} R f

variable {F S A : Type} [Field F] [Fintype F] [CommRing S] [CommRing A] [Algebra F S] [Algebra F A]

def multiplierIntegrand (a b : S) (G : Mod S) (N : Mod (Polynomial F)) : Mod (Polynomial S) :=
  (pb (pr S)).obj G ⊗ (pb (multiplierPhaseMap (F := F) a b)).obj N

local notation "base" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "line" f:arg => Spec.map (CommRingCat.ofHom (mapRingHom (AlgHom.toRingHom f)))

omit [Fintype F] in
theorem multiplierLine_cartesian (f : S →ₐ[F] A) :
    IsPullback (line f) (pr A) (pr S) (base f) := by
  let := f.toRingHom.toAlgebra
  exact TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial S A

omit [Fintype F] in
def multiplierIntegrandPullback (f : S →ₐ[F] A) (a b : S) (G : Mod S) (N : Mod (Polynomial F)) :
    (pb (line f)).obj (multiplierIntegrand R a b G N) ≅
      multiplierIntegrand R (f a) (f b) ((pb (base f)).obj G) N := by
  let ep : (pb (line f)).obj ((pb (pr S)).obj G) ≅ (pb (pr A)).obj ((pb (base f)).obj G) :=
    ((etaleModuleInverseImageCompIso R (line f) (pr S)).app G).symm ≪≫
      eqToIso (by rw [(multiplierLine_cartesian f).w]) ≪≫
      (etaleModuleInverseImageCompIso R (pr A) (base f)).app G
  let et : (pb (line f)).obj ((pb (multiplierPhaseMap (F := F) a b)).obj N) ≅
      (pb (multiplierPhaseMap (F := F) (f a) (f b))).obj N :=
    ((etaleModuleInverseImageCompIso R (line f) _).app N).symm ≪≫ eqToIso (by rw [multiplierPhase_map])
  exact (Functor.Monoidal.μIso (pb (line f)) _ _).symm ≪≫ (ep ⊗ᵢ et)

def multiplierDirectImage (a b : S) (G : Mod S) (N : Mod (Polynomial F))
    (j : CompactificationOf (Over.mk (pr S))) (q : ℤ) : Mod S :=
  (DerivedCategory.Plus.homologyFunctor _ q).obj ((derivedLowerShriek.{0,0} (pr S) j R).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (multiplierIntegrand R a b G N)))

variable [Finite R]
/-- The restriction of the actual higher direct image may be computed
using any compactification of the multiplier line over the new base. -/
def multiplierDirectImageBaseChange (f : S →ₐ[F] A) (a b : S) (G : Mod S) (N : Mod (Polynomial F))
    (j : CompactificationOf (Over.mk (pr S))) (j' : CompactificationOf (Over.mk (pr A))) (q : ℤ) :
    (pb (base f)).obj (multiplierDirectImage R a b G N j q) ≅
      multiplierDirectImage R (f a) (f b) ((pb (base f)).obj G) N j' q := by
  let sq := multiplierLine_cartesian f
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj (multiplierIntegrand R a b G N)
  let D := derivedLowerShriek.{0,0} (pr S) j R
  let H := DerivedCategory.Plus.homologyFunctor (Mod A) q
  let K' := (etaleModuleDerivedInverseImagePlus.{0,0} R (line f)).obj K
  let fieldSquare := TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial F A
  have : LocallyOfFiniteType (affineLineStructureMap F) := locallyOfFiniteType_specPolynomial F
  have : LocallyOfFiniteType (pr A) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) fieldSquare this
  have := isIso_derivedLowerShriekBaseChange_app R sq j K (isTorsionPlus_of_finite R _ K)
  let cmp := (derivedLowerShriekCompactificationIso (pr A) (j.baseChange sq) j' R).app
    ⟨K', isTorsionPlus_of_finite R _ K'⟩
  let eK : K' ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj
      (multiplierIntegrand R (f a) (f b) ((pb (base f)).obj G) N) :=
    (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (pb (line f)) 0).app _ ≪≫
      (DerivedCategory.Plus.singleFunctor _ 0).mapIso (multiplierIntegrandPullback R f a b G N)
  exact etaleModuleInverseImageHomologyIso R (base f) (D.obj K) q ≪≫
    H.mapIso (asIso ((derivedLowerShriekBaseChange.{0,0} R sq j).app K) ≪≫ cmp ≪≫
      (derivedLowerShriek.{0,0} (pr A) j' R).mapIso eK)

end DimensionGrowth.BettiPhaseGraph
