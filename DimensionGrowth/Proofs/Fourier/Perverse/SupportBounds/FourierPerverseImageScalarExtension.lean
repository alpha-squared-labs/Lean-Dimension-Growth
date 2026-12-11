/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseLisseImagePrecision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageExtendScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageQuotientRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveTopCompactSupportNoConstantQuotient

/-! Change of coefficients for ordinary direct-image finiteness, including
the finite levels of the original Artin–Schreier character order. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R A : Type} [CommRing R] [CommRing A] [Finite R] [Finite A] (ρ : R →+* A)
local notation "D" C:arg f:arg => etaleModuleDirectImage.{0,0} C f

/-- Over a Noetherian scheme, restriction along any homomorphism of finite
commutative rings reflects constructibility. The counit of scalar extension
is epic because the forgetful functor is faithful. -/
theorem constructible_of_finiteScalarRestriction {Y : Scheme.{0}} [IsNoetherian Y]
    (G : EtaleModules.{0,0} A Y) (hc : IsConstructibleEtaleModule R ((etaleModuleRestrictScalars ρ Y).obj G)) :
    IsConstructibleEtaleModule A G := by
  let B := BigEtaleSite.containing Y
  have mem := BigEtaleSite.contains_containing Y
  let res := etaleModuleRestrictScalars ρ Y
  have : res.Faithful := ⟨fun h ↦ eq_of_etaleModuleRestrictScalars_map_eq ρ h⟩
  let C := IsConstructibleEtaleModule (X := Y) A
  have : C.IsSerreClass := constructibleSerre A Y
  apply C.prop_of_epi ((etaleModuleExtendScalarsAdj ρ Y).counit.app G)
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf A B mem _).mpr
    (isConstructibleEtaleModule_etaleModuleExtendScalars B (B.obj Y mem) ρ _
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf R B mem _).mp hc))

include ρ in
/-- Finiteness for all lisse R-modules in one degree transfers to all lisse
A-modules in the same degree. The map of finite rings need not be surjective. -/
theorem lisseImage_of_finiteScalarRestriction {X Y : Scheme.{0}} [IsNoetherian Y]
    (f : X ⟶ Y) (q : ℕ) (finite : ∀ L : EtaleModules.{0,0} R X,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R X.smallEtaleTopology L →
      IsConstructibleEtaleModule R (((D R f).rightDerived q).obj L))
    (L : EtaleModules.{0,0} A X) (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology L) :
    IsConstructibleEtaleModule A (((D A f).rightDerived q).obj L) := by
  apply constructible_of_finiteScalarRestriction ρ
  exact (IsConstructibleEtaleModule R).prop_of_iso
    (etaleModuleRightDerivedDirectImageRestrictScalarsIso ρ f L q).symm
    (finite _ (isFiniteTypeLocallyConstant_restrictScalars_of_finite ρ L loc))

/-- The scalar map from the dyadic prime-power ring to the original
character order quotient at the same precision. -/
def characterOrderLevelScalar {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (n : ℕ) : ZMod (2^n) →+* characterOrderLevel ι ψ n :=
  (orderLevelMap ι ψ n).comp (algebraMap (ZMod (2^n)) (Level k n))

/-- On a normal integral source, residue finiteness through q gives degree q
for every lisse module over the actual finite character-order level. -/
theorem characterOrderLevel_lisseImage_of_residue {k : Type} [Field k] [Fintype k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (a : ℕ) {X Y : Scheme.{0}} [IsIntegral X]
    [IsNormal X] [IsNoetherian Y] (f : X ⟶ Y) (q : ℕ)
    (res : ∀ r ≤ q, ∀ L : EtaleModules.{0,0} (ZMod 2) X,
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod 2) X.smallEtaleTopology L →
      IsConstructibleEtaleModule (ZMod 2) (((D (ZMod 2) f).rightDerived r).obj L))
    (L : EtaleModules.{0,0} (characterOrderLevel ι ψ (a+1)) X)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (characterOrderLevel ι ψ (a+1)) X.smallEtaleTopology L) :
    IsConstructibleEtaleModule (characterOrderLevel ι ψ (a+1))
      (((D (characterOrderLevel ι ψ (a+1)) f).rightDerived q).obj L) :=
  lisseImage_of_finiteScalarRestriction (characterOrderLevelScalar ι ψ (a+1)) f q
    (lisseImage_primePower_of_residueLisse 2 a f q res) L loc

end DimensionGrowth.Fourier
