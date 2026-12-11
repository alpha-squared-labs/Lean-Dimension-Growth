/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualBoundaryIntegral
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualPhaseProjection

/-! Compact push of the actual signed coefficient on finite étale phase roots.
The binary hypothesis concerns only the untwisted compact cohomology of the
pulled-back cell. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A Λ : Type} [CommRing A] [CommRing Λ] [Finite Λ]
  (ρ : ZMod 2 →+* Λ) (u : A) (et : Algebra.Etale A (KummerSign.Cover u))
  {W Z S : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z] [CompactSpace S] [QuasiSeparatedSpace S]
  (t : W ⟶ Spec (.of A)) (f : W ⟶ Z) (J : CompactificationOf (Over.mk f))
  (b : Z ⟶ S) [IsFinite b] [Etale b] (C : CompactificationOf (Over.mk b))
  (L : EtaleModules.{0,0} Λ Z) (free : IsLocallyFreeEtaleModule Λ L)

local notation "I" R:arg a:arg => etaleModuleInverseImage.{0,0} R a
local notation "sign" R:arg => (I R t).obj (finiteKummerCoefficient u et R)
local notation "K" => ((DerivedCategory.Plus.singleFunctor _ 0).obj ((sign Λ) ⊗ (I Λ f).obj L))
local notation "shr" x:arg j:arg => derivedLowerShriek.{0,0} x j Λ

include ρ free
/-- On a finite étale boundary, change the prime binary field to any
finite algebra over it, tensor with any locally free coefficient on the
boundary (in particular the restricted Artin–Schreier line), and push
to the original parameter scheme. All three steps use the same degree. -/
theorem finiteEtale_signedBoundaryLisse_of_binary (i : ℤ)
    (binary : IsFiniteTypeLocallyConstant (ZMod 2) Z.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (ZMod 2) f J (sign (ZMod 2)) i)) :
    IsFiniteTypeLocallyConstant Λ S.smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj ((shr b C).obj ((shr f J).obj (K)))) :=
  residualBoundary_finiteEtale Λ b C _ i (relativeCompactLisse_tensorOfBase Λ f J _ L free i
    (finiteKummerCompact_lisse_of_binary ρ u et t f J i binary))

end DimensionGrowth.Fourier
