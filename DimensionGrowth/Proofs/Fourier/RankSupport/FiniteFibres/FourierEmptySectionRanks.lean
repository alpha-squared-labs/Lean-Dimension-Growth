/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricSectionRankTests
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierEmptyTower

/-! A cartesian parameter section with empty scheme fibre contributes
zero in every degree to the actual signed compact direct image. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

/-- Compact order rank of an arbitrary coefficient diagram on an empty
scheme, for every integer cohomological degree and every character. -/
theorem emptyCompactOrderRank {V : Scheme.{0}} [IsEmpty V] {K : Type} [Field K] (q : V ⟶ Spec (.of K))
    (J : CompactificationOf (Over.mk q)) (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) V) (i : ℤ) :
    multiplierCompactOrderRank ι ψ q J i T = 0 := by
  let H := (single) ⋙ compactlySupportedCohomologyGroup.{0,0} K q J (O) i
  have : H.PreservesZeroMorphisms := by dsimp [H]; infer_instance
  have z : IsZero (T ⋙ H) := (Functor.isZero_iff _).mpr fun n ↦ H.map_isZero (emptyPhaseSite_zero (O) V (T.obj n))
  have zero := (ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).map_isZero ((limit.isLimit (T ⋙ H)).isZero_pt z)
  change Module.finrank ↥(characterCoefficientField ι ψ) ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).obj (limit (T ⋙ H))) = 0
  let : Subsingleton ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).obj (limit (T ⋙ H))) := ModuleCat.isZero_iff_subsingleton.mp zero
  exact Module.finrank_zero_of_subsingleton

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r u : A) (et : Algebra.Etale A (Cover u))
    (B : BigEtaleSite.{0}) (Y : B.Scheme) (π : Spec (.of A) ⟶ Y.obj)
    [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] (j : CompactificationOf (Over.mk π))

/-- Empty point fibres require no inhabited constructible phase models. -/
theorem signedDirectImagePointRank_empty (z : GeometricPoint Y.obj) [IsEmpty (pullback π z.hom : Scheme.{0})]
    (jz : CompactificationOf (Over.mk (𝟙 (Spec (.of z.residueField))))) (i : ℤ) :
    signedDirectImageSectionRank ι ψ r u et π j z.hom (𝟙 _) jz i = 0 :=
  (signedDirectImagePointRank_eq_geometricFibre ι u et r B Y π j ψ z jz i).trans
    (emptyCompactOrderRank ι ψ (pullback.snd π z.hom) (j.baseChange (IsPullback.of_hasPullback π z.hom)) _ i)

end DimensionGrowth.Fourier
