/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryPhaseProjection
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderQuadraticSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiCoefficientTensorLift
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCoefficient
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPrecisionKernel
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteRingModuleUnderlyingAbelian

/-! Recover finite characteristic-two coefficient systems from binary
scalars, with the quadratic line carried through the scalar extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph KummerSign EtaleLinearHom EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
  SmallEtale.hasWeakSheafify_over_moduleCat_ring moduleCat_hasLimitsOfSize
  Deligne.smallEtaleModuleLift_preservesSheafification
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For finite rings the restriction of scalars detects finite local
constancy, since the underlying finite abelian sheaf is unchanged. -/
theorem finiteRestriction_reflectsLissity {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (ρ : R →+* S) (V : Scheme.{0}) (F : EtaleModules.{0,0} S V)
    (loc : IsFiniteTypeLocallyConstant R V.smallEtaleTopology ((etaleModuleRestrictScalars ρ V).obj F)) :
    IsFiniteTypeLocallyConstant S V.smallEtaleTopology F := by
  let J := V.smallEtaleTopology
  let G := (etaleModuleRestrictScalars ρ V).obj F
  have small : IsFiniteLocallyConstant J G := by
    constructor
    intro U
    obtain ⟨idx,W,g,cov,triv⟩ := loc U
    refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
    obtain ⟨M,fg,e⟩ := triv i
    have := (ModuleCat.isFG_iff M).mp fg
    exact ⟨M,Module.finite_of_finite R,e⟩
  have ab := isFiniteLocallyConstant_forget₂Module J R G small
  have full := (isFiniteLocallyConstant_moduleSheaf_iff_forget₂ J S F).mpr ab
  intro U
  obtain ⟨idx,W,g,cov,triv⟩ := full.exists_finite_cover U
  refine ⟨idx,W,g,cov,fun i ↦ ?_⟩
  obtain ⟨M,sm,e⟩ := triv i
  have : Finite M := sm
  exact ⟨M,(ModuleCat.isFG_iff _).mpr Module.Finite.of_finite,e⟩

section Sign
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] (ρ : R →+* S)
variable (u : A) (et : Algebra.Etale A (Cover u))
local notation "X₀" => Spec (.of A)
local notation "J" => (X₀).smallEtaleTopology
local notation "E" => ModuleCat.extendScalars.{0,0,0} ρ
local notation "W" => (Functor.whiskeringRight (X₀).Etaleᵒᵖ _ _).obj (E)
local notation "up" R:arg => sheafCompose (J) (ModuleCat.uliftFunctor.{1,0} R)

/-- Flatness alone suffices for the image of one minus the involution
to commute with extension of coefficients on the original small site. -/
def flatQuadraticSheafIso (flat : ρ.Flat) :
    (extendCoeff (X₀) ρ).obj (signSheaf u et R) ≅ signSheaf u et S := by
  have : PreservesFiniteLimits (E) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat
  let e := (extendFreeSectionsIso (A:=A) ρ).app (siteObject u et)
  have deckSq := (extendFreeSectionsIso (A:=A) ρ).hom.naturality (deck u et)
  have norm : e.hom ≫ signNorm u et S = (W).map (signNorm u et R) ≫ e.hom := by
    change e.hom ≫ (𝟙 _ - _) = (W).map (𝟙 _ - _) ≫ e.hom
    rw [Functor.map_sub,(W).map_id,Preadditive.comp_sub,Preadditive.sub_comp,Category.comp_id,Category.id_comp]
    exact congrArg (_ - ·) deckSq.symm
  let a := (PreservesImage.iso (W) (signNorm u et R)).symm ≪≫
    (im (C := (X₀).Etaleᵒᵖ ⥤ ModuleCat.{0} S)).mapIso (Arrow.isoMk' _ _ e e norm)
  exact extendSheafification ρ _ ≪≫ (presheafToSheaf (J) (ModuleCat.{0} S)).mapIso a

/-- The restricted quadratic sheaf is the original quadratic sheaf
tensored with the constant module of the coefficient extension. -/
def restrictedFiniteKummerIso (flat : ρ.Flat) :
    (etaleModuleRestrictScalars ρ (X₀)).obj (finiteKummerCoefficient u et S) ≅
      finiteKummerCoefficient u et R ⊗ (constantSheaf (J) (ModuleCat.{1} R)).obj
        ((ModuleCat.uliftFunctor.{1,0} R).obj ((ModuleCat.restrictScalars.{0} ρ).obj (ModuleCat.of S S))) := by
  let G := 𝟙_ (ModSheaf (X₀) S)
  let F := signSheaf u et R
  let r := restrictCoeff (X₀) ρ
  let M := 𝟙_ (ModuleCat.{0} S)
  let a := residualCoefficientTensorIso ρ (X₀) G F ≪≫ r.mapIso
    ((λ_ ((extendCoeff (X₀) ρ).obj F)) ≪≫ flatQuadraticSheafIso ρ u et flat)
  let pair := (up R).mapIso a.symm ≪≫ (liftedTensorCoefficientRight R F).app (r.obj G)
  let c := (up R).mapIso (r.mapIso (Sheaf.tensorUnitIsoConstantSheaf (J) (ModuleCat.{0} S)) ≪≫
    (constantCommuteCompose (J) (ModuleCat.restrictScalars.{0} ρ)).app M) ≪≫
    (constantCommuteCompose (J) (ModuleCat.uliftFunctor.{1,0} R)).app _
  exact pair ≪≫ β_ _ _ ≪≫ (Iso.refl _ ⊗ᵢ c)
end Sign

end DimensionGrowth.Fourier
