/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedFirstPrecision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCoefficient
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange

/-! The first-precision signed coefficient is a fixed locally free line
over the finite character ring, independent of the additive phase. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier EtaleLinearHom KummerSign
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section CoefficientLine
variable {R S : Type} [CommRing R] [CommRing S] (q : R →+* S) {A : Type} [CommRing A] [Nontrivial A]
    (u : A) (et : Algebra.Etale A (Cover u))
local notation "V₀" => Spec (.of A)
local notation "J" Z:arg => Scheme.smallEtaleTopology Z

/-- Reduction of the integral sign is étale locally free of rank one even
when the residual coefficient ring has characteristic two. -/
theorem residualSign_locallyFree (K : Type) [Field K] [IsAlgClosed K] [Algebra K A]
    (two : IsUnit (2:K)) (unit : IsUnit u) :
    IsLocallyFreeEtaleModule S ((sheafCompose (J (V₀)) (ModuleCat.uliftFunctor.{1,0} S)).obj
      ((extendCoeff (V₀) q).obj (signSheaf u et R))) := by
  apply liftedLine_locallyFree
  let V := siteObject u et
  have twoA : IsUnit (2:A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let b := (cover_finiteEtale u unit twoA).2.some
  have : Module.Finite A (Cover u) := Module.Finite.of_basis b
  have : Surjective V.hom := ⟨Algebra.IsIntegral.comap_surjective A (Cover u)⟩
  apply locallyConstant_of_etaleCover V.hom
  let E := extendCoeff V.left q
  let e := signSheaf_onCover K two u et R unit ≪≫ Sheaf.tensorUnitIsoConstantSheaf (J V.left) (ModuleCat.{0} R)
  let E₀ := ModuleCat.extendScalars.{0,0,0} q
  let M := 𝟙_ (ModuleCat.{0} R)
  let c := extendSheafification (X := V.left) q ((Functor.const _).obj M) ≪≫
    (presheafToSheaf (J V.left) (ModuleCat.{0} S)).mapIso ((Functor.compConstIso _ E₀).symm.app M)
  let iso := (extendCoeffPullbackIso V.hom q).app (signSheaf u et R) ≪≫ E.mapIso e ≪≫
    c ≪≫
    (constantSheaf (J V.left) (ModuleCat.{0} S)).mapIso (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0,0,0} q)).symm
  exact (Sheaf.isLocallyConstantIn_constantSheaf (P := fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S))
    ⟨Iso.refl _⟩).of_iso iso.symm

end CoefficientLine

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r u : A) (et : Algebra.Etale A (Cover u))
    {Y : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion j] (d : ℕ)
local notation "V₀" => Spec (CommRingCat.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => characterOrderLevel ι ψ 1
local notation "ρ" => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1)
local notation "N" => (extendCoeff (V₀) (ρ)).obj (signSheaf u et (O))
local notation "G" => ArtinSchreierTwist.characterSheaf r (ArtinSchreierTwist.finiteEtale_fibre k A r).1
  (orderTraceCharacterLevel ι ψ k 1)

/-- The rational signed rank is detected by compact cohomology over the
finite coefficient ring with the reduced sign tensored into the original
Artin–Schreier character sheaf. -/
theorem compactSignedRank_finiteResidual (odd : ringChar k ≠ 2) (K : Type) [Field K] [IsAlgClosed K]
    [Algebra K A] (two : IsUnit (2:K)) (unit : IsUnit u)
    (live : compactTowerRank j (signedTower (k := k) r u et) ι ψ d ≠ 0) :
    ¬ IsZero ((fourierCompactModuleFunctor j (Λ) d).obj ((G) ⊗ (N))) := by
  intro zero
  apply compactSignedRank_firstPrecision ι ψ r u et j d odd K two unit live
  apply ((ModuleCat.restrictScalars.{0} (ρ)).map_isZero zero).of_iso
  exact (fourierCompactModuleFunctor j (O) d).mapIso
    (residualCoefficientTensorIso (ρ) (Spec (.of A)) (G) (signSheaf u et (O))) ≪≫
    ((compactRestrictionNatIso (ρ) j d).app _).symm

end DimensionGrowth.Fourier
