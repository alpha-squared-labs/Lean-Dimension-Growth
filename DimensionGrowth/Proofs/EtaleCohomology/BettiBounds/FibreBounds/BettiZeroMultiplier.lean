/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationMultiplier
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible

/-! The single-multiplier calculation on the vanishing locus in Katz, Lemma 13.
Over a base on which the equation vanishes, the phase factors through the
base. The compact direct image is concentrated in degree two; for locally
free coefficients its degree-two sheaf is the original coefficient tensored
with the pullback of the top compact direct image of the affine line. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F S : Type} [CommRing F] [CommRing S] [Algebra F S]

def multiplierConstantMap (b : S) : Spec (.of S) ⟶ Spec (.of F[X]) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap F S) b))

theorem multiplierPhase_zeroSlope (b : S) :
    multiplierPhaseMap (F := F) 0 b = Spec.algebraMap S S[X] ≫ multiplierConstantMap (F := F) b := by
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x <;> simp [CommRingCat.hom_comp]

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L S]
    (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))

local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "pr" => Spec.algebraMap S S[X]
local notation "T" b:arg => multiplierConstantMap (F := L) b
local notation "baseTwist" b:arg => (pb (T b)).obj (ASₙ)
local notation "lineTwist" b:arg => (pb (multiplierPhaseMap (F := L) 0 b)).obj (ASₙ)
local notation "sq" => TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial L S

def zeroMultiplierSheafIso (b : S) (G : EtaleModules.{0,0} (Rₙ) (Spec (.of S))) :
    (pb (pr)).obj G ⊗ lineTwist b ≅ (pb (pr)).obj (G ⊗ baseTwist b) := by
  rw [multiplierPhase_zeroSlope]
  exact (Iso.refl _ ⊗ᵢ (etaleModuleInverseImageCompIso (Rₙ) (pr) (T b)).app (ASₙ)) ≪≫
    Functor.Monoidal.μIso (pb (pr)) G (baseTwist b)

variable (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor _ i
local notation "I₀" => DerivedCategory.Plus.singleFunctor _ 0
local notation "shr" => derivedLowerShriek.{0,0} (pr) (j.baseChange (sq)) (Rₙ)

/-- At zero slope there is no compact direct image in degrees other than two. -/
theorem zeroMultiplier_compact_concentrated (odd : ringChar k ≠ 2)
    (b : S) (G : EtaleModules.{0,0} (Rₙ) (Spec (.of S))) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    (i : ℤ) (hi : i ≠ 2) :
    IsZero ((H i).obj ((shr).obj ((I₀).obj ((pb (pr)).obj G ⊗ lineTwist b)))) := by
  have free := isLocallyFreeEtaleModule_tensor (Rₙ) hG (isLocallyFreeEtaleModule_inverseImage (Rₙ) (T b)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o))
  have van := isZero_homology_derivedLowerShriek_inverseImage_affineLine L (Rₙ)
    (orderTraceLevel_cardUnit ι ψ L n odd) j _ (sq) _ (finite_globalSections_inverseImage_of_isConstructible (Rₙ)
      (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (Rₙ) free)) i hi
  exact van.of_iso ((H i).mapIso ((shr).mapIso ((I₀).mapIso (zeroMultiplierSheafIso ι ψ L n B o b G))))

/-- In the surviving degree the factor is pulled back from the finite
field, independently of the equation and of the remaining phase. -/
theorem zeroMultiplier_compact_two (b : S) (G : EtaleModules.{0,0} (Rₙ) (Spec (.of S)))
    (hG : IsLocallyFreeEtaleModule (Rₙ) G) :
    Nonempty ((H 2).obj ((shr).obj ((I₀).obj ((pb (pr)).obj G ⊗ lineTwist b))) ≅
      (pb (Spec.algebraMap L S)).obj ((H 2).obj ((derivedLowerShriek.{0,0} (affineLineStructureMap L) j (Rₙ)).obj
        ((I₀).obj (𝟙_ (EtaleModules.{0,0} (Rₙ) (Spec (.of (Polynomial L)))))))) ⊗ (G ⊗ baseTwist b)) := by
  have free := isLocallyFreeEtaleModule_tensor (Rₙ) hG (isLocallyFreeEtaleModule_inverseImage (Rₙ) (T b)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o))
  obtain ⟨e⟩ := nonempty_homology_derivedLowerShriek_inverseImage_affineLine_iso (Rₙ) L j _ (sq) _ free 2
  exact ⟨(H 2).mapIso ((shr).mapIso ((I₀).mapIso (zeroMultiplierSheafIso ι ψ L n B o b G))) ≪≫ e⟩

end DimensionGrowth.BettiPhaseGraph
