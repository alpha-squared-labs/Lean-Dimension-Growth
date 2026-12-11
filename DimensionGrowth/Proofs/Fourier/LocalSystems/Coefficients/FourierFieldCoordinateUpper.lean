/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldBoundedTransform
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricUpperSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockVector

/-! The geometric coordinate integral uses the same polynomial pairing
as the clean block integral over a countable field extension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "π" => fourierVectorBase Ω m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "z" => (blockVector_planeIso Ω m).hom
local notation "b" => blockProjection Ω m
local notation "a" => Spec.map (CommRingCat.ofHom (blockInput k Ω m).toRingHom)
local notation "line" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
local notation "μ" => fourierVectorPairing Ω m ≫ (line)
local notation "ev" K:arg => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) (blockPair Ω m)).toRingHom)

private theorem fieldBlock_pairing : (z) ≫ (μ) = (ev k) := by
  rw [← Category.assoc,blockVector_pairing,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    change Polynomial.aeval (R := Ω) _ (Polynomial.map (algebraMap k Ω) (Polynomial.C c)) =
      Polynomial.aeval (R := k) _ (Polynomial.C c)
    rw [Polynomial.map_C,Polynomial.aeval_C,Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply k Ω _ c).symm
  · change Polynomial.aeval (R := Ω) _ (Polynomial.map (algebraMap k Ω) Polynomial.X) =
      Polynomial.aeval (R := k) _ Polynomial.X
    rw [Polynomial.map_X,Polynomial.aeval_X,Polynomial.aeval_X]

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "K" => fieldVectorPairingKernel k Ω m Λ ψ B o
local notation "flat" => fieldVectorPairingKernel_exact k Ω m Λ ψ B o
local notation "G" => blockIntegrand k Ω m Λ ψ B o
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))

/-- The actual coordinate integrand restricted to the polynomial product
agrees with the block integrand for any input over the larger field. -/
def fieldBlock_integrandIso (M : D) :
    (P (z)).obj ((etaleModuleDerivedTensorRight Λ (K) (flat)).obj ((P (p₁)).obj M)) ≅ (G).obj M := by
  have ex := isExactTensorRight_of_isLocallyFreeEtaleModule
    (isLocallyFreeEtaleModule_inverseImage Λ (z) (fieldVectorPairingKernel_locallyFree k Ω m Λ ψ B o))
  let phase : (I (z)).obj (K) ≅ (I (ev k)).obj (L) :=
    ((etaleModuleInverseImageCompIso Λ (z) (μ)).app (L)).symm ≪≫ eqToIso (by rw [fieldBlock_pairing])
  let input : (P (z)).obj ((P (p₁)).obj M) ≅ (P (a)).obj M :=
    ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (z) (p₁)).app M).symm ≪≫
      eqToIso (congrArg (fun f ↦ (P f).obj M) (blockVector_input Ω m))
  exact (etaleModuleDerivedInverseImageTensorRightIso Λ (z) (K) (flat) ex).app _ ≪≫
    (etaleModuleDerivedTensorRightIsoOfIso Λ phase ex (affineFourierPhase_exact k Λ ψ B o (blockPair Ω m))).app _ ≪≫
    (affineFourierTwist k Λ ψ B o (blockPair Ω m)).mapIso input

local notation "F" j:arg => fieldCoordinateFourier k Ω m Λ ψ B o j

/-- Every signed upper support bound is preserved by the coordinate Fourier
integral on all bounded inputs over a countable extension, including the
algebraic closure of the original finite field. -/
theorem fieldCoordinate_upperSupport [Countable Ω] (unit : IsUnit (Fintype.card k : Λ)) (sum : ∑ c : k, ψ c = 0)
    (j : CompactificationOf (Over.mk (π))) (M : D) (l t : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h))
    (upper : etaleUpperSupport Ω Λ (π) M t) : etaleUpperSupport Ω Λ (π) ((F j).obj M) t := by
  let c := j.baseChange (IsPullback.of_hasPullback (π) (π))
  have s : IsPullback (z) (b) (p₂) (𝟙 (V)) := IsPullback.of_horiz_isIso
    ⟨by simpa only [Category.comp_id,blockProjection] using blockVector_frequency Ω m⟩
  let Q := (etaleModuleDerivedTensorRight Λ (K) (flat)).obj ((P (p₁)).obj M)
  let v := (derivedLowerShriek.{0,0} (p₂) c Λ).obj Q
  let cmp := ((etaleModuleDerivedInverseImagePlusIdIso Λ (V)).app v).symm ≪≫
    (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ s c)).app Q ≪≫
    (derivedLowerShriek.{0,0} (b) (c.baseChange s) Λ).mapIso (fieldBlock_integrandIso k Ω m Λ ψ B o M)
  let e := (shiftFunctor _ (m:ℤ)).mapIso cmp
  have bound := relativeVector_upperSupport k Ω m Λ ψ B o unit sum (c.baseChange s) M l t h lo hi upper
  intro i g n hn high
  let stalk := etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb g.hom
  exact (bound i g n hn high).of_iso (stalk.mapIso ((DerivedCategory.Plus.homologyFunctor _ i).mapIso e))

end DimensionGrowth.Fourier
