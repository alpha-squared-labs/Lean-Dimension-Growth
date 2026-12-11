/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilAffineExcision
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform

/-! The finite-order affine phase complex is the compact integral on the
parameter line of the ordinary proper direct image twisted by the character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Proper
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (N : EtaleModules.{0,0} Λ Y) (hN : IsLocallyFreeEtaleModule Λ N)
local notation "single" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0
local notation "pb" => etaleModuleInverseImage.{0,0} Λ f
local notation "shr" => derivedLowerShriek.{0,0} f (CompactificationOf.ofProper f) Λ
local notation "tensor" => etaleModuleDerivedTensorRight Λ N (isExactTensorRight_of_isLocallyFreeEtaleModule hN)

def properCharacterProjection :
    (shr).obj ((single).obj ((pb).obj N)) ≅
      (tensor).obj ((etaleModuleDerivedDirectImage.{0,0} Λ f).obj ((single).obj (𝟙_ _))) := by
  let T := MonoidalCategory.tensorRight ((pb).obj N)
  have hf := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_inverseImage f N hN
  have := hf.1
  have := hf.2.1
  have := hf.2.2
  let proj := (derivedLowerShriekProjectionIso f (CompactificationOf.ofProper f) N hN).app ((single).obj (𝟙_ _))
  let unit := (single).mapIso (λ_ ((pb).obj N)).symm ≪≫
    ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle T 0).app (𝟙_ _)).symm
  exact (shr).mapIso unit ≪≫ proj ≪≫ (tensor).mapIso ((derivedLowerShriekOfProperIso Λ f).app _)
end Proper

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {n : ℕ}
    (Q F : Poly K (n+1)) (v : Vec K n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" => quadricCubic Q F v hq hf
local notation "f" => (P).projection
local notation "jU" => affineChartOpenImmersion Q F v hq hf
local notation "g" => Spec.algebraMap K (Polynomial K)
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "phase" => Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (affineChartIdeal Q F)).comp
  (Polynomial.eval₂RingHom MvPolynomial.C (linForm v))))
local notation "Rₘ" => characterOrderLevel ι ψ m
local notation "AS" => affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o
local notation "pb" z:arg => etaleModuleInverseImage.{0,0} (Rₘ) z
local notation "N" => (pb (u)).obj (AS)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "shr" a:arg j:arg => derivedLowerShriek.{0,0} a j (Rₘ)

theorem parameterCharacter_lisse : IsLocallyFreeEtaleModule (Rₘ) (N) :=
  isLocallyFreeEtaleModule_inverseImage (Rₘ) (u) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o)

local notation "tens" => etaleModuleDerivedTensorRight (Rₘ) (N)
  (isExactTensorRight_of_isLocallyFreeEtaleModule (parameterCharacter_lisse (K := K) ι ψ m B o))

/-- This computes the geometric affine phase before any estimates on
the cohomology sheaves of the proper pencil are imposed. -/
theorem affineChartPhase_properIntegral (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (M : CompactificationOf (Over.mk ((f) ≫ (g)))) (L : CompactificationOf (Over.mk (g))) :
    Nonempty ((shr ((jU) ≫ (f) ≫ (g)) (M.restrictOpen (jU))).obj ((sg).obj ((pb ((phase) ≫ (u))).obj (AS))) ≅
      (shr (g) L).obj ((tens).obj ((etaleModuleDerivedDirectImage.{0,0} (Rₘ) (f)).obj ((sg).obj (𝟙_ _))))) := by
  have := QuasiCompact.compactSpace_of_compactSpace (f)
  have := quasiSeparatedSpace_of_quasiSeparated (f)
  let jp := CompactificationOf.ofProper (f)
  let full := (sg).obj ((pb ((f) ≫ (u))).obj (AS))
  let comp := (derivedLowerShriekCompIso (Rₘ) (f) (g) jp L M).app ⟨full,isTorsionPlus_of_finite (Rₘ) _ _⟩
  let e := (etaleModuleInverseImageCompIso (Rₘ) (f) (u)).app (AS)
  let proj := properCharacterProjection (Rₘ) (f) (N) (parameterCharacter_lisse ι ψ m B o)
  exact ⟨(affineChartPhase_compactExcision Q F v hq hf ι ψ m odd nt B o M).some ≪≫ comp ≪≫
    (shr (g) L).mapIso ((shr (f) jp).mapIso ((sg).mapIso e) ≪≫ proj)⟩

end DimensionGrowth.Katz.ProjectivePencil
