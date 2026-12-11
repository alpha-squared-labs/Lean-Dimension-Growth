/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneConstantFunctionTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights

/-! The arithmetic permutation system computes the same compact groups as
the tower of functions on the sheets. The comparison intertwines the two
specified geometric Frobenius operators before and after rationalization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable {B : BigEtaleSite.{0}} {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
  (π : X ⟶ Y) [IsFinite (B.inclusion.map π)] [Etale (B.inclusion.map π)]
local notation "Λ" => ℤ_[2]
local notation "Q" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "π₀" => B.inclusion.map π
local notation "D" => etaleModuleDirectImage.{0,0} (Λ) (π₀)
local notation "T" => (Q) ⋙ locallyConstantCoefficient (Λ) X.obj ⋙ (D)
local notation "F" => coverPermutationSystem π
local notation "P" => LAdicSheaf.padicTower B Y 2 (F)

def coverPermutationTowerIso : (P) ≅ (T) :=
  @LAdicSheaf.padicTowerFiniteEtaleDirectImageIso B 2 inferInstance inferInstance inferInstance inferInstance
    X Y inferInstance inferInstance π inferInstance inferInstance (LAdicSheaf.constantSystem B X 2)
    (LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse _ (Marmon.constantTower_isLisse B X)) ≪≫
    Functor.isoWhiskerRight (constantPadicFunctionTowerIso 2 B X) (D)

variable {E : Type} [Field E] [Fintype E] (f : Y.obj ⟶ Spec (.of E))
    (j : CompactificationOf (Over.mk f)) (Ω : Type) [Field Ω] [Algebra E Ω] (i : ℤ)
local notation "H" => compactSupportSheafCohomology (Λ) f j Ω i
local notation "S" => LAdicSheaf.geometricCompactlySupportedCohomologySystem B Y 2 f j Ω (F) i
local notation "e₀" => LAdicSheaf.padicTowerCohomologyIso B Y 2 f j Ω (F) i

def coverFunctionCohomologySystemIso : (T) ⋙ (H) ≅ (S) :=
  Functor.isoWhiskerRight (coverPermutationTowerIso π).symm (H) ≪≫ (e₀)

local notation "e" => coverFunctionCohomologySystemIso π f j Ω i
variable (p a : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^a)
local notation "Fr" => compactSupportSheafFrobenius (Λ) f j Ω p a card i
local notation "θ" => canonicalCompactSupportFrobeniusNatTrans.{0,0} (Λ) f j Ω p a card
local notation "G" => LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B Y 2 f j Ω (F) i (θ)

theorem coverFunctionCohomologySystemIso_frobenius :
    Functor.whiskerLeft (T) (Fr) ≫ (e).hom = (e).hom ≫ (G) := by
  let τ := (Functor.isoWhiskerRight (coverPermutationTowerIso π).symm (H)).hom
  have nat : Functor.whiskerLeft (T) (Fr) ≫ τ = τ ≫ Functor.whiskerLeft (P) (Fr) := by
    apply NatTrans.ext
    funext n
    exact ((Fr).naturality ((coverPermutationTowerIso π).inv.app n)).symm
  change _ ≫ τ ≫ (e₀).hom = (τ ≫ (e₀).hom) ≫ _
  rw [← Category.assoc,nat,Category.assoc,LAdicSheaf.padicTowerCohomologyIso_hom_frobenius,Category.assoc]

def coverFunctionRationalIso :
    (rationalLim.{1} (ℓ := 2)).obj ((T) ⋙ (H)) ≅
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B Y 2 f j Ω (F) i :=
  (rationalLim.{1} (ℓ := 2)).mapIso (e)

theorem coverFunctionRationalIso_frobenius :
    (rationalLim.{1} (ℓ := 2)).map (Functor.whiskerLeft (T) (Fr)) ≫ (coverFunctionRationalIso π f j Ω i).hom =
    (coverFunctionRationalIso π f j Ω i).hom ≫ LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      B Y 2 f j Ω p a card (F) i := by
  let linear := rationalLim.{1} (ℓ := 2)
  exact (linear.map_comp _ _).symm.trans ((congrArg linear.map
    (coverFunctionCohomologySystemIso_frobenius π f j Ω i p a card)).trans (linear.map_comp _ _))

end DimensionGrowth.Deligne
