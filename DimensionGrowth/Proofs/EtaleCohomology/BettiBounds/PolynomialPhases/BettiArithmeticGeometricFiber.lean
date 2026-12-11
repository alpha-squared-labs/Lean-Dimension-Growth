/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTowerArithmeticRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactCohomologyNaturality
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExtNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportComparison

/-! Compactification base change identifies the arithmetic compact system with
absolute compact cohomology of the entire coefficient tower on the geometric fibre. -/
public noncomputable section
open Stacks.Frobenius AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R:=R)).has_limits_of_shape ℕᵒᵖ

section Fiber
variable (R : Type) [CommRing R] {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (Ω : Type) [Field Ω] [Algebra k Ω] (i : ℕ)
local notation "π" => pullback.fst f (specAlgebraMap k Ω)
local notation "g" => pullback.snd f (specAlgebraMap k Ω)
local notation "J" => compactificationFieldBaseChange f j Ω
local notation "H" => DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (g) (J) R (i:ℤ)
local notation "Γ" => etaleModuleGlobalSections.{0,0} R (fieldBaseChange (Over.mk j.toBase) Ω)
local notation "pull" => etaleModuleInverseImage.{0,0} R (fieldBaseChangeProj (Over.mk j.toBase) Ω)
local notation "extJ" => etaleModuleExtensionByZero.{0,0} R j.immersion

/-- Natural in coefficient maps, including all reductions in the adic diagram. -/
def arithmeticCompact_geometricFiber :
    compactSupportSheafCohomology R f j Ω (i:ℤ) ≅ etaleModuleInverseImage.{0,0} R (π) ⋙ H := by
  let a : compactSupportSheafCohomology R f j Ω (i:ℤ) ≅ (extJ) ⋙ (pull) ⋙ (Γ).rightDerivedPlus (i:ℤ) :=
    NatIso.ofComponents (fun M ↦ compactSupportFrobeniusSingleIso R f j Ω M (i:ℤ))
      (fun h ↦ compactSupportFrobeniusSingleIso_hom_naturality R f Ω j h (i:ℤ))
  exact a ≪≫ Functor.isoWhiskerLeft ((extJ) ⋙ (pull)) (Stacks.DerivedIndexing.rightDerivedIso (Γ) i).symm ≪≫
    Functor.isoWhiskerRight (compactificationFieldBaseChangeExtensionByZeroIso R f j Ω).symm ((Γ).rightDerived i) ≪≫
    Functor.isoWhiskerLeft _ (EndpointOrthogonality.compactDerivedSections R Ω (g) (J) i).symm
end Fiber

section Tower
variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [shT : ∀ (n : ℕ), HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [IsNoetherian X.obj] {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (Ω : Type) [Field Ω] [Algebra k Ω]
  (F : LAdicSheaf.{0,1} B X ℓ) (i : ℕ)
local notation "y" => specAlgebraMap k Ω
local notation "π" => pullback.fst f (y)
local notation "g" => pullback.snd f (y)
local notation "J" => compactificationFieldBaseChange f j Ω
local notation "H" => DerivedCategory.Plus.singleFunctor _ (0:ℤ) ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (g) (J) ℤ_[ℓ] (i:ℤ)
local notation "sections" => LAdicSheaf.geometricCompactlySupportedCohomologySystem B X ℓ f j Ω F (i:ℤ)
local notation "invIm" => etaleModuleInverseImage.{0,0} ℤ_[ℓ] (π)
local notation "tower" => LAdicSheaf.padicTower B X ℓ F

def arithmeticCompact_geometricSystem : sections ≅ (tower) ⋙ (invIm) ⋙ H :=
  (LAdicSheaf.padicTowerCohomologyIso B X ℓ f j Ω F (i:ℤ)).symm ≪≫
    Functor.isoWhiskerLeft (tower) (arithmeticCompact_geometricFiber ℤ_[ℓ] f j Ω i)

/-- A positive-precision geometric model computes the rational compact group
of the original adic sheaf, even when its integral diagram also has a zeroth level. -/
def arithmeticCompact_rationalGeometricTower
    (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} ℤ_[ℓ] (pullback f (y)))
    (model : Deligne.positivePrecision ⋙ T ≅ (tower) ⋙ (invIm)) :
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j Ω F (i:ℤ) ≅
      (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj (limit (T ⋙ H)) := by
  apply (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mapIso
  exact HasLimit.isoOfNatIso (arithmeticCompact_geometricSystem B X ℓ f j Ω F i ≪≫
    Functor.isoWhiskerRight model.symm (H)) ≪≫ Functor.Initial.limitIso Deligne.positivePrecision (T ⋙ H)
end Tower

end DimensionGrowth.BettiPhaseGraph
