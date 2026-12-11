/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionArithmeticComplex
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionLES
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TorsionCompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ProperSmoothCurveNoetherian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportPerfectCurveFinite
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-! Finite dyadic groups, their long exact coefficient sequences, and their
identification with the original arithmetic compact cohomology system. -/
public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.LAdicTower Opposite
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

theorem compactRestrictionNoetherian (M : ModuleCat.{1} ℤ_[2]) [Finite M] : IsNoetherianObject M := by
  have : Finite (Submodule ℤ_[2] M) := Finite.of_injective (fun N ↦ (N : Set M)) SetLike.coe_injective
  have : Finite (Subobject M) := Finite.of_injective _ (ModuleCat.subobjectModule M).injective
  exact ⟨inferInstanceAs (WellFoundedGT (Subobject M))⟩

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [IsNoetherian X.obj]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (F : LAdicSheaf.{0,1} B X 2)
local notation "K" => AlgebraicClosure k
local notation "T" => LAdicSheaf.padicTower B X 2 F
local notation "D" => arithmeticCompactDerived ℤ_[2] f j K
local notation "aRow" q:arg => LAdicSheaf.geometricCompactlySupportedCohomologySystem B X 2 f j K F q

abbrev restrictionCohomologyTower (q : ℤ) : ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2] := (T) ⋙ singleHomology (D) q
local notation "row" q:arg => restrictionCohomologyTower B X f j F q

def arithmeticRestrictionTowerIso (q : ℤ) : row q ≅ aRow q :=
  Functor.isoWhiskerLeft (T) (arithmeticCompactSingleIso ℤ_[2] f j K q) ≪≫
    LAdicSheaf.padicTowerCohomologyIso B X 2 f j K F q

def arithmeticRestrictionResidueIso (q : ℤ) (n : ℕ) :
    (row q).obj (op n) ≅ (ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p:=2) (n+1))).obj
      ((compactSupportSheafCohomology (ZMod (2^(n+1))) f j K q).obj (LAdicSheaf.etaleLevel B X 2 F n)) :=
  (arithmeticRestrictionTowerIso B X f j F q).app (op n) ≪≫
    (compactSupportFrobeniusFunctor.{0,0} ℤ_[2] f j K ⋙ DerivedCategory.Plus.homologyFunctor _ q).mapIso
      (LAdicSheaf.padicCoefficientComplexLevelIso B X 2 F n) ≪≫
    (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso (PadicInt.toZModPow (n+1)) f j K
      (LAdicSheaf.levelComplex B X 2 F n) q).symm

theorem arithmeticRestrictionTowerFinite (q : ℤ) (i : ℕᵒᵖ) : Finite ((row q).obj i) := by
  let n := i.unop
  let Λ := ZMod (2^(n+1))
  let G := LAdicSheaf.etaleLevel B X 2 F n
  have fin := finite_compactSupportSheafCohomology_zmod_of_isConstructible B X f j K 2 (n+1)
    (fun _ _ g _ _ _ hd _ p _ u ↦ isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian B g hd p u)
    G (LAdicSheaf.isConstructibleEtaleModule_etaleLevel B X 2 F n) q
  have : Finite ((ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p:=2) (n+1))).obj
    ((compactSupportSheafCohomology Λ f j K q).obj G)) := fin
  exact Finite.of_injective _ (arithmeticRestrictionResidueIso B X f j F q n).toLinearEquiv.injective

omit [Fintype k] [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] in
theorem arithmeticRestrictionTowerAnn (q : ℤ) (n : ℕ) : 2^(n+1) • 𝟙 (towerObj (row q) n) = 0 := by
  let Φ := singleHomology (D) q
  change 2^(n+1) • 𝟙 (Φ.obj (towerObj (T) n)) = 0
  rw [← Φ.map_id,← Φ.map_nsmul,LAdicSheaf.padicTower_annihilated B X 2 F n,Φ.map_zero]

def arithmeticRestrictionTowerLES (flat : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 F n)) (q : ℤ) :
    LESData (row q) (row (q+1)) 2 :=
  latticeCompactLESData B X 2 F flat (D) q

end DimensionGrowth.BettiPhaseGraph
