/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionArithmeticTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionAdic
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionFinite

/-! Complementary arithmetic ranks from independently constructed geometric
surjections at the finite levels of two flat coefficient lattices. The
finite fields, compactifications, and degrees may differ. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Abelian
open CategoryTheory.Limits CategoryTheory.LAdicTower Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (B : BigEtaleSite.{0}) (X Y : B.Scheme) [IsNoetherian X.obj] [IsNoetherian Y.obj]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
  (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (g : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]
  (j : CompactificationOf (Over.mk f)) (l : CompactificationOf (Over.mk g))
  (F : LAdicSheaf.{0,1} B X 2) (G : LAdicSheaf.{0,1} B Y 2)
  (flatF : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 F n))
  (flatG : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B Y 2 G n))
  (p q : ℤ)
local notation "RX" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (AlgebraicClosure k) F p
local notation "RY" => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B Y 2 g l (AlgebraicClosure K) G q
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "HX" n:arg => (compactSupportSheafCohomology (Λ n) f j (AlgebraicClosure k) p).obj (LAdicSheaf.etaleLevel B X 2 F n)
local notation "HY" n:arg => (compactSupportSheafCohomology (Λ n) g l (AlgebraicClosure K) q).obj (LAdicSheaf.etaleLevel B Y 2 G n)

include flatF flatG in
theorem arithmeticCompactSurjection_of_residue (levels : ∀ n, ∃ t : HY n →+ HX n, Function.Surjective t) :
    ∃ t : (RY) ⟶ (RX), Function.Surjective t := by
  let source := restrictionCohomologyTower B Y g l G
  let target := restrictionCohomologyTower B X f j F
  let E := arithmeticRestrictionTowerLES B X f j F flatF p
  let D := arithmeticRestrictionTowerLES B Y g l G flatG q
  have fs (a i) : Finite ((source a).obj i) := arithmeticRestrictionTowerFinite B Y g l G a i
  have ft (a i) : Finite ((target a).obj i) := arithmeticRestrictionTowerFinite B X f j F a i
  have : IsNoetherianObject (towerObj (source (q+1)) 0) := compactRestrictionNoetherian _
  have : IsNoetherianObject (towerObj (target (p+1)) 0) := compactRestrictionNoetherian _
  obtain ⟨t,ht⟩ := rationalCompactSurjection_of_levels (source q) (source (q+1)) D (target p) (target (p+1)) E
    (arithmeticRestrictionTowerAnn B Y g l G q) (arithmeticRestrictionTowerAnn B Y g l G (q+1))
    (arithmeticRestrictionTowerAnn B X f j F p) (arithmeticRestrictionTowerAnn B X f j F (p+1)) (fun n ↦ by
      obtain ⟨h,hh⟩ := levels n
      let a := arithmeticRestrictionResidueIso B Y g l G q n
      let b := arithmeticRestrictionResidueIso B X f j F p n
      let r := (ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (p:=2) (n+1))).map (ModuleCat.ofHom (h.toZModLinearMap (2^(n+1))))
      exact ⟨a.hom ≫ r ≫ b.inv, b.symm.toLinearEquiv.surjective.comp (hh.comp a.toLinearEquiv.surjective)⟩)
  let Z := ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
  let a := Z.mapIso (HasLimit.isoOfNatIso (arithmeticRestrictionTowerIso B Y g l G q))
  let b := Z.mapIso (HasLimit.isoOfNatIso (arithmeticRestrictionTowerIso B X f j F p))
  exact ⟨a.inv ≫ t ≫ b.hom,b.toLinearEquiv.surjective.comp (ht.comp a.symm.toLinearEquiv.surjective)⟩

include flatF flatG in
theorem arithmeticCompactRank_of_residue
    (levels : ∀ n, ∃ t : HY n →+ HX n, Function.Surjective t) :
    Module.finrank ℚ_[2] (RX) ≤ Module.finrank ℚ_[2] (RY) := by
  have fin : Module.Finite ℚ_[2] (RY) := arithmeticRestrictionRationalFinite B Y g l G flatG q
  obtain ⟨t,ht⟩ := arithmeticCompactSurjection_of_residue B X Y f g j l F G flatF flatG p q levels
  exact LinearMap.finrank_le_finrank_of_surjective (f:=t.hom) ht

end DimensionGrowth.BettiPhaseGraph
