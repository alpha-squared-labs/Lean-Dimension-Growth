/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonPerfectTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem

/-! Integral, rational and binary cohomology of the same geometric
compactly supported coefficient tower. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module Stacks.EtaleCohomology
open AlgebraicGeometry.SmallEtale CategoryTheory.Abelian
open Stacks.InverseSystem StacksDraft.Perfect Stacks.Frobenius
namespace DimensionGrowth.Marmon
open scoped TensorProduct
universe u
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{u}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{u+1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{u+1} (ZMod (2^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{u+1} (ZMod (2^(n+1))))]
  [IsNoetherian X.obj] {k : Type u} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar] [Algebra k kbar]
  (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
  (F : LAdicSheaf B X 2)
  (hF : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 F n))
  (hP : ∀ n, IsPerfect (DerivedCategory.Plus.ι.obj
    (compactSupportFrobeniusCohomology.{u,0} (ZMod (2^(n+1))) f j kbar (LAdicSheaf.levelComplex B X 2 F n))))

local notation "T" => LAdicSheaf.geometricPerfectTower B X 2 f j kbar p q card F hF hP
local notation "QH" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j kbar F i
local notation "BH" i => (DerivedCategory.homologyFunctor (ModuleCat (ZMod 2)) i).obj
  (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology (ZMod 2) f j kbar
    (LAdicSheaf.levelComplex B X 2 F 0)))

/-- The actual rational geometric cohomology identifies with rational
cohomology of the perfect tower, functorially on the inverse systems. -/
def geometricTowerRationalIso (i : ℤ) : (QH i) ≅
    ModuleCat.of ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] limitCohomology (T) i) :=
  (ModuleCat.extendScalars.{0,0,u+1} (algebraMap ℤ_[2] ℚ_[2])).mapIso
    (limitIsoLimitCohomology (T) i (LAdicSheaf.geometricLevelCohomologySystemIso B X 2 f j kbar p q card F hF hP i))

include p q card hF hP in
/-- The geometric rational Betti number is bounded by the first binary
coefficient Betti number, without a torsion-freeness hypothesis on cohomology. -/
theorem geometricCompactRank_le_binary (i : ℤ) : finrank ℚ_[2] (QH i) ≤ finrank (ZMod 2) (BH i) :=
  (geometricTowerRationalIso B X f j kbar p q card F hF hP i).toLinearEquiv.finrank_eq.le.trans
    (perfectTower_rationalRank_le_binary (T) i)

end DimensionGrowth.Marmon
