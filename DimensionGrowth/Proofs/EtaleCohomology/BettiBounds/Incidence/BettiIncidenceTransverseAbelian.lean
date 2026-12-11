/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceProductCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeLocalization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceTransverseFinite
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBoundarySheaf

/-! Excision on the actual affine universal incidence chart, for the
abelian finite-coefficient sheaf used on the projective compactification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k A : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable (f : A) (n : ℕ) [NeZero n] (hn : IsUnit (n : k))
local notation "π" => Spec.algebraMap A (Polynomial A)
local notation "j" => Spec.algebraMap (Polynomial A) (Localization.Away (Polynomial.X - Polynomial.C f))
local notation "Λ" => ULift.{1} (ZMod n)
local notation "sing" => DerivedCategory.Plus.singleFunctor _ 0

include k hn in
/-- In the chart where the universal hyperplane is the graph T=f, its open
direct image has zero restriction on the spatial boundary in every degree. -/
theorem interceptOpen_abelianBoundaryZero {D : Scheme.{0}} (i : D ⟶ Spec (CommRingCat.of (Polynomial A)))
    (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology Ab.{1}) (ann : n • 𝟙 G = 0)
    (hz : IsZero ((smallEtalePullbackAb (i ≫ π)).obj G)) :
    IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj
      ((smallEtalePushforwardAb (j)).rightDerivedFunctorPlus.obj
        ((sing).obj ((smallEtalePullbackAb ((j) ≫ π)).obj G)))) := by
  refine spatialSheaf_boundaryZero n (π) (j) i (fun M z => ?_) G ann hz
  let E : DerivedModules Λ (Spec (CommRingCat.of A)) := (DerivedCategory.singleFunctor _ 0).obj M
  have van := interceptComplement_boundaryZero k A f n hn i E z
  exact van.of_iso ((EtaleCoefficients.pullback Λ i).mapIso ((pushforward Λ (j)).mapIso
    (((pullbackCompIso Λ (j) (π)).app E).symm)))

include k hn in
theorem interceptOpen_higherBoundaryZero {D : Scheme.{0}} (i : D ⟶ Spec (CommRingCat.of (Polynomial A)))
    (G : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology Ab.{1}) (ann : n • 𝟙 G = 0)
    (hz : IsZero ((smallEtalePullbackAb (i ≫ π)).obj G)) (q : ℕ) :
    IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb (j)).rightDerived q).obj
      ((smallEtalePullbackAb ((j) ≫ π)).obj G))) :=
  ((DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).map_isZero
    (interceptOpen_abelianBoundaryZero k A f n hn i G ann hz)).of_iso
      ((baseChangeSourceIso i (j) q).app _)

end DimensionGrowth.BettiIncidenceBaseChange
