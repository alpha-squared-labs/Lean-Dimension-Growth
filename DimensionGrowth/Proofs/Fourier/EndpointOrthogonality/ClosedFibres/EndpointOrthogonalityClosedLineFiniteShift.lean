/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFiniteModules
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineDerivedShift

/-! The compact derived image of a closed free coordinate with a finite
residual module at every invertible modulus, including every binary precision. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (unit : (m : K) ≠ 0)
local notation "R" => ZMod m
local notation "M" => ModuleCat.{0} (R)
local notation "T" => standardLineProjectiveCompactification K
local notation "B" => Spec (.of K)
local notation "U" => Spec (.of (Polynomial K))
local notation "Φ" => Scheme.pointSmallEtale (𝟙 (B))
local notation "H" d:arg => chartCompactHigherImage (T) (R) d
local notation "C" S:arg => constantSheaf (Scheme.smallEtaleTopology S) M
variable (G : Sheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{0} (ZMod m)))
  [Finite (((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} (ZMod m))).obj G)]
local notation "pb" => arithmeticPullback (standardCompactLineProjection K) M
local notation "W" => ((Φ).sheafFiber (A := M)).obj G

private def residualConstantComparison :
    (pb).obj G ≅ ((C U)).obj (W) :=
  (pb).mapIso ((geometricPointConstantModule K (R)).app G).symm ≪≫
    arithmeticPullbackConstant M (standardCompactLineProjection K) (W)

include unit in
/-- Vanishing outside degree two for the higher compact image of a finite
residual module pulled back from the geometric base. -/
theorem closedLineFiniteResidual_higher_off (d : ℕ) (off : d ≠ 2) :
    IsZero (((H d)).obj ((pb).obj G)) := by
  have z := geometricModuleHigher_isZero (T).p _ d
    (closedLineFiniteModule_compact_off K m unit (W) d off)
  exact z.of_iso (((H d)).mapIso (residualConstantComparison K m G))

/-- The additive top-class calculation is automatically linear over the
residue ring, also for nonfree finite residual modules. -/
@[no_expose] def closedLineFiniteResidual_higher_top :
    ((H 2)).obj ((pb).obj G) ≅ G := by
  let F := ((H 2)).obj (((C U)).obj (W))
  let V := ((Φ).sheafFiber (A := M)).obj F
  let a : V ≃+ (W) := (geometricPointModuleHigher (T).p ((extensionByZero (T).j (R)).obj (((C U)).obj (W))) 2).addCommGroupIsoToAddEquiv.trans
    (closedLineFiniteModule_compact_top K m unit (W))
  let l : V ≃ₗ[(R)] (W) := { __ := a, map_smul' := ZMod.map_smul a.toAddMonoidHom }
  exact ((H 2)).mapIso (residualConstantComparison K m G) ≪≫
    ((geometricPointConstantModule K (R)).app F).symm ≪≫ ((C B)).mapIso l.toModuleIso ≪≫
    (geometricPointConstantModule K (R)).app G

/-- The compact bounded-below derived object is the original finite module
in degree two for every modulus invertible on the geometric base. -/
@[no_expose] def closedLineFiniteResidual_compactShift :
    (chartCompactImage (T) (R)).obj ((pb).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology M) 2).obj G :=
  boundedRightDerived_single (EtaleBaseChange.push (T).p (R)) _ 2
    (closedLineFiniteResidual_higher_top K m unit G) (closedLineFiniteResidual_higher_off K m unit G)

end DimensionGrowth.EndpointOrthogonality
