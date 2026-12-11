/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCompactConstants
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricPointConstantModule

/-! Integration of a free line over a geometric point, with arbitrary finite
coefficient module on the base. Only degree two survives, and its module rank
is that of the original base sheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K Λ : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field Λ] [Finite Λ] [CharP Λ 2]
local notation "T" => standardLineProjectiveCompactification K
local notation "B" => Spec (.of K)
local notation "U" => Spec (.of (Polynomial K))
local notation "M" => ModuleCat.{0} Λ
local notation "π" => standardCompactLineProjection K
local notation "P" => Scheme.pointSmallEtale (𝟙 (B))
local notation "H" d:arg => chartCompactHigherImage (T) Λ d
local notation "C" S:arg => constantSheaf (Scheme.smallEtaleTopology S) M
variable (N : ModuleCat.{0} Λ) [Module.Finite Λ N]

/-- Every higher compact direct image off degree two is zero as a module sheaf. -/
theorem closedLineConstant_higher_off (d : ℕ) (off : d ≠ 2) :
    IsZero (((H d)).obj (((C U)).obj N)) :=
  geometricModuleHigher_isZero (T).p _ d (closedLineConstant_compact_off K Λ N d off)

/-- The actual scalar structure on the top stalk has the dimension of the
original coefficients, by counting its geometric additive coordinates. -/
theorem closedLineConstant_top_finrank :
    Module.finrank Λ (((P).sheafFiber (A := M)).obj (((H 2)).obj (((C U)).obj N))) = Module.finrank Λ N := by
  let V := ((P).sheafFiber (A := M)).obj (((H 2)).obj (((C U)).obj N))
  let e := (geometricPointModuleHigher (T).p ((extensionByZero (T).j Λ).obj (((C U)).obj N)) 2).addCommGroupIsoToAddEquiv.trans
    (closedLineConstant_compact_top K Λ N)
  have : Finite N := Finite.of_equiv _ (Module.finBasis Λ N).equivFun.symm.toEquiv
  have : Finite V := Finite.of_equiv N e.symm.toEquiv
  have h := Nat.card_congr e.toEquiv
  let := Fintype.ofFinite Λ
  have card : 1 < Nat.card Λ := by simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α:=Λ)
  apply Nat.pow_right_injective (by omega : 2 ≤ Nat.card Λ)
  exact ((Module.natCard_eq_pow_finrank (K:=Λ) (V:=V)).symm.trans h).trans
    (Module.natCard_eq_pow_finrank (K:=Λ) (V:=N))

/-- The full degree-two direct image over the geometric point is isomorphic
as a sheaf of coefficient modules to the original constant sheaf. The
isomorphism chooses a linear identification of the top stalk. -/
def closedLineConstant_higher_top :
    ((H 2)).obj (((C U)).obj N) ≅ ((C B)).obj N := by
  let F := ((H 2)).obj (((C U)).obj N)
  let V := ((P).sheafFiber (A := M)).obj F
  let e := (geometricPointModuleHigher (T).p ((extensionByZero (T).j Λ).obj (((C U)).obj N)) 2).addCommGroupIsoToAddEquiv.trans
    (closedLineConstant_compact_top K Λ N)
  letI : Finite N := Finite.of_equiv _ (Module.finBasis Λ N).equivFun.symm.toEquiv
  letI : Finite V := Finite.of_equiv N e.symm.toEquiv
  let l := LinearEquiv.ofFinrankEq (R:=Λ) V N (closedLineConstant_top_finrank K Λ N)
  exact ((geometricPointConstantModule K Λ).app F).symm ≪≫ ((C B)).mapIso l.toModuleIso

variable (G : Sheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{0} Λ))
  [Module.Finite Λ (((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} Λ)).obj G)]
local notation "pb" => arithmeticPullback (π) M
local notation "W" => ((P).sheafFiber (A := M)).obj G

private def residualCoordinates :
    (pb).obj G ≅ ((C U)).obj (W) :=
  (pb).mapIso ((geometricPointConstantModule K Λ).app G).symm ≪≫ arithmeticPullbackConstant M (π) (W)

/-- Every pullback of a geometric residual module sheaf has zero compact
higher direct image along the free coordinate in degrees other than two. -/
theorem closedLineResidual_higher_off (d : ℕ) (off : d ≠ 2) :
    IsZero (((H d)).obj ((pb).obj G)) :=
  (closedLineConstant_higher_off K Λ (W) d off).of_iso (((H d)).mapIso (residualCoordinates K Λ G))

/-- The surviving actual sheaf for the pullback of a residual finite coefficient
module on a geometric base is isomorphic to that residual module sheaf. -/
@[no_expose] def closedLineResidual_higher_top :
    ((H 2)).obj ((pb).obj G) ≅ G :=
  ((H 2)).mapIso (residualCoordinates K Λ G) ≪≫ closedLineConstant_higher_top K Λ (W) ≪≫
    (geometricPointConstantModule K Λ).app G

end DimensionGrowth.EndpointOrthogonality
