/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactDerivedConcentration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFieldImage
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineCoefficientFrobenius

/-! Integration of the pullback of a geometric residual sheaf on one closed
free coordinate gives that sheaf placed in degree two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K Λ : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field Λ] [Finite Λ] [CharP Λ 2]
local notation "T" => standardLineProjectiveCompactification K
local notation "M" => ModuleCat.{0} Λ
local notation "B" => Spec (.of K)
variable (G : Sheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{0} Λ))
  [Module.Finite Λ (((Scheme.pointSmallEtale (𝟙 (Spec (.of K)))).sheafFiber (A := ModuleCat.{0} Λ)).obj G)]

/-- The bounded-below compact derived direct image on the actual standard line
of the inverse image of a geometric residual coefficient sheaf is that sheaf in
degree two. The identification chooses the linear top-class isomorphism. -/
def closedLineResidual_compactShift :
    (chartCompactImage (T) Λ).obj ((arithmeticPullback (standardCompactLineProjection K) M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology M) 2).obj G :=
  boundedRightDerived_single (EtaleBaseChange.push (T).p Λ) _ 2
    (closedLineResidual_higher_top K Λ G) (closedLineResidual_higher_off K Λ G)

end DimensionGrowth.EndpointOrthogonality
