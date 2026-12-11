/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitChartCompactTransport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterOrder
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedUnitProjector

/-! On a geometric affine chart the degreewise compact rank of the original
integral tower is the dimension of the simultaneous arithmetic character space.
The same compactification is used in all degrees. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Ω R : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω]
    [CommRing R] [Nontrivial R] [Algebra k R] [Algebra Ω R]
    (r s : R) (unit : IsUnit s) (two : IsUnit (2 : R)) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (C : TauCeti.Compactification (Spec.algebraMap Ω R)) (i : ℕ)
local notation "et" => (KummerSign.cover_finiteEtale s unit two).1

include odd in
/-- The original signed coefficient tower and the arithmetic character
summand of the root cover on the same chart have the same rank. -/
theorem affineSignedRank_eq_arithmeticCharacterSpace :
    compactTowerRank C.j (signedTower (k := k) r s et) ι ψ i =
      Module.finrank (characterCoefficientField ι ψ) (arithmeticCharacterFieldSpace ι ψ r s (EndpointOrthogonality.stacksCompactification C) (i : ℤ)) :=
  (compactSignedRank_eq_derivedOrder ι ψ odd r C i s et).trans
    ((signedDerivedOrderRank_eq_jointProjectorImage ι ψ k r odd C i s et).trans
      ((tensorRank_eq_jointProjector r s unit two odd ι ψ C i).symm.trans
        (tensorProjectorRank_eq_characterFieldSpace ι ψ r s unit two (EndpointOrthogonality.stacksCompactification C) i)))

include unit two odd in
/-- With trivial unit the additive tower has the same arithmetic character
space as the simultaneous root cover, including its quadratic sign. -/
theorem affineAdditiveRank_eq_arithmeticCharacterSpace (baseTwo : IsUnit (2 : Ω)) (one : s = 1) :
    compactTowerRank C.j (fourierIntegralLevelDiagram (k := k) r) ι ψ i =
      Module.finrank (characterCoefficientField ι ψ) (arithmeticCharacterFieldSpace ι ψ r s (EndpointOrthogonality.stacksCompactification C) (i : ℤ)) :=
  (compactAdditiveRank_eq_derivedOrder ι ψ odd r C i).trans
    ((additiveRank_eq_signedProjector_of_unit ι ψ r C i baseTwo odd s et one).trans
      ((tensorRank_eq_jointProjector r s unit two odd ι ψ C i).symm.trans
        (tensorProjectorRank_eq_characterFieldSpace ι ψ r s unit two (EndpointOrthogonality.stacksCompactification C) i)))

end DimensionGrowth.Deligne
