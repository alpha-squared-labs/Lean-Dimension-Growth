/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationDifferentEquality
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk

/-! The absolute Swan integral of each subgroup quotient in the single faithful
field equals the weighted sum of actual local subgroup different exponents. -/
public noncomputable section
open scoped WithZero Classical ENNReal IntermediateField TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "F₀" => RatFunc (Alg k)
local notation "S₀" => IsLocalRing.ResidueField Q.R
local notation "Ω" => GenericPoint (Alg k)
local notation "G" => Gal(C.N/(F₀))
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) C.N)
variable (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
local notation "X₀" => ((G) ⧸ H)
local notation "τ" => sheetPermutationAction (S₀) (G) (X₀)
include D in
/-- The right-hand side uses the original puncture, normalized place, and
the stabilizer of each coset, with no normality or tameness requirement. -/
theorem CommonConductorCover.subgroupSwan_eq_localDifferents (x : P) :
    (Nat.card ((C.w x).valuationSubring.decompositionSubgroup (F₀)) : ℝ) *
      (coefficientSwan (F := F₀) («S» := S₀) (V := (X₀) → (S₀)) (Q.O x) ((τ).comp (res))).toReal =
      ∑ t : (X₀), (weightedSubgroupWildDifferent (C.w x) (C.normalized x)
          (MulAction.stabilizer ((C.w x).valuationSubring.decompositionSubgroup (F₀)) t) : ℝ) := by
  have := coordinatePlaceResidue_closed x.val
  have eq := coefficientSwan_eq_of_finiteHerbrand (Q.O x) C.N (C.w x) (C.above x)
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
      (parameterPlace_surjective x.val) (D.above x) t le)
    ((τ).comp (res)) (τ) (Representation.Equiv.refl _)
  have : IsAlgClosed (IsLocalRing.ResidueField ((C.w x).valuationSubring.comap (algebraMap (F₀) C.N))) := by
    rw [← C.above x,levelAbove (Q.O x) C.N _ (D.above x)]
    exact coordinatePlaceResidue_closed x.val
  rw [eq]
  exact quotientPermutationSwan_eq_sheetDifferents (C.w x) (C.normalized x) (S₀) (X₀)

end DimensionGrowth.Fourier
