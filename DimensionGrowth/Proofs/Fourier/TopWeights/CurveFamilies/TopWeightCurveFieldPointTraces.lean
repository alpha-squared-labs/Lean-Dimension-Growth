/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientStrict
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndCurveStratum
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveConstantTensorTrace

/-! The original finite field-valued points account for the full E-linear
degree-two and degree-one compact Frobenius power sums. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
  (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E] {d : ℕ}
  (b : Module.Basis (Fin d) ℚ_[2] E) {r : ℕ}
  (σ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b σ))
  (θ : E →+* ℂ)
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "Cσ" τ:arg c:arg => restrictScalarsRepCoefficientSheaf B U x b τ c


variable [SmoothOfRelativeDimension 1 f] [IsAffine U.obj]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
local notation "Z" i:arg => (coefficientCompactPolynomial B U f j p n hcard hp x E b σ ct θ i).roots

/-- Sum of matrix power traces at all extension-field points of an affine
curve, expressed in the two actual compact root multisets. -/
theorem coefficientCurve_fieldPointPowerTrace (L : Type) [Field L] [Finite L] [Algebra k L]
    (N : ℕ) (pos : 0 < N) (degree : Module.finrank k L = N) :
    ∑ᶠ v : fieldValuedPoints f L, (let y := topWeightClosedPointOfFieldPoint f L v
      θ (((σ (Fr y)).val ^ (N / residueDegree f y.val)).trace)) =
      ((Z 2).map (·^N)).sum - ((Z 1).map (·^N)).sum := by
  let W := fun y : closedPoints U.obj ↦ ((σ (Fr y)).val ^ (N / residueDegree f y.val)).trace
  let h := θ.toAddMonoidHom
  change ∑ᶠ v : fieldValuedPoints f L, h (W (topWeightClosedPointOfFieldPoint f L v)) = _
  rw [← h.map_finsum_of_injective θ.injective,fieldPoint_finsum_closedPoints,degree]
  simp only [nsmul_eq_mul,W]
  rw [coefficientCurve_closedTrace B U f j p n hcard hp x E b σ ct N pos,map_add,map_neg,
    coefficientCompact_powerSum B U f j p n hcard hp x E b σ ct θ 2,
    coefficientCompact_powerSum B U f j p n hcard hp x E b σ ct θ 1]
  change -θ _ + θ _ = θ _ - θ _
  abel

end DimensionGrowth
