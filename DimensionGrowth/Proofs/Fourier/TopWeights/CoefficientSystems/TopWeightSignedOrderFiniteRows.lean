/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedOrderCurveRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteEtaleRealizability

/-! The finite étale base case for the signed character-order coefficient
of the arithmetic graph, over every permitted finite field of definition. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
  [CommRing A] [Algebra L A] [Nontrivial A] [ConnectedSpace (Spec (.of A))] [IsNoetherianRing A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P u : A) (unit : IsUnit u) (two : IsUnit (2:A))
  (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local notation "X" => B.obj (Spec (.of A)) hA
local notation "G" => signedOrderAdicSheaf (L:=L) ι ψ P u unit two x B hA
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

/-- The actual signed lattice gives lisse, realizable compact direct
images on the whole finite étale base. The weight bound in degree r is r. -/
theorem signedOrderAdic_finiteEtale_weightLocus {K : Type} [Field K] [Fintype K]
    {Y : B.Scheme} [IsNoetherian Y.obj] (g : X ⟶ Y)
    [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (q : ℕ) (e : ℚ_[2] →+* ℂ) (r : ℕ) :
    let R := LAdicSheaf.higherDirectImageShriekFamily B 2 g J (G) r
    R.IsLisse ∧ LAdicSheaf.IsIotaRealizable B Y 2 f R e ∧
      LAdicSheaf.IsPointwiseMixedOfWeightLE B Y 2 f R q e r := by
  obtain ⟨hm,hr⟩ := signedOrderAdic_weightZeroRealizable (L:=L) ι ψ P u unit two x B hA
    (B.inclusion.map g ≫ f) q e
  simpa only [zero_add] using finiteEtale_compactRows_weightLocus B g J (G) f e q 0
    (Fourier.signedOrderAdic_isLisse (L:=L) ι ψ P u unit two x B hA) hm hr r

end DimensionGrowth.Deligne
