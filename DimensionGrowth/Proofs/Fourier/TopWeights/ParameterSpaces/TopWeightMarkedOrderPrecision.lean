/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyPrecision

/-! Each arithmetic monodromy precision of the signed compact order rows
is finite. The exponent is the one on the original coefficient diagram. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiIncidenceBaseChange BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
attribute [local instance 2100] IrreducibleSpace.connectedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {k S : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S] {m : ℕ}
    (v w : Fin m) [Nontrivial (markedChartRing S w)] (T : OpenClosedCut (Spec (.of (Poly S m))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale (markedChartRing S w) (Cover (algebraMap (Poly S m) (markedChartRing S w) (X w))))
    (J : CompactificationOf (Over.mk (markedChartStructure S w))) (i : ℤ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "rows" => markedOrderCompactRows v w T ι ψ et J i
local notation "U" => Spec (.of S)

/-- Compact direct image preserves the exponent of the selected signed
coefficient at every precision. -/
theorem markedOrderCompactRows_exponent (d : ℕᵒᵖ) :
    (2^(d.unop+1) : ℕ) • 𝟙 ((rows).obj d) = 0 := by
  let := ((algebraMap S (markedChartRing S w)).comp (algebraMap k S)).toAlgebra
  let c (j : Fin m) := algebraMap (Poly S m) (markedChartRing S w) (X j)
  exact coefficientAnnihilator_map (lowerShriekHomology (O) (markedChartStructure S w) J i)
    (selectedOrderDiagram_exponent (c v) (c w) (T.pull (markedChartOpen S w)) ι ψ et d)

variable [IrreducibleSpace (Spec (.of S))] (hU : IsGeometricallyUnibranch (Spec (.of S)))
    (x : GeometricPoint (Spec (.of S)))
local instance (W : (U).Etale) : HasSheafify ((U).smallEtaleTopology.over W) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} (U).smallEtaleTopology (O) W

include hU in
/-- A locally constant precision of the original compact row has a finite
arithmetic monodromy stalk over the original coefficient order. -/
theorem markedOrderCompactRows_finitePrecision (d : ℕᵒᵖ)
    (lc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) (U).smallEtaleTopology ((rows).obj d)) :
    Finite ((arithmeticMonodromyTower x (rows)).V.obj d) := by
  let n := 2^(d.unop+1)
  have : Finite ((O) ⧸ Ideal.span ({(n : O)} : Set (O))) := by
    simpa only [characterOrderLevel,n,Nat.cast_pow,Nat.cast_ofNat,Ideal.span_singleton_pow] using
      (characterOrderLevel_finite ι ψ (d.unop+1))
  exact arithmeticMonodromyTower_finitePrecision hU x (rows) d lc n
    (markedOrderCompactRows_exponent v w T ι ψ et J i d)

end DimensionGrowth.Deligne
