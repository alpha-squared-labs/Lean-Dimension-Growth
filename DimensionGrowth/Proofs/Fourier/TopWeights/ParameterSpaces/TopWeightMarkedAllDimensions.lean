/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSelectedAllDimensions
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightGeometricOrderRows

/-! The compact rows used in the original arithmetic top-weight comparison
on a marked chart in every generic fibre dimension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K R : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing R] [Algebra k R]
    [IsIntegral (Spec (.of R))] [IsNormal (Spec (.of R))]
    {m : ℕ} (v w : Fin m) [Nontrivial (markedChartRing R w)] (C : OpenClosedCut (Spec (.of (Poly R m))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (f : Spec (.of R) ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "cm" => markedChartRing R w
local notation "X" => Spec (.of (cm))
local notation "baseS" => Spec (.of R)
local notation "π" => markedChartStructure R w
local notation "c" i:arg => algebraMap (Poly R m) (cm) (MvPolynomial.X (i))
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" z:arg => etaleModuleInverseImage.{0,0} (O) (z)

include odd in
/-- One affine open gives all compact rows, actual dyadic levels and
geometric marks on the arithmetic graph. The selector is arbitrary on the generic fibre. -/
theorem markedOrderCompactRows_allDimensions
    (et : Algebra.Etale (cm) (Cover (c w))) (J : CompactificationOf (Over.mk (π))) :
    ∃ W : (baseS).Opens, IsAffineOpen W ∧ (W : Set (baseS)).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme]
      (y : GeometricPoint W.toScheme) (i : ℤ),
        finiteRealizableOnOpen ι ψ f (markedOrderCompactRows v w C ι ψ et J i) W y := by
  have : IsLocallyNoetherian (baseS) := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing R := isLocallyNoetherian_Spec.mp ‹IsLocallyNoetherian (baseS)›
  have : IsNoetherianRing (cm) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : Smooth (π) := (markedChart_smooth R w).smooth
  have : LocallyOfFiniteType (π) := inferInstance
  let := ((algebraMap R (cm)).comp (algebraMap k R)).toAlgebra
  have unit : IsUnit (c w) := IsLocalization.Away.algebraMap_isUnit (S:=cm) (MvPolynomial.X w)
  have two : IsUnit (2 : cm) := by simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (cm))
  let T := C.pull (markedChartOpen R w)
  let D := selectedOrderDiagram (c v) (c w) T ι ψ et
  obtain ⟨W,aff,ne,good⟩ := selectedOrderRows_allDimensions (c v) (c w) unit two et T ι ψ odd f (𝟙 (X)) (π) J
  refine ⟨W,aff,ne,?_⟩
  intro ir y i
  let e := Functor.isoWhiskerLeft D (etaleModuleInverseImageIdIso (O) (X)) ≪≫ D.rightUnitor
  have iso := Functor.isoWhiskerRight (Functor.isoWhiskerRight e (lowerShriekHomology (O) (π) J i)) (pull W.ι)
  exact finiteRealizable_of_iso ι ψ isGeometricallyUnibranch_of_isNormal y (W.ι ≫ f) iso (good y i).1 (good y i).2

end DimensionGrowth.Deligne
