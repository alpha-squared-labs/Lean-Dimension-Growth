/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericBinaryFiniteness
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionIntegerLevels
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderRepresentationLevels
import Mathlib.Algebra.Module.ZMod
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks

/-! Finite-precision middle-perverse truncations in every affine dimension,
over the geometric field, including the integers of ramified finite
extensions of the coefficient field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]

/-- The actual character-order coefficients have perverse truncations at
every positive precision on geometric affine space of any dimension. -/
theorem characterOrderLevel_geometricPerverseTruncations {K : Type} [Field K] [Fintype K]
    (ι : Coeff →+* ℂ) (ψ : AddChar K ℂ) (m a : ℕ) :
    HasVectorPerverseTruncations k m (characterOrderLevel ι ψ (a+1)) :=
  characterOrderLevel_perverseTruncations_of_genericOrdinaryImagesBelow ι ψ k m
    (isUnit_iff_ne_zero.mpr (NeZero.ne 2)) (genericOrdinaryImagesBelow_binary k m) a

/-- Over the same geometric field the truncations exist for any finite
flat coefficient algebra at a given dyadic precision. -/
theorem finiteFlat_geometricPerverseTruncations (m a : ℕ) {A : Type} [CommRing A] [Finite A]
    (φ : ZMod (2^(a+1)) →+* A) (flat : φ.Flat) : HasVectorPerverseTruncations k m A := by
  let unit : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (NeZero.ne 2)
  apply hasVectorPerverseTruncations_of_flatScalarExtension k m φ flat (by simpa using unit.pow (a+1))
  intro S _ _ j _ e _ L loc q _ _
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth e _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal S := isNormal_of_smooth (j ≫ p)
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  apply lisseImage_primePower_of_residueLisse 2 a j q _ L loc
  intro r _ G lc
  apply immersion_directImages_of_genericOrdinaryImagesBelow k (ZMod 2)
    (genericOrdinaryImagesBelow_binary k m) p j _ G
    (isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant (ZMod 2) lc) r
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (j ≫ p)]
  exact_mod_cast Nat.lt_succ_of_le (vectorSmoothStratum_dimension_le k m j e)

variable (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E]
local notation "O" => integralClosure ℤ_[2] E
local notation "I" => Ideal.span ({(2:O)} : Set (O))

/-- Every positive quotient of the full coefficient integer ring is flat
over the corresponding binary quotient, including for ramified fields. -/
theorem extensionIntegerLevel_flat (a : ℕ) (φ : ZMod (2^(a+1)) →+* extensionIntegerLevel E a) : φ.Flat := by
  let := φ.toAlgebra
  have eq : (I)^(a+1) = (Ideal.span ({algebraMap ℤ_[2] (O) 2} : Set (O)))^(a+1) := by rw [map_ofNat]
  let e := (Ideal.quotientEquivAlgOfEq ℤ_[2] eq).toLinearEquiv.trans
    (Katz.ProjectivePencil.principalPowerCoordinates (padicIntegerRingBasis 2 E) 2 (a+1))
  let z := e.toAddEquiv.trans
    (AddEquiv.piCongrRight fun _ ↦ EtaleSpecialization.coefficientTowerResidue 2 a)
  let v := LinearEquiv.ofBijective (z.toAddMonoidHom.toZModLinearMap (2^(a+1))) z.bijective
  exact Module.Flat.of_linearEquiv v

/-- Perverse truncations for the entire integer ring of any finite field
of definition at every positive binary precision and in every dimension. -/
theorem extensionIntegerLevel_geometricPerverseTruncations (m a : ℕ) :
    HasVectorPerverseTruncations k m (extensionIntegerLevel E a) := by
  have ann : ((2^(a+1) : ℕ) : extensionIntegerLevel E a) = 0 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change (Ideal.Quotient.mk ((I)^(a+1)) 2)^(a+1) = 0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ := ZMod.castHom (ringChar.dvd ann) (extensionIntegerLevel E a)
  exact finiteFlat_geometricPerverseTruncations k m a φ (extensionIntegerLevel_flat E a φ)

end DimensionGrowth.Fourier
