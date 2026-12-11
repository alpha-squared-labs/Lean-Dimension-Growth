/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricOrderTruncations
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticOrdinaryImages

/-! Middle-perverse truncations at finite dyadic precision on arithmetic
affine space. Both ordinary finiteness and vanishing with support are
applied over the original perfect field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [PerfectField k] [NeZero (2:k)] (m a : ℕ)

/-- Every finite flat algebra at positive binary precision has genuine
perverse truncations over the perfect base field in every affine dimension. -/
theorem finiteFlat_arithmeticPerverseTruncations {A : Type} [CommRing A] [Finite A]
    (φ : ZMod (2^(a+1)) →+* A) (flat : φ.Flat) : HasVectorPerverseTruncations k m A := by
  let N := 2^(a+1)
  have one : IsUnit (2:k) := isUnit_iff_ne_zero.mpr (NeZero.ne 2)
  apply hasVectorPerverseTruncations_of_smoothDirectImages_flat k m N A φ flat (by simpa [N] using one.pow (a+1))
  intro W _ _ j _ e _ L loc q _ _
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact p := quasiCompact_of_compactSpace p
  have : LocallyOfFiniteType j := IsImmersion.instLocallyOfFiniteType j
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  have ann : ((2^(a+1):ℕ):A) = 0 := by rw [← map_natCast φ,ZMod.natCast_self,map_zero]
  exact arithmeticSeparatedOrdinaryImages_dyadic k A (a+1) ann p j L
    (isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant A loc) q

/-- In particular these truncations exist over the original arithmetic
field at every level of the coefficient order of the additive character. -/
theorem characterOrderLevel_arithmeticPerverseTruncations {K : Type} [Field K] [Fintype K]
    (ι : Coeff →+* ℂ) (ψ : AddChar K ℂ) :
    HasVectorPerverseTruncations k m (characterOrderLevel ι ψ (a+1)) :=
  finiteFlat_arithmeticPerverseTruncations k m a (characterOrderLevelScalar ι ψ (a+1))
    (characterOrderLevelScalar_flat ι ψ a)

/-- Every finite coefficient field, including a ramified extension, has
the perverse truncation triangles over the same arithmetic base. -/
theorem extensionIntegerLevel_arithmeticPerverseTruncations
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] :
    HasVectorPerverseTruncations k m (extensionIntegerLevel E a) := by
  let O := integralClosure ℤ_[2] E
  let J := Ideal.span ({(2:O)} : Set O)
  have ann : ((2^(a+1) : ℕ) : extensionIntegerLevel E a) = 0 := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    change (Ideal.Quotient.mk (J^(a+1)) 2)^(a+1) = 0
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ := ZMod.castHom (ringChar.dvd ann) (extensionIntegerLevel E a)
  exact finiteFlat_arithmeticPerverseTruncations k m a φ (extensionIntegerLevel_flat E a φ)

end DimensionGrowth.Fourier
