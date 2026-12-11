/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticCohomologyFinite
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierShriekGeneratorExtFinite
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricOrderTruncations

/-! Hom finiteness for the actual bounded constructible category at every
dyadic precision on affine space over an odd finite field. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard padicIntAlgebraOfRat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (m : ℕ)

/-- On arithmetic affine space the Ext groups of any two constructible
sheaves of finite dyadic modules are finite in every degree. -/
theorem arithmetic_finiteConstructibleExt (Λ : Type) [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) : HasFiniteConstructibleExt k m Λ :=
  hasFiniteConstructibleExt_of_finiteTypeCohomology Λ k m (fun p _ _ _ M c q ↦
    finiteType_finiteModuleCohomology k Λ a ann p M c q)

/-- Arbitrary bounded ordinary amplitudes are allowed on both sides. -/
theorem arithmetic_finiteBoundedConstructibleHom (Λ : Type) [CommRing Λ] [Finite Λ]
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) (X Y : (vectorBoundedConstructible k m Λ).FullSubcategory) :
    Finite (X ⟶ Y) :=
  finiteHom_boundedConstructible_of_sheafExt k m Λ (arithmetic_finiteConstructibleExt k m Λ a ann) X Y

/-- The positive precision n+1 quotient of the integer ring is killed by
the corresponding power of two, independently of the ramification index. -/
theorem extensionIntegerLevel_twoPow_zero (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (n : ℕ) :
    ((2^(n+1) : ℕ) : extensionIntegerLevel E n) = 0 := by
  let O := integralClosure ℤ_[2] E
  let J := Ideal.span ({(2:O)} : Set O)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  change (Ideal.Quotient.mk (J^(n+1)) 2)^(n+1) = 0
  rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- Finite Hom sets for the integer-ring levels of any finite 2-adic
coefficient field, including ramified fields. -/
theorem extensionIntegerLevel_finiteHom (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E] (n : ℕ) (X Y : (vectorBoundedConstructible k m (extensionIntegerLevel E n)).FullSubcategory) :
    Finite (X ⟶ Y) :=
  arithmetic_finiteBoundedConstructibleHom k m _ (n+1) (extensionIntegerLevel_twoPow_zero E n) X Y

end DimensionGrowth.Fourier
