/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricPrecisionRestriction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticCoefficientComparison
import Mathlib.CategoryTheory.CatCommSq
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Fourier commutes with extension of the finite coefficient rings on the
whole geometric bounded constructible category at each dyadic precision. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ)
    {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (ef : E ≤ F) (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (n : ℕ)
local notation "A" K:arg => extensionIntegerLevel K n
local notation "χ" K:arg h:arg => extensionIntegerCharacter ι ψ K h n
local notation "G" K:arg h:arg => fieldBoundedCoordinateFourier k Ω m (χ K h) B (fourierOriginLift k) j
local notation "ρ" => extensionLevelInclusion ef n
local notation "flat" => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat ef n)).1
local notation "U" => boundedConstructibleFiniteRingRestrict (ρ) Ω m
local notation "L" => boundedConstructibleFlatExtend (ρ) (flat) Ω m

/-- The forward coefficient-extension square on arbitrary geometric complexes
is induced by the restriction square and the two Fourier equivalences. -/
def geometricLevelInclusion_extendFourierIso :
    (G E inc) ⋙ (L) ≅ (L) ⋙ (G F (inc.trans ef)) := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have eqv (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K]
      (h : characterCoefficientField ι ψ ≤ K) : (G K h).IsEquivalence :=
    fieldBoundedCoordinateFourier_isEquivalence k Ω m (A K) (χ K h) B (fourierOriginLift k) j IsCofiltered.nonempty.some
      (extensionIntegerCharacter_sum ι ψ K h odd nt n) (extensionIntegerCardUnit ι ψ K h odd n)
  let e := (G E inc).asEquivalence
  let f := (G F (inc.trans ef)).asEquivalence
  let sq : CatCommSq (U) f.functor e.functor (U) := ⟨fieldBoundedCoordinateFourierRestrictScalars B Ω (ρ)
    (χ E inc) (χ F (inc.trans ef)) (extensionLevelInclusion_character ef ι ψ inc n) m (fourierOriginLift k) j⟩
  let a := boundedConstructibleFlatAdjunction (ρ) (flat) Ω m
  exact ((conjugateIsoEquiv (e.toAdjunction.comp a) (a.comp f.toAdjunction)).symm (CatCommSq.vInv _ f e _ sq).iso).symm

end DimensionGrowth.Fourier
