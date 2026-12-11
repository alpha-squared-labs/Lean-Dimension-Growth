/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCoefficientExtension
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricRationalSystems
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierDyadicScalarExtension

/-! On bounded geometric lattices and their rational localization the normalized
Fourier transform commutes objectwise with every finite coefficient extension. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ) [FiniteDyadicLevelHom Ω m]
    {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (ef : E ≤ F) (B : BigEtaleSite.{0}) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (inc : characterCoefficientField ι ψ ≤ E) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "lat" K:arg => extensionBoundedLattices Ω m K
local notation "D" K:arg => extensionRationalSystems Ω m K
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q
local notation "T" K:arg h:arg => (extensionGeometricLatticeFourierEquivalence k Ω m K B ι ψ h j odd nt).functor
local notation "G" K:arg h:arg => (extensionGeometricRationalFourierEquivalence k Ω m K B ι ψ h j odd nt).functor
local notation "L" => extensionFieldChangeLattices Ω m ef
local notation "H" => extensionFieldChangeRational Ω m ef

/-- On a bounded universal geometric lattice the separate finite-precision
comparisons yield one isomorphism compatible with all transition maps. -/
theorem geometricLatticeFourier_compare (X : (lat E).FullSubcategory) :
    Nonempty ((L).obj ((T E inc).obj X) ≅ (T F (inc.trans ef)).obj ((L).obj X)) :=
  (dyadicLattice_iso_iff_levels Ω m _ _).mpr (fun n ↦
    ⟨(geometricLevelInclusion_extendFourierIso k Ω m ef B ι ψ inc j odd nt n).app (X.obj.level n)⟩)

/-- The comparison after inverting two holds on every geometric rational object. -/
theorem geometricRationalFourier_compare (Y : D E) :
    Nonempty ((H).obj ((G E inc).obj Y) ≅ (G F (inc.trans ef)).obj ((H).obj Y)) := by
  let X := (Q E).objPreimage Y
  let e := (Q E).objObjPreimageIso Y
  let ce := extensionGeometricRationalFourierLatticeSquare k Ω m E B ι ψ inc j odd nt
  let cf := extensionGeometricRationalFourierLatticeSquare k Ω m F B ι ψ (inc.trans ef) j odd nt
  let sq := extensionFieldChangeRationalSquare Ω m ef
  obtain ⟨v⟩ := geometricLatticeFourier_compare k Ω m ef B ι ψ inc j odd nt X
  exact ⟨(H).mapIso ((G E inc).mapIso e.symm ≪≫ ce.app X) ≪≫ sq.app _ ≪≫ (Q F).mapIso v ≪≫
    (cf.app _).symm ≪≫ (G F (inc.trans ef)).mapIso ((sq.app X).symm ≪≫ (H).mapIso e)⟩

end DimensionGrowth.Fourier
