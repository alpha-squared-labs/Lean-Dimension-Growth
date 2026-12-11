/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientReverseAdjunction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierSystemAdjointPair
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionPushout
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementLattices
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! Restricting an entire bounded universal lattice to the smaller
coefficient field by the reverse adjunction and the precision pushout. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "res" n:arg => boundedConstructibleFiniteRingRestrict (extensionLevelInclusion EF n) k m
local notation "rev" n:arg => extensionLevelInclusion_reverseAdjunction EF k m n
local notation "sq" n:arg => extensionFieldChange_precisionIso k m EF (Nat.le_succ n)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "levels" K:arg => extensionLatticeRestrict k m K

/-- The adjunction supplies transitions of an original lattice over the
smaller field while retaining the universal property at every precision. -/
@[expose] def extensionFieldRestrictionSystems :
    CoefficientSystem (levels F) ⥤ CoefficientSystem (levels E) :=
  CoefficientSystem.extendByAdjunction (fun n ↦ rev n) (fun n ↦ sq n)

/-- Restriction along a coefficient extension preserves uniform ordinary
cohomological bounds and hence the category of bounded universal lattices. -/
@[expose] def extensionFieldRestrictionLattices : (lat F).FullSubcategory ⥤ (lat E).FullSubcategory := by
  apply (lat E).lift ((lat F).ι ⋙ extensionFieldRestrictionSystems k m EF)
  intro X
  obtain ⟨a,b,bounds⟩ := X.property.1
  refine ⟨⟨a,b,fun n ↦ ?_⟩,CoefficientSystem.extendByAdjunction_universal _ _ X.obj X.property.2⟩
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let T := etaleModuleRestrictScalars (extensionLevelInclusion EF n) V
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app (X.obj.level n).obj.obj
  exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦
      (T.map_isZero ((DerivedCategory.Plus.isGE_iff ..).mp (bounds n).1 i hi)).of_iso (e i)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦
      (T.map_isZero ((DerivedCategory.Plus.isLE_iff ..).mp (bounds n).2 i hi)).of_iso (e i))⟩

/-- Restriction of a bounded universal lattice does not change its
geometric perverse upper support bounds. -/
theorem extensionFieldRestrictionLattices_upper_iff (X : (lat F).FullSubcategory) (b : ℤ) :
    extensionLatticeUpper k m E b ((extensionFieldRestrictionLattices k m EF).obj X) ↔
      extensionLatticeUpper k m F b X := by
  exact forall_congr' (fun n ↦ vectorUpperCondition_finiteRingRestrict_iff (extensionLevelInclusion EF n) k m _ b)

end DimensionGrowth.Fourier
