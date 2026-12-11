/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionCoefficientMate
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDerivedMate
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatCoefficientAdjunction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionPushout
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementLattices
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrecisionCoefficientMate
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsComp

/-! The mixed precision pushout is the mate used by the original universal
lattice functor, with both bounded constructible adjunctions unchanged. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

private theorem exactComposition_refl {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    (P : A ⥤ B) (S : B ⥤ C) [P.Additive] [S.Additive]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P] [PreservesFiniteLimits S] [PreservesFiniteColimits S] :
    exactDerivedCompositionIso (Iso.refl (P ⋙ S)) = mapDerivedCategoryPlusCompIso P S := by
  apply Iso.ext
  ext M : 2
  change _ ≫ (mapDerivedCategoryPlusNatTrans (𝟙 (P ⋙ S))).app M = _
  rw [mapDerivedCategoryPlusNatTrans_id_app,Category.comp_id]

section BoundedUnit
variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S) (flat : ρ.Flat)
    (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "ind" => etaleModuleExtendScalars ρ (V)
local notation "res" => etaleModuleRestrictScalars ρ (V)
local notation "a" => etaleModuleExtendScalarsAdj ρ (V)
local notation "Db" => boundedConstructibleFlatAdjunction ρ flat k m
local notation "P" T:arg => vectorBoundedConstructible k m T

private theorem boundedUnit (M : (P R).FullSubcategory) :
    letI := (a).isLeftAdjoint
    letI := (a).left_adjoint_additive
    letI := flatEtaleExtendScalars_preservesFiniteLimits ρ flat (V)
    ((Db).unit.app M).hom =
      ((a).mapDerivedCategoryPlusAdjunction.ofNatIsoRight (res).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).unit.app M.obj := by
  let := (a).isLeftAdjoint
  let := (a).left_adjoint_additive
  let := flatEtaleExtendScalars_preservesFiniteLimits ρ flat (V)
  change (P R).ι.map ((Db).unit.app M) = _
  unfold boundedConstructibleFlatAdjunction
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp

end BoundedUnit

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)
local notation "r" K:arg n:arg => extensionLatticeRestrict k m K n
local notation "e" n:arg => extensionLevelInclusion EF n
local notation "flat" n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "bAd" n:arg => boundedConstructibleFlatAdjunction (e n) (flat n) k m
local notation "bRes" n:arg => boundedConstructibleFiniteRingRestrict (e n) k m

/-- The adjacent pushout isomorphism has exactly the unit formula for the
square of restrictions used to build the forward functor on universal lattices. -/
theorem extensionFieldChange_precisionIso_unit (n : ℕ) (M : (P E n).FullSubcategory) :
    (bAd (n+1)).unit.app ((r E n).obj M) ≫
        (bRes (n+1)).map ((extensionFieldChange_precisionIso k m EF (Nat.le_succ n)).hom.app M) =
      (r E n).map ((bAd n).unit.app M) ≫
        (extensionLevelInclusion_reductionSquare k m EF n).inv.app _ := by
  let X := Spec (.of (MvPolynomial (Fin m) k))
  let d K := extensionIntegerReduce K (Nat.le_succ n)
  let i := extensionLevelInclusion EF
  let h := (i n).comp (d E)
  let push := extensionLevelInclusion_ringPushout EF (Nat.le_succ n)
  let adj (s : ℕ) := etaleModuleExtendScalarsAdj (i s) X
  let ext (s : ℕ) := etaleModuleExtendScalars (i s) X
  let res (s : ℕ) := etaleModuleRestrictScalars (i s) X
  let prec K := etaleModuleRestrictScalars (d K) X
  have (s : ℕ) : (ext s).IsLeftAdjoint := (adj s).isLeftAdjoint
  have (s : ℕ) : (ext s).Additive := (adj s).left_adjoint_additive
  have (s : ℕ) : PreservesFiniteLimits (ext s) := flatEtaleExtendScalars_preservesFiniteLimits _ (flat s) _
  let left := pushoutEtaleModuleScalarIso (d E) (i (n+1)) (d F) (i n) push X
  let low := etaleModuleRestrictScalarsComp (d E) (i n) h rfl X
  let high := etaleModuleRestrictScalarsComp (i (n+1)) (d F) h (pushoutScalar_comp _ _ _ _ push) X
  have u (Y : EtaleModules.{0,0} (A E n) X) :
      (prec E).map ((adj n).unit.app Y) ≫ (low ≪≫ high.symm).hom.app ((ext n).obj Y) =
        (adj (n+1)).unit.app ((prec E).obj Y) ≫ (res (n+1)).map ((left ≪≫ (Iso.refl _).symm).hom.app Y) := by
    simpa only [pushoutEtaleRestrictionSquare,Iso.trans_inv,Iso.symm_inv,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Iso.refl_inv,NatTrans.id_app,Category.comp_id] using
      (pushoutEtaleModuleScalarIso_unit (d E) (i (n+1)) (d F) (i n) push X Y).symm
  have der := exactDerivedSquare_unit (adj n) (adj (n+1)) left (Iso.refl _) low high u M.obj
  rw [exactComposition_refl] at der
  apply (P E (n+1)).ι.map_injective
  change ((bAd (n+1)).unit.app ((r E n).obj M)).hom ≫
      (res (n+1)).mapDerivedCategoryPlus.map (((extensionFieldChange_precisionIso k m EF (Nat.le_succ n)).hom.app M).hom) =
    (prec E).mapDerivedCategoryPlus.map (((bAd n).unit.app M).hom) ≫
      ((extensionLevelInclusion_reductionSquare k m EF n).inv.app _).hom
  rw [boundedUnit,boundedUnit]
  have le : ((extensionFieldChange_precisionIso k m EF (Nat.le_succ n)).hom.app M).hom =
      (exactDerivedCompositionIso left ≪≫ (mapDerivedCategoryPlusCompIso (ext n) (prec F)).symm).hom.app M.obj := by
    unfold extensionFieldChange_precisionIso exactDerivedCompositionIso
    change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc]
    rfl
  have ri : ((extensionLevelInclusion_reductionSquare k m EF n).inv.app ((boundedConstructibleFlatExtend (e n) (flat n) k m).obj M)).hom =
      (exactDerivedCompositionIso low ≪≫ (exactDerivedCompositionIso high).symm).hom.app ((ext n).mapDerivedCategoryPlus.obj M.obj) := by
    rfl
  rw [le,ri]
  exact der.symm

end DimensionGrowth.Fourier
