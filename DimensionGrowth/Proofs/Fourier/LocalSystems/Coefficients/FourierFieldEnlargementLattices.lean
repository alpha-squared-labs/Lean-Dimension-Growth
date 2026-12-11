/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatCoefficientAdjunction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionLevelFlatness
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionMiddleSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsComp
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! Forward change between the actual integer coefficient fields on whole
universal lattices. Adjunction transfers each initial reduction arrow, and
flatness preserves the two ordinary cohomological bounds uniformly in precision. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (EF : E ≤ F)
local notation "A" K:arg n:arg => extensionIntegerLevel K n
local notation "P" K:arg n:arg => vectorBoundedConstructible k m (A K n)
local notation "R" K:arg n:arg => extensionLatticeRestrict k m K n
local notation "res" n:arg => boundedConstructibleFiniteRingRestrict (extensionLevelInclusion EF n) k m
local notation "flat" n:arg => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
local notation "ind" n:arg => boundedConstructibleFlatExtend (extensionLevelInclusion EF n) (flat n) k m
local notation "ad" n:arg => boundedConstructibleFlatAdjunction (extensionLevelInclusion EF n) (flat n) k m
local notation "lat" K:arg => extensionBoundedLattices k m K

/-- On the bounded constructible categories, changing the coefficient field
by restriction commutes with the adjacent integral precision restriction. -/
def extensionLevelInclusion_reductionSquare (n : ℕ) :
    (R F n) ⋙ (res (n+1)) ≅ (res n) ⋙ (R E n) := by
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let d K := extensionIntegerReduce K (Nat.le_succ n)
  let e := extensionLevelInclusion EF
  let h := (e n).comp (d E)
  have sq : h = (d F).comp (e (n+1)) := RingHom.ext fun z ↦ (extensionLevelInclusion_reduce EF (Nat.le_succ n) z).symm
  let c := mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso (etaleModuleRestrictScalarsComp (e (n+1)) (d F) h sq V)
  let b := mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso (etaleModuleRestrictScalarsComp (d E) (e n) h rfl V)
  apply ((P E (n+1)).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (P F n).ι (c ≪≫ b.symm)

/-- Forward extension, with the actual semilinear maps at each precision. -/
@[expose] def extensionFieldChangeSystems : CoefficientSystem (extensionLatticeRestrict k m E) ⥤
    CoefficientSystem (extensionLatticeRestrict k m F) :=
  CoefficientSystem.extendByAdjunction (fun n ↦ ad n) (extensionLevelInclusion_reductionSquare k m EF)
local notation "G" => extensionFieldChangeSystems k m EF

/-- The exact inclusion of finite coefficient rings preserves the chosen ordinary cohomological window. -/
theorem extensionFieldChangeLevel_bounds (n : ℕ) (Y : (P E n).FullSubcategory) (a b : ℤ) (l : Y.obj.IsGE a) (h : Y.obj.IsLE b) :
    ((ind n).obj Y).obj.IsGE a ∧ ((ind n).obj Y).obj.IsLE b := by
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let T := etaleModuleExtendScalars (extensionLevelInclusion EF n) V
  let adj := etaleModuleExtendScalarsAdj (extensionLevelInclusion EF n) V
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits _ (flat n) _
  let e (i : ℤ) := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app Y.obj.obj
  exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun i hi ↦ (T.map_isZero ((DerivedCategory.Plus.isGE_iff ..).mp l i hi)).of_iso (e i)),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦ (T.map_isZero ((DerivedCategory.Plus.isLE_iff ..).mp h i hi)).of_iso (e i))⟩

/-- Extension along the integer coefficient field inclusion preserves the
same uniform ordinary bounds and the universal property at every precision. -/
@[expose] def extensionFieldChangeLattices : (lat E).FullSubcategory ⥤ (lat F).FullSubcategory := by
  apply (lat F).lift ((lat E).ι ⋙ (G))
  intro X
  obtain ⟨a,b,bounds⟩ := X.property.1
  exact ⟨⟨a,b,fun n ↦ extensionFieldChangeLevel_bounds k m EF n (X.obj.level n) a b (bounds n).1 (bounds n).2⟩,
    CoefficientSystem.extendByAdjunction_universal _ _ X.obj X.property.2⟩

/-- Every perverse upper support bound holds on the enlarged lattice if it
holds on the initial lattice at all its precisions. -/
theorem extensionFieldChangeLattices_upper (X : (lat E).FullSubcategory) (t : ℤ)
    (upper : extensionLatticeUpper k m E t X) :
    extensionLatticeUpper k m F t ((extensionFieldChangeLattices k m EF).obj X) :=
  fun n ↦ vectorUpperCondition_flatExtend _ (flat n) k m (X.obj.level n) t (upper n)

end DimensionGrowth.Fourier
