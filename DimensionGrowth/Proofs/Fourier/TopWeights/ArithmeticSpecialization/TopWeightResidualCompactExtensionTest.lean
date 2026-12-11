/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIteratedPrecisionOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightNestedWeakSerre

/-! Extension generators in the finite lisse source category test all
compact rows against a weak Serre property on any parameter chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf Stacks.EtaleCohomology
open scoped ZeroObject
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
variable (R : Type) [CommRing R] [IsNoetherianRing R] {X Y W : Scheme.{0}}
  (g : X ⟶ Y) (J : CompactificationOf (Over.mk g)) (v : W ⟶ Y)
local notation "P" => ftlcProperty X R
local notation "image" q:arg => lowerShriekHomology R g J (q) ⋙ etaleModuleInverseImage.{0,0} R v
/-- Control of all compact degrees for the generators extends to all
degrees of the original rows, before and after arbitrary base change. -/
theorem compactResidualRows_test_onChart {N : ℕ} {I : Type*} (T : Fin N → (ftlcProperty X R).FullSubcategory) (H : I → (ftlcProperty X R).FullSubcategory)
  (gen : ∀ (Q : ObjectProperty (ftlcProperty X R).FullSubcategory) [Q.ContainsZero] [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderExtensions], (∀ i, Q (T i)) → ∀ d, Q (H d))
    (Q : ObjectProperty (EtaleModules.{0,0} R W)) [Q.IsWeakSerreClass]
    (base : ∀ i q, Q ((image q).obj (T i).obj)) : ∀ d q, Q ((image q).obj (H d).obj) := by
  have : (P).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits (P).ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits (P).ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  let F := etaleModuleInverseImage.{0,0} R v
  let Q₀ := Q.inverseImage F
  have : Q₀.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage Q F
  let A : ObjectProperty (P).FullSubcategory := fun C ↦ ∀ q : ℤ, Q ((image q).obj C.obj)
  have : A.ContainsZero := ⟨0,isZero_zero _,fun q ↦
    Q.prop_of_isZero ((image q).map_isZero ((P).ι.map_isZero (isZero_zero _)))⟩
  have : A.IsClosedUnderIsomorphisms := ⟨fun e h q ↦ Q.prop_of_iso ((image q).mapIso ((P).ι.mapIso e)) (h q)⟩
  have : A.IsClosedUnderExtensions := ⟨fun {S} ex l r ↦
    prop_singleHomology_X₂_of_shortExact (derivedLowerShriek.{0,0} g J R) Q₀ (ex.map_of_exact (P).ι) l r⟩
  exact gen A base

end DimensionGrowth.Deligne
