/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactTowerIsogenies
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteOrderParameterRows

/-! A source restriction, including restriction to a reduced radicial model,
retains the original dyadic comparison with the pulled-back adic sheaf. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- Pull back a dyadic comparison at all precisions along an arbitrary source
map, retaining the original coefficient order and the reindexing. -/
theorem orderModel_inverseImage {R : Type} [CommRing R] (c : ℤ_[2] →+* R) (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
    (j : Y ⟶ X) (G : LAdicSheaf.{0,1} B X 2) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} R X.obj) (prec : ℕᵒᵖ ⥤ ℕᵒᵖ)
    (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G) (prec ⋙ D ⋙ etaleModuleRestrictScalars c X.obj)) :
    DyadicallyIsogenous (LAdicSheaf.padicTower B Y 2 (LAdicSheaf.inverseImage j G))
      (prec ⋙ (D ⋙ etaleModuleInverseImage.{0,0} R (B.inclusion.map j)) ⋙ etaleModuleRestrictScalars c Y.obj) := by
  let p := etaleModuleInverseImage.{0,0} ℤ_[2] (B.inclusion.map j)
  let H := (Functor.whiskeringRight ℕᵒᵖ _ _).obj p
  have : H.Additive := ⟨by intros; exact NatTrans.ext (funext fun _ ↦ p.map_add)⟩
  let a := DyadicallyIsogenous.of_iso (LAdicSheaf.padicTowerInverseImageIso B 2 j G).symm
  let e := Functor.isoWhiskerLeft (prec ⋙ D) (etaleModuleInverseImageRestrictScalars c (B.inclusion.map j))
  exact a.trans ((model.map H).trans (DyadicallyIsogenous.of_iso e))

end DimensionGrowth.Deligne
