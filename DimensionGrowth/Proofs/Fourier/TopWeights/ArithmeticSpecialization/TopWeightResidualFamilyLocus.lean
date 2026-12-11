/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIteratedPrecisionOpen
import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyInverseImage

/-! On one neighbourhood of a target generic point, every compact degree
of every residual generator is lisse after any further parameter change. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 210000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (R : Type) [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0})
  {X Y : B.Scheme} [IsNoetherian Y.obj] [IsReduced Y.obj]
  (g : X.obj ⟶ Y.obj) [IsSeparated g] [LocallyOfFinitePresentation g] [QuasiCompact g]
  (J : CompactificationOf (Over.mk g)) {I : Type*} [Finite I] (T : I → (ftlcProperty X.obj R).FullSubcategory)
  (m : ℕ) (pos : 0 < m) (ann : ∀ i, m • 𝟙 (T i).obj = 0)
local notation "row" q:arg => lowerShriekHomology R g J (q)

include pos ann in
/-- All further parameter charts inside the common residual locus work,
with the coefficient still over the original ring. -/
theorem compactResidualFamily_genericChart {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ {Z : Scheme.{0}} (v : Z ⟶ Y.obj), Set.range v.base ⊆ (V : Set Y.obj) →
      ∀ (i : I) (q : ℤ), ftlcProperty Z R ((etaleModuleInverseImage.{0,0} R v).obj ((row q).obj (T i).obj)) := by
  classical
  have cons (i : I) : IsBigSiteConstructibleEtaleModule.{0,0} B X R (T i).obj :=
    isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X R _
      ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X R _).2 (T i).property)
  choose A mem good using fun i ↦ compactResidualRows_commonOpen R B g J (T i).obj (cons i) m pos (ann i) generic
  let V := ⨅ i, A i
  have hV : η ∈ V := by
    change η ∈ ((⨅ i, A i : Y.obj.Opens) : Set Y.obj)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr mem
  refine ⟨V,hV,fun v sub i q ↦ ?_⟩
  let p := IsOpenImmersion.lift V.ι v (by rwa [Scheme.Opens.range_ι])
  have fac : p ≫ V.ι = v := IsOpenImmersion.lift_fac _ _ _
  let F := (row q).obj (T i).obj
  have loc := good i V (iInf_le A i) q
  rw [←fac]
  exact isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageCompIso.{0,0} R p V.ι).app F).symm
    (AlgebraicGeometry.isFiniteTypeLocallyConstant_etaleModuleInverseImage p R _ loc)

end DimensionGrowth.Deligne
