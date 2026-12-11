/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualGeneratorsUnderCompactImage
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualFamilyLocus
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualPrecisionFamily

/-! All ordinary compact rows of an entire precision family again have
finite residual generators on a generic parameter chart. The output is
the original transition diagram and can be the input of the next step. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable (R : Type) [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0})
  {X Y : B.Scheme} [IsNoetherian Y.obj] [IsReduced Y.obj]
  (g : X.obj ⟶ Y.obj) [IsSeparated g] [LocallyOfFinitePresentation g] [QuasiCompact g]
  (J : CompactificationOf (Over.mk g))
  {I : Type*} (D : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} R X.obj) (m : ℕ) (pos : 0 < m)
  [Finite (R ⧸ Ideal.span ({(m:R)} : Set R))] (h : ResiduallyGeneratedPrecisionFamily R m D)
local notation "row" v:arg b:arg => ((D (b).1) ⋙ lowerShriekHomology R g J (b).2) ⋙ etaleModuleInverseImage.{0,0} R (v)

include h pos in
/-- The induction step works for a tuple of arbitrarily many preceding
degrees indexed by any type. It appends one degree, keeps the same
residual exponent and preserves the actual transition maps. -/
theorem residualPrecisionFamily_compactImage {η : Y.obj} (generic : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens, η ∈ V ∧ ∀ {W : Scheme.{0}} [IrreducibleSpace W], IsGeometricallyUnibranch W →
      ∀ (_ : GeometricPoint W) (v : W ⟶ Y.obj), Set.range v.base ⊆ (V : Set Y.obj) →
        ResiduallyGeneratedPrecisionFamily R m (fun b : I × ℤ ↦ row v b) := by
  obtain ⟨lc,N,T,ann,gen⟩ := h
  obtain ⟨V,hV,loc⟩ := compactResidualFamily_genericChart R B g J T m pos ann generic
  refine ⟨V,hV,fun {_} [_] uni x v sub ↦ ?_⟩
  let H (d : I × ℕᵒᵖ) : (ftlcProperty X.obj R).FullSubcategory := ⟨(D d.1).obj d.2,lc d.1 d.2⟩
  obtain ⟨c,A,kill,all⟩ := compactResidualGenerators_onChart R uni x g J v (I:=I × ℕᵒᵖ) T m pos ann (loc v sub)
  obtain ⟨localOn,tests⟩ := all H (fun Q _ _ _ base d ↦ gen Q base d.1 d.2)
  exact ⟨fun b t ↦ localOn (b.1,t) b.2,c,A,kill,fun Q _ _ _ base b t ↦ tests Q base (b.1,t) b.2⟩

end DimensionGrowth.Deligne
