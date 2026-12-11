/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen

/-! Transport from a normal parameter open to its image under an open
immersion into a possibly nonnormal parameter scheme. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 170000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {S V : Scheme.{0}} (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) S) (v : V ⟶ S) [IsOpenImmersion v] (W : V.Opens) [IsNormal W.toScheme]
    [IrreducibleSpace W.toScheme] [IrreducibleSpace (v ''ᵁ W).toScheme] (w : GeometricPoint W.toScheme) (x : GeometricPoint (v ''ᵁ W).toScheme)
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)

/-- A normal marked open maps to a good open through any open immersion,
including into a possibly nonnormal ambient parameter scheme. -/
theorem finiteRealizableOnOpen_normalImage (good : finiteRealizableOnOpen ι ψ (v ≫ f) (D ⋙ pull v) W w) :
    finiteRealizableOnOpen ι ψ f D (v ''ᵁ W) x := by
  let j := (v.isoImage W).inv
  let H := v ''ᵁ W
  have side : j ≫ (W.ι ≫ v) = H.ι := v.isoImage_inv_ι W
  have h : j ≫ (W.ι ≫ v ≫ f) = H.ι ≫ f := by simp only [←Category.assoc,←side]
  have ub : IsGeometricallyUnibranch W.toScheme := isGeometricallyUnibranch_of_isNormal
  have : IsNormal H.toScheme := isNormal_of_isOpenImmersion j
  have hb : IsGeometricallyUnibranch H.toScheme := isGeometricallyUnibranch_of_isNormal
  have deg (y : closedPoints H.toScheme) : residueFieldMapDegree j y = 1 := by
    let := (j.residueFieldMap y.val).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (j.residueFieldMap y.val))
  obtain ⟨l,r⟩ := finiteRealizable_pullback_degree_one ι ψ ub hb w j x ((D ⋙ pull v) ⋙ pull W.ι) good.1 (W.ι ≫ v ≫ f) deg good.2
  simp only [h] at r
  let e := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso (O) W.ι v).symm
  let e' := Functor.associator D (pull (W.ι ≫ v)) (pull j) ≪≫
    Functor.isoWhiskerLeft D ((etaleModuleInverseImageCompIso (O) j (W.ι ≫ v)).symm ≪≫ eqToIso (congrArg (etaleModuleInverseImage.{0,0} (O)) side))
  exact finiteRealizable_of_iso ι ψ hb x (H.ι ≫ f) (Functor.isoWhiskerRight e (pull j) ≪≫ e') l r

end DimensionGrowth.Deligne
