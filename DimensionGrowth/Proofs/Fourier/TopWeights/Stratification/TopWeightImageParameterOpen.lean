/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen

/-! A companion obtained after first shrinking the parameter base can be
returned to the corresponding affine open on the original parameter scheme. -/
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
    {S : Scheme.{0}} [IsNormal S] (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) S) (V : S.Opens) (W : V.toScheme.Opens)
    [IrreducibleSpace W.toScheme] [IrreducibleSpace (V.ι ''ᵁ W).toScheme] (w : GeometricPoint W.toScheme) (x : GeometricPoint (V.ι ''ᵁ W).toScheme)
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)

/-- Replace two successive parameter opens by their image in the original
scheme, allowing any new mark on the image. -/
theorem finiteRealizableOnOpen_image (good : finiteRealizableOnOpen ι ψ (V.ι ≫ f) (D ⋙ pull V.ι) W w) :
    finiteRealizableOnOpen ι ψ f D (V.ι ''ᵁ W) x := by
  let j := (V.ι.isoImage W).inv
  let H := V.ι ''ᵁ W
  have side : j ≫ (W.ι ≫ V.ι) = H.ι := V.ι.isoImage_inv_ι W
  have h : j ≫ (W.ι ≫ V.ι ≫ f) = H.ι ≫ f := by simp only [←Category.assoc,←side]
  have ub : IsGeometricallyUnibranch W.toScheme := isGeometricallyUnibranch_of_isNormal
  have hb : IsGeometricallyUnibranch H.toScheme := isGeometricallyUnibranch_of_isNormal
  have deg (y : closedPoints H.toScheme) : residueFieldMapDegree j y = 1 := by
    let := (j.residueFieldMap y.val).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (j.residueFieldMap y.val))
  obtain ⟨l,r⟩ := finiteRealizable_pullback_degree_one ι ψ ub hb w j x ((D ⋙ pull V.ι) ⋙ pull W.ι) good.1 (W.ι ≫ V.ι ≫ f) deg good.2
  simp only [h] at r
  let e := Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D (etaleModuleInverseImageCompIso (O) W.ι V.ι).symm
  let e' := Functor.associator D (pull (W.ι ≫ V.ι)) (pull j) ≪≫
    Functor.isoWhiskerLeft D ((etaleModuleInverseImageCompIso (O) j (W.ι ≫ V.ι)).symm ≪≫ eqToIso (congrArg (etaleModuleInverseImage.{0,0} (O)) side))
  exact finiteRealizable_of_iso ι ψ hb x (H.ι ≫ f) (Functor.isoWhiskerRight e (pull j) ≪≫ e') l r

end DimensionGrowth.Deligne
