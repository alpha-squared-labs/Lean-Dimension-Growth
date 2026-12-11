/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeCoefficientSplitting
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso

/-! A retract of the identity among the coefficient functors detects
all maps, including derived maps inducing zero on ordinary cohomology. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem faithfulDerived_of_retraction {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) (G : B ⥤ A)
    [T.Additive] [G.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (u : 𝟭 A ⟶ T ⋙ G) (v : T ⋙ G ⟶ 𝟭 A)
    (ret : u ≫ v = 𝟙 _) : T.mapDerivedCategory.Faithful := by
  let I := (𝟭 A).mapDerivedCategory
  let H := (T ⋙ G).mapDerivedCategory
  let a := mapDerivedNatTrans u
  let b := mapDerivedNatTrans v
  have ab : a ≫ b = 𝟙 I := by
    rw [← mapDerivedNatTrans_comp,ret]
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) fun K ↦ ?_
    simp [I,← cancel_mono ((𝟭 A).mapDerivedCategoryFactors.hom.app K),mapDerivedNatTrans_factors_app]
  have : I.Faithful := Functor.Faithful.of_iso (Functor.mapDerivedCategoryIdIso A).symm
  have : H.Faithful := by
    constructor
    intro X Y f g h
    apply I.map_injective
    have r : a.app Y ≫ b.app Y = 𝟙 (I.obj Y) := congr_app ab Y
    calc
      I.map f = (I.map f ≫ a.app Y) ≫ b.app Y := by rw [Category.assoc,r,Category.comp_id]
      _ = (I.map g ≫ a.app Y) ≫ b.app Y := by rw [a.naturality,a.naturality,h]
      _ = I.map g := by rw [Category.assoc,r,Category.comp_id]
  exact Functor.Faithful.of_comp_iso (Functor.mapDerivedCategoryCompIso T G)

variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (flat : (algebraMap R S).Flat)
    (k : Type) [Field k] (m : ℕ)

include b in
/-- Positive-rank free extension is faithful on bounded constructible
complexes over the original arithmetic vector space. -/
theorem boundedConstructibleFreeExtend_faithful (i : Fin d) :
    (boundedConstructibleFlatExtend (algebraMap R S) flat k m).Faithful := by
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let T := etaleModuleExtendScalars (algebraMap R S) V
  let G := etaleModuleRestrictScalars (algebraMap R S) V
  let adj := etaleModuleExtendScalarsAdj (algebraMap R S) V
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits _ flat _
  obtain ⟨u,v,ret,_⟩ := exists_freeCoefficientSplitting b V
  have := faithfulDerived_of_retraction T G (u i) (v i) (ret i)
  let J (A : Type) [CommRing A] [Finite A] := (vectorBoundedConstructible k m A).ι ⋙ DerivedCategory.Plus.ι
  refine ⟨fun h ↦ (J R).map_injective (T.mapDerivedCategory.map_injective ?_)⟩
  exact congrArg (J S).map h

end DimensionGrowth.Fourier
