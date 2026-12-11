/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso

/-! Composition of constant coefficient comparisons on exact derived functors. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier

local notation "η" F:arg => (Functor.mapDerivedCategorySingleFunctor F 0)

/-- A square of sheaf maps and the comparison on single complexes give
the composition law for their derived coefficient maps. -/
theorem phaseExactSingle_comparison {C₁ C₂ C₃ : Type*}
    [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
    [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₁ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    {V : C₁} {W : C₂} {M : C₃} (a : F.obj V ⟶ W) (b : G.obj W ⟶ M)
    (ab : H.obj V ⟶ M) (e : G.obj (F.obj V) ⟶ H.obj V)
    (cD : G.mapDerivedCategory.obj (F.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C₁ 0).obj V)) ⟶
      H.mapDerivedCategory.obj ((DerivedCategory.singleFunctor C₁ 0).obj V))
    (sheaf : G.map a ≫ b = e ≫ ab)
    (deriv : cD ≫ (η H).hom.app V = G.mapDerivedCategory.map ((η F).hom.app V) ≫
      (η G).hom.app (F.obj V) ≫ (DerivedCategory.singleFunctor C₃ 0).map e) :
    G.mapDerivedCategory.map ((η F).hom.app V ≫ (DerivedCategory.singleFunctor C₂ 0).map a) ≫
        (η G).hom.app W ≫ (DerivedCategory.singleFunctor C₃ 0).map b =
      cD ≫ (η H).hom.app V ≫ (DerivedCategory.singleFunctor C₃ 0).map ab := by
  let S := DerivedCategory.singleFunctor C₃ 0
  have nat := (η G).hom.naturality a
  change G.mapDerivedCategory.map ((DerivedCategory.singleFunctor C₂ 0).map a) ≫ (η G).hom.app W =
    (η G).hom.app (F.obj V) ≫ S.map (G.map a) at nat
  change _ ≫ _ ≫ S.map b = _ ≫ _ ≫ S.map ab
  rw [G.mapDerivedCategory.map_comp,Category.assoc,← Category.assoc _ ((η G).hom.app W),nat,Category.assoc,
    ← S.map_comp,sheaf,S.map_comp,← Category.assoc cD,deriv]
  simp only [S,Category.assoc]


end DimensionGrowth.Fourier
