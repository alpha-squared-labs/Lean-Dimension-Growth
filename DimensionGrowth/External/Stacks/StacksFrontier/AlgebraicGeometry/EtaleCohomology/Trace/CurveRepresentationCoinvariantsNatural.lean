/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveRepresentationCoinvariantsMap

/-! Naturality of the curve coinvariants map in its local system. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Stacks.GroupCohomology Stacks.Frobenius

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Stacks.EtaleCohomology

attribute [local instance] etaleModulesEnoughInjectivesZero'

section Psi

variable (B : BigEtaleSite.{u}) (U : B.Scheme) [ConnectedSpace U.obj] (y : GeometricPoint U.obj)
  {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (q : C ⟶ Spec (.of K))
  [IsCurve K q] [Smooth q] [IsProper q] (Λ : Type) [Ring Λ] [Fintype Λ]
  (hn : IsUnit ((Fintype.card Λ : ℕ) : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card Λ))
  (jC : U.obj ⟶ C) [IsOpenImmersion jC] (hfin : ((Set.range jC.base)ᶜ).Finite)

/-- **`ψ` is natural in the representation.** -/
theorem curveRepresentationCoinvariantsMap_naturality
    {N N' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup U.obj y)}
    (v : N ⟶ N')
    (x : ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ jC).obj ((representationSheaf B U y Λ).obj N))) :
    curveRepresentationCoinvariantsMap B U y q Λ hn hζ jC hfin N'
        ((((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
          ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((representationSheaf B U y Λ).map v))).hom
          x) =
      finiteTypeContinuousModuleCoinvariantsMap Λ _ v
        (curveRepresentationCoinvariantsMap B U y q Λ hn hζ jC hfin N x) := by
  let c : finiteTypeContinuousModuleCoinvariantsModule Λ _ N ⟶
      finiteTypeContinuousModuleCoinvariantsModule Λ _ N' :=
    ObjectProperty.homMk (ModuleCat.ofHom (finiteTypeContinuousModuleCoinvariantsMap Λ _ v))
  have hq := congrArg (representationSheaf B U y Λ).map
      (finiteTypeContinuousModuleCoinvariantsQuotient_naturality Λ _ v)
  have he := (representationSheafTrivialIsoConstant B U y Λ).hom.naturality c
  have key : (representationSheaf B U y Λ).map v ≫ (representationSheaf B U y Λ).map
      (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N') ≫
        (representationSheafTrivialIsoConstant B U y Λ).hom.app
            (finiteTypeContinuousModuleCoinvariantsModule Λ _ N') =
      ((representationSheaf B U y Λ).map (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N) ≫
        (representationSheafTrivialIsoConstant B U y Λ).hom.app
            (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)) ≫
        (constantSheaf U.obj.smallEtaleTopology (ModuleCat.{u + 1} Λ)).map
          ((ModuleCat.uliftFunctor.{0, u + 1} Λ).map ((ModuleCat.isFG Λ).ι.map c)) := by
    rw [← Category.assoc, ← (representationSheaf B U y Λ).map_comp, hq, (representationSheaf B U y
        Λ).map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) he
  have hm : ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
      ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((representationSheaf B U y Λ).map v)) ≫
      ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
      ((etaleModuleExtensionByZero.{u, 0} Λ jC).map
        ((representationSheaf B U y Λ).map (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N') ≫
          (representationSheafTrivialIsoConstant B U y Λ).hom.app
              (finiteTypeContinuousModuleCoinvariantsModule Λ _ N'))) =
      ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
          ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((representationSheaf B U y Λ).map
          (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N) ≫
          (representationSheafTrivialIsoConstant B U y Λ).hom.app
              (finiteTypeContinuousModuleCoinvariantsModule Λ _ N))) ≫
        ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
            ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((constantSheaf U.obj.smallEtaleTopology
            (ModuleCat.{u + 1} Λ)).map
          ((ModuleCat.uliftFunctor.{0, u + 1} Λ).map ((ModuleCat.isFG Λ).ι.map c)))) := by
    simp only [← Functor.map_comp, key]
  have h1 := congrArg (fun φ => φ.hom x) hm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have hτ := curveExtensionByZeroConstantTrace_naturality q Λ hn hζ jC hfin
    ((ModuleCat.uliftFunctor.{0, u + 1} Λ).map ((ModuleCat.isFG Λ).ι.map c))
    ((((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
        ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((representationSheaf B U y Λ).map
        (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N) ≫
          (representationSheafTrivialIsoConstant B U y Λ).hom.app
              (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)))).hom x)
  rw [curveRepresentationCoinvariantsMap_apply, curveRepresentationCoinvariantsMap_apply, h1, hτ,
    ulift_moduleEquiv_uliftFunctor_map]
  exact finiteTypeContinuousModuleCoinvariantsModuleEquiv_naturality Λ _ v _

/-- **`ψ` is natural in the representation**, as an equation of linear maps. -/
theorem curveRepresentationCoinvariantsMap_comp
    {N N' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup U.obj y)}
    (v : N ⟶ N') :
    curveRepresentationCoinvariantsMap B U y q Λ hn hζ jC hfin N' ∘ₗ
        (((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
          ((etaleModuleExtensionByZero.{u, 0} Λ jC).map ((representationSheaf B U y Λ).map v))).hom
              =
      finiteTypeContinuousModuleCoinvariantsMap Λ _ v ∘ₗ
        curveRepresentationCoinvariantsMap B U y q Λ hn hζ jC hfin N :=
  LinearMap.ext (curveRepresentationCoinvariantsMap_naturality B U y q Λ hn hζ jC hfin v)

end Psi

end Stacks.EtaleCohomology

end
