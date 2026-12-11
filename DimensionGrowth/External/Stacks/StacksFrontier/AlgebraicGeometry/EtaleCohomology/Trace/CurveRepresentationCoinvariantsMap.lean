/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FiniteTypeContinuousModuleCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveConstantModuleCohomology

/-! The map from second compactly supported cohomology to coinvariants on a smooth model. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Stacks.GroupCohomology Stacks.Frobenius

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Stacks.EtaleCohomology

/-- **Three commutative squares of linear maps compose.** -/
theorem linearMap_comp_three_squares {R : Type*} [Ring R] {A A' B B' C C' E E' : Type*}
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup C]
    [AddCommGroup C'] [AddCommGroup E] [AddCommGroup E'] [Module R A] [Module R A'] [Module R B]
    [Module R B'] [Module R C] [Module R C'] [Module R E] [Module R E']
    {S : A →ₗ[R] B} {S' : A' →ₗ[R] B'} {h₀ : A →ₗ[R] A'} {h₁ : B →ₗ[R] B'} {P : B →ₗ[R] C}
    {P' : B' →ₗ[R] C'} {h₂ : C →ₗ[R] C'} {ψ : C →ₗ[R] E} {ψ' : C' →ₗ[R] E'} {h₃ : E →ₗ[R] E'}
    (hS : S' ∘ₗ h₀ = h₁ ∘ₗ S) (hP : P' ∘ₗ h₁ = h₂ ∘ₗ P) (hψ : ψ' ∘ₗ h₂ = h₃ ∘ₗ ψ) :
    (ψ' ∘ₗ P' ∘ₗ S') ∘ₗ h₀ = h₃ ∘ₗ ψ ∘ₗ P ∘ₗ S := by
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, hS, ← LinearMap.comp_assoc S h₁ P', hP,
    LinearMap.comp_assoc, ← LinearMap.comp_assoc _ h₂ ψ', hψ, LinearMap.comp_assoc]

/-- The category of étale sheaves of `Λ`-modules, for `Λ : Type`, has enough injectives. -/
local instance etaleModulesEnoughInjectivesZero' (Λ : Type) [Ring Λ] (Y : Scheme.{u}) :
    EnoughInjectives (EtaleModules.{u, 0} Λ Y) :=
  etaleModules_enoughInjectives.{u, 0} Λ Y

/-- `ULift.moduleEquiv` intertwines `ModuleCat.uliftFunctor.map φ` with `φ`. -/
lemma ulift_moduleEquiv_uliftFunctor_map (Λ : Type) [Ring Λ] {E E' : ModuleCat.{u + 1} Λ}
    (φ : E ⟶ E') (w : (ModuleCat.uliftFunctor.{0, u + 1} Λ).obj E) :
    ULift.moduleEquiv.{0} (R := Λ) (ConcreteCategory.hom ((ModuleCat.uliftFunctor.{0, u + 1} Λ).map
        φ) w) =
      ConcreteCategory.hom φ (ULift.moduleEquiv.{0} (R := Λ) w) := rfl

section Psi

variable (B : BigEtaleSite.{u}) (U : B.Scheme) [ConnectedSpace U.obj] (y : GeometricPoint U.obj)
  {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}} (q : C ⟶ Spec (.of K))
  [IsCurve K q] [Smooth q] [IsProper q] (Λ : Type) [Ring Λ] [Fintype Λ]
  (hn : IsUnit ((Fintype.card Λ : ℕ) : K)) {ζ : K} (hζ : IsPrimitiveRoot ζ (Fintype.card Λ))
  (jC : U.obj ⟶ C) [IsOpenImmersion jC] (hfin : ((Set.range jC.base)ᶜ).Finite)

omit [Fintype Λ] in
/-- The universe lift of the coinvariants `N_π` of a finite `Λ`-module `N` is finite. -/
instance finite_ulift_coinvariants [Finite Λ]
    (N : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup U.obj y)) :
    Finite ((ModuleCat.uliftFunctor.{0, u + 1} Λ).obj
      ((ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _ N))) := by
  have : Module.Finite Λ ((ModuleCat.isFG Λ).ι.obj
      (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)) :=
    (finiteTypeContinuousModuleCoinvariantsModule Λ _ N).property
  have : Finite ((ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)) :=
    Module.finite_of_finite Λ
  exact Finite.of_equiv _ Equiv.ulift.symm

/-- **`ψ_N : H²(C, j_! ℱ_N) ⟶ N_π`** for a finite `Λ`-module `N` with continuous action of
`π = π₁(U, y)`: `H²` of the largest constant quotient `ℱ_N ⟶ (N_π)_U`, followed by
`H²(C, j_!(N_π)_U) ≅ N_π`. -/
def curveRepresentationCoinvariantsMap
    (N : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup U.obj y)) :
    ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ jC).obj ((representationSheaf B U y Λ).obj N)) →ₗ[Λ]
      Stacks.Trace.coinvariants (finiteTypeContinuousModuleRepresentation Λ _ N) :=
  (finiteTypeContinuousModuleCoinvariantsModuleEquiv Λ _ N).toLinearMap ∘ₗ
    (ULift.moduleEquiv.{0} (R := Λ)
      (M := (ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _
          N))).toLinearMap ∘ₗ
    (curveExtensionByZeroConstantTrace q Λ hn hζ jC hfin
      ((ModuleCat.uliftFunctor.{0, u + 1} Λ).obj
        ((ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _
            N)))).toLinearMap ∘ₗ
    (((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
      ((etaleModuleExtensionByZero.{u, 0} Λ jC).map
        ((representationSheaf B U y Λ).map (finiteTypeContinuousModuleCoinvariantsQuotient Λ _ N) ≫
          (representationSheafTrivialIsoConstant B U y Λ).hom.app
            (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)))).hom

/-- `curveRepresentationCoinvariantsMap` evaluated at a class `x`, as the composite of its
factors applied to `x`. -/
lemma curveRepresentationCoinvariantsMap_apply
    (N : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ (EtaleFundamentalGroup U.obj y))
    (x : ((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).obj
        ((etaleModuleExtensionByZero.{u, 0} Λ jC).obj ((representationSheaf B U y Λ).obj N))) :
    curveRepresentationCoinvariantsMap B U y q Λ hn hζ jC hfin N x =
      finiteTypeContinuousModuleCoinvariantsModuleEquiv Λ _ N (ULift.moduleEquiv.{0} (R := Λ)
        (M := (ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _ N))
        (curveExtensionByZeroConstantTrace q Λ hn hζ jC hfin
        ((ModuleCat.uliftFunctor.{0, u + 1} Λ).obj
          ((ModuleCat.isFG Λ).ι.obj (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)))
        ((((etaleModuleGlobalSections.{u, 0} Λ C).rightDerivedPlus ((2 : ℕ) : ℤ)).map
          ((etaleModuleExtensionByZero.{u, 0} Λ jC).map
            ((representationSheaf B U y Λ).map (finiteTypeContinuousModuleCoinvariantsQuotient Λ _
                N) ≫
              (representationSheafTrivialIsoConstant B U y Λ).hom.app
                (finiteTypeContinuousModuleCoinvariantsModule Λ _ N)))).hom x))) := rfl

end Psi

end Stacks.EtaleCohomology

end
