/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! A split quotient of the coefficient ring commutes with the full inverse
limit, after tensoring any diagram of modules with that quotient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
local notation "E" => ModuleCat.extendScalars.{0,0,0} p
local notation "U" => ModuleCat.restrictScalars.{0} p
local notation "S₀" => (U).obj (ModuleCat.of S S)
variable (s : (S₀) →ₗ[R] R)

def splitCoefficientApp (s : (S₀) →ₗ[R] R) (M : ModuleCat.{0} R) :
    (U).obj ((E).obj M) ⟶ M := by
  let g := (TensorProduct.lid R M).toLinearMap.comp (s.rTensor M)
  apply ModuleCat.ofHom (X := (U).obj ((E).obj M)) (Y := M)
  exact {
    toFun := fun x ↦ g x
    map_add' := g.map_add
    map_smul' := by
      intro r x
      change g (p r • (x : (E).obj M)) = r • g x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul a m =>
        change s (r • a) • m = r • (s a • m)
        rw [map_smul, smul_assoc] }

def splitCoefficientInclusion (s : (S₀) →ₗ[R] R) : (E) ⋙ (U) ⟶ 𝟭 (ModuleCat.{0} R) where
  app M := splitCoefficientApp p s M
  naturality := by
    intro M N f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a m =>
      change s a • f m = f (s a • m)
      rw [map_smul]

@[simp] theorem splitCoefficientInclusion_tmul (M : ModuleCat.{0} R) (a : (S₀)) (m : M) :
    (splitCoefficientInclusion p s).app M (a ⊗ₜ[R] m) = s a • m := rfl

def splitCoefficientRetract (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) : Retract ((E) ⋙ (U)) (𝟭 (ModuleCat.{0} R)) where
  i := splitCoefficientInclusion p s
  r := (extendRestrictScalarsAdj p).unit
  retract := by
    ext M : 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a m =>
      let := p.toAlgebra
      change (1 : S) ⊗ₜ[R,p] (s a • m) = a ⊗ₜ[R,p] m
      rw [← TensorProduct.smul_tmul]
      congr 1
      change p (s a) * 1 = a
      rw [section_eq,mul_one]

/-- The projector on the original module is multiplication by the lift of one. -/
theorem splitCoefficient_projector (s : (S₀) →ₗ[R] R) (M : ModuleCat.{0} R) :
    (extendRestrictScalarsAdj p).unit.app M ≫ (splitCoefficientInclusion p s).app M =
      s (1 : S) • 𝟙 M := by ext x; rfl

theorem restrictQuotientScalars_full (sur : Function.Surjective p) : (U).Full where
  map_surjective {M N} f := by
    let g : M →ₗ[S] N := {
      toFun := fun x ↦ f x
      map_add' := f.hom.map_add
      map_smul' := fun a x ↦ by
        obtain ⟨r,rfl⟩ := sur a
        exact f.hom.map_smul r x }
    exact ⟨ModuleCat.ofHom g, rfl⟩

theorem splitCoefficient_preservesLimit (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) {J : Type*} [Category* J] (D : J ⥤ ModuleCat.{0} R) :
    PreservesLimit D (E) := by
  have : PreservesLimit D ((E) ⋙ (U)) :=
    (ObjectProperty.preservesLimit D).prop_of_retract (splitCoefficientRetract p s section_eq)
      (inferInstance : PreservesLimit D (𝟭 (ModuleCat.{0} R)))
  have : (U).Full := restrictQuotientScalars_full p fun a ↦ ⟨s a, section_eq a⟩
  exact preservesLimit_of_reflects_of_preserves (E) (U)

end DimensionGrowth.BettiPhaseGraph
