/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! The abelian group of compatible maps of coefficient systems, and
additivity of the functors obtained from levelwise additive functors. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive
namespace DimensionGrowth.Fourier.CoefficientSystem
universe v u
variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)]
    {R : ∀ n, C n ⥤ C (n+1)} [∀ n, (R n).Additive]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[expose] def compatible (X Y : CoefficientSystem R) : AddSubgroup (∀ n, X.level n ⟶ Y.level n) where
  carrier := {f | ∀ n, X.transition n ≫ (R n).map (f n) = f (n+1) ≫ Y.transition n}
  zero_mem' := by intro n; simp
  add_mem' {f g} hf hg := by
    intro n
    simp only [Pi.add_apply,Functor.map_add,comp_add,add_comp,hf n,hg n]
  neg_mem' {f} hf := by
    intro n
    simp only [Pi.neg_apply,Functor.map_neg,comp_neg,neg_comp,hf n]

@[expose] def compatibleEquiv (X Y : CoefficientSystem R) : (X ⟶ Y) ≃ compatible X Y where
  toFun f := ⟨f.app,f.naturality⟩
  invFun f := ⟨f.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance preadditive : Preadditive (CoefficientSystem R) where
  homGroup X Y := (compatibleEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g := Hom.ext (by funext n; exact add_comp _ _ _ (f.app n) (f'.app n) (g.app n))
  comp_add _ _ _ f g g' := Hom.ext (by funext n; exact comp_add _ _ _ (f.app n) (g.app n) (g'.app n))

instance evaluation_additive (n : ℕ) : (evaluation (R := R) n).Additive where
  map_add := rfl

instance transform_additive (F : ∀ n, C n ⥤ C n) [∀ n, (F n).Additive] (s : ∀ n, R n ⋙ F (n+1) ≅ F n ⋙ R n) :
    (transform R F s).Additive where
  map_add {X Y f g} := Hom.ext (by funext n; exact (F n).map_add)

end DimensionGrowth.Fourier.CoefficientSystem
