/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-! A commuting square of right adjoints transports systems by its left mate.
Initial reduction arrows stay initial by the hom adjunction at both levels. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier.CoefficientSystem
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v₁ v₂ u₁ u₂
variable {C : ℕ → Type u₁} [∀ n, Category.{v₁} (C n)] {D : ℕ → Type u₂} [∀ n, Category.{v₂} (D n)]
    {R : ∀ n, C n ⥤ C (n+1)} {S : ∀ n, D n ⥤ D (n+1)}
    {L : ∀ n, C n ⥤ D n} {G : ∀ n, D n ⥤ C n}
    (a : ∀ n, L n ⊣ G n) (w : ∀ n, S n ⋙ G (n+1) ≅ G n ⋙ R n)

private def transitionHomEquiv (n : ℕ) (X : C (n+1)) (Y : D n) :
    ((L (n+1)).obj X ⟶ (S n).obj Y) ≃ (X ⟶ (R n).obj ((G n).obj Y)) where
  toFun f := ((a (n+1)).homEquiv _ _) f ≫ (w n).hom.app Y
  invFun g := ((a (n+1)).homEquiv _ _).symm (g ≫ (w n).inv.app Y)
  left_inv f := by simp
  right_inv g := by simp

/-- The mate transition along a commutative square of restriction functors. -/
def extendTransition (n : ℕ) {X : C (n+1)} {Y : C n} (u : X ⟶ (R n).obj Y) :
    (L (n+1)).obj X ⟶ (S n).obj ((L n).obj Y) :=
  (transitionHomEquiv a w n X _).symm (u ≫ (R n).map ((a n).unit.app Y))

private theorem transitionHomEquiv_left (n : ℕ) {X X' : C (n+1)} {Y : D n}
    (f : X' ⟶ X) (h : (L (n+1)).obj X ⟶ (S n).obj Y) :
    transitionHomEquiv a w n _ _ ((L (n+1)).map f ≫ h) = f ≫ transitionHomEquiv a w n _ _ h := by
  change ((a (n+1)).homEquiv _ _) (_ ≫ _) ≫ _ = f ≫ _ ≫ _
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]

private theorem transitionHomEquiv_right (n : ℕ) {X : C (n+1)} {Y Z : D n}
    (h : (L (n+1)).obj X ⟶ (S n).obj Y) (f : Y ⟶ Z) :
    transitionHomEquiv a w n _ _ (h ≫ (S n).map f) = transitionHomEquiv a w n _ _ h ≫ (R n).map ((G n).map f) := by
  change ((a (n+1)).homEquiv _ _) (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _
  rw [Adjunction.homEquiv_naturality_right,Category.assoc,Category.assoc]
  exact congrArg (fun t ↦ ((a (n+1)).homEquiv _ _) h ≫ t) ((w n).hom.naturality f)

private theorem extendTransition_precomp (n : ℕ) {X : C (n+1)} {Y : C n} {Z : D n}
    (u : X ⟶ (R n).obj Y) (f : (L n).obj Y ⟶ Z) :
    transitionHomEquiv a w n _ _ (extendTransition a w n u ≫ (S n).map f) =
      u ≫ (R n).map (((a n).homEquiv _ _) f) := by
  rw [transitionHomEquiv_right,extendTransition,Equiv.apply_symm_apply,Category.assoc,← Functor.map_comp]
  rfl

/-- The forward change of coefficients on systems, with the transition at
each precision transposed along the two level adjunctions. -/
@[expose] def extendByAdjunction : CoefficientSystem R ⥤ CoefficientSystem S where
  obj X := ⟨fun n ↦ (L n).obj (X.level n),fun n ↦ extendTransition a w n (X.transition n)⟩
  map f := ⟨fun n ↦ (L n).map (f.app n),fun n ↦ by
    apply (transitionHomEquiv a w n _ _).injective
    rw [extendTransition_precomp,transitionHomEquiv_left]
    change _ = _ ≫ (transitionHomEquiv a w n _ _) ((transitionHomEquiv a w n _ _).symm _)
    rw [Equiv.apply_symm_apply]
    have nat := (a n).unit.naturality (f.app n)
    dsimp only [Functor.id_map,Functor.comp_map] at nat
    rw [Adjunction.homEquiv_unit,← nat,Functor.map_comp,← Category.assoc,f.naturality,Category.assoc]⟩
  map_id _ := Hom.ext (by funext n; exact (L n).map_id _)
  map_comp f g := Hom.ext (by funext n; exact (L n).map_comp (f.app n) (g.app n))

@[simp] theorem extendByAdjunction_level (X : CoefficientSystem R) (n : ℕ) :
    ((extendByAdjunction a w).obj X).level n = (L n).obj (X.level n) := rfl

private def reductionEquiv {A B : Type*} [Category* A] [Category* B] {T : A ⥤ B}
    {X : B} {Y : A} (u : X ⟶ T.obj Y) (h : IsInitial (StructuredArrow.mk u)) (Z : A) :
    (Y ⟶ Z) ≃ (X ⟶ T.obj Z) where
  toFun f := u ≫ T.map f
  invFun g := (h.to (StructuredArrow.mk g)).right
  left_inv f := congrArg CommaMorphism.right (h.hom_ext _ (StructuredArrow.homMk' (StructuredArrow.mk u) f))
  right_inv g := StructuredArrow.w (h.to (StructuredArrow.mk g))

private def initialOfReductionEquiv {A B : Type*} [Category* A] [Category* B] {T : A ⥤ B}
    {X : B} {Y : A} (u : X ⟶ T.obj Y) (h : ∀ Z : A, Function.Bijective (fun f : Y ⟶ Z ↦ u ≫ T.map f)) :
    IsInitial (StructuredArrow.mk u) where
  desc s := StructuredArrow.homMk (((h s.pt.right).surjective s.pt.hom).choose) (((h s.pt.right).surjective s.pt.hom).choose_spec)
  uniq s m _ := by
    apply StructuredArrow.ext
    exact (h s.pt.right).injective ((StructuredArrow.w m).trans (((h s.pt.right).surjective s.pt.hom).choose_spec).symm)

/-- Forward scalar change carries every universal transition to a universal
transition when the two restriction functors commute. -/
theorem extendByAdjunction_universal (X : CoefficientSystem R) (h : hasUniversalReductions R X) :
    hasUniversalReductions S ((extendByAdjunction a w).obj X) := by
  intro n
  refine ⟨initialOfReductionEquiv _ (fun Z ↦ ?_)⟩
  let u := X.transition n
  let e := ((a n).homEquiv (X.level n) Z).trans ((reductionEquiv u (h n).some _).trans
    (transitionHomEquiv a w n (X.level (n+1)) Z).symm)
  have he (f : (L n).obj (X.level n) ⟶ Z) : e f = extendTransition a w n u ≫ (S n).map f :=
    (Equiv.symm_apply_eq _).mpr (extendTransition_precomp a w n u f).symm
  exact (funext he) ▸ e.bijective

end DimensionGrowth.Fourier.CoefficientSystem
