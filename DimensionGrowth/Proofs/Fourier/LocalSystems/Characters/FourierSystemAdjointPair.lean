/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction

/-! The Hom-adjunction of whole coefficient towers. Its compatibility
condition is precisely the equation for their original transition arrows. -/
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

/-- Action of a family of functors on whole towers via its commuting
restriction squares, possibly between distinct coefficient categories. -/
@[expose] def changeSystems : CoefficientSystem S ⥤ CoefficientSystem R where
  obj Y := ⟨fun n ↦ (G n).obj (Y.level n),fun n ↦ (G (n+1)).map (Y.transition n) ≫ (w n).hom.app _⟩
  map f := ⟨fun n ↦ (G n).map (f.app n), fun n ↦ by
    have sq := (w n).hom.naturality (f.app n)
    dsimp only [Functor.comp_map] at sq
    rw [Category.assoc,← sq,← Category.assoc,← Functor.map_comp,f.naturality,Functor.map_comp,Category.assoc]⟩
  map_id _ := Hom.ext (by funext n; exact (G n).map_id _)
  map_comp f g := Hom.ext (by funext n; exact (G n).map_comp (f.app n) (g.app n))

private theorem adjointFamilies_iff (X : CoefficientSystem R) (Y : CoefficientSystem S)
    (f : ∀ n, (L n).obj (X.level n) ⟶ Y.level n) (n : ℕ) :
    (extendTransition a w n (X.transition n) ≫ (S n).map (f n) = f (n+1) ≫ Y.transition n) ↔
      X.transition n ≫ (R n).map (((a n).homEquiv _ _) (f n)) =
        ((a (n+1)).homEquiv _ _) (f (n+1)) ≫ ((changeSystems w).obj Y).transition n := by
  let e := transitionHomEquiv a w n (X.level (n+1)) (Y.level n)
  rw [← e.injective.eq_iff]
  change transitionHomEquiv a w n _ _ (_ ≫ _) = _ ↔ _
  rw [extendTransition_precomp]
  change _ = ((a (n+1)).homEquiv _ _) (_ ≫ _) ≫ (w n).hom.app _ ↔ _
  rw [Adjunction.homEquiv_naturality_right,Category.assoc]
  rfl

private def towerHomEquiv (X : CoefficientSystem R) (Y : CoefficientSystem S) :
    ((extendByAdjunction a w).obj X ⟶ Y) ≃ (X ⟶ (changeSystems w).obj Y) where
  toFun f := ⟨fun n ↦ ((a n).homEquiv _ _) (f.app n),fun n ↦ (adjointFamilies_iff a w X Y f.app n).mp (f.naturality n)⟩
  invFun g := ⟨fun n ↦ ((a n).homEquiv _ _).symm (g.app n),fun n ↦
    (adjointFamilies_iff a w X Y (fun j ↦ ((a j).homEquiv _ _).symm (g.app j)) n).mpr
      (by simpa only [Equiv.apply_symm_apply] using g.naturality n)⟩
  left_inv f := Hom.ext (by funext n; exact ((a n).homEquiv _ _).symm_apply_apply _)
  right_inv g := Hom.ext (by funext n; exact ((a n).homEquiv _ _).apply_symm_apply _)

/-- The extension constructed from the two level adjunctions is left
adjoint to the levelwise right functors with their given squares. -/
def changeSystemsAdjunction : extendByAdjunction a w ⊣ changeSystems w :=
  Adjunction.mkOfHomEquiv {
    homEquiv := towerHomEquiv a w
    homEquiv_naturality_left_symm f g := Hom.ext (by
      funext n
      exact (a n).homEquiv_naturality_left_symm (f.app n) (g.app n))
    homEquiv_naturality_right f g := Hom.ext (by
      funext n
      exact (a n).homEquiv_naturality_right (f.app n) (g.app n)) }

end DimensionGrowth.Fourier.CoefficientSystem
