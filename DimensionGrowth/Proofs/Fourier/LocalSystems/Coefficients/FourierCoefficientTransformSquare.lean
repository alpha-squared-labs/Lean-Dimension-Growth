/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTowerAdjunction
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems

/-! Assembly of level comparisons using the transitions of the original
scalar extension functor on coefficient systems. -/
public noncomputable section
open CategoryTheory
namespace DimensionGrowth.Fourier.CoefficientSystem
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v₁ v₂ u₁ u₂
variable {C : ℕ → Type u₁} [∀ n, Category.{v₁} (C n)] {D : ℕ → Type u₂} [∀ n, Category.{v₂} (D n)]
    {R : ∀ n, C n ⥤ C (n+1)} {S : ∀ n, D n ⥤ D (n+1)}
    {L : ∀ n, C n ⥤ D n} {G : ∀ n, D n ⥤ C n}
    (a : ∀ n, L n ⊣ G n) (w : ∀ n, S n ⋙ G (n+1) ≅ G n ⋙ R n)
    (c : ∀ n, R n ⋙ L (n+1) ≅ L n ⋙ S n)
    (unit : ∀ n (Y : C n), (a (n+1)).unit.app ((R n).obj Y) ≫ (G (n+1)).map ((c n).hom.app Y) =
      (R n).map ((a n).unit.app Y) ≫ (w n).inv.app ((L n).obj Y))

include unit in
/-- A mate presented by a precision isomorphism acts on an arbitrary
transition by applying extension first and then its comparison component. -/
theorem extendTransition_eq_map_comp (n : ℕ) {X : C (n+1)} {Y : C n} (u : X ⟶ (R n).obj Y) :
    extendTransition a w n u = (L (n+1)).map u ≫ (c n).hom.app Y := by
  change ((a (n+1)).homEquiv _ _).symm ((u ≫ (R n).map ((a n).unit.app Y)) ≫ (w n).inv.app _) = _
  apply ((a (n+1)).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply,Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_unit,unit,Category.assoc]

variable (E : ∀ n, C n ⥤ C n) (F : ∀ n, D n ⥤ D n)
    (s : ∀ n, R n ⋙ E (n+1) ≅ E n ⋙ R n) (t : ∀ n, S n ⋙ F (n+1) ≅ F n ⋙ S n)
    (e : ∀ n, E n ⋙ L n ≅ L n ⋙ F n)
    (square : ∀ n (Y : C n),
      (L (n+1)).map ((s n).hom.app Y) ≫ (c n).hom.app ((E n).obj Y) ≫
        (S n).map ((e n).hom.app Y) =
      (e (n+1)).hom.app ((R n).obj Y) ≫ (F (n+1)).map ((c n).hom.app Y) ≫ (t n).hom.app ((L n).obj Y))

include unit square in
/-- A commutative square at the identity of each restricted input gives
a natural isomorphism of the two transformations on entire towers. -/
def transformExtendIso :
    transform R E s ⋙ extendByAdjunction a w ≅ extendByAdjunction a w ⋙ transform S F t := by
  refine NatIso.ofComponents (fun X ↦ isoMk (fun n ↦ (e n).app (X.level n)) (fun n ↦ ?_)) ?_
  · change extendTransition a w n ((E (n+1)).map (X.transition n) ≫ (s n).hom.app _) ≫ _ =
      _ ≫ (F (n+1)).map (extendTransition a w n (X.transition n)) ≫ (t n).hom.app _
    rw [extendTransition_eq_map_comp a w c unit,extendTransition_eq_map_comp a w c unit]
    simp only [Functor.map_comp,Category.assoc]
    simp only [Iso.app_hom] at *
    rw [square n (X.level n)]
    have h := (e (n+1)).hom.naturality (X.transition n)
    change (L (n+1)).map ((E (n+1)).map _) ≫ _ = _ ≫ (F (n+1)).map ((L (n+1)).map _) at h
    rw [reassoc_of% h]
  · intro X Y f
    apply Hom.ext
    funext n
    exact (e n).hom.naturality (f.app n)

end DimensionGrowth.Fourier.CoefficientSystem
