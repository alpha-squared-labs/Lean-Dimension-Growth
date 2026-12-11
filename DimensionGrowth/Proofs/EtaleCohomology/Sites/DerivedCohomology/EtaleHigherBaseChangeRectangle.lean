/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleSheafBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedBaseChangePasting
import all TauCeti.CategoryTheory.Sites.Pullback
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeContinuous
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsClosed.InverseImage

/-! Composition of the SGA 4 XII higher base-change maps. The two usual
constructions of the ordinary map transpose the same identification of
direct images. Its pasting law then lifts to every right-derived degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local instance adjointPush : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), (smallEtalePushforward f M).IsRightAdjoint :=
  fun {_ _} f ↦ inferInstanceAs ((push f R).IsRightAdjoint)

private theorem pullbackComp_named {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (w : h = f ≫ g) :
    (smallEtaleSheafPullbackComp' M f g h w).inv =
      eqToHom (congrArg (fun v ↦ arithmeticPullback v M) w) ≫ (arithmeticPullbackComp M f g).hom := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  simp only [smallEtaleSheafPullbackComp', smallEtalePushforwardComp', smallEtaleBaseChangeComp',
    eqToIso_refl, Iso.refl_trans, arithmeticPullbackComp, Iso.symm_hom, Functor.sheafPullbackComp',
    smallEtaleSheafAdjunction, smallEtaleBaseChangeComp]
  rfl

/-- The mate of the square of arithmetic inverse images agrees with the
Stacks construction using the square of direct images. -/
theorem comparison_eq_smallEtale {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (a : X' ⟶ X) (b : X' ⟶ Y') (w : a ≫ f = b ≫ g) :
    comparison (R := R) f g a b w = smallEtaleSheafBaseChange M g f b a w.symm := by
  apply (mateEquiv (smallEtaleSheafAdjunction M a) (smallEtaleSheafAdjunction M g)).injective
  change mateEquiv _ _ (mateEquiv (smallEtaleSheafAdjunction M f) (smallEtaleSheafAdjunction M b) _) = _
  rw [iterated_mateEquiv_conjugateEquiv]
  refine Eq.trans ?_ (mateEquiv_smallEtaleSheafBaseChange M g f b a w.symm).symm
  have sq : (arithmeticPullbackSquare M f g a b w).inv =
      (smallEtaleSheafPullbackComp' M b g (b ≫ g) rfl).hom ≫
        (smallEtaleSheafPullbackComp' M a f (b ≫ g) w.symm).inv := by
    rw [pullbackComp_named]
    simp only [arithmeticPullbackSquare, Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
    have eqInv : (smallEtaleSheafPullbackComp' M b g (b ≫ g) rfl).inv =
        (arithmeticPullbackComp M b g).hom := by simpa using pullbackComp_named (R := R) b g (b ≫ g) rfl
    rw [((Iso.inv_eq_inv (smallEtaleSheafPullbackComp' M b g (b ≫ g) rfl) (arithmeticPullbackComp M b g).symm).mp eqInv)]
    rfl
  rw [sq, ← conjugateEquiv_comp _ (smallEtaleSheafAdjunction M (b ≫ g)),
    conjugateEquiv_smallEtaleSheafPullbackComp'_hom, conjugateEquiv_smallEtaleSheafPullbackComp'_inv]
  rfl

section Rectangle

variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}
  (f₀ : X₀ ⟶ S₀) (f₁ : X₁ ⟶ S₁) (f₂ : X₂ ⟶ S₂)
  (u₁ : S₁ ⟶ S₀) (u₂ : S₂ ⟶ S₁) (v₁ : X₁ ⟶ X₀) (v₂ : X₂ ⟶ X₁)
  (w₁ : v₁ ≫ f₀ = f₁ ≫ u₁) (w₂ : v₂ ≫ f₁ = f₂ ≫ u₂)
  (w : (v₂ ≫ v₁) ≫ f₀ = f₂ ≫ (u₂ ≫ u₁))

private theorem comparison_rectangle :
    comparison (R := R) f₀ (u₂ ≫ u₁) (v₂ ≫ v₁) f₂ w =
      ((TwoSquare.vComp (comparison f₀ u₁ v₁ f₁ w₁) (comparison f₁ u₂ v₂ f₂ w₂)).whiskerLeft
        (arithmeticPullbackComp M v₂ v₁).inv).whiskerRight (arithmeticPullbackComp M u₂ u₁).hom := by
  rw [comparison_eq_smallEtale, comparison_eq_smallEtale, comparison_eq_smallEtale]
  have h := smallEtaleSheafBaseChange_paste M f₀ f₁ f₂ u₁ u₂ v₁ v₂ w₁.symm w₂.symm
  have cv : (smallEtaleSheafPullbackComp' M v₂ v₁ (v₂ ≫ v₁) rfl).inv =
      (arithmeticPullbackComp M v₂ v₁).hom := by simpa using pullbackComp_named (R := R) v₂ v₁ _ rfl
  have cu : (smallEtaleSheafPullbackComp' M u₂ u₁ (u₂ ≫ u₁) rfl).inv =
      (arithmeticPullbackComp M u₂ u₁).hom := by simpa using pullbackComp_named (R := R) u₂ u₁ _ rfl
  rw [cu, (Iso.inv_eq_inv _ (arithmeticPullbackComp M v₂ v₁).symm).mp cv] at h
  exact h

/-- For two commutative squares of schemes the SGA 4 higher base-change
map of their outer rectangle is the composite of the two maps, through
the canonical identifications of the pullbacks on the base and the source. -/
theorem higher_rectangle (F : Sheaf X₀.smallEtaleTopology M) (q : ℕ) :
    higher f₀ (u₂ ≫ u₁) (v₂ ≫ v₁) f₂ w F q =
      (arithmeticPullbackComp M u₂ u₁).hom.app (((push f₀ R).rightDerived q).obj F) ≫
        (arithmeticPullback u₂ M).map (higher f₀ u₁ v₁ f₁ w₁ F q) ≫
          higher f₁ u₂ v₂ f₂ w₂ ((arithmeticPullback v₁ M).obj F) q ≫
            ((push f₂ R).rightDerived q).map ((arithmeticPullbackComp M v₂ v₁).inv.app F) := by
  have {X Y : Scheme.{0}} (g : X ⟶ Y) : PreservesFiniteLimits (arithmeticPullback g M) :=
    EtaleNearbyCycles.pullback_finiteLimits g
  change (DerivedComparison.deriveSquare (comparison f₀ (u₂ ≫ u₁) (v₂ ≫ v₁) f₂ w) q).app F = _
  rw [comparison_rectangle f₀ f₁ f₂ u₁ u₂ v₁ v₂ w₁ w₂ w,
    DerivedComparison.deriveSquare_whiskerRight, DerivedComparison.deriveSquare_whiskerLeft,
    DerivedComparison.deriveSquare_vComp, Category.assoc]
  rfl

end Rectangle

end DimensionGrowth.EtaleBaseChange
