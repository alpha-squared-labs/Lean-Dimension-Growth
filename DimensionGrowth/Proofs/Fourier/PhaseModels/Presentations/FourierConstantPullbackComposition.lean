/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckPullbackUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback

/-! Pullback of the constant coefficient is Cartesian on a deck square.
The proof by evaluating transposes on constant sections follows the abelian
case in StacksFrontier, ProperBaseChange.ConstantSheafInverseImage. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private theorem transposeComp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ C} {P : D ⥤ E} {Q : E ⥤ D}
    (a : F ⊣ G) (b : P ⊣ Q) {A : C} {B : D} {K : E} (x : F.obj A ⟶ B) (y : P.obj B ⟶ K) :
    (a.comp b).homEquiv A K (P.map x ≫ y) = a.homEquiv A B x ≫ G.map (b.homEquiv B K y) := by
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv _ _ (b.homEquiv _ _ (P.map x ≫ y)) = _
  rw [b.homEquiv_naturality_left x y,a.homEquiv_naturality_right x (b.homEquiv B K y)]

variable (Λ : Type) [CommRing Λ] {X Y Z : Scheme.{0}}
private theorem constantPullbackTranspose (i : Y ⟶ X)
    (A : ModuleCat.{1} Λ) :
    ((constantSheafAdj _ _ (etaleSiteTerminalIsTerminal X)).comp
          (etaleModuleInverseImageAdj.{0,0} Λ i)).homEquiv A
        ((constantSheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)).obj A)
        ((etaleModuleInverseImageConstantIso.{0,0} Λ i).hom.app A) =
      Stacks.ConstantSheaf.constantSheafSection Y.smallEtaleTopology _ A
        ((smallEtaleBaseChange i).obj (etaleSiteTerminal X)) := by
  rw [etaleModuleInverseImageConstantIso_eq, Adjunction.homEquiv_unit]
  exact (Adjunction.unit_leftAdjointUniq_hom_app _ _ A).trans
    (Stacks.ConstantSheaf.constantSheafAdj_unit_app_eq Y.smallEtaleTopology _ _ A)

/-- The transpose along the constant-sheaf adjunction of the site of `X` followed by any
adjunction is the transpose along that adjunction, evaluated on the canonical section over the
terminal object. -/
private theorem constantCompTranspose {D : Type*} [Category D]
    {L : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ) ⥤ D}
    {R : D ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)} (adj : L ⊣ R)
    (A : ModuleCat.{1} Λ) (W : D)
    (θ : L.obj ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj A) ⟶ W) :
    ((constantSheafAdj _ _ (etaleSiteTerminalIsTerminal X)).comp adj).homEquiv A W θ =
      Stacks.ConstantSheaf.constantSheafSection X.smallEtaleTopology _ A
          (etaleSiteTerminal X) ≫
        (adj.homEquiv _ W θ).hom.app (op (etaleSiteTerminal X)) := by
  rw [Adjunction.comp_homEquiv]
  exact Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply_eq X.smallEtaleTopology _ _ A _ _

/-- The transpose of the constant-sheaf comparison along the inverse-image adjunction carries the
canonical section of the constant sheaf over an étale `U` to the canonical section over the base
change of `U`. -/
theorem phaseConstantSection_pullback (i : Y ⟶ X)
    (A : ModuleCat.{1} Λ) (U : X.Etale) :
    Stacks.ConstantSheaf.constantSheafSection X.smallEtaleTopology _ A U ≫
        ((etaleModuleInverseImageAdj.{0,0} Λ i).homEquiv _ _
          ((etaleModuleInverseImageConstantIso.{0,0} Λ i).hom.app A)).hom.app (op U) =
      Stacks.ConstantSheaf.constantSheafSection Y.smallEtaleTopology _ A
        ((smallEtaleBaseChange i).obj U) := by
  have hT := (constantCompTranspose Λ
    (etaleModuleInverseImageAdj.{0,0} Λ i) A _
    ((etaleModuleInverseImageConstantIso.{0,0} Λ i).hom.app A)).symm.trans
      (constantPullbackTranspose Λ i A)
  rw [Stacks.ConstantSheaf.constantSheafSection_comp X.smallEtaleTopology _ A
    ((etaleModuleInverseImageAdj.{0,0} Λ i).homEquiv _ _
      ((etaleModuleInverseImageConstantIso.{0,0} Λ i).hom.app A))
    ((etaleSiteTerminalIsTerminal X).from U), hT]
  exact Stacks.ConstantSheaf.constantSheafSection_restrict Y.smallEtaleTopology _ A
    ((smallEtaleBaseChange i).map ((etaleSiteTerminalIsTerminal X).from U))

/-- The canonical pullback of a constant module is compatible with a named composite. -/
theorem phaseConstantPullback_comp (a : Y ⟶ X) (b : Z ⟶ Y) (ba : Z ⟶ X)
    (hba : ba = b ≫ a) (A : ModuleCat.{1} Λ) :
    (etaleModuleInverseImage.{0,0} Λ b).map
          ((etaleModuleInverseImageConstantIso.{0,0} Λ a).hom.app A) ≫
        (etaleModuleInverseImageConstantIso.{0,0} Λ b).hom.app A =
      (etaleModuleInverseImageCompIso'.{0,0} Λ b a ba hba).inv.app
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj A) ≫
        (etaleModuleInverseImageConstantIso.{0,0} Λ ba).hom.app A := by
  have hconj := unit_conjugateEquiv (etaleModuleInverseImageAdj.{0,0} Λ ba)
    ((etaleModuleInverseImageAdj.{0,0} Λ a).comp
      (etaleModuleInverseImageAdj.{0,0} Λ b))
    (etaleModuleInverseImageCompIso'.{0,0} Λ b a ba hba).inv
    ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj A)
  have mate : conjugateEquiv (etaleModuleInverseImageAdj.{0,0} Λ ba)
      ((etaleModuleInverseImageAdj.{0,0} Λ a).comp (etaleModuleInverseImageAdj.{0,0} Λ b))
      (etaleModuleInverseImageCompIso'.{0,0} Λ b a ba hba).inv =
        (smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv :=
    Equiv.apply_symm_apply _ _
  rw [mate] at hconj
  have hL : ((etaleModuleInverseImageAdj.{0,0} Λ a).comp
        (etaleModuleInverseImageAdj.{0,0} Λ b)).homEquiv _ _
          ((etaleModuleInverseImage.{0,0} Λ b).map
              ((etaleModuleInverseImageConstantIso.{0,0} Λ a).hom.app A) ≫
            (etaleModuleInverseImageConstantIso.{0,0} Λ b).hom.app A) =
      (etaleModuleInverseImageAdj.{0,0} Λ a).homEquiv _ _
          ((etaleModuleInverseImageConstantIso.{0,0} Λ a).hom.app A) ≫
        (etaleModuleDirectImage.{0,0} Λ a).map
          ((etaleModuleInverseImageAdj.{0,0} Λ b).homEquiv _ _
            ((etaleModuleInverseImageConstantIso.{0,0} Λ b).hom.app A)) := by
    exact transposeComp _ _ _ _
  have hR : ((etaleModuleInverseImageAdj.{0,0} Λ a).comp
        (etaleModuleInverseImageAdj.{0,0} Λ b)).homEquiv _ _
          ((etaleModuleInverseImageCompIso'.{0,0} Λ b a ba hba).inv.app
              ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj A) ≫
            (etaleModuleInverseImageConstantIso.{0,0} Λ ba).hom.app A) =
      (etaleModuleInverseImageAdj.{0,0} Λ ba).homEquiv _ _
          ((etaleModuleInverseImageConstantIso.{0,0} Λ ba).hom.app A) ≫
        (smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv.app
          ((constantSheaf Z.smallEtaleTopology (ModuleCat.{1} Λ)).obj A) := by
    have hnat : (smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv.app
            ((etaleModuleInverseImage.{0,0} Λ ba).obj
              ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)).obj A)) ≫
          (etaleModuleDirectImage.{0,0} Λ b ⋙ etaleModuleDirectImage.{0,0} Λ a).map
            ((etaleModuleInverseImageConstantIso.{0,0} Λ ba).hom.app A) =
        (etaleModuleDirectImage.{0,0} Λ ba).map
            ((etaleModuleInverseImageConstantIso.{0,0} Λ ba).hom.app A) ≫
          (smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv.app
            ((constantSheaf Z.smallEtaleTopology (ModuleCat.{1} Λ)).obj A) :=
      ((smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv.naturality _).symm
    conv_lhs => rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, ← hconj]
    rw [Category.assoc, hnat, ← Category.assoc, ← Adjunction.homEquiv_unit]
  have hsec : Stacks.ConstantSheaf.constantSheafSection Z.smallEtaleTopology _ A
          ((smallEtaleBaseChange ba).obj (etaleSiteTerminal X)) ≫
        ((smallEtalePushforwardComp' b a ba hba (ModuleCat.{1} Λ)).inv.app
            ((constantSheaf Z.smallEtaleTopology (ModuleCat.{1} Λ)).obj A)).hom.app
          (op (etaleSiteTerminal X)) =
      Stacks.ConstantSheaf.constantSheafSection Z.smallEtaleTopology _ A
        ((smallEtaleBaseChange b).obj
          ((smallEtaleBaseChange a).obj (etaleSiteTerminal X))) := by
    change _ ≫ ((constantSheaf _ _).obj A).obj.map _ = _
    exact Stacks.ConstantSheaf.constantSheafSection_restrict Z.smallEtaleTopology _ A
      ((smallEtaleBaseChangeComp' b a ba hba).inv.app (etaleSiteTerminal X))
  refine (((constantSheafAdj _ _ (etaleSiteTerminalIsTerminal X)).comp
    ((etaleModuleInverseImageAdj.{0,0} Λ a).comp
      (etaleModuleInverseImageAdj.{0,0} Λ b))).homEquiv A _).injective ?_
  rw [constantCompTranspose, constantCompTranspose, hL, hR]
  simp only [sheaf_comp_hom_app, ← Category.assoc]
  rw [phaseConstantSection_pullback Λ a A (etaleSiteTerminal X),
    phaseConstantSection_pullback Λ ba A (etaleSiteTerminal X)]
  exact (phaseConstantSection_pullback Λ b A
    ((smallEtaleBaseChange a).obj (etaleSiteTerminal X))).trans hsec.symm

end DimensionGrowth.Fourier
