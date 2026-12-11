/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTensor
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange
import StacksFrontier.Homology.KFlat.ScalarBaseChange

/-! A first-precision sheaf tensored with an integral coefficient is
the restriction of a tensor over the actual finite quotient, even
when scalar extension along the quotient is not exact. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Fourier
open EtaleLinearHom BettiPhaseGraph
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (q : R →+* S) (X : Scheme.{0})
local notation "J" => X.smallEtaleTopology
local notation "res" => ModuleCat.restrictScalars.{0} q
local notation "extS" => ModuleCat.extendScalars.{0,0,0} q
local notation "sh" T:arg => presheafToSheaf (J) (ModuleCat.{0} T)

/-- Projection formula on the original small-coefficient site. -/
def residualCoefficientTensorIso (G : ModSheaf X S) (F : ModSheaf X R) :
    (tensorCoefficientRight F).obj ((restrictCoeff X q).obj G) ≅
      (restrictCoeff X q).obj (G ⊗ (extendCoeff X q).obj F) := by
  let E := F.obj ⋙ (extS)
  let a : ((G.obj ⊗ E) ⋙ (res)) ≅ ((G.obj ⋙ (res)) ⊗ F.obj) :=
    NatIso.ofComponents (fun U ↦ _root_.projectionFormulaIso q (G.obj.obj U) (F.obj.obj U)) (fun f ↦ by
      change (res).map ((G.obj.map f) ⊗ₘ ((extS).map (F.obj.map f))) ≫ _ =
        _ ≫ ((res).map (G.obj.map f) ⊗ₘ (F.obj.map f))
      rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,Functor.map_comp,Category.assoc,
        _root_.projectionFormulaIso_natural_right,← Category.assoc,_root_.projectionFormulaIso_natural_left,Category.assoc])
  let e := sheafComposeNatIso (J) (res) (sheafificationAdjunction (J) (ModuleCat.{0} S))
    (sheafificationAdjunction (J) (ModuleCat.{0} R))
  exact (sh R).mapIso a.symm ≪≫ e.app (G.obj ⊗ E) ≪≫ (restrictCoeff X q).mapIso
    ((Functor.Monoidal.μIso (sh S) G.obj E).symm ≪≫ ((sheafificationIso G).symm ⊗ᵢ Iso.refl _))

end DimensionGrowth.Fourier
