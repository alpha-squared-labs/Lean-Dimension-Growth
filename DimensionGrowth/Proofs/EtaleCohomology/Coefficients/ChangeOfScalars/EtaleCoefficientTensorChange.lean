/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquareMap
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-! Scalar extension on the small étale site preserves tensor products,
including reduction modulo a nonflat coefficient quotient. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite
namespace DimensionGrowth.EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{0} S

/-- Extending a sheafification agrees with sheafifying the extended
presheaf, by the two adjunctions to the same restriction functor. -/
def extendSheafification (q : R →+* S) (P : X.Etaleᵒᵖ ⥤ (M)) :
    (extendCoeff X q).obj ((presheafToSheaf (J) (M)).obj P) ≅
      (presheafToSheaf (J) (N)).obj (P ⋙ ModuleCat.extendScalars.{0,0,0} q) :=
  (((sheafificationAdjunction (J) (M)).comp (coeffAdj X q)).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} q).whiskerRight X.Etaleᵒᵖ).comp
      (sheafificationAdjunction (J) (N)))).app P

/-- The tensor comparison for extension along an arbitrary ring map. -/
def extendCoeffTensor (q : R →+* S) (F G : ModSheaf X R) :
    (extendCoeff X q).obj (F ⊗ G) ≅ (extendCoeff X q).obj F ⊗ (extendCoeff X q).obj G := by
  let E := ModuleCat.extendScalars.{0,0,0} q
  let L := presheafToSheaf (J) (N)
  let a : F ⊗ G ≅ (presheafToSheaf (J) (M)).obj (F.obj ⊗ G.obj) :=
    (sheafificationIso F ⊗ᵢ sheafificationIso G) ≪≫ Functor.Monoidal.μIso _ _ _
  let b : ((F.obj ⊗ G.obj) ⋙ E) ≅ ((F.obj ⋙ E) ⊗ (G.obj ⋙ E)) :=
    NatIso.ofComponents (fun U ↦ (Functor.Monoidal.μIso E (F.obj.obj U) (G.obj.obj U)).symm)
      (fun f ↦ (Functor.OplaxMonoidal.δ_natural E (F.obj.map f) (G.obj.map f)).symm)
  exact (extendCoeff X q).mapIso a ≪≫ extendSheafification q _ ≪≫ L.mapIso b ≪≫
    (Functor.Monoidal.μIso L _ _).symm

/-- Extending twice uses the original composition of coefficient maps. -/
def extendCoeffComposite (h : R →+* S) (q : S →+* T) (F : ModSheaf X R) :
    (extendCoeff X q).obj ((extendCoeff X h).obj F) ≅ (extendCoeff X (q.comp h)).obj F :=
  extendSheafification q _ ≪≫ (presheafToSheaf (J) (ModuleCat.{0} T)).mapIso
    (Functor.associator _ _ _ ≪≫ isoWhiskerLeft F.obj (ModuleCat.extendScalarsComp h q).symm)

end DimensionGrowth.EtaleLinearHom
