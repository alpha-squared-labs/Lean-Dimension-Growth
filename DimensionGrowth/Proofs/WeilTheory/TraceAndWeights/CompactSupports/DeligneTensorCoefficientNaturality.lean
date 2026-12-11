/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneJointCharacterSplit

/-! Naturality of the comparison between sheafified tensor coefficients
and the tensor product on sheaves in the quadratic factor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "S" => ModSheaf X R
local notation "sh" => presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} R)
local notation "un" => sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R)
local notation "unit" => sheafificationNatIso X.smallEtaleTopology (ModuleCat.{0} R)

/-- A map of fixed tensor coefficients, natural in the varying sheaf. -/
def tensorCoefficientMap {G H : S} (b : G ⟶ H) : tensorCoefficientRight G ⟶ tensorCoefficientRight H :=
  Functor.whiskerRight (Functor.whiskerLeft (un) ((curriedTensor _).flip.map b.hom)) (sh)

theorem tensorCoefficientMap_comparison {G H : S} (b : G ⟶ H) (M : S) :
    (tensorCoefficientMap b).app M ≫ (coefficientTensorSheafIso H).hom.app M =
      (coefficientTensorSheafIso G).hom.app M ≫ (M ◁ b) := by
  let f := (sheafificationIso M).inv
  let g := (sheafificationIso G).inv
  let j := (sheafificationIso H).inv
  let l := (sh).map b.hom
  have nat : l ≫ j = g ≫ b := (unit).inv.naturality b
  have exchange : ((sh).obj M.obj ◁ l) ≫ (f ▷ (sh).obj H.obj) =
    (f ▷ (sh).obj G.obj) ≫ (M ◁ l) := whisker_exchange f l
  change (sh).map (M.obj ◁ b.hom) ≫ (δ (sh) M.obj H.obj ≫ (f ▷ (sh).obj H.obj)) ≫ (M ◁ j) =
    ((δ (sh) M.obj G.obj ≫ (f ▷ (sh).obj G.obj)) ≫ (M ◁ g)) ≫ (M ◁ b)
  simp only [Category.assoc]
  rw [← Category.assoc,← δ_natural_right (sh) M.obj b.hom,Category.assoc]
  apply congrArg (δ (sh) M.obj G.obj ≫ ·)
  rw [← Category.assoc,exchange,Category.assoc,← MonoidalCategory.whiskerLeft_comp,nat,MonoidalCategory.whiskerLeft_comp]

theorem tensorCoefficientMap_diagram {G H : S} (D : ℕᵒᵖ ⥤ S) (b : G ⟶ H) :
    Functor.whiskerLeft D (tensorCoefficientMap b) = (KummerSign.tensorDiagram D).map b :=
  NatTrans.ext (funext fun _ ↦ rfl)

end DimensionGrowth.Deligne
