/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignAdicSummand
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback

/-! Pulling back the tensor of a tower with a fixed coefficient sheaf
commutes with all reduction maps on the small étale site. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Functor.OplaxMonoidal
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom KummerSign
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} {R : Type} [CommRing R] (f : Y ⟶ X)
local notation "pb" => arithmeticPullback f (ModuleCat.{0} R)
private def sheafTensorDiagram (D : ℕᵒᵖ ⥤ ModSheaf X R) (F : ModSheaf X R) :
    (tensorDiagram D).obj F ≅ D ⋙ tensorRight F := by
  let J := X.smallEtaleTopology
  let M := ModuleCat.{0} R
  let s := presheafToSheaf J M
  let q := sheafToPresheaf J M
  let δD : (tensorDiagram D).obj F ≅ (D ⋙ q ⋙ s) ⋙ tensorRight (s.obj F.obj) := by
    refine NatIso.ofComponents (fun a ↦ (Functor.Monoidal.μIso s (D.obj a).obj F.obj).symm) ?_
    intro a b u
    exact (δ_natural_left s (D.map u).hom F.obj).symm
  let a := Functor.isoWhiskerLeft D (sheafificationNatIso J M).symm
  let b := (curriedTensor (ModSheaf X R)).flip.mapIso (sheafificationIso F).symm
  exact δD ≪≫ Functor.isoWhiskerRight a (tensorRight (s.obj F.obj)) ≪≫ Functor.isoWhiskerLeft D b

/-- The signed tower also acts functorially on the first coefficient.
This presentation preserves the scalar double lifts of its reductions. -/
def tensorCoefficientRight (F : ModSheaf X R) : ModSheaf X R ⥤ ModSheaf X R :=
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} R) ⋙ tensorRight F.obj ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} R)

instance (F : ModSheaf X R) : (tensorCoefficientRight F).Additive := by
  have : (tensorRight F.obj).Additive := by
    constructor
    intro A B g h
    apply NatTrans.ext
    funext W
    change (g.app W + h.app W) ▷ F.obj.obj W = g.app W ▷ F.obj.obj W + h.app W ▷ F.obj.obj W
    exact MonoidalPreadditive.add_whiskerRight _ _
  unfold tensorCoefficientRight
  infer_instance

/-- Tensoring with the trivial line retains all the given transition maps. -/
@[no_expose] def tensorDiagram_unit (D : ℕᵒᵖ ⥤ ModSheaf X R) :
    (tensorDiagram D).obj (𝟙_ (ModSheaf X R)) ≅ D :=
  sheafTensorDiagram D _ ≪≫ NatIso.ofComponents (fun j ↦ ρ_ (D.obj j))
    (fun g ↦ rightUnitor_naturality (D.map g))

variable (D : ℕᵒᵖ ⥤ ModSheaf X R) (T : ℕᵒᵖ ⥤ ModSheaf Y R)
    (e : D ⋙ arithmeticPullback f (ModuleCat.{0} R) ≅ T)
    (F : ModSheaf X R) (G : ModSheaf Y R) (l : (arithmeticPullback f (ModuleCat.{0} R)).obj F ≅ G)

@[no_expose] def tensorDiagram_pullback :
    (tensorDiagram D).obj F ⋙ pb ≅ (tensorDiagram T).obj G := by
  let t : (D ⋙ tensorRight F) ⋙ pb ≅ (D ⋙ pb) ⋙ tensorRight ((pb).obj F) := by
    have inst (a) := pullbackTensor_isIso f (D.obj a) F
    refine NatIso.ofComponents (fun a ↦ asIso (δ (pb) (D.obj a) F)) ?_
    intro a b u
    exact (δ_natural_left (pb) (D.map u) F).symm
  exact Functor.isoWhiskerRight (sheafTensorDiagram D F) (pb) ≪≫ t ≪≫
    Functor.isoWhiskerRight e (tensorRight ((pb).obj F)) ≪≫
    Functor.isoWhiskerLeft T ((curriedTensor _).flip.mapIso l) ≪≫ (sheafTensorDiagram T G).symm

end DimensionGrowth.BettiPhaseGraph
