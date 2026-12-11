/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderQuadraticSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTensorDiagramPullback

/-! Tensoring a whole diagram by a fixed coefficient sheaf commutes
naturally with extension to a split coefficient quotient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
local notation "J" => V.smallEtaleTopology
local notation "E" => ModuleCat.extendScalars.{0,0,0} p
local notation "W" => (Functor.whiskeringRight V.Etaleᵒᵖ _ _).obj (E)
local notation "q" T:arg => sheafToPresheaf (J) (ModuleCat.{0} T)
local notation "sh" T:arg => presheafToSheaf (J) (ModuleCat.{0} T)

private def presheafTensorChange (P : V.Etaleᵒᵖ ⥤ ModuleCat.{0} R) :
    tensorRight P ⋙ (W) ≅ (W) ⋙ tensorRight (P ⋙ (E)) := by
  refine NatIso.ofComponents (fun F ↦ NatIso.ofComponents
    (fun U ↦ (Functor.Monoidal.μIso (E) (F.obj U) (P.obj U)).symm)
    (fun u ↦ (Functor.OplaxMonoidal.δ_natural (E) (F.map u) (P.map u)).symm)) ?_
  intro F G f
  apply NatTrans.ext
  funext U
  exact (Functor.OplaxMonoidal.δ_natural_left (E) (f.app U) (P.obj U)).symm

local notation "M" => (ModuleCat.restrictScalars.{0} p).obj (ModuleCat.of S S)
@[no_expose] def splitTensorCoefficientIso (s : (M) →ₗ[R] R) (sec : ∀ a, p (s a) = a)
    (F : ModSheaf V R) (G : ModSheaf V S) (identify : (extendCoeff V p).obj F ≅ G) :
    tensorCoefficientRight F ⋙ extendCoeff V p ≅ extendCoeff V p ⋙ tensorCoefficientRight G := by
  have : (J).HasSheafCompose (E) := splitCoefficient_hasSheafCompose p s sec
  let C := sheafCompose (J) (E)
  let c : C ≅ extendCoeff V p := Functor.isoWhiskerLeft C (sheafificationNatIso (J) (ModuleCat.{0} S))
  let a : sh R ⋙ extendCoeff V p ≅ (W) ⋙ sh S :=
    (((sheafificationAdjunction (J) (ModuleCat.{0} R)).comp (coeffAdj V p)).leftAdjointUniq
      (((ModuleCat.extendRestrictScalarsAdj.{0,0,0} p).whiskerRight V.Etaleᵒᵖ).comp
        (sheafificationAdjunction (J) (ModuleCat.{0} S))))
  let v : F.obj ⋙ (E) ≅ G.obj := (q S).mapIso (c.app F ≪≫ identify)
  let d := ((curriedTensor (V.Etaleᵒᵖ ⥤ ModuleCat.{0} S)).flip).mapIso v
  exact Functor.isoWhiskerLeft (q R ⋙ tensorRight F.obj) a ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (q R) (presheafTensorChange p F.obj)) (sh S) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ((q R) ⋙ (W)) d) (sh S) ≪≫
    Functor.isoWhiskerRight c (tensorCoefficientRight G)

end DimensionGrowth.BettiPhaseGraph
