/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsRefinement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.EtaleNeighbourhoodLimitSections

/-! Sections of a set-valued inverse image on the strict localization of a qcqs morphism. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open Stacks.EtaleCohomology Stacks.EtaleCohomology.LimitExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] IsCofiltered.nonempty
variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
local notation "D" => chartEtaleDiagram s ⋙ EtaleCompactSections.etaleBaseChange f
local notation "C" => (Over.pullback f).mapCone (chartOverCone s)
local notation "w" => (C).pt.hom
local notation "Γ₀" F:arg => ((smallEtaleInverseImage.{0,0} (w)).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 (C).pt.left)))

/-- The unit of inverse image at a pointed chart followed by restriction
along the map from the strict localization to that chart. -/
def strictSetStageSection (F : Sheaf X.smallEtaleTopology (Type 1)) (i : smallPointedChart s) :
    F.obj.obj (op ((D).obj i)) ⟶ Γ₀ F :=
  ((smallEtaleInverseImageAdjunction.{0,0} (w)).unit.app F).hom.app (op ((D).obj i)) ≫
    ((smallEtaleInverseImage.{0,0} (w)).obj F).obj.map
      (smallEtaleBaseChangeLift (w) ((D).obj i) ((strictFibreCone s f).π.app i) (Over.w ((C).π.app i))).op

/-- Every section on the qcqs strict localization, for an arbitrary
set-valued sheaf on the source, lifts to a pointed affine base chart. -/
theorem strictSetSection_lifts (F : Sheaf X.smallEtaleTopology (Type 1)) (z : Γ₀ F) :
    ∃ (i : smallPointedChart s) (x : F.obj.obj (op ((D).obj i))), strictSetStageSection s f F i x = z := by
  obtain ⟨P,_,_,_,G,_⟩ := IsFiltered.exists_directed (smallPointedChart s)ᵒᵖ
  let p₀ : P := Classical.arbitrary _
  let := geIndexBot p₀
  let K := (geIncl p₀).op ⋙ G.leftOp
  let W := K ⋙ (D)
  let c := (strictFibreCone s f).whisker K
  have hc := (Functor.Initial.isLimitWhiskerEquiv K (strictFibreCone s f)).symm (strictFibreIsLimit s f)
  have {i j} (v : i ⟶ j) : IsAffineHom (W.map v).left := inferInstanceAs (IsAffineHom ((strictFibreDiagram s f).map (K.map v)))
  have : CompactSpace (W.obj (op ⊥)).left := strictFibreStage_compact s f _
  have : QuasiSeparatedSpace (W.obj (op ⊥)).left := strictFibreStage_quasiSeparated s f _
  have hw (i) : c.π.app i ≫ (W.obj i).hom = (w) := Over.w ((C).π.app (K.obj i))
  obtain ⟨i,x,h⟩ := (EtaleLimitSections.limitSections_colimit W c hc hw F).1 z
  exact ⟨K.obj (op i),x,h⟩

end DimensionGrowth.EtaleBaseChange
