/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsSetSections
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionCoefficient
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsCohomology

/-! The ordinary and higher stalk formulas for qcqs morphisms, in the
original small module category of the compactification. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections EtaleField Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {S X : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation "D" => chartEtaleDiagram s ⋙ etaleBaseChange f
local notation "C" => (Over.pullback f).mapCone (chartOverCone s)
local notation "w" => (C).pt.hom
local notation "T" => baseObject (C).pt.left

omit [QuasiCompact f] [QuasiSeparated f] in
private theorem strictSetStageLeg_eq (i : smallPointedChart s) :
    smallEtaleBaseChangeLift (w) ((D).obj i) ((strictFibreCone s f).π.app i) (Over.w ((C).π.app i)) =
      etaleStageLeg (D) (C) i := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
    simp only [pullback.lift_fst]
    exact (Category.id_comp _).symm
  · exact (MorphismProperty.Over.w (smallEtaleBaseChangeLift (w) ((D).obj i) ((strictFibreCone s f).π.app i) (Over.w ((C).π.app i)))).trans (MorphismProperty.Over.w (etaleStageLeg (D) (C) i)).symm

/-- Every module section on the strict localization comes from a section
over the inverse image of a single pointed affine base neighbourhood. -/
theorem strictModuleSection_lifts (z : ((arithmeticPullback (w) M).obj F).obj.obj (op (T))) :
    ∃ (i : smallPointedChart s) (x : F.obj.obj (op ((D).obj i))),
      EtaleField.chartSection (w) F (etaleStageLeg (D) (C) i) x = z := by
  let Q := liftedModuleSets X R
  let e := strictModuleSetPullback (w) F
  let eT := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (T))).mapIso e
  let liftedSection : ((liftedModuleSets (C).pt.left R).obj ((arithmeticPullback (w) M).obj F)).obj.obj (op (T)) := ULift.up z
  obtain ⟨i,x,hx⟩ := strictSetSection_lifts s f (Q.obj F) (eT.inv liftedSection)
  let m := etaleStageLeg (D) (C) i
  let U := (D).obj i
  let η := ((etaleBaseChange (w)).sheafAdjunctionContinuous M X.smallEtaleTopology (C).pt.left.smallEtaleTopology).unit.app F
  let η' := (smallEtaleInverseImageAdjunction.{0,0} (w)).unit.app (Q.obj F)
  have eq := congrArg (fun h ↦ h.hom.app (op U) x) (strictModuleSetPullback_unit (w) F)
  have nat := ConcreteCategory.congr_hom («C» := Type 1) (e.hom.hom.naturality m.op) (η'.hom.app (op U) x)
  unfold strictSetStageSection at hx
  rw [strictSetStageLeg_eq s f i] at hx
  have src := congrArg eT.hom hx
  have et : eT.hom (eT.inv liftedSection) = liftedSection := eT.toEquiv.apply_symm_apply liftedSection
  refine ⟨i,x.down,?_⟩
  apply congrArg ULift.down
  exact ((congrArg (fun a ↦ ((liftedModuleSets (C).pt.left R).obj ((arithmeticPullback (w) M).obj F)).obj.map m.op a) eq).symm.trans nat.symm).trans (src.trans et)

/-- The actual direct-image stalk on the project site is the module of
sections over the strict localization for every qcqs morphism. -/
theorem strictDirectImageSectionMap_qcqs_bijective : Function.Bijective (strictDirectImageSectionMap s f F) := by
  let germs := (Functor.Elements.π (Scheme.pointSmallEtale s).fiber).op ⋙ ((push f R).obj F).obj
  let e := Functor.Final.colimitIso (chartInclusion s).op germs
  let H := kanStages (D) (C) (w) (T) (etaleLimitTerminalPresentation (D) (C))
  refine ⟨strictDirectImageSectionMap_injective s f F,fun z ↦ ?_⟩
  obtain ⟨i,x,hx⟩ := strictModuleSection_lifts s f F z
  let b := colimit.ι (chartSectionDiagram (w) F H) (op i) x
  refine ⟨e.hom b,?_⟩
  change chartSectionComparison (w) F H (e.inv (e.hom b)) = z
  rw [show e.inv (e.hom b) = b from ConcreteCategory.congr_hom e.hom_inv_id b]
  exact (ConcreteCategory.congr_hom (colimit.ι_desc (chartSectionCocone (w) F H) (op i)) x).trans hx

/-- Stacks 03Q9 for every qcqs morphism, every geometric point, and all
degrees, with the original small module sheaves and derived functors. -/
@[no_expose] def strictFibre_qcqsHigherStalk (q : ℕ) :
    let Φ := (Scheme.pointSmallEtale s).sheafFiber (A := M)
    let Γₛ := (sheafSections (C).pt.left.smallEtaleTopology M).obj (op (T))
    Φ.obj (((push f R).rightDerived q).obj F) ≅ (Γₛ.rightDerived q).obj ((arithmeticPullback (w) M).obj F) :=
  strictFibre_higherStalk_of_injectiveSectionLifts s f (fun I _ ↦ (strictDirectImageSectionMap_qcqs_bijective s f I).2) F q

end DimensionGrowth.EtaleBaseChange
