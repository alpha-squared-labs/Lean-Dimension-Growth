/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineSchemeGroup
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSchemeMonodromy
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineSchemeGroup
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineArtinSchreierCharacter
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSheaf.Sheaf

/-! The ratio twist on algebra-valued fibres agrees with the geometric
Artin–Schreier character of the same phase on the small étale site. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry CommAlgCat
namespace DimensionGrowth
set_option quotPrecheck false
set_option maxHeartbeats 250000
private theorem finiteCancelIso_apply {C : Type*} [Category* C] {G H : C ⥤ FintypeCat.{0}}
    (J : G ⋙ FintypeCat.incl ≅ H ⋙ FintypeCat.incl) (Y : C) (w : G.obj Y) :
    (Functor.fullyFaithfulCancelRight FintypeCat.incl J).hom.app Y w = J.hom.app Y w := by
  rw [Functor.fullyFaithfulCancelRight_hom_app]
  exact ConcreteCategory.congr_hom (FintypeCat.incl.map_preimage (X := G.obj Y) (Y := H.obj Y) (J.hom.app Y)) w

private theorem finiteCancelIso_inv_apply {C : Type*} [Category* C] {G H : C ⥤ FintypeCat.{0}}
    (J : G ⋙ FintypeCat.incl ≅ H ⋙ FintypeCat.incl) (Y : C) (w : H.obj Y) :
    (Functor.fullyFaithfulCancelRight FintypeCat.incl J).inv.app Y w = J.inv.app Y w := by
  rw [Functor.fullyFaithfulCancelRight_inv_app]
  exact ConcreteCategory.congr_hom (FintypeCat.incl.map_preimage (X := H.obj Y) (Y := G.obj Y) (J.inv.app Y)) w

private theorem typeIso_cancel {C : Type*} [Category* C] {G H : C ⥤ Type} (J : G ≅ H)
    (Y : C) (w : H.obj Y) : J.hom.app Y (J.inv.app Y w)=w :=
  ConcreteCategory.congr_hom (J.inv_hom_id_app Y) w

variable (A Ω : Type) [CommRing A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω]
variable [ConnectedSpace (Spec (.of A))]
local notation "x" => ratioAffineSchemePoint A Ω
local notation "e" => ratioAffineSchemeGroup A Ω
local notation "F" => finiteEtaleFiberFunctor (x)
local notation "T" => FiniteEtale.fiber.{0} A Ω

theorem ratioAffineSchemeFiberIso_action (g : EtaleFundamentalGroup (Spec (.of A)) (x))
    (Y : (FiniteEtale.{0} A)ᵒᵖ) (v : (T).obj Y) :
    (ratioAffineSchemeFiberIso A Ω).hom.app Y (((e) g).asIso.hom.app Y v) =
      g.asIso.hom.app ((finiteEtaleSpecPoint A).obj Y) ((ratioAffineSchemeFiberIso A Ω).hom.app Y v) := by
  let I := ratioAffineFiniteIso A Ω
  let Q := finiteEtaleFiberFintypeFunctor (Spec (.of A)) (x)
  let τ := (autContinuousMulEquivEtaleFundamentalGroup _ (x)).symm g
  have hh := (autContinuousMulEquivEtaleFundamentalGroup _ (x)).apply_symm_apply g
  change ((ratioAffineSchemeFiberIso A Ω).hom.app Y
    (I.hom.app Y ((τ.asIso.hom.app ((finiteEtaleSpecPoint A).obj Y)) (I.inv.app Y v)))) = _
  let J := ratioAffineSchemeFiberIso A Ω
  let G := finiteEtaleSpecPoint A ⋙ Q
  have ih (w : G.obj Y) : I.hom.app Y w = J.inv.app Y w :=
    finiteCancelIso_apply (G := G) (H := T) J.symm Y w
  have ii : I.inv.app Y v = J.hom.app Y v :=
    finiteCancelIso_inv_apply (G := G) (H := T) J.symm Y v
  let Y' := (finiteEtaleSpecPoint A).obj Y
  let act (w : Q.obj Y') : Q.obj Y' := τ.asIso.hom.app Y' w
  have swap (w : Q.obj Y') : J.hom.app Y (I.hom.app Y w)=w :=
    (congrArg (fun t : (T).obj Y ↦ J.hom.app Y t) (ih w)).trans
      (typeIso_cancel J Y w)
  have step := (swap (act (I.inv.app Y v))).trans (congrArg act ii)
  refine step.trans ?_
  exact congrArg (fun z : EtaleFundamentalGroup _ (x) ↦
    z.asIso.hom.app Y' (J.hom.app Y v)) hh

end DimensionGrowth
