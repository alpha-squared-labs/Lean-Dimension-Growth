/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverOrdinaryShapiro

/-! For a finite étale object with sheets enumerated étale-locally, the
free module sheaf on the cover is the direct image of its constant module.
Taking ordinary cohomology identifies it with cohomology on the cover. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist EtaleLinearHom
attribute [local instance] sliceDense sliceSheafify
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} (R : Type) [CommRing R] (V : S.Etale)
local notation "J" => S.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "P" X:arg => coverPermutationSheaf R X
local notation "B" => baseObject S
local notation "L" => (constantSheaf (J) M).obj (ModuleCat.of R R)

/-- The free sheaf on the identity scheme is the constant rank-one module. -/
def terminalCoverPermutationIso : P B ≅ L := by
  let single (U : S.Etaleᵒᵖ) : (shrinkYoneda.{0}.obj B).obj U ≃ PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ shrinkYonedaObjObjEquiv.symm (toBase U.unop)
      left_inv := fun a ↦ shrinkYonedaObjObjEquiv.injective
        ((shrinkYonedaObjObjEquiv.apply_symm_apply _).trans (eq_toBase _).symm)
      right_inv := fun _ ↦ rfl }
  let e : shrinkYoneda.{0}.obj B ≅ (Functor.const S.Etaleᵒᵖ).obj PUnit.{1} :=
    NatIso.ofComponents (fun U ↦ (single U).toIso) (fun _ ↦ rfl)
  let iso := (Functor.isoWhiskerRight e (ModuleCat.free R)) ≪≫
    (Functor.constComp _ _ _) ≪≫ (Functor.const S.Etaleᵒᵖ).mapIso (ModuleCat.FreeMonoidal.εIso R).symm
  exact (presheafToSheaf J M).mapIso iso

/-- The internal linear Hom from the free represented cover computes
the direct image of the restricted coefficient sheaf on its slice. -/
def coverHomDirectImageIso (G : Sheaf (J) M) :
    linearHomSheaf (P V) G ≅ (coverDirectImage M V).obj (G.over V) := by
  let swap : Over.star V ⋙ Over.forget V ≅ prod.functor.flip.obj V :=
    NatIso.ofComponents (fun U ↦ prod.braiding V U) (fun f ↦ braid_natural _ _)
  exact (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (coverHomProductIso V G ≪≫ Functor.isoWhiskerRight (NatIso.op swap) G.obj)

variable [IsFinite V.hom] {T : S.Etale} {I : Type} [Finite I]
  (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V)) (enum : enumeratesCoverSheets V sheet)

/-- On geometric fibres the matrix units identify the sheet basis with
coordinate functions. This comparison is defined even on a nonsplit cover. -/
def permutationDirectImageIso :
    P V ≅ (coverDirectImage M V).obj ((L).over V) := by
  let drop : V ⨯ B ≅ V :=
    { hom := prod.fst
      inv := prod.lift (𝟙 V) (toBase V)
      hom_inv_id := prod.hom_ext (by simp) (eq_toBase _ |>.trans (eq_toBase _).symm)
      inv_hom_id := prod.lift_fst .. }
  let c := terminalCoverPermutationIso (S := S) R
  let matrix := coverMatrixIso_of_sheets R V B surj sheet (fun x y ↦ (enum x y).surjective)
  let Pfun := freeSections R S ⋙ presheafToSheaf J M
  exact Pfun.mapIso drop.symm ≪≫ matrix ≪≫ coverHomDirectImageIso R V (P B) ≪≫
    (coverDirectImage M V).mapIso ((S.smallEtaleTopology.overPullback M V).mapIso c)

local notation "Ab" => AddCommGrpCat.{0}
local notation "forgetAb" => forget₂ M Ab

/-- The ordinary cohomology of the permutation module is the cohomology of
the constant additive coefficient group on the actual covering scheme. -/
def permutationOrdinaryCohomology (n : ℕ) :
    moduleCohomology (P V) n ≃+
      Sheaf.H.{0} ((constantSheaf V.left.smallEtaleTopology Ab).obj (AddCommGrpCat.of R)) n := by
  let a := permutationDirectImageIso R V surj sheet enum
  let F := sheafCompose J forgetAb
  let D := coverDirectImage Ab V
  letI : (forgetAb).IsLeftAdjoint := inferInstanceAs
    ((ModuleCat.restrictScalars.{0} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{0} ℤ) Ab).IsLeftAdjoint)
  let c := (constantCommuteCompose J forgetAb).app (ModuleCat.of R R)
  let lc := (constantSheaf J Ab).obj (AddCommGrpCat.of R)
  let e := sliceSheafEquiv Ab V
  let b : lc.over V ≅ e.inverse.obj ((constantSheaf V.left.smallEtaleTopology Ab).obj (AddCommGrpCat.of R)) :=
    e.unitIso.app _ ≪≫ e.inverse.mapIso (schemeCoverConstant V (AddCommGrpCat.of R))
  let coeff : F.obj (P V) ≅ D.obj (e.inverse.obj ((constantSheaf V.left.smallEtaleTopology Ab).obj (AddCommGrpCat.of R))) :=
    F.mapIso a ≪≫ D.mapIso (((S.smallEtaleTopology.overPullback Ab V).mapIso c) ≪≫ b)
  exact ((Sheaf.functorH.{0} J n).mapIso coeff).addCommGroupIsoToAddEquiv.trans
    (coverOrdinaryShapiro V sheet surj enum _ n)

end DimensionGrowth.EtaleCompactSections
