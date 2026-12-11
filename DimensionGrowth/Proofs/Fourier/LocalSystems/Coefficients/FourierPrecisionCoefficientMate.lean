/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionPushout
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPushoutModuleScalars
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionPrecisionPushout
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsComp
import Mathlib.CategoryTheory.Sites.Adjunction

/-! Compatibility of the pushout isomorphism with the units of scalar
extension and restriction. This fixes the actual mate, including its action
on sections through sheafification. -/
public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    (p : R →+* A) (i : R →+* S) (q : S →+* B) (j : A →+* B)
    (push : IsPushout (CommRingCat.ofHom p) (CommRingCat.ofHom i) (CommRingCat.ofHom j) (CommRingCat.ofHom q))
local notation "res" f:arg => ModuleCat.restrictScalars.{1} f
local notation "ind" f:arg => ModuleCat.extendScalars.{0,0,1} f

include push in
theorem pushoutScalar_comp : j.comp p = q.comp i := RingHom.ext fun x ↦ congrArg (fun h ↦ (CommRingCat.Hom.hom h) x) push.w

/-- Transposing the tensor pushout map sends each element to the ordinary
unit `1 ⊗ x`, read via the actual right-hand restriction square. -/
theorem pushoutModuleScalarIso_unit (M : ModuleCat.{1} A) :
    (ModuleCat.extendRestrictScalarsAdj.{1} i).unit.app ((res p).obj M) ≫
        (res i).map ((pushoutModuleScalarIso p i q j push).hom.app M) =
      (res p).map ((ModuleCat.extendRestrictScalarsAdj.{1} j).unit.app M) ≫
      (ModuleCat.restrictScalarsComp'.{1} p j (j.comp p) rfl).inv.app ((ind j).obj M) ≫
      (ModuleCat.restrictScalarsComp'.{1} i q (j.comp p) (pushoutScalar_comp p i q j push)).hom.app ((ind j).obj M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let := p.toAlgebra
  let := i.toAlgebra
  let := j.toAlgebra
  let := q.toAlgebra
  let := (j.comp p).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun z ↦ DFunLike.congr_fun (pushoutScalar_comp p i q j push) z
  have : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp push.flip
  let : Module R M := Module.compHom M p
  have : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  change (Algebra.IsPushout.cancelBaseChange R S A B M).symm ((1:S) ⊗ₜ[R] (x:M)) = _
  rw [Algebra.IsPushout.cancelBaseChange_symm_tmul,map_one]
  rfl

/-- The compositors of the two restrictions, oriented from the high
coefficient field to the low coefficient field. -/
def pushoutEtaleRestrictionSquare (X : Scheme.{0}) :
    etaleModuleRestrictScalars q X ⋙ etaleModuleRestrictScalars i X ≅
      etaleModuleRestrictScalars j X ⋙ etaleModuleRestrictScalars p X :=
  etaleModuleRestrictScalarsComp i q (j.comp p) (pushoutScalar_comp p i q j push) X ≪≫
    (etaleModuleRestrictScalarsComp p j (j.comp p) rfl X).symm

private theorem sheafUnit_apply {U V : Type} [CommRing U] [CommRing V] (ρ : U →+* V)
    (X : Scheme.{0}) (M : EtaleModules.{0,0} U X) (T : X.Etaleᵒᵖ) (y : M.obj.obj T) :
    (((etaleModuleExtendScalarsAdj ρ X).unit.app M).hom.app T).hom y =
      ((toSheafify X.smallEtaleTopology (M.obj ⋙ (ind ρ))).app T).hom
        (((ModuleCat.extendRestrictScalarsAdj.{1} ρ).unit.app (M.obj.obj T)).hom y) := by
  change (((Sheaf.adjunction X.smallEtaleTopology _).unit.app M).hom.app T).hom y = _
  rw [Sheaf.adjunction_unit_app_hom]
  rfl

/-- The sheafified pushout comparison is precisely the mate of the natural
square of restrictions for the two actual extension/restriction adjunctions. -/
theorem pushoutEtaleModuleScalarIso_unit (X : Scheme.{0}) (M : EtaleModules.{0,0} A X) :
    (etaleModuleExtendScalarsAdj i X).unit.app ((etaleModuleRestrictScalars p X).obj M) ≫
        (etaleModuleRestrictScalars i X).map ((pushoutEtaleModuleScalarIso p i q j push X).hom.app M) =
      (etaleModuleRestrictScalars p X).map ((etaleModuleExtendScalarsAdj j X).unit.app M) ≫
        (pushoutEtaleRestrictionSquare p i q j push X).inv.app _ := by
  let J := X.smallEtaleTopology
  let M' := (etaleModuleRestrictScalars p X).obj M
  let P := M'.obj ⋙ (ind i)
  let Q := M.obj ⋙ (ind j)
  let e := pushoutModuleScalarIso p i q j push
  let z : P ⟶ Q ⋙ (res q) := whiskerLeft M.obj e.hom
  let c := (pushoutEtaleModuleScalarIso p i q j push X).hom.app M
  have fac : toSheafify J P ≫ c.hom = z ≫ whiskerRight (toSheafify J Q) (res q) := by
    change toSheafify J P ≫ sheafifyMap J z ≫ (sheafifyComposeIso J (res q) Q).hom = _
    rw [← Category.assoc,← toSheafify_naturality,Category.assoc,sheafComposeIso_hom_fac]
  apply Sheaf.hom_ext
  ext T y
  change (c.hom.app T).hom ((((etaleModuleExtendScalarsAdj i X).unit.app M').hom.app T).hom y) =
    (((etaleModuleExtendScalarsAdj j X).unit.app M).hom.app T).hom y
  rw [sheafUnit_apply,sheafUnit_apply]
  let u := ((ModuleCat.extendRestrictScalarsAdj.{1} i).unit.app (M'.obj.obj T)).hom y
  have step := congrArg (fun h : P ⟶ _ ↦ (h.app T).hom u) fac
  have line := congrArg (fun h ↦ h.hom y) (pushoutModuleScalarIso_unit p i q j push (M.obj.obj T))
  exact step.trans (congrArg ((toSheafify J Q).app T).hom line)

end DimensionGrowth.Fourier
