/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonMiddleStalkFibre
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CohomologyVanishingTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.EtaleSiteStalkFinite
import Mathlib.Algebra.Module.ZMod
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! Binary middle cohomology on the projective scheme cut out by the
original homogeneous equations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
attribute [local instance] SmoothFrobenius.additive SmoothFrobenius.moduleSpace
local notation "Λ" => ZMod 2
local notation "Ab" => AddCommGrpCat.{1}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Z : Scheme.{0}) : HasExt.{1} (Sheaf Z.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

variable {n r b : ℕ} {k : Type} [Field k] (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n)
local notation "B" => familySite n r b
local notation "S" => Spec (.of (ParameterRing n r b))
local notation "X" => universalTotal (n := n) ds
local notation "f" => universalProjection (n := n) ds
local notation "s" => parameterPoint (b := b) fs
local notation "d" => n-r-1

local notation "Fibre" => pullback (f) (s).hom
local notation "binaryLine" => AddCommGrpCat.of (ULift.{1} (ZMod 2))

private def inverseConstantBinary {Y T : Scheme.{0}} (a : T ⟶ Y) :
    (etaleAbelianInverseImage.{0,0} a).obj ((etaleModuleForgetAb Λ Y).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{1} Λ)).obj (ModuleCat.of Λ (ULift.{1} Λ)))) ≅
      (constantSheaf T.smallEtaleTopology Ab).obj binaryLine :=
  (etaleAbelianInverseImage.{0,0} a).mapIso ((Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} Λ
    Y.smallEtaleTopology).app (ModuleCat.of Λ (ULift.{1} Λ))) ≪≫
    (etaleAbelianInverseImageConstantIso.{0,0} a).app binaryLine

private def constantCohomologyAlongIso {T Y : Scheme.{0}} (i : T ≅ Y) (q : ℕ) :
    AddCommGrpCat.of (Sheaf.H.{1} ((constantSheaf Y.smallEtaleTopology Ab).obj binaryLine) q) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((constantSheaf T.smallEtaleTopology Ab).obj binaryLine) q) := by
  let G := (constantSheaf Y.smallEtaleTopology Ab).obj binaryLine
  let e := AddEquiv.ofBijective (etaleCohomologyRestrictionMap.{0,0,1} i.hom G q)
    (bijective_etaleCohomologyRestrictionMap_of_isIso i.hom G q)
  exact e.toAddCommGrpIso ≪≫ (Sheaf.functorH.{1} T.smallEtaleTopology q).mapIso
    ((etaleAbelianInverseImageConstantIso.{0,0} i.hom).app binaryLine)

/-- The geometric fibre has constant binary coefficients. -/
@[no_expose] def middleStalkConstantFibreIso (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj (middleStalk ds fs) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((constantSheaf (Fibre).smallEtaleTopology Ab).obj binaryLine) (d)) :=
  middleStalkFibreIso ds fs bc ≪≫ (Sheaf.functorH.{1} (Fibre).smallEtaleTopology (d)).mapIso
    (inverseConstantBinary (pullback.fst (f) (s).hom))

variable (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "Z" => (Arrow.mk (projectiveProjection (Alg k) (fun i ↦ geometric (fs i))
  (fun i ↦ (ds i).val) (fun i ↦ (hom i).map _))).left

/-- The stalk used in the uniform bound computes the binary middle
étale cohomology of the projective scheme cut out by the given forms
over the algebraic closure of their own coefficient field. -/
@[no_expose] def middleStalkProjectiveIso (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj (middleStalk ds fs) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((constantSheaf (Z).smallEtaleTopology Ab).obj binaryLine) (d)) := by
  let cart := projectiveProjection_geometricFibre fs ds hom
  let i : (Z) ≅ (Fibre) := cart.choose_spec.isoPullback
  exact middleStalkConstantFibreIso ds fs bc ≪≫ constantCohomologyAlongIso i (d)

local notation "π" => projectiveProjection k fs (fun i ↦ (ds i).val) hom

/-- Constructibility in degree `i` on the coefficient scheme gives
finite mod-two cohomology in degree `i` on the geometric base change
of each original arithmetic fibre. -/
theorem finite_projectiveBinaryCohomology (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) (i : ℕ)
    (hc : IsBigSiteConstructibleEtaleModule (B) ((B).obj (S) familySite_contains_base) Λ
      (((etaleModuleDirectImage.{0,0} Λ (f)).rightDerived i).obj (universalConstant ds))) :
    Finite (Sheaf.H.{1} ((constantSheaf
      (Stacks.Frobenius.fieldBaseChange (Over.mk (π)) (Alg k)).smallEtaleTopology Ab).obj binaryLine) i) := by
  let G := ((etaleModuleDirectImage.{0,0} Λ (f)).rightDerived i).obj (universalConstant ds)
  let M := (Scheme.pointSmallEtale (s).hom).sheafFiber.obj G
  have : Module.Finite Λ M := finite_sheafFiber_of_isConstructibleEtaleSiteModuleSheaf
    (B) ((B).obj (S) familySite_contains_base) Λ G hc (s)
  have : Finite M := Module.finite_of_finite Λ
  let parameter := projectiveProjection_geometricFibre fs ds hom
  let arithmetic := @projectiveProjection_baseChange k (Alg k) _ _ _ n r fs (fun i ↦ (ds i).val) hom
  let e := parameterStalkFibreIso ds fs bc i ≪≫
    (Sheaf.functorH.{1} (Fibre).smallEtaleTopology i).mapIso
      (inverseConstantBinary (pullback.fst (f) (s).hom)) ≪≫
    constantCohomologyAlongIso parameter.choose_spec.isoPullback i ≪≫
    (constantCohomologyAlongIso arithmetic.choose_spec.isoPullback i).symm
  exact Finite.of_equiv M e.addCommGroupIsoToAddEquiv.toEquiv

/-- The same comparison on the field base change of the original
arithmetic scheme, where its geometric coefficient tower is computed. -/
@[no_expose] def middleStalkArithmeticFibreIso (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj (middleStalk ds fs) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((constantSheaf
        (Stacks.Frobenius.fieldBaseChange (Over.mk (π)) (Alg k)).smallEtaleTopology Ab).obj binaryLine) (d)) := by
  let cart := @projectiveProjection_baseChange k (Alg k) _ _ _ n r fs (fun i ↦ (ds i).val) hom
  exact middleStalkProjectiveIso ds fs hom bc ≪≫ (constantCohomologyAlongIso cart.choose_spec.isoPullback (d)).symm

/-- To identify the first level of a tower with the universal stalk it
suffices to identify its underlying additive group with the cohomology
of the original projective fibre. Additive maps of binary modules are linear. -/
@[no_expose] def middleStalkLinearEquiv {V : Type*} [AddCommGroup V] [Module Λ V]
    (bc : CohomologyCommutesWithBaseChange.{0,0} (f))
    (binary : V ≃+ Sheaf.H.{1} ((constantSheaf (Z).smallEtaleTopology Ab).obj binaryLine) (d)) :
    V ≃ₗ[Λ] middleStalk ds fs := by
  let e : V ≃+ middleStalk ds fs := binary.trans (middleStalkProjectiveIso ds fs hom bc).addCommGroupIsoToAddEquiv.symm
  exact LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 2) e.bijective

open scoped TensorProduct in
/-- A simultaneous model for the complex middle group and the first
binary cohomology of the projective fibre supplies the comparison used
by the uniform point count. -/
theorem integralMiddle_of_projectiveFibre.{v} [Fintype k] {points : ℕ}
    {H : SmoothFrobenius (Fintype.card k) (d) points} (T : Stacks.InverseSystem.PerfectTower.{v} 2)
    (ι : ℚ_[2] →+* ℂ) (bc : CohomologyCommutesWithBaseChange.{0,0} (f))
    (rational : H.H (d) ≃ₗ[ℂ] (ModuleCat.extendScalars.{0,0,v} ι).obj (ModuleCat.of ℚ_[2]
      (ℚ_[2] ⊗[ℤ_[2]] Stacks.InverseSystem.limitCohomology T ((d) : ℕ))))
    (binary : Stacks.InverseSystem.levelCohomology T ((d) : ℕ) 0 ≃+
      Sheaf.H.{1} ((constantSheaf (Z).smallEtaleTopology Ab).obj binaryLine) (d)) :
    Nonempty (IntegralMiddle.{v} ds fs H) :=
  integralMiddle_of_perfectTower T ι rational (middleStalkLinearEquiv ds fs hom bc binary)

end DimensionGrowth.Marmon
