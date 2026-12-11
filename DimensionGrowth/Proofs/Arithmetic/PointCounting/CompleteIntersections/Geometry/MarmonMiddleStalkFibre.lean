/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSmoothFamily
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.GeometricPointStalkCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDirectImageForget
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.DerivedFunctor
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.DerivedCollapse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkComparison
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE
import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFibre

/-! The binary middle stalk on the universal parameter scheme and the
ordinary cohomology of its geometric fibre. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
local notation "Λ" => ZMod 2
local notation "Ab" => AddCommGrpCat.{1}
local instance (Z : Scheme.{0}) : HasExt.{1} (Sheaf Z.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Z.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

private def forgetHigher {X Y : Scheme.{0}} (f : X ⟶ Y) (F : EtaleModules.{0,0} Λ X) (d : ℕ) :
    (etaleModuleForgetAb Λ Y).obj (((etaleModuleDirectImage Λ f).rightDerived d).obj F) ≅
      ((etaleAbelianDirectImage.{0,0} f).rightDerived d).obj ((etaleModuleForgetAb Λ X).obj F) := by
  let G := etaleModuleForgetAb.{0,0} Λ X
  let T := etaleModuleForgetAb.{0,0} Λ Y
  have : T.PreservesHomology := Functor.preservesHomologyOfExact _
  let e : etaleModuleDirectImage Λ f ⋙ T ≅ G ⋙ etaleAbelianDirectImage.{0,0} f :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  exact Stacks.DerivedFunctor.rightDerivedEvaluationIso (etaleModuleDirectImage Λ f) T F d ≪≫
    (Stacks.DerivedFunctor.rightDerivedIso e.symm d).app F ≪≫
    (Stacks.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfAcyclic G (etaleAbelianDirectImage.{0,0} f)
      (fun I _ ↦ rightAcyclic_etaleAbelianDirectImage_etaleModuleForgetUniv_obj Λ f I) d).app F

variable {n r b : ℕ} {k : Type} [Field k] (ds : Fin r → Fin (b+1)) (fs : Fin r → Poly k n)
local notation "B" => familySite n r b
local notation "S" => Spec (.of (ParameterRing n r b))
local notation "X" => universalTotal (n := n) ds
local notation "f" => universalProjection (n := n) ds
local notation "s" => parameterPoint (b := b) fs
local notation "d" => n-r-1

/-- The parameter stalk, on Mathlib's small site in its original
module universe. -/
def middleStalkSiteIso : middleStalk ds fs ≅
    (Scheme.pointSmallEtale (s).hom).sheafFiber.obj (middleDirectImage ds) := by
  let P := (B).obj (S) familySite_contains_base
  let E := SmallEtale.sheafEquiv (B) (S) familySite_contains_base (ModuleCat.{1} Λ)
  let M := middleDirectImage (n := n) ds
  exact ((sheafEquivCompSheafFiberIso.{0,1,0} (B) P Λ (s)).app (E.inverse.obj M)).symm ≪≫
    (Scheme.pointSmallEtale (s).hom).sheafFiber.mapIso (E.counitIso.app M)

/-- Every higher direct image of the universal binary sheaf computes
the cohomology of the original geometric fibre at this parameter. -/
@[no_expose] def geometricParameterStalkFibreIso (x : GeometricPoint (S))
    (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) (i : ℕ) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj ((Scheme.pointSmallEtale x.hom).sheafFiber.obj
      (((etaleModuleDirectImage.{0,0} Λ (f)).rightDerived i).obj (universalConstant ds))) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (pullback.fst (f) x.hom)).obj
        ((etaleModuleForgetAb Λ (X)).obj (universalConstant ds))) i) := by
  let F := universalConstant (n := n) ds
  let G := (etaleModuleForgetAb Λ (X)).obj F
  let A := forget₂ (ModuleCat.{1} Λ) Ab
  let pt := Scheme.pointSmallEtale x.hom
  have : PreservesFilteredColimitsOfSize.{0,0} A := preservesFilteredColimitsOfSize_shrink.{0,1,0,1} _
  have torsion : Stacks.Torsion.torsionSheafProperty (X).smallEtaleTopology G := by
    intro U x
    refine ⟨⊤,(X).smallEtaleTopology.top_mem U,fun V g _ ↦ ⟨2,by decide,?_⟩⟩
    change 2 • (F.obj.map g.op x : F.obj.obj (Opposite.op V)) = 0
    rw [← Nat.cast_smul_eq_nsmul Λ,show ((2 : ℕ) : Λ) = 0 by decide,zero_smul]
  let P := (((etaleAbelianDirectImage.{0,0} (f)).rightDerived i).obj G).obj
  exact (pt.sheafFiberCompIso A).symm.app _ ≪≫ pt.sheafFiber.mapIso (forgetHigher (f) F i) ≪≫
    (pt.uliftPresheafFiberIso (A := Ab)).symm.app P ≪≫
    etaleAbelianSheafFiberRightDerivedDirectImageIso.{0,0} (f) x.hom bc G torsion i

/-- Proper base change at the geometric parameter of an arithmetic system of equations. -/
@[no_expose] def parameterStalkFibreIso (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) (i : ℕ) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj ((Scheme.pointSmallEtale (s).hom).sheafFiber.obj
      (((etaleModuleDirectImage.{0,0} Λ (f)).rightDerived i).obj (universalConstant ds))) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (pullback.fst (f) (s).hom)).obj
        ((etaleModuleForgetAb Λ (X)).obj (universalConstant ds))) i) :=
  geometricParameterStalkFibreIso ds (s) bc i

/-- Proper base change computes the specific middle stalk used in
the uniform bound for this multidegree. -/
@[no_expose] def middleStalkFibreIso (bc : CohomologyCommutesWithBaseChange.{0,0} (f)) :
    (forget₂ (ModuleCat.{1} Λ) Ab).obj (middleStalk ds fs) ≅
      AddCommGrpCat.of (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (pullback.fst (f) (s).hom)).obj
        ((etaleModuleForgetAb Λ (X)).obj (universalConstant ds))) (d)) :=
  (forget₂ (ModuleCat.{1} Λ) Ab).mapIso (middleStalkSiteIso ds fs) ≪≫ parameterStalkFibreIso ds fs bc (d)

end DimensionGrowth.Marmon
