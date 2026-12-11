/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilLisseParameterFibres
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafStalkLinear
/-! Parallel transport on finite locally constant module sheaves over an
arbitrary coefficient ring. Naturality preserves every transition and the
action of the integral coefficient ring on the inverse limit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] ModuleCat.hasLimitsOfSize
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (R : Type) [CommRing R]
local notation "J" => SmallEtale.topology B X.obj X.property
local notation "M" => ModuleCat.{1} R
local notation "Ab" => AddCommGrpCat.{1}
local notation "Sh" => Sheaf (J) (M)
local notation "ab" => sheafCompose (J) (forget₂ (M) (Ab))
local notation "FinAb" => isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J)
local notation "P" => (FinAb).inverseImage (ab)
local notation "V" x:arg => sheafToPresheaf (J) (M) ⋙ etaleStalkPresheafFunctor B X.obj X.property x (M)
local notation "A" x:arg => abelianEtaleStalkFunctor.{0,1} B X.obj X.property x
local notation "st" x:arg => (P).ι ⋙ (V x)

private def forgetStalk (x : GeometricPoint X.obj) :
    (V x) ⋙ forget₂ (M) (Ab) ≅ (ab) ⋙ (A x) :=
  NatIso.ofComponents (etaleStalkForget₂Iso B X.obj X.property x R)
    (fun f ↦ etaleStalkForget₂Iso_hom_naturality B X.obj X.property x R f)

private def pathAb {x y : GeometricPoint X.obj} (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor y) :
    (st x) ⋙ forget₂ (M) (Ab) ≅ (st y) ⋙ forget₂ (M) (Ab) := by
  let select := (FinAb).lift ((P).ι ⋙ (ab)) (fun F ↦ F.property)
  let compare := finiteLocallyConstantAbelianStalkIso B X t ≪≫
    (finiteLocallyConstantAbelianStalkIso B X (Iso.refl (finiteEtaleFiberFunctor y))).symm
  exact Functor.isoWhiskerLeft (P).ι (forgetStalk B X R x) ≪≫
    Functor.isoWhiskerLeft select compare ≪≫ (Functor.isoWhiskerLeft (P).ι (forgetStalk B X R y)).symm

private def liftModuleNatIso {C : Type*} [Category C] (F G : C ⥤ M)
    (e : F ⋙ forget₂ (M) (Ab) ≅ G ⋙ forget₂ (M) (Ab))
    (scalar : ∀ (Y : C) (a : R), ∃ m : Y ⟶ Y,
      (∀ z : F.obj Y,F.map m z=a • z) ∧ ∀ z : G.obj Y,G.map m z=a • z) : F ≅ G := by
  let equiv (Y : C) : F.obj Y ≃ₗ[R] G.obj Y := {
    (e.app Y).addCommGroupIsoToAddEquiv with
    map_smul' := fun a z ↦ by
      obtain ⟨m,mF,mG⟩ := scalar Y a
      have nat := ConcreteCategory.congr_hom (e.hom.naturality m) z
      exact (congrArg (e.hom.app Y) (mF z).symm).trans (nat.trans (mG _)) }
  refine NatIso.ofComponents (fun Y ↦ (equiv Y).toModuleIso) ?_
  intro Y W u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact ConcreteCategory.congr_hom (e.hom.naturality u) z

/-- The same étale path acts linearly, even for an infinite integral
coefficient ring. Only the underlying additive local systems must be finite. -/
@[no_expose] def finiteModuleStalkPathIso {x y : GeometricPoint X.obj} (t : finiteEtaleFiberFunctor x ≅ finiteEtaleFiberFunctor y) :
    (st x) ≅ (st y) := by
  apply liftModuleNatIso R (st x) (st y) (pathAb B X R t)
  intro F c
  let m : F ⟶ F := ObjectProperty.homMk (etaleModuleSheafSMul B X.obj X.property R F.obj c)
  exact ⟨m,etaleStalk_map_etaleModuleSheafSMul_apply B X.obj X.property R x F.obj c,
    etaleStalk_map_etaleModuleSheafSMul_apply B X.obj X.property R y F.obj c⟩

/-- All arrows of a tower of finite locally constant module sheaves are
transported at once, so the actual inverse limits are linearly isomorphic. -/
@[no_expose] def finiteModuleStalkLimitIso {I : Type} [SmallCategory I] (D : I ⥤ (Sh))
    (finiteLevels : ∀ i,(P) (D.obj i)) (x y : GeometricPoint X.obj) :
    limit (D ⋙ (V x)) ≅ limit (D ⋙ (V y)) := by
  let e := (nonempty_finiteEtaleFiberFunctorIso X.obj x y).some
  exact HasLimit.isoOfNatIso (Functor.isoWhiskerLeft ((P).lift D finiteLevels) (finiteModuleStalkPathIso B X R e))

end DimensionGrowth.Fourier
