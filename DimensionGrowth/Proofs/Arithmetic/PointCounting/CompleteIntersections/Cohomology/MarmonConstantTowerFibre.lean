/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonProperConstantCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Restriction.ShriekConstantPresentable
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleAffineVanishing
import StacksFrontier.Homology.Perfect.ZModPrimePowerBaseChange
import StacksFrontier.CategoryTheory.Sites.GrothendieckAbelianUnivLE

/-! The actual constant 2-adic tower on a proper scheme, at every
finite precision. Its first group is the group occurring in proper
base change for the universal projective family. -/

@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian Opposite Stacks.EtaleCohomology Stacks.Frobenius
open Stacks.InverseSystem Stacks.ZModPrimePower
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local notation "Ab" => AddCommGrpCat.{1}
local instance (Y : Scheme.{0}) : HasSheafify Y.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [IsNoetherian X.obj]
local notation "line" => LAdicSheaf.constantSystem B X 2
local notation "R_" n => ZMod (2^(n+1))

/-- At the final object of the bounded small site, extension by zero
represents global sections. This identifies the given coefficient level
with the ordinary constant module on the full small site. -/
@[no_expose] def constantTowerLevelIso (n : ℕ) :
    LAdicSheaf.etaleLevel B X 2 (line) n ≅
      Stacks.Cohomology.GlobalSections.constantModuleSheaf (R_ n) X.obj.smallEtaleTopology := by
  let R := R_ n
  let E := SmallEtale.sheafEquiv B X.obj X.property (ModuleCat.{1} R)
  let U := SmallEtale.final B X.obj X.property
  let S := (sheafSections X.obj.smallEtaleTopology (ModuleCat.{1} R)).obj
    (op ((toEtaleSite B X.obj X.property).obj U)) ⋙ forget _
  let a : coyoneda.obj (op (E.functor.obj (moduleShriekConstant.{0,0,0} B X R U))) ≅ S :=
    E.toAdjunction.compCoyonedaIso.app _ ≪≫
      Functor.isoWhiskerLeft E.inverse (moduleShriekConstantCoyonedaIso.{0,0,0} B X R U)
  let b : coyoneda.obj (op (Stacks.Cohomology.GlobalSections.constantModuleSheaf R X.obj.smallEtaleTopology)) ≅ S :=
    (constantSheafAdj X.obj.smallEtaleTopology (ModuleCat.{1} R)
      (isTerminal_toEtaleSite_final B X.obj X.property)).compCoyonedaIso.app _ ≪≫
      Functor.isoWhiskerLeft _ (ModuleCat.coyonedaULiftSelfIso.{0,1} R)
  exact (Coyoneda.fullyFaithful.preimageIso (a ≪≫ b.symm)).unop.symm

private theorem powExactAlongIso {C : Type*} [Category* C] [Abelian C] {U V : C} {p m : ℕ}
    (e : U ≅ V) (h : PowExact p m V) : PowExact p m U := by
  intro a ha T x hx
  have hy : (x ≫ e.hom) ≫ ((p^a) • 𝟙 V) = 0 := by
    rw [Category.assoc, ← nsmul_id_comp, ← Category.assoc, hx, zero_comp]
  obtain ⟨T',f,hf,y,eq⟩ := h a ha (x ≫ e.hom) hy
  refine ⟨T',f,hf,y ≫ e.inv,?_⟩
  calc
    f ≫ x = (f ≫ x ≫ e.hom) ≫ e.inv := by simp
    _ = (y ≫ ((p^(m-a)) • 𝟙 V)) ≫ e.inv := by rw [eq]
    _ = (y ≫ e.inv) ≫ ((p^(m-a)) • 𝟙 U) := by rw [Category.assoc, nsmul_id_comp, Category.assoc]

/-- The coefficient levels of the geometric constant line are flat. -/
theorem constantTowerLevel_powExact (n : ℕ) : PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 (line) n) := by
  apply powExactAlongIso (constantTowerLevelIso B X n)
  let R := R_ n
  let M := ModuleCat.of R (ULift.{1} R)
  have killed : (2^(n+1)) • 𝟙 M = 0 := by
    ext x
    change ((2^(n+1)) • x).down = (0 : ULift.{1} R).down
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul]
  have flat : IsPowExact 2 (n+1) M :=
    (isPowExact_finsupp Unit).of_addEquiv
      ((Finsupp.uniqueLinearEquiv R R ()).toAddEquiv.trans AddEquiv.ulift.symm)
  exact PowExact.map _ killed (powExact_of_isPowExact flat)

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    (f : X.obj ⟶ Spec (.of k)) [IsProper f]

/-- For every finite precision, the geometric compact cohomology of
the original arithmetic constant tower computes constant-coefficient
étale cohomology on its field base change. -/
@[no_expose] def properConstantTowerCohomology (n i : ℕ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{1} (R_ n)) (i : ℤ)).obj
      (DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology (R_ n) f (.ofProper f) K
        (LAdicSheaf.levelComplex B X 2 (line) n)))) ≃+
      Sheaf.H.{1} ((constantSheaf (fieldBaseChange (Over.mk f) K).smallEtaleTopology Ab).obj
        (AddCommGrpCat.of (ULift.{1} (R_ n)))) i := by
  let G := Stacks.DerivedIndexing.singlePlusFunctor _ 0 ⋙
    compactSupportFrobeniusFunctor.{0,0} (R_ n) f (.ofProper f) K ⋙
      DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} (R_ n)) (i : ℤ)
  exact (G.mapIso (constantTowerLevelIso B X n)).toLinearEquiv.toAddEquiv.trans
    (properConstantCompactCohomology (K := K) f (R_ n) i)

end DimensionGrowth.Marmon
