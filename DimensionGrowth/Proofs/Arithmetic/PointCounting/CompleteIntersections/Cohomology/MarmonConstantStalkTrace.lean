/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerFibre
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FiniteLevelStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FlatStalkTrace
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RationalPointsDegreeOne
import StacksFrontier.CategoryTheory.Sites.Point.ConstantSheafFiber

/-! Every geometric point endomorphism has trace one on the rational
stalk of the same constant tower used for geometric compact cohomology. -/

@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Opposite Module
open Stacks.EtaleCohomology Stacks.InverseSystem CategoryTheory.Sites Stacks.ZModPrimePower Stacks.Frobenius
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
local notation "J" => SmallEtale.topology B X.obj X.property
local notation "site" => SmallEtale B X.obj X.property
local notation "line" => LAdicSheaf.constantSystem B X 2
local notation "R_" n => ZMod (2^(n+1))

/-- On the bounded site, the actual level at its final étale object
represents the same sections as the constant free rank-one module. -/
def boundedConstantTowerLevelIso (n : ℕ) : (line).level n ≅
    (constantSheaf (J) (ModuleCat.{1} (R_ n))).obj (ModuleCat.of (R_ n) (ULift.{1} (R_ n))) := by
  let R := R_ n
  let U := SmallEtale.final B X.obj X.property
  let a := moduleShriekConstantCoyonedaIso.{0,0,0} B X R U
  let b := (constantSheafAdj (J) (ModuleCat.{1} R) (SmallEtale.finalIsTerminal B X.obj X.property)).compCoyonedaIso.app
    (op (ModuleCat.of R (ULift.{1} R))) ≪≫ Functor.isoWhiskerLeft _ (ModuleCat.coyonedaULiftSelfIso.{0,1} R)
  exact (Coyoneda.fullyFaithful.preimageIso (a ≪≫ b.symm)).unop.symm

variable (s : GeometricPoint X.obj)
local notation "Φ" => finiteLevelStalkPoint B X s

/-- The finite-level stalk of the arithmetic constant line has rank one
over its original finite residue ring. -/
@[no_expose] def constantTowerStalkEquiv (n : ℕ) :
    finiteLevelStalk B X 2 (line) s n ≃ₗ[R_ n] (R_ n) :=
  (((Φ).sheafFiber.mapIso (boundedConstantTowerLevelIso B X n)) ≪≫
    (constantSheafFiberNatIso (D := ModuleCat.{1} (R_ n)) (Φ)).app
      (ModuleCat.of (R_ n) (ULift.{1} (R_ n)))).toLinearEquiv.trans ULift.moduleEquiv

/-- The levelwise action of the actual endomorphism of the geometric
point is the identity, including at nonrational points. -/
theorem constantTowerStalkEnd (a : GeometricPoint.Hom s s) (n : ℕ) :
    finiteLevelStalkEnd B X 2 (line) a n = 𝟙 _ := by
  let R := R_ n
  let M : ModuleCat.{1} R := ModuleCat.of R (ULift.{1} R)
  let P : (site)ᵒᵖ ⥤ ModuleCat.{1} R := (Functor.const (site)ᵒᵖ).obj M
  let α : (Φ).presheafFiber (A := ModuleCat.{1} R) ⟶ (Φ).presheafFiber :=
    geometricPointStalkMap B X.obj X.property a _
  have const : α.app P = 𝟙 _ := by
    rw [← cancel_mono (constantPresheafFiberIso (Φ) M).hom,Category.id_comp]
    apply (Φ).presheafFiber_hom_ext
    intro U y
    let G := (Functor.Elements.π (Φ).fiber).op ⋙ P
    let E := (neighborhoodFunctor B X.obj X.property a).op
    let V := op ((Φ).fiber.elementsMk U y)
    rw [← Category.assoc,show (Φ).toPresheafFiber U y P ≫ α.app P = colimit.ι G (E.obj V)
      from colimit.ι_pre G E V]
    exact (constantPresheafFiberIso_ι (Φ) M U _).trans (constantPresheafFiberIso_ι (Φ) M U y).symm
  let e := boundedConstantTowerLevelIso B X n
  have sheaf : α.app (sheafify (J) P) = 𝟙 _ := by
    let unit : P ⟶ sheafify (J) P := toSheafify (J) P
    let c := ((Φ).presheafToSheafCompSheafFiberIso (ModuleCat.{1} R)).app P
    apply (cancel_epi c.inv).mp
    change (Φ).presheafFiber.map unit ≫ _ = (Φ).presheafFiber.map unit ≫ 𝟙 _
    simpa only [const,Category.id_comp,Category.comp_id] using α.naturality unit
  change α.app ((line).level n).obj = 𝟙 _
  let b := (sheafToPresheaf (J) (ModuleCat.{1} R)).mapIso e
  let c := ((Φ).presheafFiber (A := ModuleCat.{1} R)).mapIso b
  apply (cancel_mono c.hom).mp
  change α.app ((line).level n).obj ≫ (Φ).presheafFiber.map e.hom.hom =
    𝟙 _ ≫ (Φ).presheafFiber.map e.hom.hom
  have natural := (α.naturality e.hom.hom).symm
  change _ = _ ≫ α.app (sheafify (J) P) at natural
  simpa only [sheaf,Category.comp_id,Category.id_comp] using natural

theorem constantTowerRationalStalkTrace (a : GeometricPoint.Hom s s) :
    LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkEnd B X 2 (line) a) = 1 := by
  have flat (n : ℕ) : IsPowExact 2 (n+1) (finiteLevelStalk B X 2 (line) s n) :=
    (isPowExact_finsupp Unit).of_addEquiv ((Finsupp.uniqueLinearEquiv (R_ n) (R_ n) ()).toAddEquiv.trans
      (constantTowerStalkEquiv B X s n).symm.toAddEquiv)
  obtain ⟨t,ht,red⟩ := LAdicSheaf.exists_trace_rationalStalkEnd_of_flat (line) s flat a
  have eq : t = 1 := by
    apply eq_of_toZModPow_succ_eq
    intro n
    let e := constantTowerStalkEquiv B X s n
    have := Module.Free.of_equiv e.symm
    have := Module.Finite.equiv e.symm
    rw [red,constantTowerStalkEnd,map_one]
    change LinearMap.trace (R_ n) _ LinearMap.id = 1
    rw [LinearMap.trace_id,e.finrank_eq]
    simp
  simpa only [eq,PadicInt.coe_one] using ht

variable {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f]

/-- The point side of the global trace formula for this very tower
counts the scheme-valued rational points over the original field. -/
theorem constantTower_pointSum :
    ∑ᶠ (v : closedPoints X.obj) (_ : residueDegree f v.val = 1),
      LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkFrobenius B X 2 (line) v.val
        (finite_residueField f v.val v.property)) = (Nat.card (EtaleSections f) : ℚ_[2]) := by
  classical
  have := finite_rationalPoints f
  let := Fintype.ofFinite (rationalPoints f)
  rw [finsum_residueDegree_eq_one_eq_sum f]
  have atPoint (v : closedPoints X.obj) : LinearMap.trace ℚ_[2] _
      (LAdicSheaf.rationalStalkFrobenius B X 2 (line) v.val (finite_residueField f v.val v.property)) = 1 := by
    have := finite_residueField f v.val v.property
    exact constantTowerRationalStalkTrace B X _ (frobeniusPointHom X.obj v.val)
  simp only [atPoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.card_eq_fintype_card (α := rationalPoints f)).symm

end DimensionGrowth.Marmon
