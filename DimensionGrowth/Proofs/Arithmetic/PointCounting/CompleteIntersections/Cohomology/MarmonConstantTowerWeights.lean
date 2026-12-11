/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantStalkTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.FiniteEtalePushforward.OverSiteDisjointCover

/-! Local weight zero of the arithmetic constant tower, at every closed
point of the original scheme. The Frobenius used here is the one that
enters the global weight and trace theorems. -/

@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Frobenius
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
local notation "line" => LAdicSheaf.constantSystem B X 2
local notation "J" => SmallEtale.topology B X.obj X.property

/-- Every given finite level is globally trivial on the bounded site. -/
theorem constantTower_isLisse : (line).IsLisse := by
  intro n
  let R := ZMod (2^(n+1))
  let M := ModuleCat.of R (ULift.{1} R)
  refine ⟨fun U ↦ ?_⟩
  have cover : Sieve.ofArrows (fun _ : PUnit.{2} ↦ U) (fun _ ↦ 𝟙 U) = ⊤ :=
    (Sieve.id_mem_iff_eq_top).mp (Sieve.ofArrows_mk _ _ PUnit.unit)
  refine ⟨PUnit,fun _ ↦ U,fun _ ↦ 𝟙 U,cover ▸ (J).top_mem U,fun _ ↦ ?_⟩
  apply Sheaf.isConstant_of_iso ((J).over U) (X := M)
  exact ((J).overPullback (ModuleCat.{1} R) U).mapIso (boundedConstantTowerLevelIso B X n) ≪≫
    (constantSheaf_overPullback_iso (J) U M).symm

variable (s : GeometricPoint X.obj) (a : GeometricPoint.Hom s s)
local notation "V" => LAdicSheaf.rationalStalkLeft B X 2 (line) s
local notation "Fr" => LAdicSheaf.rationalStalkEnd B X 2 (line) a

/-- An endomorphism of the original geometric point acts trivially on
the full rational stalk of the constant tower. -/
theorem constantTowerRationalStalkEnd : (Fr) = 1 := by
  have integral : LAdicSheaf.stalkEnd B X 2 (line) a = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext n
    change (finiteLevelStalkEnd B X 2 (line) a n).hom (v.val n) = v.val n
    rw [constantTowerStalkEnd]
    rfl
  exact (congrArg (LinearMap.baseChange ℚ_[2]) integral).trans (LinearMap.baseChange_one _ _)

/-- Its rational stalk is one-dimensional. -/
theorem constantTowerRationalStalk_rank : finrank ℚ_[2] (V) = 1 := by
  let e : GeometricPoint.Hom s s := ⟨𝟙 _,Category.id_comp _⟩
  have h := constantTowerRationalStalkTrace B X s e
  rw [constantTowerRationalStalkEnd,LinearMap.trace_one] at h
  exact_mod_cast h

theorem constantTowerRationalStalk_charpoly :
    (Fr).charpoly = Polynomial.X - 1 := by
  rw [constantTowerRationalStalkEnd,LinearMap.charpoly_one,constantTowerRationalStalk_rank,pow_one]

variable {k : Type} [Field k] [Finite k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]

/-- The constant system is pointwise pure of weight zero in the
pointwise mixedness predicate used by Weil II. -/
theorem constantTower_pointwiseWeightZero (q : ℕ) (ι : ℚ_[2] →+* ℂ) :
    LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f (line) q ι 0 := by
  intro y z hz
  have := finite_residueField f y.val y.property
  change (((LAdicSheaf.rationalStalkEnd B X 2 (line) (frobeniusPointHom X.obj y.val)).charpoly).map ι).IsRoot z at hz
  rw [constantTowerRationalStalk_charpoly,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one] at hz
  have one : z = 1 := by simpa only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_one,sub_eq_zero] using hz
  exact ⟨0,le_rfl,by simp [one]⟩

/-- The two copies of the constant line have combined trace two at
every closed point for all positive powers of its Frobenius. -/
theorem constantTower_isIotaRealizable (ι : ℚ_[2] →+* ℂ) :
    LAdicSheaf.IsIotaRealizable B X 2 f (line) ι := by
  refine ⟨line,constantTower_isLisse B X,fun y n _ ↦ ?_⟩
  have := finite_residueField f y.val y.property
  have fr : LAdicSheaf.rationalStalkFrobenius B X 2 (line) y.val
      (finite_residueField f y.val y.property) = 1 :=
    constantTowerRationalStalkEnd B X _ (frobeniusPointHom X.obj y.val)
  rw [fr,one_pow,LinearMap.trace_one,constantTowerRationalStalk_rank]
  refine ⟨2, ?_⟩
  norm_num
  simp only [map_ofNat]

end DimensionGrowth.Marmon
