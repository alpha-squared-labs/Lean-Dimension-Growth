/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportPerfectCurveFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTowerSystem
import all StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower
import all StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower.TraceFormula
import StacksFrontier.Homology.ExtendScalars.DerivedHomology

/-! The compact coefficient tower of a geometric curve local system.
The base field can already be algebraically closed, so the construction
applies to systems given only on the marked geometric curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open AlgebraicGeometry.SmallEtale CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.InverseSystem StacksDraft.Perfect Stacks.Frobenius
open Opposite CochainComplex.DerivedExtensionScalars
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (ℓ^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (ℓ^(n+1))))]
  [IsNoetherian X.obj]
  {k : Type} [Field k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
  (dim : topologicalKrullDim X.obj ≤ 1) (F : LAdicSheaf B X ℓ)
  (flat : ∀ n, PowExact ℓ (n+1) (LAdicSheaf.etaleLevel B X ℓ F n))

local notation "level" n => DerivedCategory.Plus.ι.obj (compactSupportFrobeniusCohomology.{0,0}
  (ZMod (ℓ^((n)+1))) f j K (LAdicSheaf.levelComplex B X ℓ F n))

include dim flat in
/-- At every flat precision the actual compact complex of a curve is perfect.
The base field of the sheaf may equal its algebraically closed extension. -/
theorem geometricCurveLevel_isPerfect (n : ℕ) : IsPerfect (level n) := by
  apply isPerfect_compactSupportFrobeniusCohomology_single_of_powExact f j K ℓ (n+1)
    (LAdicSheaf.etaleLevel B X ℓ F n) (flat n) 1 dim
  exact module_finite_homology_derivedDirectImageSections_reduction_of_topologicalKrullDim_le_one
    B X f j K ℓ (n+1) dim _ (LAdicSheaf.isConstructibleEtaleModule_etaleLevel B X ℓ F n)

/-- The genuine compact complexes and coefficient transitions, with identity
as endomorphism for integral descent of the underlying cohomology (Stacks
03V2, 03V3 and 03V4). -/
def geometricCurvePerfectTower : PerfectTower.{1} ℓ where
  obj n := level n
  isPerfect n := geometricCurveLevel_isPerfect B X ℓ f j K dim F flat n
  endo _ := 𝟙 _
  transition n := DerivedCategory.Plus.ι.map
    ((compactSupportFrobeniusFunctor.{0,0} _ f j K).map (LAdicSheaf.levelComplexTransition B X ℓ F n) ≫
      (compactSupportFrobeniusCohomologyRestrictScalarsIso (levelCast ℓ n) f j K
        (LAdicSheaf.levelComplex B X ℓ F n)).inv)
  comparison_isIso n := isIso_levelAdjunction_homEquiv_symm_compactSupport n f j K _ _ _
    (fun i ↦ powExact_single_X (flat (n+1)) i) _
    (LAdicSheaf.levelComplexTransitionIsCokernel B X ℓ F n) (geometricCurveLevel_isPerfect B X ℓ f j K dim F flat (n+1))
  endo_compatible _ := by simp

local notation "T" => geometricCurvePerfectTower B X ℓ f j K dim F flat
local notation "sections" i => LAdicSheaf.geometricCompactlySupportedCohomologySystem
  B X ℓ f j K F i

/-- Reading a finite level over the ℓ-adic integers commutes with compact sections. -/
def geometricCurveLevelIso (i : ℤ) (n : ℕ) :
    (sections i).obj (op n) ≅ (levelCohomologySystem (T) i).obj (op n) :=
  (compactSupportFrobeniusFunctor.{0,0} ℤ_[ℓ] f j K ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} ℤ_[ℓ]) i).mapIso
      (LAdicSheaf.padicCoefficientComplexLevelIso B X ℓ F n) ≪≫
    (compactSupportFrobeniusCohomologyGroupRestrictScalarsIso (PadicInt.toZModPow (n+1))
      f j K (LAdicSheaf.levelComplex B X ℓ F n) i).symm

local notation "e" => geometricCurveLevelIso B X ℓ f j K dim F flat

/-- The adjacent-level square follows by composing restriction of scalars
from level `n+1` to level `n` with restriction to the ℓ-adic integers. -/
theorem geometricCurveLevelIso_naturality (i : ℤ) (n : ℕ) :
    (sections i).map (homOfLE (n.le_add_right 1)).op ≫ ((e) i n).hom =
      ((e) i (n+1)).hom ≫ (levelCohomologySystem (T) i).map (homOfLE (n.le_add_right 1)).op := by
  have sheaf := congrArg ((compactSupportFrobeniusFunctor.{0,0} ℤ_[ℓ] f j K).map ·)
    (LAdicSheaf.padicCoefficientComplex_map_padicTransition B X ℓ F n)
  simp only [Functor.map_comp] at sheaf
  have compact := compactSupportFrobeniusFunctor_map_restrictScalars_comp f j K
    (PadicInt.toZModPow (n+1+1)) (levelCast ℓ n) (PadicInt.toZModPow (n+1))
    (toZModPow_succ_comp ℓ n) _ _ (LAdicSheaf.levelComplexTransition B X ℓ F n)
  rw [(compactSupportFrobeniusFunctor.{0,0} ℤ_[ℓ] f j K).map_comp] at compact
  have square := level_square_n3 DerivedCategory.Plus.ι _ _ _ _ _ _ _ sheaf compact
  have naturality := ((restrictHomologyIsoOfHom.{1} (PadicInt.toZModPow (n+1+1)) i).hom.naturality
    ((T).transition n)).symm
  have composite := restrictHomologyIsoOfHom_comp.{1} (PadicInt.toZModPow (n+1+1)) (levelCast ℓ n)
    (PadicInt.toZModPow (n+1)) (toZModPow_succ_comp ℓ n) i (level n)
  have comparison := level_square_aux (DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ_[ℓ]) i)
    (ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (n+1+1)))
    (ModuleCat.restrictScalars.{1} (PadicInt.toZModPow (n+1+1))).mapDerivedCategory
    (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod (ℓ^(n+1+1)))) i)
    _ _ _ _ _ _ _ _ _ naturality composite square
  rw [LAdicSheaf.geometricCompactlySupportedCohomologySystem_map_succ,
    levelCohomologySystem_map_succ]
  ext x
  exact congrArg (fun φ ↦ φ.hom x) (((eq_whisker (map_map_comp₃ _ _ _ _ _) _).symm.trans
    comparison).trans (eq_whisker (map_map_comp₂ _ _ _ _) _))

/-- The actual finite-level cohomology systems agree, including their maps. -/
def geometricCurveCohomologySystemIso (i : ℤ) :
    (sections i) ≅ levelCohomologySystem (T) i := by
  let u := NatTrans.ofOpSequence (fun n ↦ ((e) i n).hom)
    (geometricCurveLevelIso_naturality B X ℓ f j K dim F flat i)
  haveI (n : ℕᵒᵖ) : IsIso (u.app n) := by
    dsimp only [u]
    rw [NatTrans.ofOpSequence_app]
    infer_instance
  haveI : IsIso u := NatIso.isIso_of_isIso_app u
  exact asIso u

include dim flat in
/-- One perfect integral complex computes the actual integral geometric
compact cohomology in every degree and realizes every finite precision. -/
theorem geometricCurve_compactIntegralModel :
    ∃ C : DerivedCategory (ModuleCat.{1} ℤ_[ℓ]), IsPerfect C ∧
      (∀ i, Nonempty ((DerivedCategory.homologyFunctor _ i).obj C ≅
        LAdicSheaf.geometricCompactlySupportedCohomology B X ℓ f j K F i)) ∧
      ∀ n, Nonempty ((totalDerivedExtensionScalars.{0,0,1} (PadicInt.toZModPow (p := ℓ) (n+1))).functor.obj C ≅
        (level n)) := by
  let : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{1} ℤ_[ℓ]) :=
    moduleCat_hasExactLimitsOfShape_discrete ℤ_[ℓ] ℕ
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} ℤ_[ℓ])) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  obtain ⟨C,p,_,perfect,base,_,cohomology⟩ := exists_perfect_limit_with_homology (T)
  refine ⟨C,perfect,fun i ↦ ?_,fun n ↦ ?_⟩
  · exact ⟨(cohomology i).choose ≪≫ (limitIsoLimitCohomology (T) i
      (geometricCurveCohomologySystemIso B X ℓ f j K dim F flat i)).symm⟩
  · exact ⟨asIso (StacksDraft.DerivedInverseLimit.derivedBaseChangeComparison
      (PadicInt.toZModPow (n+1)) (p ≫ Pi.π _ n))⟩

end DimensionGrowth.Fourier
