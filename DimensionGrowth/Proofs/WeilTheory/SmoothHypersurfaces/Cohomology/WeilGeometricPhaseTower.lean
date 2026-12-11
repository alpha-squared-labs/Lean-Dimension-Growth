/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilDeformationConcentration
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilPerfectTowerRank
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationFlatModelLevelZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

/-! A perfect integral model for geometric compact cohomology of
the original Artin–Schreier representation, with its actual residue fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.InverseSystem Stacks.ArtinSchreier
open DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
open ArtinSchreierTwist.SchemeMonodromy
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (k : Type) [Field k] [Fintype k]
  (ℓ : ℕ) [Fact ℓ.Prime]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]

variable (ψ : AddChar k ℚ_[ℓ]) {A : Type} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  [ConnectedSpace (Spec (.of A))] (hA : B.Contains (Spec (.of A))) (x : GeometricPoint (Spec (.of A))) (F : A)
local notation "U" => B.obj (Spec (.of A)) hA
local notation "ρ" => phaseRepresentation F ψ x
local notation "cont" => (phaseRepresentation_input F ψ x (fun _ : Unit ↦ 1) (ringChar k)).1
local notation "S" => LAdicSheaf.representationSheaf B (U) x (ρ) (cont)
local instance : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))


attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local notation "M" => LAdicSheaf.flatModel B ℓ (S)
local notation "R₀" => ZMod (ℓ^(0+1))
local notation "L₀" => phaseLevelSheaf (R₀) (phaseResidueCharacter ℓ ψ 0) B hA x F
local notation "kbar" => AlgebraicClosure k

/-- The bottom sheaf of the flat model over its native coefficient ring. -/
def phaseFlatResidueSheafIso : LAdicSheaf.etaleLevel B (U) ℓ (M) 0 ≅ L₀ := by
  let ρ₀ := integralModel (ρ) (cont)
  let c := continuous_integralModel (ρ) (cont)
  let E := (SmallEtale.sheafEquiv B (U).obj (U).property (ModuleCat.{1} (R₀))).functor
  let lift := LAdicSheaf.torsionFreeModelLevelZeroIsoOfPowExact (S)
    (LAdicSheaf.powExact_underlyingLAdicLevel_representationLAdicSheaf B (U) x ρ₀ c) (LAdicSheaf.torsionBound (S))
  exact E.mapIso (lift ≪≫ eqToIso (lisseSheaf_obj_levelModule B (U) x ρ₀ c (0+1)).symm) ≪≫
    (lisseEtaleSheaf B (U) x (R₀)).mapIso (phaseRepresentationLevelIso ℓ ψ F x 0)

variable [Algebra.FiniteType k A] (jc : CompactificationOf (Over.mk (Spec.algebraMap k A)))
  (p a : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^a) (aux : ℓ ≠ p)
local notation "π" => Spec.algebraMap k A
local instance : LocallyOfFiniteType (Spec.algebraMap k A) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local notation "powExact" => LAdicSheaf.powExact_etaleLevel_torsionFreeModel B (U) ℓ (S)
  (le_refl (LAdicSheaf.torsionBound (S)))

include card aux in
/-- Compact cohomology is perfect at each level of the flat model. -/
theorem phaseFlatLevelPerfect (n : ℕ) : StacksDraft.Perfect.IsPerfect (DerivedCategory.Plus.ι.obj
    (compactSupportFrobeniusCohomology.{0,0} (ZMod (ℓ^(n+1))) (π) jc (kbar)
      (LAdicSheaf.levelComplex B (U) ℓ (M) n))) :=
  LAdicSheaf.isPerfect_compactSupportFrobeniusCohomology_levelComplex B (U) ℓ (π) jc (kbar) p a card aux
    (fun _ ↦ properDirectImageCtfInput B _) (S) n

local notation "perf" => phaseFlatLevelPerfect B k ℓ ψ hA x F jc p a card aux
include card aux in
def phasePerfectTower : PerfectTower.{1} ℓ :=
  LAdicSheaf.geometricPerfectTower B (U) ℓ (π) jc (kbar) p a card (M) (powExact) (perf)
local notation "T" => phasePerfectTower B k ℓ ψ hA x F jc p a card aux

/-- The residue complex of the geometric tower computes the original
finite phase cohomology, still over the residue coefficient ring. -/
def phaseTowerResidueIso (i : ℤ) :
    levelCohomology (T) i 0 ≅ (compactSupportSheafCohomology (R₀) (π) jc (kbar) i).obj (L₀) :=
  (compactSupportSheafCohomology (R₀) (π) jc (kbar) i).mapIso (phaseFlatResidueSheafIso B k ℓ ψ hA x F)

/-- Rationalizing the inverse limit of this geometric tower recovers the
specific rational representation of the phase, in each degree. -/
def phaseTowerRationalIso (i : ℤ) :
    LAdicSheaf.rationalGeometricCompactlySupportedCohomology B (U) ℓ (π) jc (kbar) (S) i ≅
    (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).obj
      (ModuleCat.of ℤ_[ℓ] (limitCohomology (T) i)) := by
  let N := LAdicSheaf.torsionBound (S)
  let e := LAdicSheaf.rationalGeometricCompactlySupportedCohomologyIsogenyIso B (U) ℓ (π) jc (kbar)
    (LAdicSheaf.toTorsionFreeModel (S) N) (LAdicSheaf.fromTorsionFreeModel (S) N) N
    (LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel (S) N)
    (LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel (S) N) i
  let c := LAdicSheaf.geometricLevelCohomologySystemIso B (U) ℓ (π) jc (kbar) p a card (M) (powExact) (perf) i
  exact e ≪≫ (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).mapIso (limitIsoLimitCohomology (T) i c)

end DimensionGrowth.WeilDeformation
