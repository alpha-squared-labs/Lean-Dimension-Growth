/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneUnitDeckCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicFiniteEtaleDirectImageRealizable

/-! The arithmetic permutation system of a finite étale cover. Its compact
spectrum uses the same rational Frobenius as its trace. In particular this
applies to the two-root cover on the unit locus of the square parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Permutation
variable {B : BigEtaleSite.{0}} {X Y : B.Scheme} [hX : IsNoetherian X.obj] [hY : IsNoetherian Y.obj]
    (π : X ⟶ Y) [IsFinite (B.inclusion.map π)] [Etale (B.inclusion.map π)]
local instance : QuasiSeparatedSpace X.obj := @IsLocallyNoetherian.quasiSeparatedSpace X.obj hX.toIsLocallyNoetherian
local instance : QuasiSeparatedSpace Y.obj := @IsLocallyNoetherian.quasiSeparatedSpace Y.obj hY.toIsLocallyNoetherian
local notation "L" => LAdicSheaf.constantSystem B X 2
local notation "lc" => LAdicSheaf.isFiniteTypeLocallyConstant_level_of_isLisse (L) (Marmon.constantTower_isLisse B X)

def coverPermutationSystem := SmallEtale.LAdicSheaf.directImage π (L) (lc)
local notation "F" => coverPermutationSystem π

/-- On a rational stalk, every positive power has trace the number of
geometric sheets fixed by that power. The residue field may be any finite field. -/
theorem coverPermutationSystem_stalkTrace (v : Y.obj) [hv : Finite (Y.obj.residueField v)]
    (a : ℕ) :
    haveI := isIso_frobeniusPointHom_hom Y.obj v
    LinearMap.trace ℚ_[2] _ (LAdicSheaf.rationalStalkFrobenius B Y 2 (F) v hv ^ (a+1)) =
      (Nat.card {x : GeometricLifts B π (geometricPointAt Y.obj v) //
        ((geometricLiftsPerm π (frobeniusPointHom Y.obj v)) ^ (a+1)) x = x} : ℚ_[2]) := by
  classical
  have := isIso_frobeniusPointHom_hom Y.obj v
  have := finite_geometricLifts B π (geometricPointAt Y.obj v)
  let := Fintype.ofFinite (GeometricLifts B π (geometricPointAt Y.obj v))
  let t := frobeniusPointHom Y.obj v
  let S := Finset.univ.filter (fun x ↦ ((geometricLiftsPerm π t) ^ (a+1)) x = x)
  unfold coverPermutationSystem
  rw [LAdicSheaf.trace_rationalStalkFrobenius_directImage_pow π (L) (lc) v]
  trans ∑ _x ∈ S, (1 : ℚ_[2])
  · apply Finset.sum_congr rfl
    intro x hx
    have fix := (Finset.mem_filter.mp hx).2
    have fixedMorphism : (t.iterate a).hom ≫ x.val = x.val := by
      have eq := congrArg Subtype.val fix
      rwa [geometricLiftsPerm_pow_succ_apply] at eq
    let b : GeometricPoint.Hom (geometricPointLift (B.inclusion.map π) _ x)
        (geometricPointLift (B.inclusion.map π) _ x) := ⟨(t.iterate a).hom, fixedMorphism⟩
    unfold LAdicSheaf.rationalStalkFrobenius
    rw [LAdicSheaf.directImageRationalPr_comp_rationalStalkEnd_pow_comp_inc π (L) (lc) t x a fix b rfl]
    exact Marmon.constantTowerRationalStalkTrace B X _ b
  · simp [S, Nat.card_eq_fintype_card, Fintype.card_subtype, t]

variable {E : Type} [Field E] [Fintype E] (f : Y.obj ⟶ Spec (.of E))
    [LocallyOfFiniteType f] (ι : ℚ_[2] →+* ℂ)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem coverPermutationSystem_local (q : ℕ) : (F).IsLisse ∧
    LAdicSheaf.IsPointwiseMixedOfWeightLE B Y 2 f (F) q ι 0 ∧
    LAdicSheaf.IsIotaRealizable B Y 2 f (F) ι := by
  have et : LocallyOfFiniteType (B.inclusion.map π) := inferInstance
  have src := Marmon.constantTower_pointwiseWeightZero B X (B.inclusion.map π ≫ f) q ι
  have real := Marmon.constantTower_isIotaRealizable B X (B.inclusion.map π ≫ f) ι
  unfold coverPermutationSystem
  refine ⟨SmallEtale.LAdicSheaf.directImage_isLisse π (L) (lc), ?_, ?_⟩
  · exact @LAdicSheaf.IsPointwiseMixedOfWeightLE.directImage B X Y π inferInstance inferInstance
      2 inferInstance inferInstance inferInstance inferInstance hX hY (L) (lc) E _ _ f inferInstance q ι 0 src
  · exact @LAdicSheaf.IsIotaRealizable.directImage B X Y π inferInstance inferInstance
      2 inferInstance inferInstance inferInstance inferInstance hX hY (L) (lc) E _ _ f inferInstance ι real

variable [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
local notation "V" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B Y 2 f j (Alg E) (F) i
local notation "Fr" i:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B Y 2 f j (Alg E) p e card (F) i).hom

theorem coverPermutationSystem_spectrum (i : ℤ) :
    let roots := (arithmeticCompactPolynomial B Y f j p e card hp ι (F) i).roots
    roots.card = finrank ℚ_[2] (V i) ∧
    (∀ z ∈ roots, ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
    roots.sum = ι (LinearMap.trace ℚ_[2] _ (Fr i)) := by
  let := arithmeticCompact_finite B Y f j p e card hp (F) i
  apply complexSpectrum_of_stacksMixed
  apply isCharpolyMixedOfWeightLE_of_forall_norm_eq (Cardinal.mk_le_of_injective ι.injective) Fintype.card_pos
  intro σ z root
  obtain ⟨lisse,weights,realizable⟩ := coverPermutationSystem_local π f σ (p^e)
  simpa only [zero_add] using arithmeticCompact_rootWeight B Y f j p e card hp σ (F) 0
    lisse weights realizable i z root
end Permutation

end DimensionGrowth.Deligne
