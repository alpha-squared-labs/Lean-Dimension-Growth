/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricLatticeTower
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralComplexResidue
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveIntegralModel
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing

/-! The Euler characteristic of geometric compact support before and after
reduction of a flat binary-adic lattice on a curve. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian Module Stacks.EtaleCohomology Stacks.InverseSystem
open scoped TensorProduct
namespace DimensionGrowth.Fourier

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem curveEulerThree {S : Type} [Field S] (C : CochainComplex (ModuleCat.{0} S) ℤ)
    (r : ℤ → ℕ) (ranks : ∀ i, finrank S (C.homology i) = r i)
    (off : ∀ i, i < 0 ∨ 2 < i → r i = 0) :
    C.homologyEulerChar = (r 0 : ℤ) - r 1 + r 2 := by
  apply euler_three C (fun n ↦ r n)
  intro i
  rw [ranks]
  split_ifs with h₀ h₁ h₂ <;> first | subst i; rfl | exact off i (by omega)

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S), ((smallEtaleBaseChange B g).sheafPushforwardContinuous
    (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (Y : B.Scheme) (V : SmallEtale B Y.obj Y.property),
    HasWeakSheafify ((SmallEtale.topology B Y.obj Y.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [IsNoetherian X.obj] {k : Type} [Field k] (f : X.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f))
  (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (dim : topologicalKrullDim X.obj ≤ 1)
  (F : LAdicSheaf B X 2) (flat : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 F n))

local notation "T" => geometricCurvePerfectTower B X 2 f j K dim F flat
local notation "rational" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j K F i
local notation "binary" i => compactSupportFrobeniusCohomologyGroup.{0,0} (ZMod 2) f j K
  (LAdicSheaf.levelComplex B X 2 F 0) i

include dim flat in
/-- The alternating sum of the three actual compact Betti numbers is preserved
by reduction. The lattice may be given directly over an algebraically closed field. -/
theorem geometricCurve_compactEuler_reduction :
    (finrank ℚ_[2] (rational 0) : ℤ) - finrank ℚ_[2] (rational 1) + finrank ℚ_[2] (rational 2) =
      (finrank (ZMod 2) (binary 0) : ℤ) - finrank (ZMod 2) (binary 1) + finrank (ZMod 2) (binary 2) := by
  obtain ⟨C,free,finite,bounded,levels,cohom⟩ := smallPerfectTowerModel (T)
  let rat (i : ℤ) : (rational i) ≅ ModuleCat.of ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] limitCohomology (T) i) :=
    (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])).mapIso
      (limitIsoLimitCohomology (T) i (geometricCurveCohomologySystemIso B X 2 f j K dim F flat i))
  let φ := algebraMap ℤ_[2] ℚ_[2]
  let π : ℤ_[2] →+* ZMod 2 := PadicInt.toZModPow 1
  have generic (i : ℤ) : finrank ℚ_[2] ((specializeComplex φ C).homology i) =
      finrank ℚ_[2] (rational i) :=
    (rankAfterScalarExtension C i ℚ_[2]).trans
      (((cohom i).some.baseChange ℤ_[2] ℚ_[2] _ _).trans (rat i).symm.toLinearEquiv).finrank_eq
  have residue (i : ℤ) : finrank (ZMod 2) ((specializeComplex π C).homology i) =
      finrank (ZMod 2) (binary i) := by
    let h := finiteFreeSpecializeHomology π C free bounded i ≪≫
      (DerivedCategory.homologyFunctor (ModuleCat.{1} (ZMod 2)) i).mapIso (levels 0).some
    exact (ULift.moduleEquiv.symm.trans h.toLinearEquiv).finrank_eq
  have off (i : ℤ) (hi : i < 0 ∨ 2 < i) : finrank (ZMod 2) (binary i) = 0 := by
    have vanishes : IsZero (binary i) := by
      rcases hi with neg | high
      · let A := LAdicSheaf.levelComplex B X 2 F 0
        have : A.obj.IsStrictlyGE 0 := by
          change CochainComplex.IsStrictlyGE ((HomologicalComplex.single _ (.up ℤ) 0).obj _) 0
          infer_instance
        have : (compactSupportFrobeniusCohomology.{0,0} (ZMod 2) f j K A).IsGE 0 :=
          isGE_compactSupportFrobeniusFunctor_obj.{0,0} _ f j K A 0
        exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i neg
      · exact isZero_compactSupportFrobeniusCohomologyGroup_single_of_topologicalKrullDim_le
          f j K 2 (LAdicSheaf.etaleLevel B X 2 F 0) 1 dim i (by omega)
    let := ModuleCat.subsingleton_of_isZero vanishes
    exact Module.finrank_zero_of_subsingleton
  have offRat (i : ℤ) (hi : i < 0 ∨ 2 < i) : finrank ℚ_[2] (rational i) = 0 := by
    have le : finrank ℚ_[2] (rational i) ≤ finrank (ZMod 2) (binary i) :=
      (rat i).toLinearEquiv.finrank_eq.le.trans (Marmon.perfectTower_rationalRank_le_binary (T) i)
    exact Nat.eq_zero_of_le_zero (le.trans_eq (off i hi))
  exact (curveEulerThree _ _ generic offRat).symm.trans
    ((compactEuler_reduction φ π C free finite bounded).trans (curveEulerThree _ _ residue off))

end DimensionGrowth.Fourier
