/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightBoundaryTowerRoots
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseCompactSupportZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonFlatLevelZeroDegreeZero
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ConnectedComponents

/-! On a smooth connected affine curve of arbitrary genus, the Frobenius
roots at each point omitted by a nonempty open come from the actual first
compactly supported cohomology of the restriction, raised to the residue degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (B : BigEtaleSite.{0}) {X U : B.Scheme} [IsNoetherian X.obj] [IsNoetherian U.obj]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (J : CompactificationOf (Over.mk f)) (p q : ℕ) [Fact p.Prime] [CharP k p]
  (card : Fintype.card k = p^q) (away : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
  (j : U ⟶ X) [IsOpenImmersion (B.inclusion.map j)]
  [QuasiCompact (B.inclusion.map j ≫ f)] (F : LAdicSheaf.{0,1} B X 2)
local notation "u" => B.inclusion.map j
local notation "T" => LAdicSheaf.padicTower B X 2 F
local notation "res" => etaleModuleRestriction.{0,0} ℤ_[2] (u)
local notation "Fᵤ" => LAdicSheaf.inverseImage j F
local notation "Tᵤ" => LAdicSheaf.padicTower B U 2 (Fᵤ)
local notation "Jᵤ" => J.restrictOpen (u)
local notation "hc" => compactSupportSheafCohomology ℤ_[2] (u ≫ f) (Jᵤ) (Alg k) 1
local notation "fr" => compactSupportSheafFrobenius ℤ_[2] (u ≫ f) (Jᵤ) (Alg k) p q card 1
local notation "poly" => arithmeticCompactPolynomial B U (u ≫ f) (Jᵤ) p q card away ι (Fᵤ) 1

/-- The residue degree and the corresponding power of compact Frobenius
are shared by all roots of the stalk at the chosen boundary point. -/
theorem boundaryCurve_roots_from_openCompact [IsAffine X.obj] [ConnectedSpace X.obj]
    [SmoothOfRelativeDimension 1 f] [Nonempty U.obj] (lc : F.IsLisse)
    (y : closedPoints X.obj) (outside : y.val ∉ Set.range (u).base) :
    ∃ d : ℕ, 0 < d ∧ Nat.card (X.obj.residueField y.val) = (p ^ q) ^ d ∧
      ∀ z : ℂ, ((LAdicSheaf.rationalStalkFrobenius B X 2 F y.val
        (finite_residueField f y.val y.property)).charpoly.map ι).IsRoot z →
        ∃ β : ℂ, (poly).IsRoot β ∧ β ^ d = z := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral X.obj := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f
  have : IsCurve k f := { topologicalKrullDim_eq_one := dim }
  have : Nonempty (B.inclusion.obj U) := ‹Nonempty U.obj›
  have : IsFinite (closedComplementι (u) ≫ f) :=
    isFinite_closedComplementι_comp_of_irreducibleSpace f (u) dim.le
  have : Finite (X.obj.residueField y.val) := finite_residueField f y.val y.property
  have van (n : ℕᵒᵖ) : IsZero ((compactSupportSheafCohomology ℤ_[2] f J (Alg k) 0).obj ((T).obj n)) :=
    isZero_compactSupportFrobeniusCohomologyGroup_zero_of_isFiniteTypeLocallyConstant f J (Alg k) ℤ_[2] _
      (LAdicSheaf.isFiniteTypeLocallyConstant_padicTower_of_isLisse B X 2 F lc n.unop)
  obtain ⟨d,hd,count,e,inj,comm⟩ := exists_boundaryStalkInjection ℤ_[2] f J p q card (u)
    (closedComplementι (u)) (range_eq_compl_range_closedComplementι (u)) y.val
    (mem_range_closedComplementι (u) outside) (T) van
  let eU : (T) ⋙ (res) ≅ Tᵤ :=
    Functor.isoWhiskerLeft (T) (etaleModuleInverseImageRestrictionIso.{0,0} ℤ_[2] (u)).symm ≪≫
      LAdicSheaf.padicTowerInverseImageIso B 2 j F
  let action := LAdicSheaf.geometricCompactlySupportedCohomologySystemPullback B U 2 (u ≫ f) (Jᵤ) (Alg k) (Fᵤ) 1
    (canonicalCompactSupportFrobeniusNatTrans.{0,0} ℤ_[2] (u ≫ f) (Jᵤ) (Alg k) p q card)
  let hU := Functor.isoWhiskerRight eU (hc) ≪≫ LAdicSheaf.padicTowerCohomologyIso B U 2 (u ≫ f) (Jᵤ) (Alg k) (Fᵤ) 1
  have eqn : Functor.whiskerLeft ((T) ⋙ (res)) (fr) ≫ hU.hom = hU.hom ≫ action :=
    comm_comp_of_comm (whiskerLeft_comp_isoWhiskerRight_hom eU (fr))
      (LAdicSheaf.padicTowerCohomologyIso_hom_frobenius B U 2 (u ≫ f) (Jᵤ) (Alg k) p q card (Fᵤ) 1)
  have fin := arithmeticCompact_finite B U (u ≫ f) (Jᵤ) p q card away (Fᵤ) 1
  have : Module.Finite ℚ_[2] ((rationalLim.{1} (ℓ := 2)).obj
      (LAdicSheaf.geometricCompactlySupportedCohomologySystem B U 2 (u ≫ f) (Jᵤ) (Alg k) (Fᵤ) 1)) := fin
  refine ⟨d,hd,count,fun z root ↦ exists_rationalStalkRoot_lift_to_tower B F y.val action (e ≫ hU.hom)
    (fun n ↦ (hU.app n).toLinearEquiv.injective.comp (inj n)) d hd (fun n ↦ ?_) ι root⟩
  exact comm_comp_of_comm (comm n) (end_pow_comp_of_comm _ _ _ (NatTrans.congr_app eqn n) d)

end DimensionGrowth.Deligne
