/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteStalkTowerTransport
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedParameterStrata
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePositivePermutationCoefficients
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTower

/-! Constancy for the entire inverse system of signed compact cohomology
on a stratum, including its integral order action and its rationalization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) (π : Spec (.of A) ⟶ Y.obj) (j : CompactificationOf (Over.mk π))
  (Z : B.Scheme) (g : Z.obj ⟶ Y.obj)
local notation "O" => ↥(characterOrder ι ψ)
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "rr" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1))
local notation "H" n:arg i:arg => signedOrderCompactCohomology u et r B Y π j ι ψ n i
local notation "U" => etaleModuleInverseImage.{0,0} (O) g
local notation "E" Λ:arg => SmallEtale.sheafEquiv B Z.obj Z.property (ModuleCat.{1} Λ)
local notation "J" => SmallEtale.topology B Z.obj Z.property
local notation "T" => signedPrecisionDiagram ι ψ u et r

/-- The positive tower retains the original reduction maps, followed by the
actual relative compact cohomology functor and restriction to the stratum. -/
abbrev signedStratumCohomologyDiagram (i : ℤ) :=
  Deligne.positivePrecision ⋙ (T) ⋙ lowerShriekHomology (O) π j i ⋙ (U) ⋙ (E (O)).inverse
local notation "D" i:arg => signedStratumCohomologyDiagram ι ψ u et r B Y π j Z g i
local notation "ab" => sheafCompose (J) (forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1})

/-- Finiteness is imposed on the underlying additive groups, allowing all
precisions to remain in the original, infinite coefficient order. -/
theorem signedStratumCohomologyDiagram_finite (i : ℤ)
    (loc : ∀ n,IsFiniteTypeLocallyConstant (R n) Z.obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (H n i))) (d : ℕᵒᵖ) :
    isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J) ((ab).obj ((D i).obj d)) := by
  let n := d.unop
  let M := (etaleModuleInverseImage.{0,0} (R n) g).obj (H n i)
  let L := (E (R n)).inverse.obj M
  let abR := sheafCompose (J) (forget₂ (ModuleCat.{1} (R n)) AddCommGrpCat.{1})
  have hL := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B Z (R n) M).2 (loc n)
  have hfin : IsFiniteLocallyConstant (J) L := by
    have eq := congrFun (isFiniteTypeLocallyConstant_eq_isFiniteLocallyConstant B Z (R n)) L
    exact eq.mp hL
  have hA : IsFiniteLocallyConstant (J) (abR.obj L) := isFiniteLocallyConstant_forget₂Module (J) (R n) L hfin
  let comp := (U).mapIso (signedPrecision_compactIso ι ψ u et r B Y π j n i) ≪≫
    (etaleModuleInverseImageRestrictScalars (rr n) g).app (H n i)
  let e := (E (O)).inverse.mapIso comp ≪≫ (sheafEquivInverseRestrictScalarsIso B Z.obj Z.property (rr n)).symm.app M
  apply ObjectProperty.prop_of_iso (isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J)) ((ab).mapIso e).symm
  exact hA

variable [ConnectedSpace Z.obj]
local notation "st" x:arg => etaleModuleStalkFunctor.{0,1,0} B Z (O) x

/-- One geometric path transports the whole fixed-order derived tower,
so tensoring its true inverse limit with any field yields equal ranks. -/
theorem signedStratumCohomologyDiagram_rank (i : ℤ)
    (loc : ∀ n,IsFiniteTypeLocallyConstant (R n) Z.obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (H n i))) (x y : GeometricPoint Z.obj)
    {L : Type} [Field L] (η : (O) →+* L) :
    Module.finrank L ((ModuleCat.extendScalars.{0,0,1} η).obj (limit ((D i) ⋙ (st x)))) =
    Module.finrank L ((ModuleCat.extendScalars.{0,0,1} η).obj (limit ((D i) ⋙ (st y)))) := by
  let e := finiteModuleStalkLimitIso B Z (O) (D i)
    (signedStratumCohomologyDiagram_finite ι ψ u et r B Y π j Z g i loc) x y
  exact ((ModuleCat.extendScalars.{0,0,1} η).mapIso e).toLinearEquiv.finrank_eq
end DimensionGrowth.Fourier
