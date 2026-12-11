/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSimpleFactors
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientFiniteness
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCurveFiniteness
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDerivedComparison
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveUnramified
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.BaseChangeEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Comparison of compact groups for the original residual local
system with the coefficient sheaf used by Stacks 0GJH and 0GLH. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Module
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleSiteComparison EtaleBaseChange
open EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-- On any compactification, the actual small compact group of a
residual module is the ordinary higher section module of its extension
by zero in the coefficient universe of Stacks 0GJH. -/
@[no_expose] def compactCurveDirectImageEquiv {U Y : Scheme.{0}} (j : U ⟶ Y)
    [IsOpenImmersion j] (S : Type) [CommRing S] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (i : ℕ) :
    ((fourierCompactModuleFunctor j S i).obj F) ≃+
      (((etaleModuleGlobalSections.{0,0} S Y).rightDerived i).obj
        ((etaleModuleExtensionByZero.{0,0} S j).obj
          ((sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)).obj F))) := by
  let G := (etaleModuleExtensionByZero.{0,0} S j).obj
    ((sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)).obj F)
  exact (compactCohomologyModuleExt j S F i).trans
    (((extConstantModuleSheafIsoRightDerived S Y.smallEtaleTopology i).app G).addCommGroupIsoToAddEquiv)

variable {K S : Type} [Field K] [IsAlgClosed K] [Field S] [Finite S] [CharP S 2]

section Punctures
variable {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
    (A : GenericCurveLocalSystem K j ρ)
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K

/-- Every compact cohomology group of the given residual local
system is finite, on its original punctured projective line. -/
theorem GenericCurveLocalSystem.compactFinite (i : ℕ) :
    Finite ((fourierCompactModuleFunctor j S i).obj A.F) := by
  have : IsProper (lineBase K) := lineProper K
  have := finite_cohomology_of_unibranchOpen (lineBase K) (lineDimension K).le j
    (puncturedLine_unibranch K j) (liftedResidualSystem A.F) A.lisse i
  exact Finite.of_injective _ (compactCurveDirectImageEquiv j S A.F i).injective

include A in
/-- A nontrivial generic representation realized on this open must
have a puncture, by simple connectedness of the full projective line. -/
theorem GenericCurveLocalSystem.nonempty_punctures (nontrivial : ∃ g, ρ g ≠ 1) : Nonempty (punctures K j) := by
  by_contra empty
  have full (x : binaryProjectiveLine K) : x ∈ Set.range j := by_contra fun hx ↦ empty ⟨⟨x,hx⟩⟩
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j
    (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall full))
  have : (finiteEtaleBaseChange j).IsEquivalence := Functor.IsEquivalence.mk' (finiteEtaleBaseChange (inv j))
    (finiteEtaleBaseChangeId.symm ≪≫ finiteEtaleBaseChangeComp (inv j) j (𝟙 _) (IsIso.inv_hom_id j).symm)
    ((finiteEtaleBaseChangeComp j (inv j) (𝟙 _) (IsIso.hom_inv_id j).symm).symm ≪≫ finiteEtaleBaseChangeId)
  let x := curveGeometricGenericPoint K j
  have := projectiveLine_trivialFundamentalGroup K (x.map j)
  have : Subsingleton (EtaleFundamentalGroup U x) := (bijective_etaleFundamentalGroupMap_of_isEquivalence j x).1.subsingleton
  obtain ⟨g,hg⟩ := nontrivial
  apply hg
  ext v
  apply A.fibre.injective
  rw [A.equivariant, Subsingleton.elim (curveGenericMonodromy K j g) 1, one_smul]
  rfl

/-- Degree-zero compact cohomology vanishes for every nontrivial
descended generic representation, including reducible representations. -/
theorem GenericCurveLocalSystem.compactZero_of_nontrivial (nontrivial : ∃ g, ρ g ≠ 1) :
    Subsingleton ((fourierCompactModuleFunctor j S 0).obj A.F) := by
  obtain ⟨x⟩ := A.nonempty_punctures nontrivial
  exact compactDegreeZero j
    ⟨x.val,j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j x.val,x.property⟩ A.F
    (Deligne.smallModule_locallyConstant_of_lift U S A.F _ (Iso.refl _) A.lisse)

/-- For a nontrivial constituent the curve formula determines the
first compact Betti number from the second, the rank and the local conductors. -/
theorem GenericCurveLocalSystem.eulerPoincare_iff_firstRank [Fintype (punctures K j)]
    (nontrivial : ∃ g, ρ g ≠ 1) (O : punctures K j → ValuationSubring (GenericPoint K)) :
    A.eulerPoincare O ↔
      (finrank S ((fourierCompactModuleFunctor j S 1).obj A.F) : ℝ) =
        finrank S ((fourierCompactModuleFunctor j S 2).obj A.F) +
          (finrank S W : ℝ) * (Nat.card (punctures K j) - 2) + ∑ x, (coefficientSwan (O x) ρ).toReal := by
  have := A.compactZero_of_nontrivial nontrivial
  unfold GenericCurveLocalSystem.eulerPoincare GenericCurveLocalSystem.compactEuler moduleCurveEuler
  push_cast
  rw [Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor j S 0).obj A.F)]
  simp only [Nat.cast_zero, zero_sub, mul_sub]
  constructor <;> intro h <;> linarith

end Punctures

/-- At a finite binary coefficient field, Stacks 0GLH gives finite
compact groups on the chosen compactification of a lisse sheaf. -/
theorem compactFinite_of_stacks0GLH {U Y : Scheme.{0}} (c : Y ⟶ Spec (.of K)) [IsProper c]
    (j : U ⟶ Y) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant S U.smallEtaleTopology (liftedResidualSystem F))
    (fin : CompactFinitenessBoundedBelow S) (i : ℕ) : Finite ((fourierCompactModuleFunctor j S i).obj F) := by
  let f : U ⟶ Spec (.of K) := j ≫ c
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace c
  have : AlgebraicGeometry.IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian c }
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := quasiCompact_of_noetherianSpace_source j
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (j ≫ c))
  have : IsSeparated f := inferInstanceAs (IsSeparated (j ≫ c))
  have : LocallyOfFiniteType f := locallyOfFiniteType_comp j c
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated f
  let J : CompactificationOf (Over.mk f) :=
    ⟨StructuredArrow.mk (Y := Over.mk c) (Over.homMk (U := Over.mk f) j rfl), ‹IsOpenImmersion j›, ‹IsProper c›⟩
  let B := BigEtaleSite.containing U
  let X := B.obj U (BigEtaleSite.contains_containing U)
  let G := liftedResidualSystem F
  have hc : IsBigSiteConstructibleEtaleModule B X S G := isConstructibleModuleSheaf_of_isFiniteTypeLocallyConstant B X S _
    ((SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B X S G).2 lisse)
  let V := (compactlySupportedCohomologyGroup.{0,0} K f J S (i : ℤ)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G)
  have : Module.Finite S V := moduleFinite_compactSingle_of_stacks0GLH fin B X f J G hc
    (fun _ ↦ isTorsionEtaleModule_of_natCast_eq_zero S 2 (by decide) (CharP.cast_eq_zero S 2) _) (i : ℤ)
  have : Finite V := Module.finite_of_finite S
  let e := compactCohomologyDerivedEquiv S K f J F i
  exact Finite.of_injective e e.injective

/-- Finiteness in all degrees for the original descended sheaf. -/
theorem GenericCurveLocalSystem.compactFinite_of_stacks0GLH
    {U : Scheme.{0}} [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {W : Type} [AddCommGroup W] [Module S W] {ρ : Representation S (GeometricGroup K) W}
    (A : GenericCurveLocalSystem K j ρ) (fin : CompactFinitenessBoundedBelow S) (i : ℕ) :
    Finite ((fourierCompactModuleFunctor j S i).obj A.F) :=
  @Fourier.compactFinite_of_stacks0GLH K S _ _ _ _ _ U _ (lineBase K) (lineProper K) j _ A.F A.lisse fin i

section IntegralCurve
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R

/-- With compact finiteness at the residual coefficient field, the
remaining test on each nontrivial simple constituent is its Euler formula. -/
theorem DescendedCurveCohomology.curveFormula_of_stacks0GLH (odd : ringChar k ≠ 2)
    (fin : CompactFinitenessBoundedBelow (κ))
    (formula : letI := Fintype.ofEquiv P D.boundary
      ∀ {M : Type} [AddCommGroup M] [Module (κ) M] [FiniteDimensional (κ) M]
        (σ : Representation (κ) (GeometricGroup (Alg k)) M) (A : GenericCurveLocalSystem (Alg k) D.u σ),
        GenericSubquotient (extendLattice (κ) Q.ρ) σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
          A.eulerPoincare (Q.O ∘ D.boundary.symm)) : CurveFormula E L := by
  let := Fintype.ofEquiv P D.boundary
  apply D.curveFormula_of_irreducible odd
  intro M _ _ _ σ A sub simple nontrivial
  exact ⟨fun i _ ↦ A.compactFinite_of_stacks0GLH fin i,formula σ A sub simple nontrivial⟩

local notation "closedPlaces" => punctures (Alg k) D.u

/-- The first compact rank relation for the nontrivial simple
constituents of the original integral lattice, on its own open. -/
def DescendedCurveCohomology.firstRankTests : Prop :=
  letI := Fintype.ofEquiv P D.boundary
  ∀ {M : Type} [AddCommGroup M] [Module (κ) M] [FiniteDimensional (κ) M]
    (σ : Representation (κ) (GeometricGroup (Alg k)) M) (A : GenericCurveLocalSystem (Alg k) D.u σ),
    GenericSubquotient (extendLattice (κ) Q.ρ) σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
    (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
      finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 2).obj A.F) +
        (finrank (κ) M : ℝ) * (Nat.card (closedPlaces) - 2) +
          ∑ x, (coefficientSwan (Q.O (D.boundary.symm x)) σ).toReal

/-- Finiteness of the actual compact groups and vanishing in degree
zero reduce the residual Euler tests to the first compact rank. -/
theorem DescendedCurveCohomology.irreducibleTests_iff_firstRank :
    D.irreducibleTests ↔ D.firstRankTests := by
  let := Fintype.ofEquiv P D.boundary
  constructor
  · intro tests M _ _ _ σ A occurs simple nontrivial
    exact (A.eulerPoincare_iff_firstRank nontrivial _).mp (tests σ A occurs simple nontrivial).2
  · intro tests M _ _ _ σ A occurs simple nontrivial
    refine ⟨fun i _ ↦ A.compactFinite i, (A.eulerPoincare_iff_firstRank nontrivial _).mpr ?_⟩
    exact tests σ A occurs simple nontrivial

/-- Integral curve models, with only a first-cohomology computation
on nontrivial simple constituents of the non-2-group residual images. -/
def IntegralCurveFirstRankModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range → D.firstRankTests

theorem descentModels_of_firstRankModels (models : IntegralCurveFirstRankModels E) : IntegralCurveDescentModels E := by
  apply descentModels_of_irreducibleModels
  intro k _ _ P L odd
  obtain ⟨Q,D,test⟩ := models k P L odd
  exact ⟨Q,D,fun h ↦ D.irreducibleTests_iff_firstRank.mpr (test h)⟩

end IntegralCurve

end DimensionGrowth.Fourier
